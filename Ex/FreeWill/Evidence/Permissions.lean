module

public import Ex.FreeWill.Evidence.Main
public import Ex.FreeWill.Replay.Model

/-!
# What if an account supplies no probabilities?

An account permits one or more observations for each test after each record.
It constrains entire finite records through these successive permissions.
At this level there are no further restrictions linking conditional probabilities.
A completion assigns probabilities, requiring positive mass to imply permission.
It may give zero probability to a permitted answer.

## Main statements

* `common_completion_iff` characterizes when no adaptive test guarantees
  opposite reports. Exactly then a single law fits both accounts.
* `decisive_iff` says that a guaranteed test exists exactly when every pair
  of completions disagrees on a reachable prediction.

The proof asks what must happen if no decisive test can start here.
Whatever we ask, some common answer must keep the test indecisive.
Always choosing such an answer supplies the common law.
-/

@[expose] public section

namespace Ex.FreeWill.Evidence

universe u v

/-- Qualitative predictions about the next observation. The argument of `Replay`
is an experimental record and a specified test, not the entire past of the world. -/
abbrev Permissions (T : Type u) (O : Type v) := Replay (Record T O × T) O

variable {T : Type u} {O : Type v}

/-- A probability law respects the exclusions of the account on its own
positive-probability records. No restriction is inferred at unreachable records. -/
def Completes (law : Law T O) (a : Permissions T O) : Prop :=
  ∀ h, likelihood law h ≠ 0 → ∀ t o, o ∈ (law h t).support → a.possible (h, t) o

/-- Every account admits a completion. It can simply choose one answer at each question. -/
theorem completion_exists (a : Permissions T O) : ∃ law, Completes law a := by
  obtain ⟨reply, allowed⟩ := Classical.axiomOfChoice a.hasChoice
  refine ⟨fun h t => PMF.pure (reply (h, t)), fun h _ t o pos => ?_⟩
  exact ((PMF.mem_support_pure_iff _ _).mp pos).symm ▸ allowed (h, t)

/-- Every permitted path in this experiment gives the specified verdict.
This is stronger than probability one under a particular completion. -/
def Plan.forces (a : Permissions T O) (h : Record T O) (verdict : Bool) : Plan T O Bool → Prop
  | .report b => b = verdict
  | .ask t next => ∀ o, a.possible (h, t) o → (next o).forces a ((t, o) :: h) verdict

/-- A single plan identifies the right account for every permitted sequence.
It reports false for the first and true for the second. -/
def Decisive (a b : Permissions T O) (h : Record T O) : Prop :=
  ∃ plan : Plan T O Bool, plan.forces a h false ∧ plan.forces b h true

variable {a b : Permissions T O} {law : Law T O} {h : Record T O}

/-- A forced conclusion holds for every observation of the report with positive mass. -/
theorem Plan.forces.sound {v : Bool} {plan : Plan T O Bool} (forced : plan.forces a h v)
    (fits : Completes law a) (pos : likelihood law h ≠ 0)
    {w : Bool} (seen : w ∈ (plan.run law h).support) : w = v := by
  induction plan generalizing h with
  | report => exact ((PMF.mem_support_pure_iff _ _).mp seen).trans forced
  | ask t next ih =>
    rw [run, PMF.mem_support_bind_iff] at seen
    obtain ⟨o, possible, rest⟩ := seen
    exact ih o (forced o (fits h pos t o possible)) (mul_ne_zero pos possible) rest

private theorem shared_answer (openTest : ¬ Decisive a b h) (t : T) :
    ∃ o, a.possible (h, t) o ∧ b.possible (h, t) o ∧ ¬ Decisive a b ((t, o) :: h) := by
  by_contra blocked
  have continuePlan (o : O) : ∃ next : Plan T O Bool,
      (a.possible (h, t) o → next.forces a ((t, o) :: h) false) ∧
      (b.possible (h, t) o → next.forces b ((t, o) :: h) true) := by
    by_cases ha : a.possible (h, t) o
    · by_cases hb : b.possible (h, t) o
      · have win : Decisive a b ((t, o) :: h) :=
          Classical.byContradiction fun lose => blocked ⟨o, ha, hb, lose⟩
        obtain ⟨next, left, right⟩ := win
        exact ⟨next, fun _ => left, fun _ => right⟩
      · exact ⟨.report false, fun _ => rfl, fun possible => absurd possible hb⟩
    · exact ⟨.report true, fun possible => absurd possible ha, fun _ => rfl⟩
  obtain ⟨next, wins⟩ := Classical.axiomOfChoice continuePlan
  exact openTest ⟨.ask t next, fun o => (wins o).1, fun o => (wins o).2⟩

/-- At any record without a decisive test there is a common answer that preserves
this property. At other records complete the rule arbitrarily. -/
private theorem choose_reply (a b : Permissions T O) :
    ∃ reply : Record T O → T → O, ∀ h t, ¬ Decisive a b h →
      a.possible (h, t) (reply h t) ∧ b.possible (h, t) (reply h t) ∧
        ¬ Decisive a b ((t, reply h t) :: h) := by
  have existsReply (h : Record T O) (t : T) :
      ∃ o, ¬ Decisive a b h → a.possible (h, t) o ∧ b.possible (h, t) o ∧
        ¬ Decisive a b ((t, o) :: h) := by
    by_cases win : Decisive a b h
    · obtain ⟨o, _⟩ := a.hasChoice (h, t)
      exact ⟨o, fun lose => absurd win lose⟩
    · obtain ⟨o, ok⟩ := shared_answer win t
      exact ⟨o, fun _ => ok⟩
  exact Classical.axiomOfChoice fun h => Classical.axiomOfChoice (existsReply h)

/-- If no qualitative separation is guaranteed, a common law can copy even the
entire adaptive record. Conversely, a common law blocks a guaranteed separation. -/
theorem common_completion_iff (a b : Permissions T O) :
    (∃ law, Completes law a ∧ Completes law b) ↔ ¬ Decisive a b [] := by
  constructor
  · rintro ⟨p, left, right⟩ ⟨plan, no, yes⟩
    obtain ⟨v, seen⟩ := (plan.run p []).support_nonempty
    exact Bool.false_ne_true ((no.sound left one_ne_zero seen).symm.trans
      (yes.sound right one_ne_zero seen))
  · intro start
    obtain ⟨reply, stays⟩ := choose_reply a b
    let p : Law T O := fun h t => PMF.pure (reply h t)
    have openAt (h : Record T O) (pos : likelihood p h ≠ 0) : ¬ Decisive a b h := by
      induction h with
      | nil => exact start
      | cons e h ih =>
        rw [likelihood, mul_ne_zero_iff] at pos
        have same := (PMF.mem_support_pure_iff (reply h e.1) e.2).mp pos.2
        obtain ⟨t, o⟩ := e
        change o = reply h t at same
        subst o
        exact (stays h t (ih pos.1)).2.2
    have both (h : Record T O) (pos : likelihood p h ≠ 0) (t : T) (o : O)
        (seen : o ∈ (p h t).support) : a.possible (h, t) o ∧ b.possible (h, t) o := by
      have same := (PMF.mem_support_pure_iff _ _).mp seen
      have good := stays h t (openAt h pos)
      exact same.symm ▸ And.intro good.1 good.2.1
    exact ⟨p, fun h pos t o seen => (both h pos t o seen).1,
      fun h pos t o seen => (both h pos t o seen).2⟩

/-- Quantify over all probability assignments respecting only the exclusions.
Additional statistical restrictions on a hypothesis would change this test. -/
theorem decisive_iff (a b : Permissions T O) :
    Decisive a b [] ↔ ∀ p q, Completes p a → Completes q b → ¬ Agree p q := by
  constructor
  · rintro ⟨plan, no, yes⟩ p q left right same
    obtain ⟨v, seen⟩ := (plan.run p []).support_nonempty
    have refused := no.sound left one_ne_zero seen
    rw [(adaptive_iff _ _).mpr same plan] at seen
    exact Bool.false_ne_true (refused.symm.trans (yes.sound right one_ne_zero seen))
  · intro differs
    by_contra lose
    obtain ⟨p, left, right⟩ := (common_completion_iff a b).mpr lose
    exact differs p p left right (fun _ _ _ => rfl)

/--
info: 'Ex.FreeWill.Evidence.completion_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms completion_exists

/--
info: 'Ex.FreeWill.Evidence.Plan.forces.sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Plan.forces.sound

/--
info: 'Ex.FreeWill.Evidence.common_completion_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms common_completion_iff

/--
info: 'Ex.FreeWill.Evidence.decisive_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decisive_iff

end Ex.FreeWill.Evidence
