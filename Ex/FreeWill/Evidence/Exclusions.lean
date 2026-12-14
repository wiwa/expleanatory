module

public import Ex.FreeWill.Evidence.Permissions

/-!
# Prohibitions, decisive tests and adaptive questions

Two permissions-only examples. In the first a single yes rules out one account,
but no observation is guaranteed to distinguish them. In the second, both accounts
allow either initial cue. A matching follow-up query separates them for certain.
A preselected sequence of tests always admits at least one common record.

## Main statements

* `one_sided_exclusion` tests the difference between permission and positive mass.
* `adaptation_can_be_essential` gives a two-question experiment and proves the
  failure of every fixed sequence, even with arbitrarily many later questions.
-/

@[expose] public section

namespace Ex.FreeWill.Evidence

/-- An unrestricted binary report at every question. -/
def unrestricted : Permissions Unit Bool :=
  ⟨fun _ _ => True, fun _ => ⟨false, trivial⟩⟩

/-- Only negative reports are permitted. -/
def onlyNo : Permissions Unit Bool := Replay.ofPolicy fun _ => false

/-- A yes falsifies the second account. A common completion always reports no.
If every permitted answer had to have positive mass, that completion would fail. -/
theorem one_sided_exclusion :
    unrestricted.possible ([], ()) true ∧ ¬ onlyNo.possible ([], ()) true ∧
      ¬ Decisive unrestricted onlyNo [] ∧
      ∀ law, Completes law onlyNo → true ∉ (law [] ()).support := by
  obtain ⟨law, fits⟩ := completion_exists onlyNo
  have cannot : ¬ onlyNo.possible ([], ()) true := Ne.symm Bool.false_ne_true
  exact ⟨trivial, cannot, (common_completion_iff _ _).mp ⟨law, fun _ _ _ _ _ => trivial, fits⟩,
    fun _ compatible yes => cannot (compatible [] one_ne_zero () true yes)⟩

/-- First report a cue. Only the second test can reveal the hypothesis, and only if
it matches the cue. Subsequent questions always return false. -/
def keyed (hypothesis : Bool) : Permissions Bool Bool where
  possible request o := match request.1 with
    | [] => True
    | [(_, cue)] => o = (hypothesis && request.2 == cue)
    | _ :: _ :: _ => o = false
  hasChoice := by
    rintro ⟨(_ | ⟨⟨_, cue⟩, (_ | _)⟩), t⟩
    · exact ⟨false, trivial⟩
    · exact ⟨_, rfl⟩
    · exact ⟨false, rfl⟩

/-- A pair of accounts can give the same record on these tests, in chronological order. -/
def CommonPath {T O : Type*} (a b : Permissions T O) (h : Record T O) : List T → Prop
  | [] => True
  | t :: ts => ∃ o, a.possible (h, t) o ∧ b.possible (h, t) o ∧
      CommonPath a b ((t, o) :: h) ts

private theorem common_rest (ts : List Bool) (h : Record Bool Bool) (two : 2 ≤ h.length) :
    CommonPath (keyed false) (keyed true) h ts := by
  induction ts generalizing h with
  | nil => trivial
  | cons t ts ih =>
    rcases h with _ | ⟨a, (_ | ⟨b, h⟩)⟩
    · exact absurd two (by decide)
    · exact absurd two (by simp)
    exact ⟨false, rfl, rfl, ih _ (by simp)⟩

/-- For any fixed second test, the opposite cue conceals the hypothesis.
Observing the cue and choosing the second test accordingly always succeeds. -/
theorem adaptation_can_be_essential :
    Decisive (keyed false) (keyed true) [] ∧
      ∀ ts, CommonPath (keyed false) (keyed true) [] ts := by
  constructor
  · refine ⟨.ask false fun cue => .ask cue Plan.report, ?_, ?_⟩
    · exact fun _ _ _ answer => answer
    · intro cue _ o answer
      change o = (true && cue == cue) at answer
      change o = true
      simpa using answer
  · rintro (_ | ⟨first, (_ | ⟨secondTest, ts⟩)⟩)
    · trivial
    · exact ⟨false, trivial, trivial, trivial⟩
    · refine ⟨!secondTest, trivial, trivial, false, rfl, ?_, common_rest ts _ (by simp)⟩
      cases secondTest <;> rfl

/--
info: 'Ex.FreeWill.Evidence.one_sided_exclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_sided_exclusion

/--
info: 'Ex.FreeWill.Evidence.adaptation_can_be_essential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adaptation_can_be_essential

end Ex.FreeWill.Evidence
