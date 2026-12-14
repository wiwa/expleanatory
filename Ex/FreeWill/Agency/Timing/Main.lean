module

public import Ex.FreeWill.Agency.Timing.Mixed
public import Ex.FreeWill.Agency.Reports

/-!
# A measurable process with a disputed source

In each trial two considerations compete to form an intention. Give them a fixed
joint distribution of readiness times. The investigator can delay either consideration
and read the time, purpose and content of the resulting decision. Trials start afresh.
The delays affect only the named consideration and leave the law of initial times intact.

## Main statements

* `process_iff` gives a test with different report probabilities for any
  two distinct readiness laws, even when both considerations support the same answer.
* `source_still_open` gives a specific ordinary way of forming the decision from
  an outside bit and a rival that uses the proposed personal bit. Their timing
  and purpose predictions agree on the entire menu. They give opposite answers
  about exact control of a decision between conflicting reasons.
* `bounded_iff` and `feasible_iff` characterize what a bounded timing experiment
  identifies and which tables of predicted rates can arise in this model.
* `conflict_bound` and `waiting_predicts_conflict` give a predeclared statistical
  test and a rival that always satisfies its rejection condition.
  `mixed_rates` fits the proposed probabilities themselves.

The selective delays are hypothetical. In `source_still_open`, two specified
programs agree even under those delays.
-/

@[expose] public section

namespace Ex.FreeWill.Agency.Timing

open Evidence Choice

/-- At most one delay is nonzero. -/
abbrev Test := {d : Delay // Selective d}

/-- Fresh readiness times come from the same law at each selected delay.
An adaptive plan can still choose its delays using earlier observations. -/
noncomputable def trials (supports : Bool → Bool) (p : PMF Times) : Law Test Decision :=
  fun _ d => p.map (commit supports d.val)

/-- A delay and a threshold on the reported time give a joint upper tail of
the two readiness times. These tails determine the probabilities of exact pairs. -/
theorem process_iff (supports : Bool → Bool) (p q : PMF Times) :
    (∀ plan : Plan Test Decision Bool,
      plan.run (trials supports p) [] = plan.run (trials supports q) []) ↔ p = q := by
  rw [adaptive_iff]
  constructor
  · intro agree
    apply (timing_iff p q).mp
    intro d one t
    have same : p.map (commit supports d) = q.map (commit supports d) :=
      agree [] one_ne_zero ⟨d, one⟩
    let test := fun r : Decision => decide (t ≤ r.tick)
    have timing := congrArg (PMF.map test) same
    rw [PMF.map_comp, PMF.map_comp] at timing
    exact congrArg (fun prob : PMF Bool => prob true) timing
  · rintro rfl _ _ _
    rfl

/-- The selected bit gives one consideration a one-tick head start. -/
def priority (b : Bool) : Times := if b then (2, 1) else (1, 2)

/-- Baseline selection in the absence of delays with conflicting considerations.
Changing the selected bit's value changes the order of arrival. -/
def decideBy (select : Inputs → Bool) (x : Inputs) : Bool :=
  (commit id (0, 0) (priority (select x))).answer

/-- All four pairs of inputs are admitted for the baseline comparison.
On experimental trials give the two bits independent draws with the same law.
The two programs make the same predictions for any fixed assignment of reasons to answers. -/
theorem source_still_open (p : PMF Bool) :
    let readiness := fun f : Inputs → Bool => (copies p).map (priority ∘ f)
    (∀ x, ExactChoice (decideBy Prod.fst) Prod.fst Prod.snd x ∧
      ¬ ExactChoice (decideBy Prod.snd) Prod.fst Prod.snd x) ∧
    (∀ supports (plan : Plan Test Decision Bool),
      plan.run (trials supports (readiness Prod.fst)) [] =
        plan.run (trials supports (readiness Prod.snd)) []) := by
  intro readiness
  have baseline (f : Inputs → Bool) : decideBy f = f := by
    funext x
    unfold decideBy
    cases f x <;> rfl
  rw [baseline, baseline]
  refine ⟨opposed_credit, fun supports => (process_iff supports _ _).mpr ?_⟩
  obtain ⟨first, second⟩ := copies_marginals p
  rw [show readiness Prod.fst = ((copies p).map Prod.fst).map priority from
        (PMF.map_comp _ _ _).symm,
      show readiness Prod.snd = ((copies p).map Prod.snd).map priority from
        (PMF.map_comp _ _ _).symm, first, second]

/--
info: 'Ex.FreeWill.Agency.Timing.process_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms process_iff

/--
info: 'Ex.FreeWill.Agency.Timing.source_still_open' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms source_still_open

end Ex.FreeWill.Agency.Timing
