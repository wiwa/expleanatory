module

public import Ex.FreeWill.Evidence.Detection
public import Ex.FreeWill.Evidence.Update

/-!
# What can evidence about the decision discriminate?

An observation can include the intention, its timing, its purpose, or a report of agency.
Specify the permitted tests, what they record, and a discrete prediction for each next
observation after earlier tests. This model does not assign probabilities to bare possibilities.

## Main statements

* `adaptive_iff` characterizes indistinguishability by adaptive experiments with a binary final report.
  Only positive-probability histories matter. A disagreement has a prescribed record as witness.
* `randomized_reports_agree` allows randomization over plans and arbitrary discrete reports.
* `no_evidence_iff` gives the exact condition for every such binary report with positive
  predictive probability to leave a specified discrete prior unchanged.

A difference in predictions is an opportunity to obtain evidence. It gives no
guarantee of correct identification from a single observation.
-/

namespace Ex.FreeWill.Evidence

variable {T O V H : Type*}

/-- If some prescribed record has a different probability, a plan can report
whether that record occurred. The final report can therefore be binary. -/
public theorem adaptive_iff (p q : Law T O) :
    (∀ plan : Plan T O Bool, plan.run p [] = plan.run q []) ↔ Agree p q := by
  refine ⟨fun matchAll => (likelihood_eq_iff p q).mp ?_,
    fun agree plan => plan.run_eq agree [] one_ne_zero⟩
  funext h
  rw [← confirm_probability, ← confirm_probability q, matchAll]

/-- Mix adaptive experiments by an external random choice with the same distribution
under both hypotheses. The report may include the whole transcript. -/
public theorem randomized_reports_agree {p q : Law T O} (agree : Agree p q)
    (plans : PMF (Plan T O V)) :
    plans.bind (fun plan => plan.run p []) = plans.bind (fun plan => plan.run q []) := by
  exact congrArg plans.bind (funext fun plan => plan.run_eq agree [] one_ne_zero)

/-- Every update from experiments with a binary final report is neutral iff the supported
hypotheses agree on reachable next observations. Fix the menu and the laws in advance. -/
public theorem no_evidence_iff (prior : PMF H) (law : H → Law T O) :
    (∀ (plan : Plan T O Bool) (v : Bool)
      (seen : v ∈ (prior.bind fun i => plan.run (law i) []).support),
      posterior prior (fun i => plan.run (law i) []) v seen = prior) ↔
    ∀ i ∈ prior.support, ∀ j ∈ prior.support, Agree (law i) (law j) := by
  constructor
  · intro unchanged i hi j hj
    refine (adaptive_iff _ _).mp fun plan => ?_
    exact (no_update_iff prior _).mp (unchanged plan) i hi j hj
  · intro agree plan
    exact (no_update_iff prior _).mpr fun i hi j hj =>
      (adaptive_iff _ _).mpr (agree i hi j hj) plan

/--
info: 'Ex.FreeWill.Evidence.adaptive_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_iff

/--
info: 'Ex.FreeWill.Evidence.randomized_reports_agree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms randomized_reports_agree

/--
info: 'Ex.FreeWill.Evidence.no_evidence_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_evidence_iff

end Ex.FreeWill.Evidence
