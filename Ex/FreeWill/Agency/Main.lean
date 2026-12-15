module

public import Ex.FreeWill.Agency.Observation
public import Ex.FreeWill.Choice.Main
public import Ex.FreeWill.Evidence.Repetition

/-!
# Which signal did the decision follow?

One rule copies the signal A attributed to the person. The other copies an
outside signal U. When the signals agree, both give the same decision D.
All four pairs of bits are admissible, even if an experiment samples only some of them.

For each test, both models use the same distribution of inputs and the same
procedure for recording evidence given the inputs and decision. Both the
distribution and the procedure can depend on earlier observations.

## Main statements

* `opposed_credit` gives opposite verdicts under the proposed attribution.
  Whether A really belongs to the person is a further question.
* `agreement_iff` determines when even adaptive experiments cannot distinguish
  the response tables. The conditions concern only reachable records.
* `reliable_separation_iff` says exactly when some plan with independent restarts
  can discriminate the given pair to any requested positive error tolerance.
-/

namespace Ex.FreeWill.Agency

open Evidence

/-- At every actual pair copying the proposed source passes and copying the residual fails.
A pair with equal bits also produces the same actual decision. -/
public theorem opposed_credit (actual : Inputs) :
    Choice.ExactChoice Prod.fst Prod.fst Prod.snd actual ∧
    ¬ Choice.ExactChoice Prod.snd Prod.fst Prod.snd actual := by
  refine ⟨⟨⟨(!actual.1, actual.2), rfl, (Bool.not_eq_self _).mp⟩, fun _ same => same⟩, ?_⟩
  rintro ⟨⟨_, same, diff⟩, _⟩
  exact diff same

variable {T V : Type*}
  (inputs : Record T (Bool × V) → T → PMF Inputs)
  (extra : Record T (Bool × V) → T → Channel V)

/-- Each test uses the specified conditional distribution of inputs, which can
include dependence on past results. It records D and the additional information. -/
@[expose] public noncomputable def experiment (select : Inputs → Bool) : Law T (Bool × V) :=
  fun h t => observe (inputs h t) (extra h t) select

/-- An exact description of the tests that leave the hypotheses tied. The conditional
channel may record arbitrary joint information, including a first-person report. -/
public theorem agreement_iff :
    Agree (experiment inputs extra Prod.fst) (experiment inputs extra Prod.snd) ↔
    ∀ h, likelihood (experiment inputs extra Prod.fst) h ≠ 0 →
      ∀ t, SwapSymmetric (inputs h t) (extra h t) := by
  exact forall_congr' fun _ => imp_congr_right fun _ =>
    forall_congr' fun _ => indistinguishable_iff _ _

/-- The ability to drive both errors down with independent repetitions is equivalent
to violating symmetry at some reachable test. The sample size can depend on the laws. -/
public theorem reliable_separation_iff :
    let direct := experiment inputs extra Prod.fst
    let bypass := experiment inputs extra Prod.snd
    (∃ plan : Plan T (Bool × V) Bool, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      ∃ s : Set (Fin n → Bool), (repeats (plan.run direct []) n).real s < ε ∧
        (repeats (plan.run bypass []) n).real sᶜ < ε) ↔
    ∃ h t, likelihood direct h ≠ 0 ∧ ¬ SwapSymmetric (inputs h t) (extra h t) := by
  intro direct bypass
  rw [reliable_iff, agreement_iff]
  push Not
  exact exists_congr fun _ => ⟨fun ⟨h, t, ne⟩ => ⟨t, h, ne⟩, fun ⟨t, h, ne⟩ => ⟨h, t, ne⟩⟩

/--
info: 'Ex.FreeWill.Agency.opposed_credit' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms opposed_credit

/--
info: 'Ex.FreeWill.Agency.agreement_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms agreement_iff

/--
info: 'Ex.FreeWill.Agency.reliable_separation_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reliable_separation_iff

end Ex.FreeWill.Agency
