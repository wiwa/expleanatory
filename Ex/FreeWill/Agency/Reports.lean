module

public import Ex.FreeWill.Agency.Main

/-!
# Is the experience of deciding a discriminating observation?

The proposed personal and residual bits are independent draws from a common law.
Arbitrary reports conditioned only on the decision can be informative about the
answer and useless for distinguishing the sources. Even one extra bit can suffice
if it tracks a named input. A direct observation of which mechanism fired can
also violate the shared-channel assumption itself.

## Main statements

* `any_bias` realizes any binary rate on both sides with the same additional reports.
* `source_measurement` tests a report of the first input. Equal separate distributions
  can hide the entire distinction in their correlation with the decision.
* `different_channels` drops the assumption that the hypotheses agree on how the
  extra evidence is produced once the inputs and answer are specified.
-/

@[expose] public section

namespace Ex.FreeWill.Agency

/-- Independent copies with an arbitrary common law. -/
noncomputable def copies {α : Type*} (p : PMF α) : PMF (α × α) :=
  p.bind fun a => p.map (Prod.mk a)

theorem copies_apply {α : Type*} (p : PMF α) (a u : α) : copies p (a, u) = p a * p u := by
  classical
  rw [copies, PMF.bind_apply, tsum_eq_single a]
  · simp
  · intro b ne
    simp [Ne.symm ne]

/-- Each of the two candidates has the same marginal distribution. -/
theorem copies_marginals {α : Type*} (p : PMF α) :
    (copies p).map Prod.fst = p ∧ (copies p).map Prod.snd = p := by
  constructor
  · have project (a : α) : p.map (fun _ => a) = PMF.pure a := PMF.map_const _ _
    simp [copies, PMF.map_bind, PMF.map_comp, Function.comp_def, project]
  · simp [copies, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact PMF.map_id _

variable {V : Type*}

/-- The extra record may depend arbitrarily on the selected answer, including
jointly reported purpose, elapsed deliberation time and sense of agency.
The matching conclusion depends on the same conditional report law. -/
theorem any_bias (p : PMF Bool) (report : Bool → PMF V) :
    let extra : Channel V := fun _ => report
    let direct := observe (copies p) extra Prod.fst
    let bypass := observe (copies p) extra Prod.snd
    direct = bypass ∧ direct.map Prod.fst = p ∧ bypass.map Prod.fst = p := by
  intro extra direct bypass
  have same : direct = bypass :=
    (indistinguishable_iff _ _).mpr
      ⟨by rw [copies_apply, copies_apply, mul_comm], fun _ _ => rfl⟩
  have decisions : direct.map Prod.fst = p := by
    have projection (a : Bool) : (report a).map (fun _ => a) = PMF.pure a :=
      PMF.map_const _ _
    simp only [direct, observe, extra, PMF.map_bind, PMF.map_comp, projection, copies,
      PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_const, PMF.bind_pure]
  exact ⟨same, decisions, same ▸ decisions⟩

/-- A measurement of A, assumed independently available in both hypotheses. -/
noncomputable def readFirst : Channel Bool := fun x _ => PMF.pure x.1

/-- The same input and decision marginals. A positive chance of input disagreement
suffices for the paired observation to distinguish these particular hypotheses. -/
theorem source_measurement (p : PMF Bool) (no : p false ≠ 0) (yes : p true ≠ 0) :
    let direct := observe (copies p) readFirst Prod.fst
    let bypass := observe (copies p) readFirst Prod.snd
    direct.map Prod.fst = p ∧ bypass.map Prod.fst = p ∧
    direct.map Prod.snd = p ∧ bypass.map Prod.snd = p ∧ direct ≠ bypass := by
  intro direct bypass
  obtain ⟨first, second⟩ := copies_marginals p
  have read (f : Inputs → Bool) :
      observe (copies p) readFirst f = (copies p).map (fun x => (f x, x.1)) := by
    simp [observe, readFirst, PMF.map, Function.comp_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show direct = _ from read _, PMF.map_comp]
    exact first
  · rw [show bypass = _ from read _, PMF.map_comp]
    exact second
  · rw [show direct = _ from read _, PMF.map_comp]
    exact first
  · rw [show bypass = _ from read _, PMF.map_comp]
    exact first
  · intro same
    have impossible := ((indistinguishable_iff _ _).mp same).2
      (by rw [copies_apply]; exact mul_ne_zero no yes) false
    simpa [readFirst] using congrArg (fun q : PMF Bool => q false) impossible

/-- Both inputs and both decisions can be identical yet a direct route log exposes
which input was read. Its conditional law differs across the two hypotheses. -/
theorem different_channels :
    let p := PMF.pure (true, true)
    let extra := fun log : Bool => fun (_ : Inputs) (_ : Bool) => PMF.pure log
    (∀ log, SwapSymmetric p (extra log)) ∧
      observe p (extra true) Prod.fst ≠ observe p (extra false) Prod.snd := by
  intro p extra
  refine ⟨fun _ => ⟨by simp [p], fun _ _ => rfl⟩, ?_⟩
  intro same
  simpa [observe, p, extra] using congrArg (fun q : PMF (Bool × Bool) => q (true, true)) same

/--
info: 'Ex.FreeWill.Agency.any_bias' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms any_bias

/--
info: 'Ex.FreeWill.Agency.source_measurement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms source_measurement

/--
info: 'Ex.FreeWill.Agency.different_channels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms different_channels

end Ex.FreeWill.Agency
