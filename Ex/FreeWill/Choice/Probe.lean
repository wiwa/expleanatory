module

public import Ex.FreeWill.Choice.Chance
public import Ex.FreeWill.Choice.Commitments

/-!
# What changes when the candidate contribution is varied?

Suppose an intervention can set the proposed source to each value while sampling the
residual uniformly from the same finite set. Record its exact rates and the one actual run.
Even these ideal experiments leave open how responses at different settings pair up
at a particular residual. Here we give a rule that fits the two original commitments.

## Main statements

* `Trial.probe_compatible_fits` and `Trial.probe_conclusive_fits` show how two rules
  on these data can distinguish the required cases.
* `Trial.residual_chance_excludes_exact` isolates the stronger stochastic premise needed
  to rule out exact resolution by this source.
-/

namespace Ex.FreeWill.Choice

universe u v w

/-- The observed decision and both realized inputs, plus the chance of `true` for each
setting of the source at this history. -/
public structure Probe (H : Type u) (A : Type v) (U : Type w) where
  history : H
  source : A
  residual : U
  decision : Bool
  rate : A → ℚ

variable {H : Type u} {A : Type v} {U : Type w}

/-- For a probe from a finite uniform trial, the actual setting guarantees the actual
decision and another setting can give the opposite. -/
@[expose] public def Probe.Compatible (p : Probe H A U) : Prop :=
  p.rate p.source = (if p.decision then 1 else 0) ∧
    ∃ a, p.rate a ≠ (if p.decision then 1 else 0)

/-- For a probe from a finite uniform trial, the actual setting guarantees the actual
decision and another setting guarantees the opposite. -/
@[expose] public def Probe.Conclusive (p : Probe H A U) : Prop :=
  p.rate p.source = (if p.decision then 1 else 0) ∧
    ∃ a, p.rate a = (if !p.decision then 1 else 0)

namespace Trial

variable [Fintype U] [Nonempty U]

/-- The same residual law is used under every intervention. -/
@[expose] public def probe (t : Trial H A U Bool) : Probe H A U :=
  ⟨t.history, t.source, t.residual, t.actual, fun a => chance (t.response a)⟩

/-- The compatibility condition permits the decisive residual to depend on the setting. -/
public theorem compatible_iff (t : Trial H A U Bool) :
    t.probe.Compatible ↔ (∀ u, t.response t.source u = t.actual) ∧
      ∃ a u, t.response a u ≠ t.actual := by
  refine and_congr (fixed_iff_endpoint _ _).symm (exists_congr fun a => ?_)
  exact (not_congr (fixed_iff_endpoint (t.response a) t.actual).symm).trans not_forall

/-- The conclusive condition requires a single alternative setting to work at every residual. -/
public theorem conclusive_iff (t : Trial H A U Bool) :
    t.probe.Conclusive ↔ (∀ u, t.response t.source u = t.actual) ∧
      ∃ a, ∀ u, t.response a u ≠ t.actual := by
  refine and_congr (fixed_iff_endpoint _ _).symm (exists_congr fun a => ?_)
  refine (fixed_iff_endpoint (t.response a) (!t.actual)).symm.trans ?_
  have opposite (x y : Bool) : (x = !y) ↔ x ≠ y := by cases x <;> cases y <;> decide
  exact forall_congr' fun _ => opposite _ _

/-- A trial with exact resolution must pass the compatibility test. -/
public theorem Exact.compatible {t : Trial H A U Bool} (credit : t.Exact) : t.probe.Compatible := by
  obtain ⟨⟨a, changed⟩, fixed⟩ := credit
  exact (compatible_iff t).mpr ⟨fixed, a, t.residual, changed⟩

/-- Counting all compatible cases as positive honors both required judgments.
This leaves room to credit some mixed cases. -/
public theorem probe_compatible_fits :
    (tests (H := H) (A := A) (U := U) (D := Bool)).Fits (Probe.Compatible ∘ probe) := by
  constructor
  · exact fun _ h => (SourceOnly.exact h).compatible
  · intro t invariant credit
    obtain ⟨fixed, a, u, changed⟩ := (compatible_iff t).mp credit
    exact changed ((invariant a u).trans (fixed u))

/-- Crediting only conclusive cases also works. The pure positive case makes the
alternative setting reliable across all residuals. -/
public theorem probe_conclusive_fits :
    (tests (H := H) (A := A) (U := U) (D := Bool)).Fits (Probe.Conclusive ∘ probe) := by
  constructor
  · intro t pureSource
    obtain ⟨⟨a, changed⟩, fixed⟩ := (SourceOnly.exact pureSource)
    apply (conclusive_iff t).mpr
    exact ⟨fixed, a, fun u same => changed ((pureSource.2 a t.residual u).trans same)⟩
  · intro t invariant credit
    obtain ⟨_, a, changed⟩ := (conclusive_iff t).mp credit
    exact changed t.residual (invariant a t.residual)

/-- A nontrivial chance when the source is set to the actual contribution precludes
exact resolution. A marginal that averages over contributions can hide this distinction. -/
public theorem residual_chance_excludes_exact (t : Trial H A U Bool)
    (positive : 0 < t.probe.rate t.source) (below : t.probe.rate t.source < 1) :
    ¬ t.Exact := by
  intro exactCredit
  have endpoint := (fixed_iff_endpoint _ _).mp exactCredit.2
  change t.probe.rate t.source = _ at endpoint
  split at endpoint
  · exact below.ne endpoint
  · exact positive.ne' endpoint

/--
info: 'Ex.FreeWill.Choice.Trial.probe_compatible_fits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms probe_compatible_fits

/--
info: 'Ex.FreeWill.Choice.Trial.probe_conclusive_fits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms probe_conclusive_fits

/--
info: 'Ex.FreeWill.Choice.Trial.residual_chance_excludes_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms residual_chance_excludes_exact

end Trial
end Ex.FreeWill.Choice
