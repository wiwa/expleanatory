module

public import Ex.FreeWill.Choice.Sampling
public import Ex.FreeWill.Choice.Source
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The same binary law can support opposing source judgments

Give the observer every permission and exact marginal probability at every history, plus
both inputs and the decision on the actual run. The two inputs range independently over
the closed unit interval with uniform laws. At any open history, every consistent record
fits one model that reads only the personal input and another that reads only the residual.
The construction can change a response at isolated points. It assumes no regularity beyond
measurability of the decision event in the inputs.

## Main statements

* `stochastic_sources_iff` characterizes the records admitting these opposing models.
-/

namespace Ex.FreeWill.Choice.Trial

open MeasureTheory
open scoped unitInterval

universe u

variable {H : Type u} {r : Replay H Bool} {p : H → I} {h : H} {d : Bool}

private theorem swap_preserves (a b : I) :
    MeasurePreserving (Equiv.swap a b) volume volume := by
  apply (MeasurePreserving.id volume).congr
  · rw [funext (Equiv.swap_apply_def a b)]
    exact Measurable.ite measurableSet_eq measurable_const
      (Measurable.ite measurableSet_eq measurable_const measurable_id)
  · filter_upwards [volume.ae_ne a, volume.ae_ne b] with x ha hb
    exact (Equiv.swap_apply_of_ne_of_ne ha hb).symm

/-- Place a permitted decision at the prescribed sample. Swapping two points preserves
the uniform law and every permitted answer, including those of probability zero. -/
private theorem anchored (compatible : AdmitsRates r p) (actual : r.possible h d) (input : I) :
    ∃ f : Choice H (fun D => I → D) Bool, HasRates volume f p ∧
      Represents r id f (fun row answer => ∃ s, answer = row s) ∧ f h input = d := by
  obtain ⟨f, rates, faithful⟩ := (sampling_iff r p).mpr compatible
  obtain ⟨s, chosen⟩ := (faithful h d).mp actual
  refine ⟨_, rates.precomp (swap_preserves input s), ?_, ?_⟩
  · intro i b
    rw [faithful i b]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := (Equiv.swap input s).surjective x
      exact ⟨y, hx⟩
    · rintro ⟨y, hy⟩
      exact ⟨Equiv.swap input s y, hy⟩
  · rw [Equiv.swap_apply_left]
    exact chosen.symm

/-- Fix all reported data, even unequal actual values of the personal input and residual.
Opposite source judgments are both possible exactly when the rates respect permissions,
the observed decision is permitted and some alternative is permitted at the same history.
The two models need not agree on the other input-output pairs. -/
public theorem stochastic_sources_iff (r : Replay H Bool) (p : H → I) (h : H) (d : Bool)
    (a u : I) :
    (∃ direct bypass : Trial H I I Bool,
      direct.Matches r h d ∧ direct.SourceOnly ∧ HasRates volume direct.program p ∧
      direct.source = a ∧ direct.residual = u ∧
      bypass.Matches r h d ∧ bypass.SourceInvariant ∧ HasRates volume bypass.program p ∧
      bypass.source = a ∧ bypass.residual = u) ↔
      AdmitsRates r p ∧ r.possible h d ∧ r.HasAlternatives h := by
  constructor
  · rintro ⟨direct, _, matchesR, only, rates, _⟩
    refine ⟨rates.admissible ?_, sensitivity_requires_alternative matchesR only.exact.1⟩
    exact fun i pair => (matchesR.2.2 i _).mpr ⟨pair, rfl⟩
  · rintro ⟨compatible, actual, x, y, hx, hy, different⟩
    obtain ⟨f, frates, fspec, fa⟩ := anchored compatible actual a
    obtain ⟨g, grates, gspec, gu⟩ := anchored compatible actual u
    let direct : Trial H I I Bool := ⟨fun i pair => f i pair.1, h, a, u⟩
    let bypass : Trial H I I Bool := ⟨fun i pair => g i pair.2, h, a, u⟩
    refine ⟨direct, bypass, ⟨rfl, fa, ?_⟩, ⟨?_, fun _ _ _ => rfl⟩,
      frates.precomp measurePreserving_fst, rfl, rfl, ⟨rfl, gu, ?_⟩, fun _ _ => rfl,
      grates.precomp measurePreserving_snd, rfl, rfl⟩
    · intro i b
      rw [fspec i b]
      exact ⟨fun ⟨s, hs⟩ => ⟨(s, u), hs⟩, fun ⟨pair, hp⟩ => ⟨pair.1, hp⟩⟩
    · obtain ⟨s, hs⟩ := (fspec h x).mp hx
      obtain ⟨t, ht⟩ := (fspec h y).mp hy
      exact ⟨s, t, u, u, fun same => different (hs.trans (same.trans ht.symm))⟩
    · intro i b
      rw [gspec i b]
      exact ⟨fun ⟨s, hs⟩ => ⟨(a, s), hs⟩, fun ⟨pair, hp⟩ => ⟨pair.2, hp⟩⟩

/--
info: 'Ex.FreeWill.Choice.Trial.stochastic_sources_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stochastic_sources_iff

end Ex.FreeWill.Choice.Trial
