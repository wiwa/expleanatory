module

public import Ex.FreeWill.Choice.Probe
public import Mathlib.Order.UpperLower.Basic

/-!
# A known ordering of the residual can identify the whole response

Suppose lower values of the same measured residual always favor `true`, for every
setting of the proposed source. Under a finite uniform law, a rate then determines
an initial segment of the residual order. This adds a constraint on how responses
pair across settings. The actual residual value is part of the probe.

## Main statements

* `ordered_probes_identify_response` gives equality on every input pair at the actual history.
* `ordered_probes_identify_exact` transfers exact credit between matching ordered models.
* `ordered_example_needs_order` exhibits exact credit outside the unconditional lower bound.
-/

namespace Ex.FreeWill.Choice.Trial

universe u v w

variable {H : Type u} {A : Type v} {U : Type w} [LinearOrder U]

/-- At each setting, lowering the residual preserves `true`. The order and direction
are fixed across all candidate explanations. -/
@[expose] public def Ordered (t : Trial H A U Bool) : Prop :=
  ∀ a, IsLowerSet {u | t.response a u = true}

variable [Fintype U] [Nonempty U]

private theorem same_row {f g : U → Bool} (hf : IsLowerSet {u | f u = true})
    (hg : IsLowerSet {u | g u = true}) (same : chance f = chance g) : f = g := by
  let row (answer : U → Bool) := Finset.univ.filter fun u => answer u = true
  have size : (Fintype.card U : ℚ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have counts : (row f).card = (row g).card :=
    Nat.cast_injective (R := ℚ) ((div_left_inj₀ size).mp same)
  have rows : row f = row g := by
    have lower (r : U → Bool) : (↑(row r) : Set U) = {u | r u = true} := by
      ext u
      simp [row]
    rw [← lower f] at hf
    rw [← lower g] at hg
    rcases hf.total hg with subset | subset
    · exact Finset.eq_of_subset_of_card_le subset counts.ge
    · exact (Finset.eq_of_subset_of_card_le subset counts.le).symm
  funext u
  have iffTrue : (u ∈ row f) ↔ (u ∈ row g) := by rw [rows]
  simpa [row] using iffTrue

/-- Under a common order, equal intervention rates determine the entire response table. -/
public theorem ordered_probes_identify_response {x y : Trial H A U Bool}
    (hx : x.Ordered) (hy : y.Ordered) (same : x.probe = y.probe) : x.response = y.response :=
  funext fun a => same_row (hx a) (hy a) (congrArg (fun p => p.rate a) same)

/-- The same measured pair of inputs now singles out the same actual comparison. -/
public theorem ordered_probes_identify_exact {x y : Trial H A U Bool}
    (hx : x.Ordered) (hy : y.Ordered) (same : x.probe = y.probe) : x.Exact ↔ y.Exact := by
  have source : x.source = y.source := congrArg Probe.source same
  have residual : x.residual = y.residual := congrArg Probe.residual same
  simp only [Exact, Sensitive, actual, ordered_probes_identify_response hx hy same, source, residual]

/-- At setting zero the answer is always false. Setting one accepts the lower of two
residuals and changes the actual answer. The raw rates alone lack an opposite guarantee. -/
public theorem ordered_example_needs_order :
    ∃ t : Trial Unit Bool (Fin 2) Bool, t.Ordered ∧ t.Exact ∧ ¬ t.probe.Conclusive := by
  let t : Trial Unit Bool (Fin 2) Bool :=
    ⟨fun _ pair => pair.1 && threshold 1 pair.2, (), false, 0⟩
  refine ⟨t, ?_, ⟨⟨true, by decide⟩, fun _ => rfl⟩, ?_⟩
  · intro a
    unfold IsLowerSet
    cases a <;> decide
  · intro conclusive
    obtain ⟨_, a, opposite⟩ := (conclusive_iff t).mp conclusive
    cases a <;> exact opposite 1 rfl

/--
info: 'Ex.FreeWill.Choice.Trial.ordered_probes_identify_response' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ordered_probes_identify_response

/--
info: 'Ex.FreeWill.Choice.Trial.ordered_probes_identify_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ordered_probes_identify_exact

/--
info: 'Ex.FreeWill.Choice.Trial.ordered_example_needs_order' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ordered_example_needs_order

end Ex.FreeWill.Choice.Trial
