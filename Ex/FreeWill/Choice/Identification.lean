module

public import Ex.FreeWill.Choice.Probe

import Mathlib.Logic.Equiv.Basic

/-!
# When exact resolution can be inferred from intervention rates

We observe one cell of the response table, including both inputs and the decision.
For each row (source setting) we also know the fraction of columns (equally likely
residual values) giving `true`. The frequencies leave one question that matters for credit.
Which residuals at the other settings would give the opposite decision?
Permuting the residuals separately for each setting realizes the two bounds below.
We allow all response tables consistent with the probe, imposing no shape restrictions.

## Main statements

* `exact_possible_iff` characterizes when some matching table gives exact credit.
* `exact_forced_iff` characterizes when every matching table gives exact credit.
* `same_probes_opposite_credit` witnesses the gap with two binary inputs.
-/

namespace Ex.FreeWill.Choice.Trial

universe u v w

variable {H : Type u} {A : Type v} {U : Type w} [Fintype U] [Nonempty U]

private theorem chance_permuted (answer : U → Bool) (perm : Equiv.Perm U) :
    chance (answer ∘ perm) = chance answer := by
  have counts :
      (Finset.univ.filter fun u => answer (perm u) = true).card =
      (Finset.univ.filter fun u => answer u = true).card :=
    Finset.card_equiv perm (by intro u; simp)
  exact congrArg (fun k : ℕ => (k : ℚ) / Fintype.card U) counts

/-- Put a chosen response in the actual residual column of each row.
A constant actual row ensures that this preserves the actual decision too. -/
private theorem rearrange (t : Trial H A U Bool)
    (fixed : ∀ u, t.response t.source u = t.actual) (pick : A → U) :
    ∃ other : Trial H A U Bool, other.probe = t.probe ∧
      (other.Exact ↔ ∃ a, t.response a (pick a) ≠ t.actual) := by
  classical
  let perm (a : A) := Equiv.swap t.residual (pick a)
  let other : Trial H A U Bool := { t with
    program := fun h pair => t.program h (pair.1, perm pair.1 pair.2) }
  have same : other.actual = t.actual := fixed (perm t.source t.residual)
  have rates : other.probe.rate = t.probe.rate :=
    funext fun a => chance_permuted (t.response a) (perm a)
  refine ⟨other, ?_, ?_⟩
  · change Probe.mk t.history t.source t.residual other.actual other.probe.rate = t.probe
    rw [same, rates]
    rfl
  · have stable : ∀ u, other.response other.source u = other.actual :=
      fun u => (fixed (perm t.source u)).trans same.symm
    have atActual (a : A) : other.response a other.residual = t.response a (pick a) := by
      change t.response a (Equiv.swap t.residual (pick a) t.residual) = _
      rw [Equiv.swap_apply_left]
    rw [Exact, and_iff_left stable]
    simp only [Sensitive, same, atActual]

/-- Some table credits this contribution exactly iff its actual row fixes the observed
decision and at least one setting has positive probability of the opposite. -/
public theorem exact_possible_iff (t : Trial H A U Bool) :
    (∃ other : Trial H A U Bool, other.probe = t.probe ∧ other.Exact) ↔ t.probe.Compatible := by
  constructor
  · rintro ⟨other, same, exactCredit⟩
    rw [← same]
    exact exactCredit.compatible
  · intro compatible
    obtain ⟨fixed, a, u, different⟩ := (compatible_iff t).mp compatible
    obtain ⟨other, same, iffCredit⟩ := rearrange t fixed (fun _ => u)
    exact ⟨other, same, iffCredit.mpr ⟨a, different⟩⟩

/-- All tables credit this contribution exactly iff its actual row fixes the observed
decision and another setting fixes the opposite. If each row allows the actual answer,
line those answers up at the actual residual to remove sensitivity. -/
public theorem exact_forced_iff (t : Trial H A U Bool) :
    (∀ other : Trial H A U Bool, other.probe = t.probe → other.Exact) ↔ t.probe.Conclusive := by
  constructor
  · intro forced
    have fixed := (forced t rfl).2
    apply (conclusive_iff t).mpr
    refine ⟨fixed, ?_⟩
    by_contra noOpposite
    have matching : ∀ a, ∃ u, t.response a u = t.actual := by
      intro a
      by_contra none
      exact noOpposite ⟨a, fun u equal => none ⟨u, equal⟩⟩
    obtain ⟨pick, agrees⟩ := Classical.axiomOfChoice matching
    obtain ⟨other, same, iffCredit⟩ := rearrange t fixed pick
    obtain ⟨a, changed⟩ := iffCredit.mp (forced other same)
    exact changed (agrees a)
  · intro conclusive other same
    rw [← same] at conclusive
    obtain ⟨fixed, a, different⟩ := (conclusive_iff other).mp conclusive
    exact ⟨⟨a, different other.residual⟩, fixed⟩

/-- A closed gate always gives `false`. Opening it copies a fair residual bit.
At the actual residual `false` the gate makes no difference. Another table matches
this observation and both intervention rates while making the gate decisive. -/
public theorem same_probes_opposite_credit :
    ∃ x y : Trial Unit Bool Bool Bool, x.probe = y.probe ∧ x.Exact ∧ ¬ y.Exact := by
  let gate : Trial Unit Bool Bool Bool := ⟨fun _ pair => pair.1 && pair.2, (), false, false⟩
  have possible : gate.probe.Compatible :=
    (compatible_iff gate).mpr ⟨fun _ => rfl, true, true, by decide⟩
  obtain ⟨other, same, credit⟩ := (exact_possible_iff gate).mpr possible
  refine ⟨other, gate, same, credit, ?_⟩
  rintro ⟨⟨a, changed⟩, _⟩
  cases a <;> exact changed rfl

/--
info: 'Ex.FreeWill.Choice.Trial.exact_possible_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_possible_iff

/--
info: 'Ex.FreeWill.Choice.Trial.exact_forced_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_forced_iff

/--
info: 'Ex.FreeWill.Choice.Trial.same_probes_opposite_credit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms same_probes_opposite_credit

end Ex.FreeWill.Choice.Trial
