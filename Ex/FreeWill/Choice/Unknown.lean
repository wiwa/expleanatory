module

public import Ex.FreeWill.Choice.Marker

import Mathlib.RingTheory.Algebraic.Integral

/-!
# A reverse selector with an unknown decimal expansion

The position is now known and the decimal must represent a transcendental number.
For each possible next answer we construct a digit algorithm matching any finite record.
Even an idealized infinite record can leave every next digit possible if the sequence
is unknown. These are different candidate selectors,
so the comparison supplies no alternative under a fully specified selector.

## Main statements

* `unknown_expansion` allows every next digit at every position and finite record.
* `change_one_digit` preserves transcendence even with every other digit fixed.

[Hossenfelder, *The Free Will Function*, §3](https://arxiv.org/pdf/1202.0720#page=8)
-/

namespace Ex.FreeWill.Choice.Reverse

/-- Put the target at position `i`, followed by the observations in order of recency.
Use the same transcendental tail for all completions. -/
@[expose] public def withRecord {k : ℕ} (i : ℕ) (record : Fin k → Fin 10) (digit : Fin 10)
    (j : ℕ) : Fin 10 :=
  if j = i then digit
  else if h : i < j ∧ j < i + 1 + k then record ⟨j - i - 1, by omega⟩
  else markedDecimal (j - (i + 1 + k))

private theorem transcendental_iff_tail (digits : ℕ → Fin 10) (n : ℕ) :
    Transcendental ℤ (Real.ofDigits digits) ↔
      Transcendental ℤ (Real.ofDigits (fun j => digits (j + n))) := by
  have ten : IsAlgebraic ℤ ((10 : ℕ) : ℝ) := isAlgebraic_natCast 10
  have block : IsAlgebraic ℤ (∑ j ∈ Finset.range n, Real.ofDigitsTerm digits j) :=
    Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero
      (fun j _ => (isAlgebraic_natCast (digits j).val).mul (ten.pow (j + 1)).inv)
  rw [Real.ofDigits_eq_sum_add_ofDigits digits n]
  constructor
  · exact fun tr alg => tr (block.add ((ten.pow n).inv.mul alg))
  · intro tail alg
    have prod := alg.sub block
    rw [add_sub_cancel_left] at prod
    apply tail
    exact IsAlgebraic.of_mul (mem_nonZeroDivisors_iff_ne_zero.mpr (by positivity))
      (ten.pow n).inv prod

/-- Transcendence and the observed digits alone impose no restriction on the next one.
Each completion is an explicit function of its index and the finite data. -/
public theorem unknown_expansion {k : ℕ} (i : ℕ) (record : Fin k → Fin 10) (digit : Fin 10) :
    Transcendental ℤ (Real.ofDigits (withRecord i record digit)) ∧
      window (withRecord i record digit) k i = record ∧
      withRecord i record digit i = digit := by
  refine ⟨(transcendental_iff_tail _ (i + 1 + k)).mpr ?_, ?_, by simp [withRecord]⟩
  · have same : (fun j => withRecord i record digit (j + (i + 1 + k))) = markedDecimal := by
      funext j
      simp [withRecord, show j + (i + 1 + k) ≠ i by omega,
        show ¬ j + (i + 1 + k) < i + 1 + k by omega]
    rw [same]
    exact transcendental_with_predictable_record.1
  · funext j
    change withRecord i record digit (i + 1 + j.val) = record j
    rw [withRecord, ite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg record (Fin.ext (by simp only; omega))

/-- If the underlying sequence may change, even the entire idealized infinite record
is compatible with every next digit. All other digits can be left untouched. -/
public theorem change_one_digit (digits : ℕ → Fin 10)
    (tr : Transcendental ℤ (Real.ofDigits digits)) (i : ℕ) (digit : Fin 10) :
    ∃ other, Transcendental ℤ (Real.ofDigits other) ∧ other i = digit ∧
      ∀ j, j ≠ i → other j = digits j := by
  let other := Function.update digits i digit
  have same (j : ℕ) (ne : j ≠ i) : other j = digits j := Function.update_of_ne ne _ _
  have tail : (fun j => other (j + (i + 1))) = fun j => digits (j + (i + 1)) :=
    funext fun _ => same _ (by omega)
  refine ⟨other, ?_, Function.update_self .., same⟩
  rw [transcendental_iff_tail other (i + 1), tail]
  exact (transcendental_iff_tail digits (i + 1)).mp tr

/--
info: 'Ex.FreeWill.Choice.Reverse.unknown_expansion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unknown_expansion

/--
info: 'Ex.FreeWill.Choice.Reverse.change_one_digit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms change_one_digit

end Ex.FreeWill.Choice.Reverse
