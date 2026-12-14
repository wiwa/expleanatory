module

public import Ex.FreeWill.Agency.Main

/-!
# How much of the decision table must be known?

Assume we know the actual answer and can measure individual responses of one stable
binary rule on a specified subset of the admissible runs. Two measurements of the
same run always agree. Use one run per admissible pair for a table indexed by (A,U).
With multiple runs at the same pair, the rule can answer differently on each.

## Main statements

* `identifies_iff` is the exact requirement for a design to work for **all** rules.
  Unless the personal input is already fixed at the actual residual, one must measure
  every run sharing either the actual contribution or the actual residual.
  A particular set of answers can settle the question with fewer measurements.
* `pairwise_test_insufficient` distinguishes the two copy programs but leaves the
  answer to the strong test unknown among other Boolean programs.
-/

namespace Ex.FreeWill.Agency

open Choice

variable {R A U : Type*} (a : R → A) (u : R → U) (actual : R) (measured : R → Prop)

/-- The observations decide the verdict for all possible binary tables. -/
@[expose] public def Identifies : Prop :=
  ∀ f g : R → Bool, (∀ r, measured r → f r = g r) →
    (ExactChoice f a u actual ↔ ExactChoice g a u actual)

/-- If the verdict can ever be positive, a missing run at fixed outside inputs can
hide the sole contrasting answer. A missing run at fixed personal contribution
can hide an exception to the claimed guarantee. Nothing else is needed. -/
public theorem identifies_iff (known : measured actual) :
    Identifies a u actual measured ↔
      (∀ r, u r = u actual → a r = a actual) ∨
      (∀ r, a r = a actual ∨ u r = u actual → measured r) := by
  classical
  constructor
  · intro identify
    by_cases fixed : ∀ r, u r = u actual → a r = a actual
    · exact Or.inl fixed
    push Not at fixed
    obtain ⟨other, outside, diff⟩ := fixed
    right
    intro x relevant
    by_contra missed
    have ne : actual ≠ x := fun h => missed (h ▸ known)
    have unseen : ∀ r, measured r → r ≠ x := fun r hr e => missed (e ▸ hr)
    by_cases same : a x = a actual
    · let f := fun r => decide (a r ≠ a actual)
      let g := fun r => if r = x then true else f r
      have passes : ExactChoice f a u actual :=
        ⟨⟨other, outside, by simp [f, diff]⟩, fun r h => by simp [f, h]⟩
      have also := (identify f g (fun r hr => by simp [g, unseen r hr])).mp passes
      simpa [g, f, ne] using also.2 x same
    · let f := fun r => decide (r = x)
      have passes : ExactChoice f a u actual := by
        refine ⟨⟨x, relevant.resolve_left same, by simp [f, ne]⟩, fun r h => ?_⟩
        have away : r ≠ x := fun e => same (e ▸ h)
        simp [f, ne, away]
      obtain ⟨⟨_, _, impossible⟩, _⟩ :=
        (identify f (fun _ => false) (fun r hr => by simp [f, unseen r hr])).mp passes
      exact impossible rfl
  · rintro (fixed | cover) f g agree
    · have never (d : R → Bool) : ¬ ExactChoice d a u actual := by
        intro yes
        obtain ⟨r, same, _, diff⟩ := yes.witness
        exact diff (fixed r same)
      exact iff_of_false (never f) (never g)
    · have transfer (d e : R → Bool) (eq : ∀ r, measured r → d r = e r)
          (passes : ExactChoice d a u actual) : ExactChoice e a u actual := by
        obtain ⟨⟨r, same, diff⟩, fixed⟩ := passes
        refine ⟨⟨r, same, ?_⟩, fun s hs => ?_⟩
        · rwa [← eq r (cover r (.inr same)), ← eq actual known]
        · rw [← eq s (cover s (.inl hs)), ← eq actual known, fixed s hs]
      exact ⟨transfer f g agree, transfer g f (fun r h => (agree r h).symm)⟩

/-- Measure the actual pair and the pair that changes A alone. This identifies
which of the two copy programs is in use if we know it is one of them. A conjunction
matches the first program on both observations and violates its guarantee. -/
public theorem pairwise_test_insufficient :
    let measured := fun p : Inputs => p.2 = true
    let both := fun p : Inputs => p.1 && p.2
    let actual := (true, true)
    measured actual ∧ measured (false, true) ∧
      (false, true).1 ≠ (false, true).2 ∧
      (∀ r, measured r → r.1 = both r) ∧
      ExactChoice Prod.fst Prod.fst Prod.snd actual ∧
      ¬ ExactChoice both Prod.fst Prod.snd actual := by
  intro measured both actual
  refine ⟨rfl, rfl, Bool.false_ne_true, ?_, (opposed_credit _).1, ?_⟩
  · rintro ⟨x, y⟩ (same : y = true)
    subst y
    cases x <;> rfl
  · exact fun yes => Bool.false_ne_true (yes.2 (true, false) rfl)

/--
info: 'Ex.FreeWill.Agency.identifies_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms identifies_iff

/--
info: 'Ex.FreeWill.Agency.pairwise_test_insufficient' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pairwise_test_insufficient

end Ex.FreeWill.Agency
