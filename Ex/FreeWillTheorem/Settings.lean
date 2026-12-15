module

public import Ex.FreeWillTheorem.Peres.Data
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Fin

/-!
# The 40-by-33 experiment

Bob can measure along any of the 33 Peres rays. Alice uses the 16 triads in the
configuration and a triple completing each of the 24 remaining pairs.
The two original rays of a completed pair occupy slots zero and one.
Bob has no setting for the completion slot in the matching rules.

## Main statements

* `setting_counts` checks the numbers of settings.
* `pair_covered` and `triad_covered` connect the menu to the coloring certificate.
* `ray_has_match` and `context_has_match` show every setting participates in a match.
-/

@[expose] public section

namespace Ex.FreeWillTheorem

/-- Bob's setting labels. -/
abbrev Ray := Fin 33

/-- The three ascending pairs in a listed triad. -/
def triadPairs (t : ℕ × ℕ × ℕ) : List (ℕ × ℕ) :=
  [(t.1, t.2.1), (t.1, t.2.2), (t.2.1, t.2.2)]

/-- Pairs that need a new third direction. The certificate lists ordered labels. -/
def extraPairs : List (ℕ × ℕ) :=
  Peres.sys.pairs.filter fun p =>
    !(Peres.sys.triads.any fun t => (triadPairs t).contains p)

/-- Alice's settings are either indexed triads or indexed completed pairs. -/
abbrev Context := Fin Peres.sys.triads.length ⊕ Fin extraPairs.length

/-- The original ray in a slot, if there is one. -/
def axisLabel (ctx : Context) (i : Fin 3) : Option ℕ :=
  match ctx with
  | .inl k =>
      let t := Peres.sys.triads.get k
      ![some t.1, some t.2.1, some t.2.2] i
  | .inr k =>
      let p := extraPairs.get k
      ![some p.1, some p.2, none] i

/-- Interpret a valid label as a setting for Bob. -/
def rayOfLabel (n : ℕ) : Option Ray :=
  if h : n < 33 then some ⟨n, h⟩ else none

/-- Which setting of Bob matches the specified coordinate of Alice's setting. -/
def slot (ctx : Context) (i : Fin 3) : Option Ray :=
  (axisLabel ctx i).bind rayOfLabel

/-- The result on Bob's side is compared with an Alice coordinate only on a match. -/
def Incident (ctx : Context) (w : Ray) : Prop := ∃ i, slot ctx i = some w

/-- Exactly one coordinate is zero, so the SPIN outcome is determined by this index. -/
abbrev ZeroSlot := Fin 3

/-- We use `true` to record spin value zero on a ray. -/
def isZero (z : ZeroSlot) (i : Fin 3) : Bool := decide (i = z)

/-- The finite proof uses 16 triads and 24 completed pairs. -/
theorem setting_counts :
    Peres.sys.triads.length = 16 ∧ extraPairs.length = 24 ∧
      Fintype.card Context = 40 ∧ Fintype.card Ray = 33 := by decide +kernel

/-- Every pair in the refutation is read at two distinct coordinates of some setting. -/
theorem pair_covered : ∀ p ∈ Peres.sys.pairs,
    ∃ ctx i j, i ≠ j ∧
      (slot ctx i).map Fin.val = some p.1 ∧ (slot ctx j).map Fin.val = some p.2 := by
  decide +kernel

/-- The refutation triads occur in their original order. -/
theorem triad_covered : ∀ t ∈ Peres.sys.triads,
    ∃ ctx, (slot ctx 0).map Fin.val = some t.1 ∧
      (slot ctx 1).map Fin.val = some t.2.1 ∧ (slot ctx 2).map Fin.val = some t.2.2 := by
  decide +kernel

/-- All slots have distinct rays when Bob can measure them. -/
theorem match_unique :
    ∀ ctx i j w, slot ctx i = some w → slot ctx j = some w → i = j := by
  decide +kernel

/-- For each ray there is an incident context. -/
theorem ray_has_match : ∀ w, ∃ ctx, Incident ctx w := by
  unfold Incident
  decide +kernel

/-- Even a triple with a completion axis can be sampled on a match. -/
theorem context_has_match : ∀ ctx, ∃ w, Incident ctx w := by
  unfold Incident
  decide +kernel

/--
info: 'Ex.FreeWillTheorem.context_has_match' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms context_has_match

/--
info: 'Ex.FreeWillTheorem.setting_counts'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms setting_counts

/--
info: 'Ex.FreeWillTheorem.pair_covered'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pair_covered

/--
info: 'Ex.FreeWillTheorem.triad_covered'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triad_covered

/--
info: 'Ex.FreeWillTheorem.match_unique'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms match_unique

/--
info: 'Ex.FreeWillTheorem.ray_has_match'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ray_has_match

end Ex.FreeWillTheorem
