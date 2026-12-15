module

public import Ex.FreeWillTheorem.Tables

/-!
# The two-triple variant

In [Cator and Landsman's version](https://arxiv.org/pdf/1402.1972#page=6)
each wing measures a triple. Use the same finite list on both wings.
A fixed hidden state with joint availability of the two settings gives
two local tables of zero indices. Agreement on the shared original Peres rays suffices.

## Main statements

* `no_two_triple_tables` extracts a ray table by choosing one context per ray.
* `no_two_triple_model` derives the two tables from a shared, attained
  background at which every combination of the settings can occur.
-/

namespace Ex.FreeWillTheorem

/-- The finite two-triple obstruction. Each comparison concerns a ray
that both parties can measure in their respective contexts. -/
public theorem no_two_triple_tables (alice bob : Context → ZeroSlot)
    (twin : ∀ ctx other i j w, slot ctx i = some w → slot other j = some w →
      isZero (alice ctx) i = isZero (bob other) j) : False := by
  classical
  have covered : ∀ w, ∃ ctx i, slot ctx i = some w := ray_has_match
  choose other index hitAt using covered
  apply no_local_tables alice (fun w => isZero (bob (other w)) (index w))
  intro ctx w i hit
  exact (twin ctx (other w) i (index w) w hit (hitAt w)).symm

/-- The finite restriction of the two-triple hidden-state reformulation.
The earlier value `h` is supplied in the theorem and can occur at every
combination of measurement settings. Agreement is required on admitted runs. -/
public theorem no_two_triple_model {Run H : Type*} (left right : Run → Context)
    (earlier : Run → H) (h : H) (joint : ∀ ctx other, ∃ r, left r = ctx ∧
      right r = other ∧ earlier r = h) (alice bob : Context → H → ZeroSlot)
    (twin : ∀ r i j w, slot (left r) i = some w → slot (right r) j = some w →
      isZero (alice (left r) (earlier r)) i = isZero (bob (right r) (earlier r)) j) :
    False := by
  apply no_two_triple_tables (fun ctx => alice ctx h) (fun other => bob other h)
  intro ctx other i j w hitLeft hitRight
  obtain ⟨r, rl, rr, rh⟩ := joint ctx other
  simpa only [rl, rr, rh] using
    twin r i j w (by simpa only [rl] using hitLeft) (by simpa only [rr] using hitRight)

/--
info: 'Ex.FreeWillTheorem.no_two_triple_tables'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_two_triple_tables

/--
info: 'Ex.FreeWillTheorem.no_two_triple_model'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_two_triple_model

end Ex.FreeWillTheorem
