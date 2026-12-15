module

public import Ex.FreeWillTheorem.Cells

/-!
# Two different answers on one shared axis

For each triple, suppose Alice has at least one answer that remains possible
against every matching Bob setting. If Bob were fixed at every match, agreement
of his forced answers would give a table compatible with those Alice answers.
The Peres obstruction rules this out. TWIN then makes the two responses vary
together at one match.

## Main statements

* `both_vary_of_common_answer` proves this using only matches.
* `common_alice_of_preservation` supplies the Alice answers when a change
  of either setting preserves all possible responses at the other lab.
* `both_vary_on_a_match` gives the result under that preservation assumption.
* `no_alice_with_remote_changes` recovers the conclusion for Alice alone.
-/

namespace Ex.FreeWillTheorem.Experiment

variable {Run H : Type*}

/-- Alice's zero position may depend on her triple. For each matching Bob
ray a different run may witness that position at the same background. -/
@[expose] public def CommonAliceAnswer (e : Experiment Run) (bg : Run → H) (h : H) : Prop :=
  ∀ ctx, ∃ z, ∀ w, Incident ctx w → ∃ r,
    bg r = h ∧ e.context r = ctx ∧ e.ray r = w ∧ e.alice r = z

/-- One common answer per triple supplies coverage of the matches. We only
compare Bob's forced values on those matches. By TWIN a change in his bit
forces a change in Alice's answer on that very axis. -/
public theorem both_vary_of_common_answer (e : Experiment Run) (bg : Run → H)
    (h : H) (twin : e.Twin) (common : e.CommonAliceAnswer bg h)
    (locB : e.LocalOnForcedMatches bg h e.bob e.ray) :
    ∃ r s, e.SameMatchAt bg h r s ∧ e.alice r ≠ e.alice s ∧ e.bob r ≠ e.bob s := by
  by_contra! agrees
  have fixed (r : Run) (hr : bg r = h) (hit : Incident (e.context r) (e.ray r)) :
      e.FixedOnCell bg h e.bob r := by
    intro s hs ctx ray
    by_cases equal : e.alice r = e.alice s
    · obtain ⟨i, hi⟩ := hit
      have hi' : slot (e.context s) i = some (e.ray s) := by rwa [← ctx, ← ray]
      rw [twin r i hi, twin s i hi', equal]
    exact agrees r s ⟨hr, hs, ctx, ray, hit⟩ equal
  choose alice realize using common
  have atRay (w : Ray) : ∃ r, bg r = h ∧ e.ray r = w ∧ Incident (e.context r) (e.ray r) := by
    obtain ⟨ctx, hit⟩ := ray_has_match w
    obtain ⟨r, hr, hc, hw, _⟩ := realize ctx w hit
    exact ⟨r, hr, hw, by rwa [hc, hw]⟩
  choose rb hb wb ib using atRay
  apply no_local_tables alice (fun w => e.bob (rb w))
  intro ctx w i matchAt
  obtain ⟨r, hr, hc, hw, ha⟩ := realize ctx w ⟨i, matchAt⟩
  have hit : slot (e.context r) i = some (e.ray r) := by rwa [hc, hw]
  have equal := locB (rb w) r (hb w) hr ((wb w).trans hw.symm) (ib w) ⟨i, hit⟩
    (fixed _ (hb w) (ib w)) (fixed r hr ⟨i, hit⟩)
  exact equal.trans (by rw [twin r i hit, ha])

/-- Reach each triple once. Its answer survives every change of Bob's setting. -/
public theorem common_alice_of_preservation (e : Experiment Run) (background : Run → H)
    (actual : Run) (changeA : e.CanChangeAlice background (background actual))
    (changeB : e.CanChangeBob background (background actual)) :
    e.CommonAliceAnswer background (background actual) := by
  intro ctx
  obtain ⟨r, hr, hc, _, _⟩ := changeA actual rfl ctx
  refine ⟨e.alice r, fun w _ => ?_⟩
  obtain ⟨s, hs, sc, sw, sa⟩ := changeB r hr w
  exact ⟨s, hs, sc.trans hc, sw, sa⟩

/-- The witness runs share the background of `actual`, but need not use its settings.
They agree on both settings with each other. Bob's bit changes, so by TWIN
Alice's result changes on that very axis. -/
public theorem both_vary_on_a_match (e : Experiment Run) (background : Run → H)
    (actual : Run) (twin : e.Twin)
    (changeA : e.CanChangeAlice background (background actual))
    (changeB : e.CanChangeBob background (background actual)) :
    ∃ r s, e.SameMatchAt background (background actual) r s ∧
      e.alice r ≠ e.alice s ∧ e.bob r ≠ e.bob s :=
  e.both_vary_of_common_answer background _ twin
    (e.common_alice_of_preservation background actual changeA changeB)
    (e.forced_agreement_of_preservation background _ changeA changeB).2.on_matches

/-- Even both settings together with the background cannot fix Alice's answer. -/
public theorem no_alice_with_remote_changes (e : Experiment Run) (background : Run → H)
    (actual : Run) (twin : e.Twin)
    (changeA : e.CanChangeAlice background (background actual))
    (changeB : e.CanChangeBob background (background actual)) :
    ¬ e.AliceFixedAt background (background actual) := by
  obtain ⟨r, s, ⟨rh, sh, ctxEq, rayEq, _⟩, diffA, _⟩ :=
    e.both_vary_on_a_match background actual twin changeA changeB
  exact fun fixed => diffA (fixed r s rh sh ctxEq rayEq)

/--
info: 'Ex.FreeWillTheorem.Experiment.both_vary_of_common_answer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms both_vary_of_common_answer

/--
info: 'Ex.FreeWillTheorem.Experiment.common_alice_of_preservation' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms common_alice_of_preservation

/--
info: 'Ex.FreeWillTheorem.Experiment.both_vary_on_a_match' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms both_vary_on_a_match

/--
info: 'Ex.FreeWillTheorem.Experiment.no_alice_with_remote_changes'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_alice_with_remote_changes

end Ex.FreeWillTheorem.Experiment
