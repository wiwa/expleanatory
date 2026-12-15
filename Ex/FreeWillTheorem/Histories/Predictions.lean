module

public import Ex.FreeWillTheorem.Cells

/-!
# Testing Alice's predictions against each of Bob's rays

Suppose a record and a triple suffice to predict Alice's answer. At any
one value of the record this gives 40 predictions. If Alice can change
her triple while keeping that record and Bob's setting and answer, TWIN
tests the predictions at every triple containing his ray.

## Main statements

* `sheet_fails_at_ray` finds a ray where either answer Bob can give
  refutes a proposed sheet. The refuting triple can depend on his answer.
* `profile_excludes_ray` applies this to a predictor on actual histories.
* `dependence_after_substitution` allows a different earlier record for
  each Bob setting. Every resulting table varies with that setting.
* `no_prediction_of_overlap` rules out a predictor if one history has
  compatible alternatives at all 33 rays.
-/

namespace Ex.FreeWillTheorem.Experiment

variable {Run Data : Type*} {e : Experiment Run} {past : Run → Data}

/-- Pick the ray first. Whichever answer Bob gives there, a triple
containing that ray exposes a wrong entry. A separate availability
hypothesis is needed to guarantee that the ray is used. -/
public theorem sheet_fails_at_ray (twin : e.Twin)
    (change : ∀ r, e.CanChangeAlice past (past r)) (sheet : Context → ZeroSlot) :
    ∃ w, ∀ r, e.ray r = w → ∃ s, past s = past r ∧ e.ray s = w ∧ e.bob s = e.bob r ∧
      Incident (e.context s) w ∧ e.alice s ≠ sheet (e.context s) := by
  by_contra! works
  choose run ray accepts using works
  apply no_local_tables sheet (fun w => e.bob (run w))
  intro ctx w i hit
  obtain ⟨s, same, sc, sw, sb⟩ := change (run w) _ rfl ctx
  have hw := sw.trans (ray w)
  have matchAt : slot (e.context s) i = some w := by rwa [sc]
  have correct := accepts w s same hw sb ⟨i, matchAt⟩
  rw [← sb, ← sc, ← correct]
  exact twin s i (by rwa [hw])

/-- Even the entries for matching triples cannot recur at every Bob ray.
The predictor may read Alice's entire record before she chooses. -/
public theorem profile_excludes_ray (twin : e.Twin)
    (change : ∀ r, e.CanChangeAlice past (past r))
    (predict : Data → Context → ZeroSlot)
    (correct : ∀ r, e.alice r = predict (past r) (e.context r)) (base : Run) :
    ∃ w, ∀ r, e.ray r = w → ∃ ctx, Incident ctx w ∧
      predict (past r) ctx ≠ predict (past base) ctx := by
  obtain ⟨w, fails⟩ := sheet_fails_at_ray twin change (predict (past base))
  refine ⟨w, fun r hr => ?_⟩
  obtain ⟨s, same, _, _, hit, diff⟩ := fails r hr
  exact ⟨e.context s, hit, by rwa [correct s, same] at diff⟩

/-- Pick one admitted history for each Bob ray. Substituting the resulting
list into a correct prediction rule gives a 40-by-33 table. Some row varies
even among the rays that match it. The selected histories need not share
any physical preparation, so this is a test of the substitution alone. -/
public theorem dependence_after_substitution (twin : e.Twin)
    (change : ∀ r, e.CanChangeAlice past (past r))
    (predict : Data → Context → ZeroSlot)
    (correct : ∀ r, e.alice r = predict (past r) (e.context r))
    (pick : Ray → Run) (realizes : ∀ w, e.ray (pick w) = w) :
    let table := fun ctx w => predict (past (pick w)) ctx
    ∃ ctx w v, Incident ctx w ∧ Incident ctx v ∧ table ctx w ≠ table ctx v := by
  choose test hit using context_has_match
  let sheet := fun ctx => predict (past (pick (test ctx))) ctx
  obtain ⟨w, fails⟩ := sheet_fails_at_ray twin change sheet
  obtain ⟨s, same, _, _, matchAt, diff⟩ := fails (pick w) (realizes w)
  refine ⟨e.context s, w, test (e.context s), matchAt, hit _, ?_⟩
  rwa [correct s, same] at diff

/-- Which answers remain possible with this record and this triple?
The record may itself reveal Bob's setting. -/
@[expose] public def PossibleAt (e : Experiment Run) (past : Run → Data) (r : Run)
    (ctx : Context) (z : ZeroSlot) : Prop :=
  ∃ s, past s = past r ∧ e.context s = ctx ∧ e.alice s = z

/-- At one base record, find an alternative record for each Bob setting.
It must share a possible answer with the base at each matching triple.
The alternative record is chosen once per ray, before looking at the triple.
This is a proposed independence condition, not a consequence of spacelike order. -/
@[expose] public def Overlap (e : Experiment Run) (past : Run → Data) : Prop :=
  ∃ base, ∀ w, ∃ r, e.ray r = w ∧ ∀ ctx, Incident ctx w →
    ∃ z, e.PossibleAt past base ctx z ∧ e.PossibleAt past r ctx z

/-- A deterministic Alice would turn the common possibilities into equal
predictions. Bob need never have a prediction rule of his own. -/
public theorem no_prediction_of_overlap (twin : e.Twin)
    (change : ∀ r, e.CanChangeAlice past (past r)) (overlap : e.Overlap past) :
    ¬ e.LocalAlice past := by
  intro fixed
  obtain ⟨base, alternatives⟩ := overlap
  obtain ⟨rule, spec⟩ := (Function.factorsThrough_iff e.alice).mp fixed
  let predict := fun d ctx => rule (ctx, d)
  have correct (r : Run) : e.alice r = predict (past r) (e.context r) := congrFun spec r
  have reads {r : Run} {ctx : Context} {z : ZeroSlot} (works : e.PossibleAt past r ctx z) :
      predict (past r) ctx = z := by
    obtain ⟨s, same, sc, sz⟩ := works
    rwa [correct s, same, sc] at sz
  obtain ⟨w, differs⟩ := profile_excludes_ray twin change predict correct base
  obtain ⟨r, hr, compare⟩ := alternatives w
  obtain ⟨ctx, hit, diff⟩ := differs r hr
  obtain ⟨_, atBase, atRay⟩ := compare ctx hit
  exact diff ((reads atRay).trans (reads atBase).symm)

/--
info: 'Ex.FreeWillTheorem.Experiment.sheet_fails_at_ray'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sheet_fails_at_ray

/--
info: 'Ex.FreeWillTheorem.Experiment.profile_excludes_ray'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms profile_excludes_ray

/--
info: 'Ex.FreeWillTheorem.Experiment.dependence_after_substitution'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dependence_after_substitution

/--
info: 'Ex.FreeWillTheorem.Experiment.no_prediction_of_overlap'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_prediction_of_overlap

end Ex.FreeWillTheorem.Experiment
