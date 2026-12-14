module

public import Ex.FreeWill.Attribution.Main

/-!
# Which input could be the original contribution?

Suppose a rule for crediting inputs applies both to calibration cases and to local differences
in the formation of a decision. On a path of changed parts to the contribution, suppose
a first difference at fixed outside inputs must be credited when the decision differs.
This last premise is the disputed completeness claim.
One can reject it by leaving a further source outside both classifications.

## Main statements

* `origin_requires_distinction` locates a difference on the path to the contribution
  whose evidence must differ from every rejected case, under any such rule.
* `origin_example` tests the requirements with one credited and one excluded input.
-/

namespace Ex.FreeWill.Attribution

open Choice

/-- A single path witnesses the change in the decision, the proposed contribution
and a locally new input. A rule that also rejects a matching example is inconsistent.
The evidence can include the context and what happened internally on the two runs. -/
public theorem origin_requires_distinction {Run D A U : Type*} {answer : Run → D}
    {personal : Run → A} {outside : Run → U} {actual : Run}
    (exact : ExactChoice answer personal outside actual)
    {Part : Type*} {Value Input : Part → Type*} {before : Part → Part → Prop}
    {value : (i : Part) → Run → Value i} {input : (i : Part) → Run → Input i}
    (localRule : FromInputs before value input) (founded : WellFounded before) (target : Part)
    (captures : ResolvedAt personal (fun r => (outside r, value target r)) actual)
    {Case Evidence : Type*} {tests : Commitments Case} {observe : Case → Evidence}
    {rule : Evidence → Prop} (fits : tests.Fits (rule ∘ observe))
    (record : Part → Run → Evidence)
    (coverage : ∀ i r, outside r = outside actual → answer r ≠ answer actual →
      input i r ≠ input i actual → value i r ≠ value i actual →
      (∀ j, before j i → value j r = value j actual) →
      Authorship.Ancestry before (fun j => value j r ≠ value j actual) i target →
      rule (record i r)) :
    ∃ r i, outside r = outside actual ∧ answer r ≠ answer actual ∧
      personal r ≠ personal actual ∧ input i r ≠ input i actual ∧ value i r ≠ value i actual ∧
      (∀ j, before j i → value j r = value j actual) ∧
      Authorship.Ancestry before (fun j => value j r ≠ value j actual) i target ∧
      unopposed tests observe (record i r) := by
  obtain ⟨r, i, same, diff, changed, fresh, distinct, parents, path⟩ :=
    exact.requires_new_input localRule founded target captures
  exact ⟨r, i, same, diff, changed, fresh, distinct, parents, path,
    ((fits_iff_bounds _).mp fits).2 _ (coverage i r same diff fresh distinct parents path)⟩

/-- Use the two-part formation with the first input credited and the second excluded.
The record identifies which input changed. Forgetting that identity merges the
calibration examples and precludes any fitting rule. -/
public theorem origin_example :
    let tests : Commitments Bool := ⟨(· = false), (· = true)⟩
    let input := fun (i : Bool) (r : Bool × Bool) => if i then r.2 else r.1
    let value := fun (i : Bool) (r : Bool × Bool) => if i then r.1 ^^ r.2 else r.1
    let answer := fun r => value true r && r.2
    let actual := (true, true)
    let rule := fun i : Bool => i = false
    FromInputs (· < ·) value input ∧ WellFounded (α := Bool) (· < ·) ∧
      ExactChoice answer (value true) Prod.snd actual ∧
      ResolvedAt (value true) (fun r => (r.2, value true r)) actual ∧
      tests.Fits (rule ∘ id) ∧
      (∀ i r, r.2 = actual.2 → input i r ≠ input i actual →
        (∀ j, j < i → value j r = value j actual) → rule i) ∧
      ¬ ∃ revise, tests.Fits (revise ∘ fun _ => ()) := by
  intro tests input value answer actual rule
  obtain ⟨localRule, wf, credit, _⟩ := two_input_formation
  refine ⟨localRule, wf, credit, fun _ same => congrArg Prod.snd same,
    ⟨fun _ h => h, ?_⟩, ?_, ?_⟩
  · rintro _ rfl
    decide
  · rintro (_ | _) r same diff _
    · rfl
    · exact absurd same diff
  · rintro ⟨_, yes, no⟩
    exact no true rfl (yes false rfl)

/--
info: 'Ex.FreeWill.Attribution.origin_requires_distinction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms origin_requires_distinction

/--
info: 'Ex.FreeWill.Attribution.origin_example' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms origin_example

end Ex.FreeWill.Attribution
