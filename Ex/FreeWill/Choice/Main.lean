module

public import Ex.FreeWill.Authorship.Main
public import Ex.FreeWill.Choice.AlmostSure
public import Ex.FreeWill.Choice.Comparison
public import Ex.FreeWill.Choice.Computation
public import Ex.FreeWill.Choice.Dynamics
public import Ex.FreeWill.Choice.Evidence
public import Ex.FreeWill.Choice.Formation
public import Ex.FreeWill.Choice.Identification
public import Ex.FreeWill.Choice.Information
public import Ex.FreeWill.Choice.Prediction
public import Ex.FreeWill.Choice.Priority
public import Ex.FreeWill.Choice.Stochastic
public import Ex.FreeWill.Choice.Unknown

/-!
# Who resolved this decision?

Keep the modeled past and laws fixed. The actual contribution must guarantee the answer,
and an alternative answer must be possible without changing inputs outside the person's control.
The modeler supplies the admissible runs and the distinction between the two kinds of inputs.

## Main statements

* `exact_choice_example` gives a [case that passes](COMPANION.md). The actual contribution
  guarantees the answer even though its alternative makes the opposite answer merely possible.
* `ExactChoice.witness` extracts a comparison changing both the answer and the attributed input.
  `ExactChoice.requires_new_input` traces the change through a well-founded process
  to a part whose local input differs even though its parents' values agree.
* `assigning_resolving_information` tests a circular attribution. A copy of the answer would make
  either the guarantee or the failure of alternatives automatic, depending on where it was put.
* `exact_choice_iff_trial` connects the definition to a table admitting every pair of inputs.
  `missing_pair_can_change_verdict` shows why the admitted pairs matter.

The [design notes](NOTES.md) link the results about prediction, probabilities and earlier choices.
-/

namespace Ex.FreeWill.Choice

universe u v w z

variable {Run : Type u} {D : Type v} {A : Type w} {U : Type z}

/-- The proposed reading concerns the content `answer actual`. With the same outside
inputs, a different decision is possible. With the same contribution by the person,
only the actual decision is possible. Each run already shares the past and laws. -/
@[expose] public def ExactChoice (answer : Run → D) (personal : Run → A) (outside : Run → U)
    (actual : Run) : Prop :=
  (∃ other, outside other = outside actual ∧ answer other ≠ answer actual) ∧
    ResolvedAt answer personal actual

/-- One and the same admissible comparison must change the person's contribution and
the decision, with all outside inputs fixed. -/
public theorem ExactChoice.witness {answer : Run → D} {personal : Run → A}
    {outside : Run → U} {actual : Run} (credit : ExactChoice answer personal outside actual) :
    ∃ other, outside other = outside actual ∧ answer other ≠ answer actual ∧
      personal other ≠ personal actual := by
  obtain ⟨⟨other, same, different⟩, resolved⟩ := credit
  exact ⟨other, same, different, fun equal => different (resolved other equal)⟩

/-- If all the modeled runs really are possible at the same history, a replay admitting
them must have alternatives there. Soundness alone suffices for this direction. -/
public theorem ExactChoice.replay_alternatives {H : Type*} {answer : Run → D}
    {personal : Run → A} {outside : Run → U} {actual : Run}
    (credit : ExactChoice answer personal outside actual)
    (replay : Replay H D) (h : H) (sound : ∀ r, replay.possible h (answer r)) :
    replay.HasAlternatives h := by
  obtain ⟨other, _, different, _⟩ := credit.witness
  exact ⟨_, _, sound other, sound actual, different⟩

/-- Neither the decision nor the proposed contribution can be fixed by the outside inputs.
Since the past is common, this includes any rule using that past and outside noise.
Independence here concerns variation at fixed inputs, with no probabilistic assumption. -/
public theorem exact_choice_needs_independent_variation {answer : Run → D}
    {personal : Run → A} {outside : Run → U} {actual : Run}
    (credit : ExactChoice answer personal outside actual) :
    ¬ Function.FactorsThrough answer outside ∧ ¬ Function.FactorsThrough personal outside := by
  obtain ⟨_, same, changed, personalChanged⟩ := credit.witness
  exact ⟨fun fixed => changed (fixed same), fun fixed => personalChanged (fixed same)⟩

/-- Suppose the contribution is read from a specified part of a well-founded process
at fixed outside inputs. On a single comparison changing the answer, a local input must
vary at a first differing part on a path to that report. The theorem gives no grounds
for attributing the input itself to the person. -/
public theorem ExactChoice.requires_new_input {answer : Run → D} {personal : Run → A}
    {outside : Run → U} {actual : Run} (credit : ExactChoice answer personal outside actual)
    {Part : Type*} {Value Input : Part → Type*} {before : Part → Part → Prop}
    {value : (i : Part) → Run → Value i} {input : (i : Part) → Run → Input i}
    (localRule : FromInputs before value input) (founded : WellFounded before) (target : Part)
    (captures : ResolvedAt personal (fun r => (outside r, value target r)) actual) :
    ∃ other first, outside other = outside actual ∧ answer other ≠ answer actual ∧
      personal other ≠ personal actual ∧ input first other ≠ input first actual ∧
      value first other ≠ value first actual ∧
      (∀ j, before j first → value j other = value j actual) ∧
      Authorship.Ancestry before (fun i => value i other ≠ value i actual) first target := by
  obtain ⟨other, same, changed, different⟩ := credit.witness
  have terminal : value target other ≠ value target actual :=
    fun equal => different (captures other (Prod.ext same equal))
  obtain ⟨first, origin⟩ := localRule.first_difference founded terminal
  exact ⟨other, first, same, changed, different, origin⟩

/-- Keep the same runs, decision and existing inputs. Add one coordinate that resolves the
actual answer. Calling it personal leaves only the open-alternative test. Calling it outside
precludes exact choice. Taking `key := answer` always supplies such a coordinate, so either
classification needs independent grounds. -/
public theorem assigning_resolving_information {Key : Type*} {answer : Run → D} {key : Run → Key}
    {actual : Run} (resolved : ResolvedAt answer key actual) (personal : Run → A) (outside : Run → U) :
    (ExactChoice answer (fun r => (personal r, key r)) outside actual ↔
      ∃ other, outside other = outside actual ∧ answer other ≠ answer actual) ∧
    ¬ ExactChoice answer personal (fun r => (outside r, key r)) actual := by
  constructor
  · exact ⟨fun h => h.1, fun alternative =>
      ⟨alternative, fun other same => resolved other (congrArg Prod.snd same)⟩⟩
  · rintro ⟨⟨other, same, different⟩, _⟩
    exact different (resolved other (congrArg Prod.snd same))

/-- If all pairs of input values are admissible, the general reading is exactly the
one tested by the finite examples and intervention theorems. -/
public theorem exact_choice_iff_trial {H : Type u} (t : Trial H A U D) :
    ExactChoice (t.program t.history) Prod.fst Prod.snd (t.source, t.residual) ↔ t.Exact := by
  rw [t.exact_iff_sensitive_and_resolved, ExactChoice]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨a, u⟩, (same : u = t.residual), different⟩
    subst u
    exact ⟨a, different⟩
  · rintro ⟨a, different⟩
    exact ⟨(a, t.residual), rfl, different⟩

/-- Only three input pairs are admitted. A false personal value requires a false outside value. -/
public abbrev Constrained := {p : Bool × Bool // p.1 = true ∨ p.2 = false}

/-- The first coordinate and disjunction agree on every admitted pair. Exact resolution at
the actual pair holds there. Extending to the full product preserves it for the first
coordinate but destroys it for disjunction, solely because of the new pair (false, true). -/
public theorem missing_pair_can_change_verdict :
    let actual : Constrained := ⟨(false, false), Or.inr rfl⟩
    let personal := fun p : Constrained => p.val.1
    let outside := fun p : Constrained => p.val.2
    let either := fun p : Bool × Bool => p.1 || p.2
    personal = either ∘ Subtype.val ∧
      ExactChoice (either ∘ Subtype.val) personal outside actual ∧
      ExactChoice Prod.fst Prod.fst Prod.snd (false, false) ∧
      ¬ ExactChoice either Prod.fst Prod.snd (false, false) := by
  intro actual personal outside either
  have agrees : personal = either ∘ Subtype.val := by
    funext p
    rcases p with ⟨⟨a, u⟩, legal⟩
    change a = true ∨ u = false at legal
    rcases legal with rfl | rfl
    · rfl
    · cases a <;> rfl
  refine ⟨agrees, ?_, ⟨⟨(true, false), rfl, by decide⟩, fun _ equal => equal⟩, ?_⟩
  · rw [← agrees]
    exact ⟨⟨⟨(true, false), Or.inl rfl⟩, rfl, by decide⟩, fun _ equal => equal⟩
  · intro credit
    exact Bool.false_ne_true (credit.2 (false, true) rfl).symm

/-- If the description omits the deciding bit, a different answer at the same recorded
outside inputs is compatible with absolutely no variation in the personal input. -/
public theorem omitted_input_can_mimic_openness :
    let answer := @id Bool
    let personal := fun _ : Bool => ()
    let outside := fun _ : Bool => ()
    (∃ other, outside other = outside false ∧ answer other ≠ answer false) ∧
      (∀ other, personal other = personal false) ∧
      ¬ ExactChoice answer personal outside false := by
  refine ⟨⟨true, rfl, by decide⟩, fun _ => rfl, ?_⟩
  intro credit
  obtain ⟨_, _, _, changed⟩ := credit.witness
  exact changed rfl

/-- The decision and proposed contribution can each vary at fixed outside inputs while
the actual contribution still fails to resolve the answer. -/
public theorem variation_alone_is_insufficient :
    let answer := Trial.mixed.program ()
    ¬ Function.FactorsThrough answer Prod.snd ∧
      ¬ Function.FactorsThrough (Prod.fst : Bool × Bool → Bool) Prod.snd ∧
      ¬ ExactChoice answer Prod.fst Prod.snd (false, false) := by
  refine ⟨fun fixed => ?_, fun fixed => ?_, fun credit =>
    Trial.mixed_decision_separates_readings.2 ((exact_choice_iff_trial _).mp credit)⟩
  · exact Bool.false_ne_true (fixed (a := (false, false)) (b := (true, false)) rfl)
  · exact Bool.false_ne_true (fixed (a := (false, false)) (b := (true, false)) rfl)

/-- An explicit consistency witness. The answer requires both inputs. At the actual pair
the first input is false and the second is true. Only the first fixes this answer. -/
public theorem exact_choice_example :
    ExactChoice (fun pair : Bool × Bool => pair.1 && pair.2) Prod.fst Prod.snd (false, true) := by
  refine ⟨⟨(true, true), rfl, by decide⟩, ?_⟩
  rintro ⟨a, _⟩ (same : a = false)
  subst a
  rfl

/-- The first part supplies a bit. The second combines it with the outside bit by
exclusive or to form the contribution. The decision requires both this contribution
and the outside bit. Classifying the first bit too as outside defeats exact credit. -/
public theorem two_input_formation :
    let input := fun (i : Bool) (r : Bool × Bool) => if i then r.2 else r.1
    let value := fun (i : Bool) (r : Bool × Bool) => if i then r.1 ^^ r.2 else r.1
    let answer := fun r => value true r && r.2
    FromInputs (· < ·) value input ∧ WellFounded (α := Bool) (· < ·) ∧
      ExactChoice answer (value true) Prod.snd (true, true) ∧
      ¬ ExactChoice answer (value true) id (true, true) := by
  intro input value answer
  have rule : FromInputs (· < ·) value input := by
    intro i x y same parents
    cases i
    · exact same
    · exact congrArg₂ Bool.xor (parents false (by decide)) same
  refine ⟨rule, wellFounded_lt, ⟨⟨(false, true), rfl, by decide⟩, ?_⟩, ?_⟩
  · intro r same
    change value true r = false at same
    simp only [answer, same, Bool.false_and]
    rfl
  · intro credit
    have covered : ∀ i, Function.FactorsThrough (input i) id :=
      fun i _ _ same => congrArg (input i) same
    exact (exact_choice_needs_independent_variation credit).2 (rule.fixed wellFounded_lt covered true)

/--
info: 'Ex.FreeWill.Choice.ExactChoice.witness' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms ExactChoice.witness

/--
info: 'Ex.FreeWill.Choice.exact_choice_needs_independent_variation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_choice_needs_independent_variation

/--
info: 'Ex.FreeWill.Choice.ExactChoice.requires_new_input' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExactChoice.requires_new_input

/--
info: 'Ex.FreeWill.Choice.ExactChoice.replay_alternatives' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms ExactChoice.replay_alternatives

/--
info: 'Ex.FreeWill.Choice.assigning_resolving_information' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms assigning_resolving_information

/--
info: 'Ex.FreeWill.Choice.exact_choice_iff_trial' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_choice_iff_trial

/--
info: 'Ex.FreeWill.Choice.missing_pair_can_change_verdict' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms missing_pair_can_change_verdict

/--
info: 'Ex.FreeWill.Choice.omitted_input_can_mimic_openness' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms omitted_input_can_mimic_openness

/--
info: 'Ex.FreeWill.Choice.variation_alone_is_insufficient' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms variation_alone_is_insufficient

/--
info: 'Ex.FreeWill.Choice.exact_choice_example' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_choice_example

/--
info: 'Ex.FreeWill.Choice.two_input_formation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_input_formation

end Ex.FreeWill.Choice
