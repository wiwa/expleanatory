module

public import Ex.FreeWillTheorem.Experiment

/-!
# What can a remote change of setting affect?

At a fixed background, a cell consists of the runs with a particular pair
of settings. A response is forced there if it is the same on every run in
that cell. We can require that changing the remote setting preserve each
possible response, or just compare forced answers where both cells have one.

## Main statements

* `forced_agreement_of_preservation` derives the second requirement from the
  first. [The constant-Bob examples](ConstantBob.lean) separate them.
* `LocalWhenForced.on_matches` restricts the comparison to cells where the
  labs share an axis. These are the only comparisons needed in the proofs.
-/

namespace Ex.FreeWillTheorem.Experiment

variable {Run H D S : Type*}

/-- A different setting for Bob admits the same Alice outcome with the same
background and Alice setting. Both possible directions of the change are allowed. -/
@[expose] public def CanChangeBob (e : Experiment Run) (background : Run → H) (h : H) : Prop :=
  ∀ r, background r = h → ∀ w, ∃ s,
    background s = h ∧ e.context s = e.context r ∧ e.ray s = w ∧ e.alice s = e.alice r

/-- A different setting for Alice admits the same Bob outcome with the same
background and Bob setting. -/
@[expose] public def CanChangeAlice (e : Experiment Run) (background : Run → H) (h : H) : Prop :=
  ∀ r, background r = h → ∀ ctx, ∃ s,
    background s = h ∧ e.context s = ctx ∧ e.ray s = e.ray r ∧ e.bob s = e.bob r

/-- At the fixed background, determinism for Alice allows an arbitrary dependence
on both settings. -/
@[expose] public def AliceFixedAt (e : Experiment Run) (background : Run → H) (h : H) : Prop :=
  ∀ r s, background r = h → background s = h →
    e.context r = e.context s → e.ray r = e.ray s → e.alice r = e.alice s

/-- The same pair of settings at the same background, with Bob's ray among
Alice's axes. This says nothing yet about the responses. -/
@[expose] public def SameMatchAt (e : Experiment Run) (bg : Run → H) (h : H)
    (r s : Run) : Prop :=
  bg r = h ∧ bg s = h ∧ e.context r = e.context s ∧ e.ray r = e.ray s ∧
    Incident (e.context r) (e.ray r)

/-- The indicated result is fixed on the setting cell of the representative
run. The independence premise separately requires that this run occur at `h`. -/
@[expose] public def FixedOnCell (e : Experiment Run) (bg : Run → H) (h : H)
    (out : Run → D) (r : Run) : Prop :=
  ∀ s, bg s = h → e.context r = e.context s → e.ray r = e.ray s → out r = out s

/-- Every matching pair of settings occurs at the specified background. -/
@[expose] public def CoversMatches (e : Experiment Run) (bg : Run → H) (h : H) : Prop :=
  ∀ ctx w, Incident ctx w → ∃ r, e.context r = ctx ∧ e.ray r = w ∧ bg r = h

/-- Across two nonempty cells where the result is fixed, changing only the
remote setting cannot change the forced result. -/
@[expose] public def LocalWhenForced (e : Experiment Run) (bg : Run → H) (h : H)
    (out : Run → D) (localSetting : Run → S) : Prop :=
  ∀ r s, bg r = h → bg s = h → localSetting r = localSetting s →
    e.FixedOnCell bg h out r → e.FixedOnCell bg h out s → out r = out s

/-- Each of the two cells must contain a match. No condition is placed on
the response when Bob's ray is absent from Alice's triple. -/
@[expose] public def LocalOnForcedMatches (e : Experiment Run) (bg : Run → H) (h : H)
    (out : Run → D) (localSetting : Run → S) : Prop :=
  ∀ r s, bg r = h → bg s = h → localSetting r = localSetting s →
    Incident (e.context r) (e.ray r) → Incident (e.context s) (e.ray s) →
    e.FixedOnCell bg h out r → e.FixedOnCell bg h out s → out r = out s

public theorem LocalWhenForced.on_matches {e : Experiment Run} {bg : Run → H} {h : H}
    {out : Run → D} {localSetting : Run → S} (loc : e.LocalWhenForced bg h out localSetting) :
    e.LocalOnForcedMatches bg h out localSetting :=
  fun r s hr hs eq _ _ => loc r s hr hs eq

/-- Preservation of possible responses implies that forced values must agree.
The comparison of forced values itself imposes no constraint between two
cells whose outcomes are both left open. -/
public theorem forced_agreement_of_preservation (e : Experiment Run) (bg : Run → H)
    (h : H) (moveA : e.CanChangeAlice bg h) (moveB : e.CanChangeBob bg h) :
    e.LocalWhenForced bg h e.alice e.context ∧ e.LocalWhenForced bg h e.bob e.ray := by
  constructor
  · intro r s hr _ localEq _ fixedS
    obtain ⟨t, ht, ctx, ray, a⟩ := moveB r hr (e.ray s)
    exact ((fixedS t ht (ctx.trans localEq).symm ray.symm).trans a).symm
  · intro r s hr _ localEq _ fixedS
    obtain ⟨t, ht, ctx, ray, b⟩ := moveA r hr (e.context s)
    exact ((fixedS t ht ctx.symm (ray.trans localEq).symm).trans b).symm

/--
info: 'Ex.FreeWillTheorem.Experiment.LocalWhenForced.on_matches' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LocalWhenForced.on_matches

/--
info: 'Ex.FreeWillTheorem.Experiment.forced_agreement_of_preservation'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms forced_agreement_of_preservation

end Ex.FreeWillTheorem.Experiment
