module

public import Ex.FreeWillTheorem.Support

/-!
# Independence only where a response is forced

The functional reading of MIN needs comparisons of assigned values.
Even without a global function for Bob, TWIN forces a value within each
matching cell if Alice has a function on those cells.
One can therefore require locality only between two cells which already
force their local response. We state that condition at fixed background.

## Main statements

* `no_alice_with_forced_agreement` excludes Alice's response function under
  the restricted condition and joint coverage of matching cells.
* `forced_agreement_of_preservation` derives that condition from preservation
  of possible responses.
-/

namespace Ex.FreeWillTheorem.Experiment

variable {Run H D S : Type*}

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

/-- TWIN propagates Alice's fixed output to Bob in each matching cell.
Locality of forced outputs on those cells gives the two prohibited tables.
Bob need not be determined off matches. The proof uses locality only on matches. -/
public theorem no_alice_with_forced_agreement (e : Experiment Run) (bg : Run → H)
    (h : H) (twin : e.Twin) (coverage : e.CoversMatches bg h)
    (locA : e.LocalWhenForced bg h e.alice e.context)
    (locB : e.LocalWhenForced bg h e.bob e.ray) : ¬ e.AliceFixedAt bg h := by
  intro fixed
  let MatchRun := {r : Run // bg r = h ∧ Incident (e.context r) (e.ray r)}
  let restricted : Experiment MatchRun :=
    ⟨fun r => e.context r.val, fun r => e.ray r.val,
      fun r => e.alice r.val, fun r => e.bob r.val⟩
  have fixA (r : MatchRun) : e.FixedOnCell bg h e.alice r.val :=
    fun s hs => fixed r.val s r.property.1 hs
  have fixB (r : MatchRun) : e.FixedOnCell bg h e.bob r.val := by
    intro s hs ctx ray
    obtain ⟨i, matchI⟩ := r.property.2
    have matchS : slot (e.context s) i = some (e.ray s) := by
      rw [← ctx, ← ray]
      exact matchI
    rw [twin r.val i matchI, twin s i matchS, fixA r s hs ctx ray]
  apply restricted.no_joint_locality (fun _ => ()) (fun _ => ()) () () (fun r => twin r.val)
  · intro ctx w incident
    obtain ⟨r, hc, hw, hr⟩ := coverage ctx w incident
    exact ⟨⟨r, hr, by rwa [hc, hw]⟩, hc, hw, rfl, rfl⟩
  exact ⟨fun {r s} same => locA r.val s.val r.property.1 s.property.1
      (congrArg Prod.fst same) (fixA r) (fixA s),
    fun {r s} same => locB r.val s.val r.property.1 s.property.1
      (congrArg Prod.fst same) (fixB r) (fixB s)⟩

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
info: 'Ex.FreeWillTheorem.Experiment.no_alice_with_forced_agreement'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_alice_with_forced_agreement

/--
info: 'Ex.FreeWillTheorem.Experiment.forced_agreement_of_preservation'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms forced_agreement_of_preservation

end Ex.FreeWillTheorem.Experiment
