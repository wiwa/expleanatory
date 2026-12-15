module

public import Ex.FreeWillTheorem.Cells

/-!
# What an admissible change of setting buys us

[Cator and Landsman, Definition 4.1](https://arxiv.org/pdf/1402.1972#page=6)
use all setting pairs at each hidden state and local dependence given
that state. Here Bob measures one ray. An admissible change preserves the
background, the other setting and the other result. The next two implications
do not use TWIN or a coloring contradiction.

## Main statements

* `RemoteChanges.all_pairs` gives setting freedom for every attained background.
* `RemoteChanges.parameter_independence` drops the remote setting from each
  proposed deterministic rule.
-/

namespace Ex.FreeWillTheorem.Experiment

variable {Run Data : Type*} {e : Experiment Run} {bg : Run → Data}

/-- State the change condition only at backgrounds realized by a run.
Both settings can be changed in the [display model](Display.lean). -/
@[expose] public def RemoteChanges (e : Experiment Run) (bg : Run → Data) : Prop :=
  ∀ r, e.CanChangeAlice bg (bg r) ∧ e.CanChangeBob bg (bg r)

/-- Neither operation has to preserve the answer at the lab being changed. -/
public theorem RemoteChanges.all_pairs (moves : e.RemoteChanges bg) (actual : Run)
    (ctx : Context) (w : Ray) :
    ∃ s, e.context s = ctx ∧ e.ray s = w ∧ bg s = bg actual := by
  obtain ⟨r, hr, hc, _⟩ := (moves actual).1 actual rfl ctx
  obtain ⟨s, hs, sc, sw, _⟩ := (moves actual).2 r hr w
  exact ⟨s, sc.trans hc, sw, hs⟩

/-- Move one run to the other's remote setting. Now both settings and
the background agree, so a deterministic rule must agree too. The two
implications can be used independently. -/
public theorem RemoteChanges.parameter_independence (moves : e.RemoteChanges bg) :
    let inputs := fun r => (bg r, e.context r, e.ray r)
    (Function.FactorsThrough e.alice inputs → e.LocalAlice bg) ∧
      (Function.FactorsThrough e.bob inputs → e.LocalBob bg) := by
  constructor
  · intro fixed r s same
    obtain ⟨ctx, data⟩ := Prod.mk.inj same
    obtain ⟨t, ht, tc, tw, ta⟩ := (moves r).2 r rfl (e.ray s)
    exact ta.symm.trans (fixed (Prod.ext (ht.trans data) (Prod.ext (tc.trans ctx) tw)))
  · intro fixed r s same
    obtain ⟨ray, data⟩ := Prod.mk.inj same
    obtain ⟨t, ht, tc, tw, tb⟩ := (moves r).1 r rfl (e.context s)
    exact tb.symm.trans (fixed (Prod.ext (ht.trans data) (Prod.ext tc (tw.trans ray))))

/-- Without TWIN even constant answers satisfy both deterministic hypotheses.
The two-lab contradiction needs a comparison on the shared axis. -/
public theorem constant_answers_without_twin :
    let pair : Experiment (Context × Ray) := ⟨Prod.fst, Prod.snd, fun _ => 0, fun _ => false⟩
    let bg := fun _ : Context × Ray => ()
    pair.RemoteChanges bg ∧ pair.LocalAlice bg ∧ pair.LocalBob bg ∧ ¬ pair.Twin := by
  refine ⟨fun _ => ⟨fun r _ ctx => ⟨(ctx, r.2), rfl, rfl, rfl, rfl⟩,
    fun r _ w => ⟨(r.1, w), rfl, rfl, rfl, rfl⟩⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro twin
  exact Bool.false_ne_true (twin (.inl ⟨0, by decide⟩, 0) 0 (by decide +kernel))

/--
info: 'Ex.FreeWillTheorem.Experiment.RemoteChanges.all_pairs'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms RemoteChanges.all_pairs

/--
info: 'Ex.FreeWillTheorem.Experiment.RemoteChanges.parameter_independence'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms RemoteChanges.parameter_independence

/--
info: 'Ex.FreeWillTheorem.Experiment.constant_answers_without_twin'
depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms constant_answers_without_twin

end Ex.FreeWillTheorem.Experiment
