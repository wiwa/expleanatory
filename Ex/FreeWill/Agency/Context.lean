module

public import Ex.FreeWill.Agency.Main

/-!
# Does a probe measure the same rule?

The actual pair is (true, true). Later tests can set both inputs and record both inputs
and the decision. A change in response to being tested can defeat the inference from
even the entire experimental table to the original decision.

## Main statements

* `probe_changes_rule` allows the agent or mechanism to detect the test context.
  It supplies identical observations and opposite exact-choice verdicts at the original run.
-/

namespace Ex.FreeWill.Agency

/-- In the ordinary setting only the actual decision is observed. In the probe setting
the entire response table is observed. The rival switches to the first input on every
probe and reads only the residual under ordinary conditions. -/
public theorem probe_changes_rule :
    let actual : Inputs := (true, true)
    let stable := fun (_ : Bool) (r : Inputs) => r.1
    let switches := fun (probe : Bool) (r : Inputs) => if probe then r.1 else r.2
    stable false actual = switches false actual ∧
      (∀ r, stable true r = switches true r) ∧
      Choice.ExactChoice (stable true) Prod.fst Prod.snd actual ∧
      Choice.ExactChoice (switches true) Prod.fst Prod.snd actual ∧
      Choice.ExactChoice (stable false) Prod.fst Prod.snd actual ∧
      ¬ Choice.ExactChoice (switches false) Prod.fst Prod.snd actual := by
  intro actual stable switches
  obtain ⟨yes, no⟩ := opposed_credit actual
  exact ⟨rfl, fun _ => rfl, yes, yes, yes, no⟩

/--
info: 'Ex.FreeWill.Agency.probe_changes_rule' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms probe_changes_rule

end Ex.FreeWill.Agency
