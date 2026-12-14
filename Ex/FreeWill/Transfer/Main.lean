module

public import Ex.FreeWill.Transfer.UntossedCoin

/-!
# Two readings of “no choice about”

The untossed coin separates the ability to guarantee falsification from the ability to
make falsification possible. On the guarantee reading, “no choice about” can hold of each
conjunct and fail of their conjunction. On the possibility reading, the example loses both
premises and the operator is closed under conjunction in this model of actions and outcomes.
The operators here range over one agent's fixed menu of actions.
The Consequence Argument's revised operator also ranges over agents and times.
[Arguments for Incompatibilism](https://plato.stanford.edu/entries/incompatibilism-arguments/)

## Main statements

* `untossed_coin_guarantee_counterexample`
* `untossed_coin_possibility_premises_fail`
* `noChoiceByPossibility_and`

The coin example is from McKay and Johnson.
[A Reconsideration of an Argument Against Compatibilism](https://doi.org/10.5840/philtopics199624219)
-/

namespace Ex.FreeWill.Transfer

universe u v

/-- In the untossed-coin model the agent cannot guarantee heads or guarantee tails separately,
but can guarantee that at least one face comes up. This refutes conjunction closure for this
reading of “no choice about.” -/
public theorem untossed_coin_guarantee_counterexample :
    untossedCoin.NoChoiceByGuarantee NotHeads ∧
      untossedCoin.NoChoiceByGuarantee NotTails ∧
      ¬ untossedCoin.NoChoiceByGuarantee (fun outcome => NotHeads outcome ∧ NotTails outcome) := by
  refine ⟨⟨nofun, ?_⟩, ⟨nofun, ?_⟩, ?_⟩
  · rintro ⟨action, forcesHeads⟩
    cases action with
    | leave => exact forcesHeads .untossed rfl nofun
    | toss => exact forcesHeads .tails nofun nofun
  · rintro ⟨action, forcesTails⟩
    cases action with
    | leave => exact forcesTails .untossed rfl nofun
    | toss => exact forcesTails .heads nofun nofun
  · rintro ⟨_, cannotFalsify⟩
    apply cannotFalsify
    refine ⟨.toss, fun outcome possible holds => ?_⟩
    cases outcome with
    | untossed => exact possible rfl
    | heads => exact holds.1 rfl
    | tails => exact holds.2 rfl

/-- Tossing might falsify each conjunct. Both premises of the guarantee counterexample fail
when “no choice about” rules out merely possible falsification. -/
public theorem untossed_coin_possibility_premises_fail :
    ¬ untossedCoin.NoChoiceByPossibility NotHeads ∧
      ¬ untossedCoin.NoChoiceByPossibility NotTails := by
  constructor
  · intro noChoice
    exact noChoice.2 ⟨.toss, .heads, nofun, fun h => h rfl⟩
  · intro noChoice
    exact noChoice.2 ⟨.toss, .tails, nofun, fun h => h rfl⟩

/-- Ruling out possible falsification of each conjunct rules out possible falsification of
their conjunction. This holds for any action and outcome model of this form. -/
public theorem noChoiceByPossibility_and {Action : Type u} {Outcome : Type v}
    (menu : Menu Action Outcome) {p q : Outcome → Prop}
    (hp : menu.NoChoiceByPossibility p) (hq : menu.NoChoiceByPossibility q) :
    menu.NoChoiceByPossibility (fun outcome => p outcome ∧ q outcome) := by
  refine ⟨⟨hp.1, hq.1⟩, ?_⟩
  rintro ⟨action, outcome, possible, hNotBoth⟩
  have hNotP : ¬ p outcome := fun hP =>
    hq.2 ⟨action, outcome, possible, fun hQ => hNotBoth ⟨hP, hQ⟩⟩
  exact hp.2 ⟨action, outcome, possible, hNotP⟩

/--
info: 'Ex.FreeWill.Transfer.untossed_coin_guarantee_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms untossed_coin_guarantee_counterexample

/--
info: 'Ex.FreeWill.Transfer.untossed_coin_possibility_premises_fail' does not depend on any axioms
-/
#guard_msgs in
#print axioms untossed_coin_possibility_premises_fail

/-- info: 'Ex.FreeWill.Transfer.noChoiceByPossibility_and' does not depend on any axioms -/
#guard_msgs in
#print axioms noChoiceByPossibility_and

end Ex.FreeWill.Transfer
