module

public import Ex.FreeWill.ActionModel

/-!
# The untossed coin

The actual coin is left alone. An agent who tosses it can get heads or tails.
The model assigns both outcomes to the same action and makes no assumption about their probabilities.

## Main statements

[The conjunction test](Main.lean) proves `untossed_coin_guarantee_counterexample`
and `untossed_coin_possibility_premises_fail` for this menu.
-/

@[expose] public section

namespace Ex.FreeWill.Transfer

/-- The two actions available in the untossed-coin example. -/
inductive CoinAction where
  | leave
  | toss

/-- The three outcomes of the untossed-coin example. -/
inductive CoinOutcome where
  | untossed
  | heads
  | tails
  deriving DecidableEq

/-- Leaving the coin results in an untossed coin. Tossing it permits either face. -/
def untossedCoin : Menu CoinAction CoinOutcome where
  possible
    | .leave, outcome => outcome = .untossed
    | .toss, outcome => outcome ≠ .untossed
  hasOutcome
    | .leave => ⟨.untossed, rfl⟩
    | .toss => ⟨.heads, by decide⟩
  actualAction := .leave
  actualOutcome := .untossed
  actualPossible := rfl

/-- The outcome is one in which the coin does not land heads. -/
def NotHeads (outcome : CoinOutcome) : Prop := outcome ≠ .heads

/-- The outcome is one in which the coin does not land tails. -/
def NotTails (outcome : CoinOutcome) : Prop := outcome ≠ .tails

end Ex.FreeWill.Transfer
