module

public import Ex.FreeWill.ActionModel

/-!
# The untossed coin

The actual coin is left alone. An agent who tosses it can get heads or tails.
The model assigns both outcomes to the same action and makes no assumption about their probabilities.
In a second menu the agent also has a way to guarantee heads.

## Main statements

[The transfer tests](Main.lean) compare `untossed_coin_beta_counterexample`
with `adding_heads_restores_beta`. The actual action and outcome stay the same.
-/

@[expose] public section

namespace Ex.FreeWill.Transfer

inductive CoinAction where
  | leave
  | toss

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

/-- The extra action changes what the agent can guarantee without introducing
any new outcomes or removing the ordinary toss. -/
inductive ExtendedCoinAction where
  | ordinary (action : CoinAction)
  | forceHeads

def coinWithHeads : Menu ExtendedCoinAction CoinOutcome where
  possible
    | .ordinary a, o => untossedCoin.possible a o
    | .forceHeads, o => o = .heads
  hasOutcome
    | .ordinary a => untossedCoin.hasOutcome a
    | .forceHeads => ⟨.heads, rfl⟩
  actualAction := .ordinary .leave
  actualOutcome := .untossed
  actualPossible := rfl

/-- True both when the coin stays put and when a toss gives tails. -/
def NotHeads (outcome : CoinOutcome) : Prop := outcome ≠ .heads

def NotTails (outcome : CoinOutcome) : Prop := outcome ≠ .tails

/-- In this three-outcome model, this holds exactly when the coin stays untossed. -/
def NeitherFace (outcome : CoinOutcome) : Prop := NotHeads outcome ∧ NotTails outcome

end Ex.FreeWill.Transfer
