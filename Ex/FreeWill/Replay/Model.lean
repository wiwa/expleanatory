module

/-!
# Replaying a history

A replay assigns possible choices to each admissible history under fixed laws.
Every admissible history has at least one continuation that makes a choice.
The history type is supplied by the modeler. Its interpretation determines which facts the replay fixes.

## Main statements

[The replay argument](Main.lean) compares `not_hasAlternatives_of_deterministic`
with `exists_deterministic_cue_responsive_replay` across different histories.
-/

@[expose] public section

namespace Ex.FreeWill

universe u v

/-- The available choices at each admissible history under fixed laws. -/
structure Replay (History : Type u) (Choice : Type v) where
  possible : History → Choice → Prop
  hasChoice : ∀ h, ∃ c, possible h c

namespace Replay

variable {History : Type u} {Choice : Type v}

/-- At most one choice is possible at any given history. `hasChoice` already supplies existence. -/
def Deterministic (replay : Replay History Choice) : Prop :=
  ∀ h, ∀ {a b}, replay.possible h a → replay.possible h b → a = b

/-- Two distinct choices are possible at the very same history. -/
def HasAlternatives (replay : Replay History Choice) (h : History) : Prop :=
  ∃ a b, replay.possible h a ∧ replay.possible h b ∧ a ≠ b

/-- A policy gives each history exactly the choice it returns there. -/
def ofPolicy (policy : History → Choice) : Replay History Choice where
  possible h c := c = policy h
  hasChoice h := ⟨policy h, rfl⟩

end Replay
end Ex.FreeWill
