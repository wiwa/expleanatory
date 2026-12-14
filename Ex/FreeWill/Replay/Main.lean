module

public import Ex.FreeWill.Replay.Model

/-!
# Fixed-history alternatives

Single-valued choice excludes alternatives at the same history.
A deterministic policy can still vary its choice with the cue in the history.
Using the first result as an objection to free will requires a further premise about which ability matters.

## Main statements

* `not_hasAlternatives_of_deterministic`
* `exists_deterministic_cue_responsive_replay`
-/

namespace Ex.FreeWill.Replay

universe u v

variable {History : Type u} {Choice : Type v}

/-- Single-valuedness excludes a pair of distinct options for any one replayed history. -/
public theorem not_hasAlternatives_of_deterministic (replay : Replay History Choice)
    (deterministic : replay.Deterministic) (h : History) : ¬ replay.HasAlternatives h := by
  intro ⟨a, b, ha, hb, hne⟩
  exact hne (deterministic h ha hb)

/-- A replay given by a policy is deterministic. -/
public theorem deterministic_ofPolicy (policy : History → Choice) : (ofPolicy policy).Deterministic := by
  intro h a b ha hb
  exact ha.trans hb.symm

/-- A binary cue can distinguish two histories with different choices under one deterministic policy.
The policy follows the cue. This witnesses responsiveness to that cue in the modeled histories. -/
public theorem exists_deterministic_cue_responsive_replay :
    ∃ replay : Replay Bool Bool,
      replay.Deterministic ∧ replay.possible false false ∧ replay.possible true true :=
  ⟨ofPolicy id, deterministic_ofPolicy id, rfl, rfl⟩

/-- info: 'Ex.FreeWill.Replay.not_hasAlternatives_of_deterministic' does not depend on any axioms -/
#guard_msgs in
#print axioms not_hasAlternatives_of_deterministic

/--
info: 'Ex.FreeWill.Replay.exists_deterministic_cue_responsive_replay' does not depend on any axioms
-/
#guard_msgs in
#print axioms exists_deterministic_cue_responsive_replay

end Ex.FreeWill.Replay
