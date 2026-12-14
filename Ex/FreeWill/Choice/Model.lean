module

public import Ex.FreeWill.Replay.Main
public import Mathlib.Logic.Function.Basic

/-!
# One decision

`Choice` leaves the form of a computation open. `Represents` compares its possible return
values with a replay, at every modeled history. An interpretation may use only the returned
computation. Include any extra state it needs in the input or quantify over it explicitly.

## Main statements

* `Choice.support_representable_iff` characterizes exactly when an input suffices.
* `Choice.delegation_can_repeat` witnesses a decision without same-history alternatives.
-/

namespace Ex.FreeWill

universe u v w z

/-- A single computation of the decision. No sequencing operation is needed. -/
public abbrev Choice (Info : Type u) (Choose : Type v → Type w) (Decision : Type v) :=
  Info → Choose Decision

namespace Choice

variable {History : Type z} {Info : Type u} {Decision : Type v} {Choose : Type v → Type w}

/-- Exact agreement on which decisions can occur, including exclusions. -/
@[expose] public def Represents (replay : Replay History Decision) (read : History → Info)
    (program : Choice Info Choose Decision) (allows : Choose Decision → Decision → Prop) : Prop :=
  ∀ h d, replay.possible h d ↔ allows (program (read h)) d

/-- A computation specified only by its permitted values. -/
public abbrev Support (Decision : Type v) := Decision → Prop

/-- Any exact interpretation forces histories indistinguishable at the input to agree
on all possible decisions. This applies even if `Choose` is a state or probability monad. -/
public theorem Represents.sufficient {replay : Replay History Decision} {read : History → Info}
    {program : Choice Info Choose Decision} {allows : Choose Decision → Decision → Prop}
    (faithful : Represents replay read program allows) :
    Function.FactorsThrough replay.possible read := by
  intro h k same
  funext d
  exact propext (by rw [faithful h d, faithful k d, same])

/-- With permission sets as results, that agreement is also sufficient.
Inputs outside the range of `read` impose no constraint. -/
public theorem support_representable_iff (replay : Replay History Decision) (read : History → Info) :
    (∃ program : Choice Info Support Decision, Represents replay read program id) ↔
      Function.FactorsThrough replay.possible read := by
  refine ⟨fun ⟨_, faithful⟩ => faithful.sufficient, fun sufficient => ?_⟩
  obtain ⟨program, spec⟩ := (Function.factorsThrough_iff _).mp sufficient
  exact ⟨program, fun h d => by rw [spec]; rfl⟩

/-- All sample values are admitted at each history. A distribution, if used, is extra data. -/
@[expose] public def fromSamples {Sample : Type w} [Nonempty Sample]
    (program : Choice History (fun D => Sample → D) Decision) : Replay History Decision where
  possible h d := ∃ s, d = program h s
  hasChoice h := by
    obtain ⟨s⟩ := ‹Nonempty Sample›
    exact ⟨program h s, s, rfl⟩

/-- The decision is whether to delegate. -/
public inductive Procedure where
  | keep
  | delegate
  deriving DecidableEq

/-- Delegate exactly when the input reports a tie. -/
@[expose] public def procedure : Choice Bool Id Procedure :=
  fun tied => if tied then .delegate else .keep

/-- The program decides to delegate on a tie. Repeating the same input allows only that decision.
Changing the input changes the decision. -/
public theorem delegation_can_repeat :
    let replay := Replay.ofPolicy (Choice := Procedure) procedure
    Represents replay id procedure (fun result d => d = result) ∧
      replay.possible true .delegate ∧ ¬ replay.HasAlternatives true ∧
      replay.possible false .keep := by
  exact ⟨fun _ _ => Iff.rfl, rfl,
    Replay.not_hasAlternatives_of_deterministic _ (Replay.deterministic_ofPolicy procedure) true, rfl⟩

/--
info: 'Ex.FreeWill.Choice.support_representable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms support_representable_iff

/--
info: 'Ex.FreeWill.Choice.delegation_can_repeat' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms delegation_can_repeat

end Choice
end Ex.FreeWill
