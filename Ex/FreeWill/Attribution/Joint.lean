module

public import Ex.FreeWill.Choice.Main

/-!
# Can both signals look random when the decision is settled?

Consider an alternative representation of a binary decision. Encode the proposed answer
using a fresh fair mask bit and recover it by testing whether the two resulting signals differ.
The two signals are parts of a single calculation. There is no execution stage.

## Main statements

* `masked_signals` preserves any given exact-choice verdict even though each
  signal has the same fair distribution at every underlying run.
* `fair_signals_opposite_verdicts` applies this to copying the first or the second input.

Thus an inference about the joint input from the two separate distributions needs a bridge.
The construction starts with a response rule. It provides no account of who owns that rule.
-/

namespace Ex.FreeWill.Attribution

open Choice

/-- One fresh mask shared by the two coordinates. -/
@[expose] public def signals (answer mask : Bool) : Bool × Bool :=
  (mask, mask ^^ answer)

/-- The decision reads only the relation between the two signals. -/
@[expose] public def parity (pair : Bool × Bool) : Bool :=
  pair.1 ^^ pair.2

/-- Average over the mask alone at each underlying run. Hold the realized mask
fixed along with the original outside inputs when testing for alternatives. -/
public theorem masked_signals {Run A U : Type*} (answer : Run → Bool)
    (personal : Run → A) (outside : Run → U) (actual : Run) (mask : Bool) :
    (∀ r, chance (Prod.fst ∘ signals (answer r)) = 1 / 2 ∧
      chance (Prod.snd ∘ signals (answer r)) = 1 / 2) ∧
    (∀ r m, parity (signals (answer r) m) = answer r) ∧
    (ExactChoice (fun p : Run × Bool => parity (signals (answer p.1) p.2))
      (personal ∘ Prod.fst) (fun p => (outside p.1, p.2)) (actual, mask) ↔
      ExactChoice answer personal outside actual) := by
  have decode (r : Run) (m : Bool) : parity (signals (answer r) m) = answer r := by
    cases answer r <;> cases m <;> rfl
  refine ⟨fun r => ?_, decode, ?_⟩
  · cases answer r <;> simp [chance, Finset.filter_insert, Finset.filter_singleton, signals]
  · simp only [ExactChoice, ResolvedAt, decode, Function.comp_apply]
    constructor
    · rintro ⟨⟨⟨r, _⟩, same, diff⟩, fixed⟩
      exact ⟨⟨r, congrArg Prod.fst same, diff⟩, fun r h => fixed (r, mask) h⟩
    · rintro ⟨⟨r, same, diff⟩, fixed⟩
      exact ⟨⟨(r, mask), Prod.ext same rfl, diff⟩, fun p h => fixed p.1 h⟩

/-- Fairness of each coordinate at every input setting permits both verdicts.
The actual answer is true in both cases. At the off-diagonal pair the parities differ. -/
public theorem fair_signals_opposite_verdicts :
    let masked := fun (f : Bool × Bool → Bool) (p : (Bool × Bool) × Bool) =>
      parity (signals (f p.1) p.2)
    let credit := fun f => ExactChoice (masked f) (Prod.fst ∘ Prod.fst)
      (fun p => (p.1.2, p.2)) ((true, true), false)
    credit Prod.fst ∧ ¬ credit Prod.snd ∧
      ∀ m, masked Prod.fst ((false, true), m) ≠ masked Prod.snd ((false, true), m) := by
  intro masked credit
  have lift (f : Bool × Bool → Bool) := (masked_signals f Prod.fst Prod.snd (true, true) false).2.2
  refine ⟨(lift _).mpr ⟨⟨(false, true), rfl, by decide⟩, fun _ h => h⟩, ?_, ?_⟩
  · intro h
    obtain ⟨⟨_, same, diff⟩, _⟩ := (lift _).mp h
    exact diff same
  · intro m
    cases m <;> decide

/--
info: 'Ex.FreeWill.Attribution.masked_signals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms masked_signals

/--
info: 'Ex.FreeWill.Attribution.fair_signals_opposite_verdicts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fair_signals_opposite_verdicts

end Ex.FreeWill.Attribution
