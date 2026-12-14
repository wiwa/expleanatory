module

public import Ex.FreeWill.Attribution.Main

/-!
# When an unclassified input matters

At the actual pair both signals are on. One was independently credited.
The second might be an accredited signal, a known relay or a source with an unfamiliar record.
For conjunction either signal alone can change the decision. For disjunction both must change.
These tables hold the replay fixed as the evidence about the second input changes.
The calibration labels are stipulations for this example.

## Main statements

* `and_or_test_different_clauses` exhibits both failures and tests the bridge to `ExactChoice`.
* `second_signal` gives a forced yes, a forced no and an unresolved case for the same table.
-/

namespace Ex.FreeWill.Attribution

open Choice

/-- Input `false` names the first signal, `true` the second. Both initially equal true. -/
@[expose] public def dropped (p : Bool × Bool) (i : Bool) : Prop :=
  (if i then p.2 else p.1) = false

/-- Credit only the first signal. For conjunction a change confined to that signal
suffices, yet a change elsewhere also suffices. Disjunction has the reverse problem. -/
public theorem and_or_test_different_clauses :
    let actual := (true, true)
    let both := fun p : Bool × Bool => p.1 && p.2
    let either := fun p : Bool × Bool => p.1 || p.2
    let first := fun i : Bool => i = false
    (∀ f : Bool × Bool → Bool, ExactChoice f Prod.fst Prod.snd actual ↔
      Settles f actual dropped first) ∧
    (∃ p, p.2 = actual.2 ∧ both p ≠ both actual) ∧ ¬ ResolvedAt both Prod.fst actual ∧
    (¬ ∃ p, p.2 = actual.2 ∧ either p ≠ either actual) ∧ ResolvedAt either Prod.fst actual := by
  intro actual both either first
  refine ⟨fun f => exact_iff_changes ?_ ?_, ⟨(false, true), rfl, by decide⟩,
    fun fixed => Bool.false_ne_true (fixed (true, false) rfl), ?_, ?_⟩
  · intro p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> unfold dropped <;> decide
  · intro p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> unfold dropped <;> decide
  · rintro ⟨⟨a, b⟩, (same : b = true), different⟩
    subst b
    cases a <;> exact different rfl
  · rintro ⟨a, b⟩ (same : a = true)
    subst a
    rfl

/-- Accept one benchmark, reject the other. `none` has no benchmark. -/
@[expose] public def benchmarks : Commitments Bool :=
  ⟨fun b => b = true, fun b => b = false⟩

/-- The same conjunction and replay in all three cases. An unknown second record
leaves both verdicts possible, even though the first signal is already credited. -/
public theorem second_signal :
    let test := fun (e : Option Bool) (rule : Option Bool → Prop) =>
      Settles (fun p : Bool × Bool => p.1 && p.2) (true, true) dropped
        (fun i => rule (if i then e else some true))
    let fits := fun rule => benchmarks.Fits (rule ∘ some)
    (∀ rule, fits rule → test (some true) rule ∧ ¬ test (some false) rule) ∧
      (∃ rule, fits rule ∧ test none rule) ∧ (∃ rule, fits rule ∧ ¬ test none rule) := by
  intro test fits
  have positive {rule : Option Bool → Prop} (h : fits rule) : rule (some true) := h.1 true rfl
  have iffCredit (e : Option Bool) (rule) (h : fits rule) : test e rule ↔ rule e := by
    constructor
    · intro settles
      obtain ⟨i, changed, own⟩ := settles.2 (true, false) (by decide)
      cases i
      · exact absurd changed (by unfold dropped; decide)
      · exact own
    · intro credit
      have all (i : Bool) : rule (if i then e else some true) := by
        cases i
        · exact positive h
        · exact credit
      refine ⟨⟨(false, true), by decide, fun i _ => all i⟩, ?_⟩
      rintro ⟨a, b⟩ different
      cases a
      · exact ⟨false, rfl, all _⟩
      cases b
      · exact ⟨true, rfl, all _⟩
      · exact absurd rfl different
  have grant : fits (· ≠ some false) := by
    constructor <;> rintro _ rfl <;> decide
  have deny : fits (· = some true) := by
    constructor <;> rintro _ rfl <;> decide
  exact ⟨fun rule h => ⟨(iffCredit _ rule h).mpr (positive h),
      fun yes => h.2 false rfl ((iffCredit _ rule h).mp yes)⟩,
    ⟨_, grant, (iffCredit _ _ grant).mpr (by decide)⟩,
    ⟨_, deny, fun yes => (by decide : (none : Option Bool) ≠ some true)
      ((iffCredit _ _ deny).mp yes)⟩⟩

/--
info: 'Ex.FreeWill.Attribution.and_or_test_different_clauses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms and_or_test_different_clauses

/--
info: 'Ex.FreeWill.Attribution.second_signal' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms second_signal

end Ex.FreeWill.Attribution
