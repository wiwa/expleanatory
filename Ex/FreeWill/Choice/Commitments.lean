module

public import Ex.FreeWill.Choice.Model

/-!
# What a proposed definition has to get right

An interlocutor supplies cases to accept and cases to reject, leaving the rest open.
A definition may use only the specified evidence. It can fit the commitments exactly
when that evidence separates every required positive from every required negative.
The application asks whether a proposed source makes the difference between this decision
and another. A backup can hide which process actually fired.

## Main statements

* `Commitments.rule_exists_iff` applies to any revision that retains those judgments.
* `Trial.two_readings_fit` checks two criteria against the same pair of commitments.
* `Trial.mixed_decision_separates_readings` shows where they disagree.
-/

@[expose] public section

namespace Ex.FreeWill.Choice

universe u v w z

/-- A partial specification of judgments. Consistency is a question to test. -/
structure Commitments (Case : Type u) where
  accept : Case → Prop
  reject : Case → Prop

namespace Commitments

variable {Case : Type u} {Evidence : Type v}

/-- The proposed definition respects every judgment the interlocutor has committed to. -/
def Fits (tests : Commitments Case) (criterion : Case → Prop) : Prop :=
  (∀ c, tests.accept c → criterion c) ∧ (∀ c, tests.reject c → ¬ criterion c)

/-- A rule on the evidence exists iff no two opposite commitments look identical.
For sufficiency, credit exactly the observations with a positive witness.
This is logical definability. The rule need not be computable. -/
theorem rule_exists_iff (tests : Commitments Case) (record : Case → Evidence) :
    (∃ rule : Evidence → Prop, tests.Fits (rule ∘ record)) ↔
      ∀ x y, tests.accept x → tests.reject y → record x ≠ record y := by
  constructor
  · rintro ⟨rule, yes, no⟩ x y hx hy same
    have credit : rule (record x) := yes x hx
    exact no y hy (same ▸ credit : rule (record y))
  · intro separates
    refine ⟨fun data => ∃ x, tests.accept x ∧ record x = data,
      fun x hx => ⟨x, hx, rfl⟩, ?_⟩
    rintro y hy ⟨x, hx, same⟩
    exact separates x y hx hy same

end Commitments

/-- One actual decision and its comparison table. Each pair of source and residual values
is admitted at each history. The source is a candidate contribution at the decision itself.
Attribution to a person and independent variation of the inputs need outside justification. -/
structure Trial (History : Type u) (Source : Type v) (Residual : Type w) (Decision : Type z) where
  program : Choice History (fun D => Source × Residual → D) Decision
  history : History
  source : Source
  residual : Residual

namespace Trial

variable {H : Type u} {A : Type v} {U : Type w} {D : Type z}

/-- Compare contributions and residuals at the actual history. -/
def response (t : Trial H A U D) (a : A) (u : U) : D :=
  t.program t.history (a, u)

/-- The particular decision for which credit is at issue. -/
def actual (t : Trial H A U D) : D := t.response t.source t.residual

/-- The decision would differ for some other source value at the same residual value. -/
def Sensitive (t : Trial H A U D) : Prop :=
  ∃ a, t.response a t.residual ≠ t.actual

/-- The actual contribution makes a difference and fixes the decision across residuals.
The alternative contribution need only change the decision at the actual residual. -/
def Exact (t : Trial H A U D) : Prop :=
  t.Sensitive ∧ ∀ u, t.response t.source u = t.actual

/-- A pure case for credit. The answer varies across the table and only the proposed
source can account for that variation. No reference to the actual pair is required. -/
def SourceOnly (t : Trial H A U D) : Prop :=
  (∃ a b u v, t.response a u ≠ t.response b v) ∧
    ∀ a u v, t.response a u = t.response a v

/-- The decision's content is invariant to the proposed source at each residual. -/
def SourceInvariant (t : Trial H A U D) : Prop :=
  ∀ a u, t.response a u = t.response t.source u

/-- Credit the only varying source of the content. Withhold credit when the content is invariant.
A mixed contribution is left for the interlocutor to judge. -/
def tests : Commitments (Trial H A U D) := ⟨SourceOnly, SourceInvariant⟩

/-- When only the source affects the answer, one of any two distinct answers must
differ from the actual one, and the actual contribution fixes its answer. -/
theorem SourceOnly.exact {t : Trial H A U D} (onlySource : t.SourceOnly) : t.Exact := by
  obtain ⟨⟨a, b, u, v, different⟩, fixed⟩ := onlySource
  refine ⟨?_, fun w => fixed t.source w t.residual⟩
  rw [fixed a u t.residual, fixed b v t.residual] at different
  by_cases same : t.response a t.residual = t.actual
  · exact ⟨b, fun equal => different (same.trans equal.symm)⟩
  · exact ⟨a, same⟩

/-- Both exact resolution and sensitivity at the actual residual fit these tests. -/
theorem two_readings_fit :
    (tests (H := H) (A := A) (U := U) (D := D)).Fits Exact ∧
      (tests (H := H) (A := A) (U := U) (D := D)).Fits Sensitive := by
  have excluded : ∀ t : Trial H A U D, t.SourceInvariant → ¬ t.Sensitive := by
    rintro t invariant ⟨a, different⟩
    exact different (invariant a t.residual)
  exact ⟨⟨fun _ h => SourceOnly.exact h, fun t h credit => excluded t h credit.1⟩,
    ⟨fun _ h => (SourceOnly.exact h).1, excluded⟩⟩

/-- Two bits jointly decide by exclusive or. -/
def mixed : Trial Unit Bool Bool Bool :=
  ⟨fun _ pair => Bool.xor pair.1 pair.2, (), false, false⟩

/-- Either bit can change the actual decision with the other fixed. Only the sensitivity
reading gives the proposed source credit. -/
theorem mixed_decision_separates_readings : mixed.Sensitive ∧ ¬ mixed.Exact := by
  exact ⟨⟨true, by decide⟩, fun credit => Bool.false_ne_true (credit.2 true).symm⟩

end Trial

/--
info: 'Ex.FreeWill.Choice.Commitments.rule_exists_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Commitments.rule_exists_iff

/--
info: 'Ex.FreeWill.Choice.Trial.two_readings_fit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Trial.two_readings_fit

/--
info: 'Ex.FreeWill.Choice.Trial.mixed_decision_separates_readings' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Trial.mixed_decision_separates_readings

end Ex.FreeWill.Choice
