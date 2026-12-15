module

public import Ex.FreeWill.ActionModel

/-!
# Two ways of transferring “no choice”

Write `N p` for having no choice about the truth of `p`. Rule Beta asks
whether that status transfers through an implication. Agglomeration asks
whether it survives putting two propositions together. The propositions
here are predicates on a common space of outcomes.

## Main statements

* `beta_iff_agglomeration` relates the two rules for any monotone operator.
* `noChoiceByGuarantee_mono` and `noChoiceByPossibility_mono` show that both
  readings on a single menu meet that hypothesis.

The [Consequence Argument](https://plato.stanford.edu/entries/incompatibilism-arguments/)
asks about all agents and times. We isolate its inference rule here.
-/

@[expose] public section

namespace Ex.FreeWill.Transfer

universe u v

variable {Action : Type u} {Outcome : Type v}

/-- The conditional is evaluated at each outcome. The second premise puts
the entire conditional under `N`. -/
def Beta (N : (Outcome → Prop) → Prop) : Prop :=
  ∀ p q, N p → N (fun o => p o → q o) → N q

/-- Closure under combining two claims into one conjunction. -/
def Agglomeration (N : (Outcome → Prop) → Prop) : Prop :=
  ∀ p q, N p → N q → N (fun o => p o ∧ q o)

/-- Monotonicity carries `N` along pointwise implications. In one direction,
`q` implies `p → (p ∧ q)`. In the other, `p ∧ (p → q)` implies `q`. -/
theorem beta_iff_agglomeration (N : (Outcome → Prop) → Prop)
    (mono : ∀ {p q : Outcome → Prop}, (∀ o, p o → q o) → N p → N q) :
    Beta N ↔ Agglomeration N := by
  constructor
  · intro beta p q hp hq
    exact beta p _ hp (mono (fun _ y x => ⟨x, y⟩) hq)
  · intro pair p q hp hpq
    exact mono (fun _ both => both.2 both.1) (pair p _ hp hpq)

/-- If `p` implies `q`, an action guaranteeing the falsity of `q` would
also guarantee the falsity of `p`. -/
theorem noChoiceByGuarantee_mono (menu : Menu Action Outcome) {p q : Outcome → Prop}
    (imp : ∀ o, p o → q o) (hp : menu.NoChoiceByGuarantee p) : menu.NoChoiceByGuarantee q := by
  refine ⟨imp _ hp.1, ?_⟩
  rintro ⟨a, h⟩
  exact hp.2 ⟨a, fun o ha ho => h o ha (imp o ho)⟩

/-- Any possible counterexample to `q` is a counterexample to `p` as well. -/
theorem noChoiceByPossibility_mono (menu : Menu Action Outcome) {p q : Outcome → Prop}
    (imp : ∀ o, p o → q o) (hp : menu.NoChoiceByPossibility p) : menu.NoChoiceByPossibility q := by
  refine ⟨imp _ hp.1, ?_⟩
  rintro ⟨a, o, ha, h⟩
  exact hp.2 ⟨a, o, ha, fun ho => h (imp o ho)⟩

/--
info: 'Ex.FreeWill.Transfer.beta_iff_agglomeration' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms beta_iff_agglomeration

/--
info: 'Ex.FreeWill.Transfer.noChoiceByGuarantee_mono' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms noChoiceByGuarantee_mono

/--
info: 'Ex.FreeWill.Transfer.noChoiceByPossibility_mono' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms noChoiceByPossibility_mono

end Ex.FreeWill.Transfer
