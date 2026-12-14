module

public import Mathlib.Logic.Relation

/-!
# Tracing a particular claim of authorship

Fix one criterion for the whole argument. At each qualifying decision, the account
can exhibit a qualifying predecessor or show that there is none. Well-foundedness
then gives a first qualifying decision in the ancestry of this one. The criterion
might concern a decision itself or ultimate responsibility for it.

## Main statements

* `qualifying_origin_of_cases` follows only links between qualifying decisions.
* `first_after_unqualified_start` witnesses a first qualification later in a history.
-/

namespace Ex.FreeWill.Authorship

universe u

variable {Decision : Type u} {prior : Decision → Decision → Prop}
  {qualifies : Decision → Prop}

/-- A qualifying decision with no qualifying predecessor under the supplied relation.
For a nontransitive relation, a more distant ancestor may still qualify. -/
@[expose] public def Origin (prior : Decision → Decision → Prop)
    (qualifies : Decision → Prop) (d : Decision) : Prop :=
  qualifies d ∧ ∀ p, prior p d → ¬ qualifies p

/-- A finite dependency path, possibly empty, through qualifying decisions. -/
@[expose] public def Ancestry (prior : Decision → Decision → Prop)
    (qualifies : Decision → Prop) :=
  Relation.ReflTransGen (fun p d => prior p d ∧ qualifies p ∧ qualifies d)

/-- The cases concern one fixed qualification predicate. The explicit disjunction
lets us trace predecessors constructively even when the relation is not transitive. -/
public theorem qualifying_origin_of_cases (founded : WellFounded prior)
    (casesAt : ∀ d, qualifies d →
      (∀ p, prior p d → ¬ qualifies p) ∨ ∃ p, prior p d ∧ qualifies p)
    (current : Decision) (credit : qualifies current) :
    ∃ first, Origin prior qualifies first ∧ Ancestry prior qualifies first current := by
  induction current using founded.induction with
  | h d earlier =>
    rcases casesAt d credit with original | ⟨p, before, inherited⟩
    · exact ⟨d, ⟨credit, original⟩, .refl⟩
    · obtain ⟨first, origin, path⟩ := earlier p before inherited
      exact ⟨first, origin, path.tail ⟨before, inherited, credit⟩⟩

/-- Requiring some qualifications to be inherited is consistent. Give credit from
stage one onward. Every credited stage after one has a credited predecessor. -/
public theorem first_after_unqualified_start :
    let qualifies : Nat → Prop := (1 ≤ ·)
    ¬ qualifies 0 ∧ (∀ d, 1 < d → ∃ p, p < d ∧ qualifies p) ∧
      ∀ d, qualifies d → ∃ first, Origin (· < ·) qualifies first ∧
        Ancestry (· < ·) qualifies first d := by
  intro qualifies
  refine ⟨Nat.not_succ_le_zero 0, fun d later => ⟨1, later, Nat.le_refl 1⟩, ?_⟩
  apply qualifying_origin_of_cases Nat.lt_wfRel.wf
  intro d _
  rcases Nat.lt_or_ge 1 d with later | atMost
  · exact Or.inr ⟨1, later, Nat.le_refl 1⟩
  · exact Or.inl fun _ before credited =>
      Nat.not_lt_of_ge (Nat.le_trans atMost credited) before

/--
info: 'Ex.FreeWill.Authorship.qualifying_origin_of_cases' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms qualifying_origin_of_cases

/--
info: 'Ex.FreeWill.Authorship.first_after_unqualified_start' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms first_after_unqualified_start

end Ex.FreeWill.Authorship
