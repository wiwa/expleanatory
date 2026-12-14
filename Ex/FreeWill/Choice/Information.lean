module

public import Ex.FreeWill.Choice.Commitments
public import Mathlib.Logic.Embedding.Basic

/-!
# Information needed to resolve a decision

Fix one past and the laws. `Run` indexes just the admissible continuations, with no
assumption that any pair of variables can vary independently. `contribution` records
the facts proposed as resolving the decision. Equality of these facts must at least
preserve the actual answer if they fully resolve which answer occurs.

## Main statements

* `resolution_requires_variation` excludes resolution of an open contrast solely by
  information already fixed in the common past.
* `resolution_capacity_iff` characterizes how many possible values would suffice
  if the proposed facts could be freely relabeled after seeing the decision.
* `Trial.exact_iff_sensitive_and_resolved` connects this condition to the product model.
-/

namespace Ex.FreeWill.Choice

universe u v w z

variable {Run : Type u} {Decision : Type v} {Source : Type w}

/-- At this run, the proposed contribution singles out the actual decision among
admissible continuations. There is no causal interpretation built into this test. -/
@[expose] public def ResolvedAt (answer : Run → Decision) (contribution : Run → Source)
    (actual : Run) : Prop :=
  ∀ other, contribution other = contribution actual → answer other = answer actual

/-- If changing a fully resolved answer is possible, some admissible comparison changes
the proposed contribution too. It cannot be a function solely of the common past. -/
public theorem resolution_requires_variation {answer : Run → Decision}
    {contribution : Run → Source} {actual : Run} (fixed : ResolvedAt answer contribution actual)
    (alternative : ∃ other, answer other ≠ answer actual) :
    ∃ other, answer other ≠ answer actual ∧ contribution other ≠ contribution actual := by
  obtain ⟨other, different⟩ := alternative
  exact ⟨other, different, fun same => different (fixed other same)⟩

/-- Suppose the decision type consists exactly of the answers reachable at this history.
Some labeling can resolve at least one occurrence of each answer iff the answers inject
into the label type. The reverse construction simply labels runs by their answers. -/
public theorem resolution_capacity_iff (answer : Run → Decision) (all : Function.Surjective answer)
    (Source : Type w) :
    (∃ label : Run → Source, ∀ d, ∃ r, answer r = d ∧ ResolvedAt answer label r) ↔
      Nonempty (Decision ↪ Source) := by
  constructor
  · rintro ⟨label, covers⟩
    obtain ⟨run, spec⟩ := Classical.axiomOfChoice covers
    refine ⟨⟨label ∘ run, ?_⟩⟩
    intro d e same
    exact (spec d).1.symm.trans (((spec e).2 (run d) same).trans (spec e).1)
  · rintro ⟨encode⟩
    refine ⟨encode ∘ answer, fun d => ?_⟩
    obtain ⟨r, occurs⟩ := all d
    exact ⟨r, occurs, fun _ same => encode.injective same⟩

/-- Exact contrastive credit adds sensitivity to resolution by the first coordinate.
The residual may vary arbitrarily at the actual source. -/
public theorem Trial.exact_iff_sensitive_and_resolved {H : Type z} (t : Trial H Source Run Decision) :
    t.Exact ↔ t.Sensitive ∧ ResolvedAt (t.program t.history) Prod.fst (t.source, t.residual) := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro fixed ⟨a, u⟩ (same : a = t.source)
    subst a
    exact fixed u
  · exact fun fixed u => fixed (t.source, u) rfl

/--
info: 'Ex.FreeWill.Choice.resolution_requires_variation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms resolution_requires_variation

/--
info: 'Ex.FreeWill.Choice.resolution_capacity_iff' depends on axioms:
[Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms resolution_capacity_iff

/--
info: 'Ex.FreeWill.Choice.Trial.exact_iff_sensitive_and_resolved' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Trial.exact_iff_sensitive_and_resolved

end Ex.FreeWill.Choice
