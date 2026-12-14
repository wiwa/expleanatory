module

public import Ex.FreeWill.Agency.Timing.Identification

/-!
# What a bounded menu of delays can recover

Cap the allowed delay and the binary timing threshold at the same number of ticks.
Only one consideration may be delayed. No bound is placed on the actual readiness times.

## Main statements

* `bounded_iff` identifies exactly the law of both times truncated at the limit.
* `beyond_limit` gives distinct underlying laws at every finite limit that none
  of the permitted timing questions can distinguish.
-/

namespace Ex.FreeWill.Agency.Timing

/-- Treat times at or after k as simultaneous at the resolution of these questions. -/
@[expose] public def cap (k : ℕ) (s : Times) : Times := (min k s.1, min k s.2)

private theorem within (p : PMF Times) (k : ℕ) (d : Delay) {t : ℕ} (small : t ≤ k) :
    (p.map (cap k)).map (late d t) = p.map (late (cap k d) t) := by
  rw [PMF.map_comp]
  congr 1
  ext s
  rw [Bool.eq_iff_iff]
  simp [late, stop, cap]
  omega

private theorem beyond (p : PMF Times) (k : ℕ) (d : Delay) (one : Selective d)
    {t : ℕ} (large : k < t) :
    (p.map (cap k)).map (late d t) = PMF.pure false := by
  have empty : late d t ∘ cap k = fun _ => false := by
    funext s
    unfold Selective at one
    simp [late, stop, cap]
    omega
  rw [PMF.map_comp, empty]
  exact PMF.map_const _ _

/-- Agreement on a finite menu is sufficient to recover the exact probabilities
for all pairs of truncated readiness times, including their dependence. -/
public theorem bounded_iff (p q : PMF Times) (k : ℕ) :
    (∀ d, Selective d → d.1 ≤ k → d.2 ≤ k → ∀ t, t ≤ k →
      (p.map (late d t)) true = (q.map (late d t)) true) ↔ p.map (cap k) = q.map (cap k) := by
  constructor
  · intro agree
    apply (timing_iff _ _).mp
    intro d one t
    by_cases small : t ≤ k
    · rw [within p k d small, within q k d small]
      have kept : Selective (cap k d) := by
        unfold Selective cap at *
        simp
        omega
      exact agree _ kept (min_le_left _ _) (min_le_left _ _) t small
    · rw [beyond p k d one (lt_of_not_ge small), beyond q k d one (lt_of_not_ge small)]
  · intro same d _ l r t small
    have unchanged : cap k d = d := by simp [cap, min_eq_right l, min_eq_right r]
    have result := congrArg (fun a : PMF Times => a.map (late d t)) same
    rw [within p k d small, within q k d small, unchanged] at result
    rw [result]

/-- Although both laws put all mass beyond or at the limit, the first has a tie
and the second does not. The restricted timing menu sees neither distinction. -/
public theorem beyond_limit (k : ℕ) :
    ∃ p q : PMF Times, p ≠ q ∧
      ∀ d, Selective d → d.1 ≤ k → d.2 ≤ k → ∀ t, t ≤ k →
        (p.map (late d t)) true = (q.map (late d t)) true := by
  refine ⟨PMF.pure (k, k), PMF.pure (k + 1, k), ?_, (bounded_iff _ _ k).mpr ?_⟩
  · intro same
    simpa using congrArg (fun p : PMF Times => p (k, k)) same
  · rw [PMF.pure_map, PMF.pure_map]
    simp [cap]

/--
info: 'Ex.FreeWill.Agency.Timing.bounded_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bounded_iff

/--
info: 'Ex.FreeWill.Agency.Timing.beyond_limit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms beyond_limit

end Ex.FreeWill.Agency.Timing
