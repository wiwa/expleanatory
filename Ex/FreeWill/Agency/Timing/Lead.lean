module

public import Ex.FreeWill.Agency.Timing.Identification

/-!
# Full observation with a limited ability to delay

Assume the experimenter sees the exact decision time and winning purpose,
but can delay either consideration by at most k ticks. This is a different
restriction from bounding both the delays and the timing questions.

## Main statements

* `lead_iff` identifies the joint distribution of the original winner, its
  readiness time and how many ticks of delay it can absorb while still winning,
  capped at k. Nothing else in the two times affects these observations.
* `hidden_under_bounded_delays` exhibits the remaining ambiguity at every limit.
-/

@[expose] public section

namespace Ex.FreeWill.Agency.Timing

open MeasureTheory

/-- Winning purpose, time of commitment and tolerable delay, respectively.
The second consideration loses ties, so it can absorb one tick less than its lead. -/
def lead (k : ℕ) (s : Times) : Bool × ℕ × ℕ :=
  if s.2 < s.1 then (true, s.2, min k (s.1 - s.2 - 1))
  else (false, s.1, min k (s.2 - s.1))

private def representative (x : Bool × ℕ × ℕ) : Times :=
  if x.1 then (x.2.1 + x.2.2 + 1, x.2.1) else (x.2.1, x.2.1 + x.2.2)

private theorem retain (supports : Bool → Bool) (k : ℕ) (d : Delay) (a : d.1 ≤ k) (b : d.2 ≤ k) :
    commit supports d ∘ representative ∘ lead k = commit supports d := by
  funext s
  have order : (representative (lead k s)).2 + d.2 < (representative (lead k s)).1 + d.1 ↔
      s.2 + d.2 < s.1 + d.1 := by
    unfold lead
    split <;> simp [representative] <;> omega
  have time : stop d (representative (lead k s)) = stop d s := by
    unfold lead
    split <;> simp [stop, representative] <;> omega
  simp only [Function.comp_apply, commit, order, time]

private def holds (winner : Bool) (i u : ℕ) : Set (Bool × ℕ × ℕ) :=
  {x | x.1 = winner ∧ x.2.1 = i ∧ u ≤ x.2.2}

private theorem recover_lead {p q : PMF (Bool × ℕ × ℕ)}
    (same : ∀ b i u, p.toMeasure (holds b i u) = q.toMeasure (holds b i u)) : p = q := by
  refine PMF.ext fun ⟨b, i, u⟩ => ?_
  have sub : holds b i (u + 1) ⊆ holds b i u :=
    fun _ h => ⟨h.1, h.2.1, le_trans (Nat.le_succ u) h.2.2⟩
  have point : ({(b, i, u)} : Set (Bool × ℕ × ℕ)) = holds b i u \ holds b i (u + 1) := by
    ext x
    simp [holds, Prod.ext_iff]
    grind
  rw [← PMF.toMeasure_apply_singleton p _ MeasurableSet.of_discrete,
    ← PMF.toMeasure_apply_singleton q _ MeasurableSet.of_discrete, point,
    measure_sdiff sub MeasurableSet.of_discrete.nullMeasurableSet (measure_ne_top _ _),
    measure_sdiff sub MeasurableSet.of_discrete.nullMeasurableSet (measure_ne_top _ _), same, same]

private def delayWinner (b : Bool) (u : ℕ) : Delay := if b then (0, u) else (u, 0)

private theorem read_lead (supports : Bool → Bool) (p : PMF Times) (k : ℕ) (b : Bool)
    (i u : ℕ) :
    (p.map (lead k)).toMeasure (holds b i u) =
      (p.map (commit supports (delayWinner b u))).toOuterMeasure
        {r | u ≤ k ∧ r.purpose = b ∧ r.tick = i + u} := by
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  congr 1
  ext s
  simp only [Set.mem_preimage, lead]
  split <;> cases b <;> simp [holds, commit, stop, delayWinner] <;> omega

/-- Even the uncapped time and purpose reveal only a capped lead.
Delay the prospective winner u ticks and check whether it still wins at i + u.
The resulting probabilities let us recover each mass in the indicated joint law. -/
theorem lead_iff (supports : Bool → Bool) (p q : PMF Times) (k : ℕ) :
    (∀ d, Selective d → d.1 ≤ k → d.2 ≤ k →
      p.map (commit supports d) = q.map (commit supports d)) ↔
      p.map (lead k) = q.map (lead k) := by
  constructor
  · intro same
    refine recover_lead fun b i u => ?_
    rw [read_lead supports, read_lead supports]
    by_cases small : u ≤ k
    · have ok : Selective (delayWinner b u) ∧ (delayWinner b u).1 ≤ k ∧
          (delayWinner b u).2 ≤ k := by cases b <;> simp [Selective, delayWinner, small]
      rw [same _ ok.1 ok.2.1 ok.2.2]
    · simp [small]
  · intro eq d _ a b
    have mapped := congrArg (PMF.map (commit supports d ∘ representative)) eq
    simpa only [PMF.map_comp, Function.comp_assoc, retain supports k d a b] using mapped

/-- One reason always wins. Reading its exact time and identity under every
allowed delay cannot tell us precisely how late the second reason would be. -/
theorem hidden_under_bounded_delays (k : ℕ) :
    ∃ s t : Times, s ≠ t ∧ ∀ supports d, d.1 ≤ k → d.2 ≤ k →
      commit supports d s = commit supports d t := by
  refine ⟨(0, k + 1), (0, k + 2), by simp, fun supports d a b => ?_⟩
  have equal : lead k (0, k + 1) = lead k (0, k + 2) := by simp [lead]
  rw [← retain supports k d a b]
  simp only [Function.comp_apply, equal]

/--
info: 'Ex.FreeWill.Agency.Timing.lead_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lead_iff

/--
info: 'Ex.FreeWill.Agency.Timing.hidden_under_bounded_delays' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hidden_under_bounded_delays

end Ex.FreeWill.Agency.Timing
