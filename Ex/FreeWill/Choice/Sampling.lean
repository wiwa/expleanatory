module

public import Ex.FreeWill.Choice.Model
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Which binary chances fit a replay?

Any positive chance requires permission. Conversely, any real-valued rates obeying that
constraint can be realized by a deterministic function of the history and one uniform
sample. We reproduce every permission, including any permitted answer of probability zero.
Only measurability in the sample is required. There is no probability law on histories.

## Main statements

* `HasRates.admissible` needs only that every sampled decision is allowed.
* `sampling_iff` proves sufficiency by a threshold construction on the closed unit interval.
-/

namespace Ex.FreeWill.Choice

open Set MeasureTheory
open scoped unitInterval

universe u v w

variable {H : Type u} {S : Type v} {T : Type w}

/-- Each answer with strictly positive chance is permitted at that history. -/
@[expose] public def AdmitsRates (replay : Replay H Bool) (rate : H → I) : Prop :=
  ∀ h, (0 < rate h → replay.possible h true) ∧ (rate h < 1 → replay.possible h false)

/-- At each history the event of answering true is measurable and has the specified chance. -/
@[expose] public def HasRates [MeasurableSpace S] (law : Measure S) (f : H → S → Bool)
    (rate : H → I) : Prop :=
  ∀ h, MeasurableSet {s | f h s = true} ∧ law {s | f h s = true} = .ofReal (rate h)

variable {replay : Replay H Bool} {rate : H → I}

/-- A positive chance forces an admissible example, even for a continuous distribution. -/
public theorem HasRates.admissible [MeasurableSpace S] {law : Measure S}
    [IsProbabilityMeasure law] {f : H → S → Bool} (rates : HasRates law f rate)
    (sound : ∀ h s, replay.possible h (f h s)) : AdmitsRates replay rate := by
  intro h
  have mass := (rates h).2
  constructor
  · intro positive
    have pos : 0 < law {s | f h s = true} := by
      rw [mass, ENNReal.ofReal_pos]
      exact positive
    obtain ⟨s, hs⟩ := nonempty_of_measure_ne_zero pos.ne'
    exact (show f h s = true from hs) ▸ sound h s
  · intro below
    have proper : {s | f h s = true} ≠ univ := by
      intro all
      rw [all, measure_univ] at mass
      exact (ENNReal.ofReal_lt_one.mpr (show (rate h : ℝ) < 1 from below)).ne mass.symm
    obtain ⟨s, hs⟩ := (ne_univ_iff_exists_notMem _).mp proper
    exact (Bool.eq_false_iff.mpr hs) ▸ sound h s

/-- Pulling a decision back along a measure-preserving input leaves its rates unchanged. -/
public theorem HasRates.precomp [MeasurableSpace S] [MeasurableSpace T]
    {law : Measure S} {other : Measure T} {f : H → S → Bool} {read : T → S}
    (rates : HasRates law f rate) (preserves : MeasurePreserving read other law) :
    HasRates other (fun h s => f h (read s)) rate := by
  intro h
  obtain ⟨measurable, mass⟩ := rates h
  exact ⟨preserves.measurable measurable,
    (preserves.measure_preimage measurable.nullMeasurableSet).trans mass⟩

private theorem event_at (r : Replay H Bool) (p : H → I) (compatible : AdmitsRates r p) (h : H) :
    ∃ event : Set I, MeasurableSet event ∧ volume event = .ofReal (p h) ∧
      (r.possible h true ↔ event.Nonempty) ∧ (r.possible h false ↔ ∃ s, s ∉ event) := by
  by_cases yes : r.possible h true
  · by_cases no : r.possible h false
    · -- The endpoints witness both permissions even at rates zero and one.
      refine ⟨insert 0 (Iio (p h)), measurableSet_Iio.insert 0, ?_,
        iff_of_true yes ⟨0, mem_insert _ _⟩, iff_of_true no ⟨1, ?_⟩⟩
      · exact (measure_congr (insert_ae_eq_self _ _)).trans (unitInterval.volume_Iio _)
      · exact fun hx => (mem_insert_iff.mp hx).elim one_ne_zero
          (not_lt_of_ge (show p h ≤ 1 from unitInterval.le_one'))
    · have one : p h = 1 :=
        le_antisymm unitInterval.le_one' (le_of_not_gt (mt (compatible h).2 no))
      exact ⟨univ, MeasurableSet.univ, by simp [one], by simp [yes], by simp [no]⟩
  · have zero : p h = 0 :=
      le_antisymm (le_of_not_gt (mt (compatible h).1 yes)) unitInterval.nonneg'
    have no : r.possible h false := (compatible h).2 (by rw [zero]; exact zero_lt_one)
    exact ⟨∅, MeasurableSet.empty, by simp [zero], by simp [yes], by simp [no]⟩

/-- Exactly the compatible rates can be represented by a uniform sample with the specified
permissions. Fixing that sample instead gives a single deterministic answer at each history. -/
public theorem sampling_iff (r : Replay H Bool) (p : H → I) :
    (∃ f : Choice H (fun D => I → D) Bool, HasRates volume f p ∧
      Represents r id f (fun row d => ∃ s, d = row s)) ↔ AdmitsRates r p := by
  classical
  constructor
  · rintro ⟨f, rates, faithful⟩
    exact rates.admissible fun h s => (faithful h _).mpr ⟨s, rfl⟩
  · intro compatible
    obtain ⟨event, spec⟩ := Classical.axiomOfChoice (event_at r p compatible)
    refine ⟨fun h s => decide (s ∈ event h), fun h => ?_, fun h d => ?_⟩
    · simpa only [decide_eq_true_eq, ofPred_mem_eq] using
        And.intro (spec h).1 (spec h).2.1
    · cases d
      · simpa only [id_eq, false_eq_decide_iff] using (spec h).2.2.2
      · simpa only [id_eq, true_eq_decide_iff, Set.Nonempty] using (spec h).2.2.1

/--
info: 'Ex.FreeWill.Choice.HasRates.admissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HasRates.admissible

/--
info: 'Ex.FreeWill.Choice.sampling_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampling_iff

end Ex.FreeWill.Choice
