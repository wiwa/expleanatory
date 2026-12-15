module

public import Ex.FreeWillTheorem.Histories.Cones
public import Ex.FreeWillTheorem.Histories.Copies
public import Ex.FreeWillTheorem.Histories.Display
public import Ex.FreeWillTheorem.Histories.Information
public import Ex.FreeWillTheorem.Histories.Limit
public import Ex.FreeWillTheorem.Histories.Plans
public import Ex.FreeWillTheorem.Histories.TwoRays

/-!
# Can the past predict Alice's answer?

Every recorded fact has a spacetime location. If Alice had chosen another
triple, which of those facts could have stayed the same? The [companion](COMPANION.md)
shows how two individually possible comparisons can conflict.
The [notes](NOTES.md) compare our readings of MIN with other formalizations.

## Main statements

Names below are relative to `Ex.FreeWillTheorem`.

* `History.new_fact_or_excluded_ray` tests a predictor from the whole
  recorded past of the readout. Under TWIN and `History.TwoFrames`, either
  answers can differ at fixed pre-choice record and settings, or predictions
  from the pre-choice record exclude an available Bob setting.
* `History.predictive_data_exclude_ray` tests just the data a predictor
  reads. `History.Framewise.no_prediction_from_invariant_past` covers data
  that come from events preceding the choice in every frame.
* `History.Framewise.invariant_past`, `History.TwoFrames.early_record` and
  `History.AllFrames.outside_both` give three choices of background.
  `Experiment.RemoteChanges.all_pairs` and
  `Experiment.RemoteChanges.parameter_independence` relate them to the
  shared-state argument. `History.both_vary_before_settings` finds two
  different answers at one match.
* `Experiment.dependence_after_substitution` tests a fixed list of earlier
  records indexed by Bob's setting. `History.no_prediction_before_choice`
  uses overlap across those settings to exclude a predictor for Alice alone.
* `Copies.early_copies` and `Copies.not_two_frames` separate keeping each
  past in turn from keeping both at once. `Plans.prediction_without_overlap` works
  even with `History.AllFrames`. `Plans.partial_information` shows how a
  prediction sheet can exclude a ray without identifying the one chosen.
* `History.free_input_boundary` dates a given set of inputs.
  `History.first_sufficient_time` dates the first sufficient record in
  each tested frame for a finite history. `Display.display_iff_stored` and
  `Limit.no_first_time` illustrate the timing and finiteness assumptions.

No result identifies the frame-dependent information boundary with the
physical onset of a particle's response.
-/
