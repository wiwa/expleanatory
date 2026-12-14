module

public import Ex.FreeWillTheorem.Countermodels
public import Ex.FreeWillTheorem.Onset
public import Ex.FreeWillTheorem.Peres.Matching
public import Ex.FreeWillTheorem.Readout
public import Ex.FreeWillTheorem.Seeds
public import Ex.FreeWillTheorem.TwoTriples

/-!
# The Conway–Kochen Free Will experiment

The [companion](COMPANION.md) explains the finite obstruction. The [notes](NOTES.md)
give the assumptions of the frame-relative results and their relation to the published theorem.

## Main statements

* `Ex.FreeWillTheorem.setting_counts` and
  `Ex.FreeWillTheorem.Peres.setting_geometry` check the actual settings.
  `Ex.FreeWillTheorem.Peres.complete_matching` checks the incidence relation.
* `Ex.FreeWillTheorem.no_local_tables` excludes two local tables.
  `Ex.FreeWillTheorem.Experiment.no_joint_locality` derives the contradiction
  at a fixed pair of earlier data.
  `Ex.FreeWillTheorem.no_two_triple_model` handles two triple measurements.
* `Ex.FreeWillTheorem.Experiment.no_alice_with_remote_changes` gives a
  one-particle result with conditional preservation of possible responses.
  `Ex.FreeWillTheorem.Experiment.no_alice_with_forced_agreement` needs only
  agreement of forced responses and joint availability on matches.
* `Ex.FreeWillTheorem.spacelike_orders` produces the two frame orders.
  `Ex.FreeWillTheorem.Experiment.earlier_difference_if_determined` traces the
  functional hypothesis to an earlier difference at fixed settings and background.
  `Ex.FreeWillTheorem.Experiment.no_determination_without_earlier_difference`
  gives the frame-relative no-go result under explicit assumptions.
  `Ex.FreeWillTheorem.Experiment.no_determination_with_forced_locality` uses
  the weaker comparison of forced responses.
  `Ex.FreeWillTheorem.Experiment.least_resolving_prefix` identifies the first
  sufficient prefix of a specified discrete information record.
* `Ex.FreeWillTheorem.Countermodels.separate_availability_without_joint`
  and `Ex.FreeWillTheorem.Seeds.prefilling_breaks_locality` show why weaker
  availability or marginal independence is insufficient.
-/
