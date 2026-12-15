module

public import Ex.FreeWillTheorem.ConstantBob
public import Ex.FreeWillTheorem.Countermodels
public import Ex.FreeWillTheorem.Histories.Main
public import Ex.FreeWillTheorem.Onset
public import Ex.FreeWillTheorem.Peres.Matching
public import Ex.FreeWillTheorem.Readout
public import Ex.FreeWillTheorem.Seeds
public import Ex.FreeWillTheorem.TwoTriples

/-!
# The Conway–Kochen Free Will experiment

Conway and Kochen conclude from SPIN, TWIN and MIN that in any inertial frame,
earlier events cannot determine the particle's response to Alice's triple.
Here Lean checks the finite obstruction and gives a conditional reconstruction
for Alice. It makes explicit which settings can occur at a common background,
which forced answers must agree and what the proposed earlier record can distinguish.

The [companion](COMPANION.md) explains why ruling out two local tables
leaves a question about Alice alone.
The [proof comparison](NOTES.md#how-this-compares-to-the-published-strong-free-will-theorem)
tracks the paper's inferences and the assumptions that still need justification.
The [follow-up on histories](Histories/COMPANION.md) tests which facts
an experimenter can keep fixed when changing a setting.
We also ask when both answers can vary at the same pair of settings.

## Main statements

* `Ex.FreeWillTheorem.setting_counts` and
  `Ex.FreeWillTheorem.Peres.setting_geometry` check the actual settings.
  `Ex.FreeWillTheorem.Peres.complete_matching` checks the incidence relation.
* `Ex.FreeWillTheorem.no_local_tables` excludes two local tables.
  `Ex.FreeWillTheorem.Experiment.no_joint_locality` derives the contradiction
  at a fixed pair of earlier data.
  `Ex.FreeWillTheorem.no_two_triple_model` handles two triple measurements.
* `Ex.FreeWillTheorem.History.new_fact_or_excluded_ray` gives two possible
  costs of predicting a readout from its strict past under a joint change
  condition. `Ex.FreeWillTheorem.History.predictive_data_exclude_ray` tests
  how much a predictor's inputs reveal about Bob's choice.
* `Ex.FreeWillTheorem.Experiment.both_vary_on_a_match` finds two runs where
  both answers change on the same shared axis, assuming remote changes preserve
  the possible answers at each lab.
  `Ex.FreeWillTheorem.Experiment.both_vary_of_common_answer` needs just one Alice
  answer per triple that works across its matches and agreement of Bob's forced
  answers on matches. `Ex.FreeWillTheorem.Countermodels.common_without_preservation`
  shows this can hold even when both labs lose possible answers.
* `Ex.FreeWillTheorem.Experiment.alice_varies_on_a_match` needs only agreement
  of forced answers at each lab and joint availability on matches.
  `Ex.FreeWillTheorem.ConstantBob.constant_bob_with_forced_agreement`
  shows why that weaker argument stops at Alice.
* `Ex.FreeWillTheorem.spacelike_orders` produces the two frame orders.
  `Ex.FreeWillTheorem.Experiment.both_vary_of_earlier_preservation`
  uses them with a separate causal premise.
  `Ex.FreeWillTheorem.Experiment.neither_determined_of_match_agreement`
  rules out determination by earlier data that agree on runs at the same
  match and background.
  `Ex.FreeWillTheorem.Experiment.earlier_difference_if_determined` traces the
  functional hypothesis to an earlier difference at fixed settings and background.
  `Ex.FreeWillTheorem.Experiment.no_determination_without_earlier_difference`
  gives the frame-relative no-go result under explicit assumptions.
  `Ex.FreeWillTheorem.Experiment.alice_not_determined_of_forced_agreement`
  gives the Alice conclusion using only forced responses on matches.
  `Ex.FreeWillTheorem.Experiment.no_determination_with_forced_locality`
  applies it with comparisons available on all settings.
  `Ex.FreeWillTheorem.Experiment.least_resolving_prefix` identifies the first
  sufficient prefix of a specified discrete information record.
* `Ex.FreeWillTheorem.Countermodels.separate_availability_without_joint`
  and `Ex.FreeWillTheorem.Seeds.prefilling_breaks_locality` show why weaker
  availability or marginal independence is insufficient.
-/
