module

public import Ex.FreeWillTheorem.ConstantBob
public import Ex.FreeWillTheorem.Countermodels
public import Ex.FreeWillTheorem.Peres.Matching
public import Ex.FreeWillTheorem.Readout
public import Ex.FreeWillTheorem.Responses.Onset
public import Ex.FreeWillTheorem.Responses.Seeds
public import Ex.FreeWillTheorem.Responses.TwoTriples

/-!
# Which responses can be fixed in advance?

Alice can give an answer for a whole triple. Bob answers for one axis.
No pair of local tables agrees on every shared axis in the Conway–Kochen experiment.
To test a predictor for Alice alone, we specify which settings can occur
at a common background and when forced answers have to agree across runs.

The [companion](COMPANION.md) explains why ruling out two local tables
leaves a question about Alice alone.
The [proof comparison](NOTES.md#how-this-compares-to-the-published-strong-free-will-theorem)
tracks the paper's inferences and the assumptions that still need justification.
The [history model](../Histories/Main.lean) tests which earlier facts
can be held fixed when a setting changes.

## Main statements

Names below are relative to `Ex.FreeWillTheorem`. A *match* means
Bob's axis belongs to Alice's triple. An answer is *forced* if every
run at the given settings and background gives that answer.

### Can two instruction sheets agree?

* `setting_counts`, `Peres.setting_geometry` and `Peres.complete_matching`
  check the 40 triples, 33 axes and the matches between them.
* `no_local_tables` rules out a pair of sheets that agree at every match.
  `Experiment.no_joint_locality` builds the sheets from local rules when
  one pair of data values is possible at every match.
  `no_two_triple_model` handles the variant where both labs measure triples.
* `Countermodels.separate_availability_without_joint` shows why having
  each lab's data available separately won't do. `Seeds.prefilling_breaks_locality`
  shows why unchanging marginal probabilities don't suffice either.

### Which answers can vary at the same settings?

* `Experiment.alice_varies_on_a_match` needs every match to be possible
  and forced answers at each lab to agree across matches at the same local setting.
  In `ConstantBob.constant_bob_with_forced_agreement` Bob always reports one.
* `Experiment.both_vary_on_a_match` gets different answers at **both** labs
  if changing either setting preserves the other lab's possible answers.
* `Experiment.both_vary_of_common_answer` needs only one Alice answer per
  triple that stays possible across its matches, plus agreement of Bob's
  forced answers. `Countermodels.common_without_preservation` separates
  these assumptions from preserving every possibility.

### Which earlier facts could determine the answers?

* `spacelike_orders` gives one frame with Alice first and another with Bob first.
  `Experiment.both_vary_of_earlier_preservation` uses both orders with a
  separate assumption about what a later change can affect.
* `Experiment.neither_determined_of_match_agreement` excludes a predictor
  for either lab if earlier data agree on runs at the same match and background.
  `Experiment.alice_not_determined_of_forced_agreement` proves the conclusion
  for Alice with just the forced-answer comparisons.
  `Experiment.no_determination_with_forced_locality` covers all frames
  when the comparisons extend to all settings.
* `Experiment.earlier_difference_if_determined` finds two runs with the
  same settings and background that any successful predictor must distinguish.
  `Experiment.no_determination_without_earlier_difference` applies this test
  in every frame. `Experiment.least_resolving_prefix` finds the first
  sufficient prefix of a discrete record when one exists.
-/
