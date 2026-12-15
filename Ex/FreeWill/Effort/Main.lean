module

public import Ex.FreeWill.Effort.Intervention
public import Ex.FreeWill.Effort.Sequence

/-!
# What successful effort establishes

An effort can form the intention it aims at even when an independently varying
condition helps it succeed. The models distinguish this causal role from improving
the odds, changing the actual answer, and guaranteeing which intention forms.

## Main statements

* `Sequence.success_needs_effort` shows that in each completed run the person tried
  to form that intention and removing the effort would have prevented it.
  `Sequence.no_exact_choice_with_both_efforts` allows the same plan to yield different answers.
* `Intervention.effort_raises_chance` gives the same improvement in both fallback models.
  `Intervention.matched_records` and `Intervention.different_withdrawal_verdicts` show
  why the matching experimental records leave the actual withdrawal comparison open.

The [companion](COMPANION.md) explains the comparison and the [notes](NOTES.md)
relate it to the philosophical argument about luck.
-/
