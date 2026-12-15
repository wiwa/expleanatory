module

public import Ex.FreeWillTheorem.Support

/-!
# Independence only where a response is forced

Suppose the only comparison we can make across remote settings is between
two already forced answers. If Alice were fixed on every match, those
comparisons would give a common Alice answer for each triple. This would
force both labs to have variable answers at some match, contradicting
the assumption about Alice.

## Main statements

* `alice_varies_on_a_match` finds two different Alice answers at the same
  matching settings. Bob can be [constant throughout](ConstantBob.lean).
* `no_alice_with_forced_agreement` excludes a response function for Alice.
-/

namespace Ex.FreeWillTheorem.Experiment

variable {Run H : Type*}

/-- Compare two matches only when each forces a unique response on the
side in question. Coverage is a separate premise. -/
public theorem alice_varies_on_a_match (e : Experiment Run) (bg : Run → H)
    (h : H) (twin : e.Twin) (coverage : e.CoversMatches bg h)
    (locA : e.LocalOnForcedMatches bg h e.alice e.context)
    (locB : e.LocalOnForcedMatches bg h e.bob e.ray) :
    ∃ r s, e.SameMatchAt bg h r s ∧ e.alice r ≠ e.alice s := by
  by_contra! fixed
  have fixedA (r : Run) (hr : bg r = h) (hit : Incident (e.context r) (e.ray r)) :
      e.FixedOnCell bg h e.alice r :=
    fun s hs ctx ray => fixed r s ⟨hr, hs, ctx, ray, hit⟩
  have common : e.CommonAliceAnswer bg h := by
    intro ctx
    obtain ⟨w, hit⟩ := context_has_match ctx
    obtain ⟨r, hc, hw, hr⟩ := coverage ctx w hit
    refine ⟨e.alice r, fun v matchV => ?_⟩
    obtain ⟨s, sc, sv, hs⟩ := coverage ctx v matchV
    have hitR : Incident (e.context r) (e.ray r) := by rwa [hc, hw]
    have hitS : Incident (e.context s) (e.ray s) := by rwa [sc, sv]
    exact ⟨s, hs, sc, sv, locA s r hs hr (sc.trans hc.symm) hitS hitR
      (fixedA s hs hitS) (fixedA r hr hitR)⟩
  obtain ⟨r, s, same, diffA, _⟩ := e.both_vary_of_common_answer bg h twin common locB
  exact diffA (fixed r s same)

/-- Variation at one match rules out determination even if a proposed rule for
Alice may use Bob's setting. -/
public theorem no_alice_with_forced_agreement (e : Experiment Run) (bg : Run → H)
    (h : H) (twin : e.Twin) (coverage : e.CoversMatches bg h)
    (locA : e.LocalWhenForced bg h e.alice e.context)
    (locB : e.LocalWhenForced bg h e.bob e.ray) : ¬ e.AliceFixedAt bg h := by
  obtain ⟨r, s, ⟨rh, sh, ctxEq, rayEq, _⟩, diffA⟩ :=
    e.alice_varies_on_a_match bg h twin coverage locA.on_matches locB.on_matches
  exact fun fixed => diffA (fixed r s rh sh ctxEq rayEq)

/--
info: 'Ex.FreeWillTheorem.Experiment.alice_varies_on_a_match' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alice_varies_on_a_match

/--
info: 'Ex.FreeWillTheorem.Experiment.no_alice_with_forced_agreement'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_alice_with_forced_agreement

end Ex.FreeWillTheorem.Experiment
