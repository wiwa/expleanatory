module

public import Ex.FreeWillTheorem.Settings

/-!
# Response tables for the Free Will experiment

Assume two tables of responses at fixed earlier data. Alice has one zero in
each triple, represented by its coordinate. Bob has a binary response for
each ray. TWIN compares Bob's answer with Alice's matching coordinate.

## Main statements

* `no_local_tables` rules out two such tables by the Peres certificate.
* `context_dependent_tables` shows that SPIN and TWIN can hold together when
  the second response is allowed to depend on the remote setting.
-/

namespace Ex.FreeWillTheorem

/-- For this pair of settings and outcomes, agreement is required on every match. -/
@[expose] public def TwinAt (ctx : Context) (w : Ray) (alice : ZeroSlot) (bob : Bool) : Prop :=
  ∀ i, slot ctx i = some w → bob = isZero alice i

private def colour (bob : Ray → Bool) (n : ℕ) : Bool :=
  (rayOfLabel n).elim false bob

private theorem matched_colour {ctx : Context} {i : Fin 3} {n : ℕ}
    {alice : Context → ZeroSlot} {bob : Ray → Bool}
    (twin : ∀ ctx w, TwinAt ctx w (alice ctx) (bob w))
    (found : (slot ctx i).map Fin.val = some n) :
    colour bob n = isZero (alice ctx) i := by
  cases eq : slot ctx i with
  | none => simp [eq] at found
  | some w =>
    have h : w.val = n := by simpa [eq] using found
    subst n
    simpa [colour, rayOfLabel, w.isLt] using twin ctx w i eq

/-- The finite response-table consequence of Conway and Kochen's argument.
Producing tables from a model of earlier information is a separate step. -/
public theorem no_local_tables (alice : Context → ZeroSlot) (bob : Ray → Bool) :
    ¬ ∀ ctx w, TwinAt ctx w (alice ctx) (bob w) := by
  intro twin
  apply Peres.no_coloring
  refine ⟨colour bob, ?_, ?_⟩
  · intro p hp ⟨first, second⟩
    obtain ⟨ctx, i, j, different, matchI, matchJ⟩ := pair_covered p hp
    have hi : i = alice ctx :=
      of_decide_eq_true ((matched_colour twin matchI).symm.trans first)
    have hj : j = alice ctx :=
      of_decide_eq_true ((matched_colour twin matchJ).symm.trans second)
    exact different (hi.trans hj.symm)
  · intro t ht
    obtain ⟨ctx, match0, match1, match2⟩ := triad_covered t ht
    rw [matched_colour twin match0, matched_colour twin match1, matched_colour twin match2]
    have valid : ∀ z : ZeroSlot,
        (isZero z 0 && !isZero z 1 && !isZero z 2) ||
          (!isZero z 0 && isZero z 1 && !isZero z 2) ||
          (!isZero z 0 && !isZero z 1 && isZero z 2) = true := by decide
    exact valid (alice ctx)

/-- Matching coordinates have a well-defined bit because a ray cannot occur twice. -/
public theorem context_dependent_tables (alice : Context → ZeroSlot) :
    ∃ bob : Context → Ray → Bool, ∀ ctx w, TwinAt ctx w (alice ctx) (bob ctx w) := by
  classical
  refine ⟨fun ctx w => decide (slot ctx (alice ctx) = some w), ?_⟩
  intro ctx w i same
  simp only [isZero, decide_eq_decide]
  exact ⟨fun h => match_unique ctx i (alice ctx) w same h, fun h => h ▸ same⟩

/--
info: 'Ex.FreeWillTheorem.no_local_tables'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_local_tables

/--
info: 'Ex.FreeWillTheorem.context_dependent_tables'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms context_dependent_tables

end Ex.FreeWillTheorem
