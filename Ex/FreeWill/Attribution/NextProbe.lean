module

public import Ex.FreeWill.Attribution.Partial
public import Ex.FreeWill.Attribution.Examples

/-!
# Which comparison to measure next?

Observe (1,1) ↦ 1 and (0,1) ↦ 0. Credit the first input. The second is unclassified
until its record is compared with the two benchmarks. Measure (1,0) next,
leaving (0,0) open. Assume throughout that these are measurements of one stable rule.

## Main statements

* `next_probe` shows which results force credit, which leave it open and which
  defeat it if the second input is independently excluded.
-/

namespace Ex.FreeWill.Attribution

/-- Does some attribution and some completion pass? Must every pair do so?
The first argument supplies the new answer if measured. The second is the evidence
for the second signal, with `none` indicating a record matching neither benchmark. -/
@[expose] public def probeVerdicts (probe second : Option Bool) : Prop × Prop :=
  let data := fun r : Bool × Bool => r.2 = true ∨ (r.1 = true ∧ probe.isSome)
  let known := fun r : Bool × Bool => if r.2 then r.1 else probe.getD false
  let fits := fun (d : Bool × Bool → Bool) => ∀ r, data r → d r = known r
  let calibrated := fun rule => benchmarks.Fits (rule ∘ some)
  let pass := fun d rule => Settles d (true, true) dropped
    (rule ∘ fun i => if i then second else some true)
  (∃ d rule, fits d ∧ calibrated rule ∧ pass d rule,
    ∀ d rule, fits d → calibrated rule → pass d rule)

/-- Credit is impossible only with a negative probe and a rejected second signal.
A positive probe or an accepted second signal forces credit.
In all remaining cases the available information leaves the verdict open. -/
public theorem next_probe (probe second : Option Bool) :
    probeVerdicts probe second =
      (probe ≠ some false ∨ second ≠ some false, probe = some true ∨ second = some true) := by
  have fits : ∃ rule, benchmarks.Fits (rule ∘ some) := by
    refine ⟨(· = some true), ?_, ?_⟩ <;> rintro _ rfl <;> decide
  let known := fun (p : Option Bool) (r : Bool × Bool) => if r.2 then r.1 else p.getD false
  let data := fun (p : Option Bool) (r : Bool × Bool) => r.2 = true ∨ (r.1 = true ∧ p.isSome)
  let record := fun (s : Option Bool) (i : Bool) => if i then s else some true
  have may (p s) := possible_from_data_iff fits (known p) (true, true) (data p)
    (Or.inl rfl) dropped (record s)
  have must (p s) := forced_from_data_iff fits (known p) (true, true) (data p)
    (Or.inl rfl) dropped (record s)
  dsimp only [known, data, record] at may must
  simp only [probeVerdicts, Prod.mk.injEq, eq_iff_iff, may, must]
  rcases probe with _ | (_ | _) <;> rcases second with _ | (_ | _) <;>
    simp [benchmarks, dropped, required, unopposed, Prod.exists, Prod.forall,
      Bool.forall_bool, Bool.exists_bool]

/--
info: 'Ex.FreeWill.Attribution.next_probe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms next_probe

end Ex.FreeWill.Attribution
