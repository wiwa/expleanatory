module

public import Ex.FreeWill.Agency.Reports

/-!
# Did my deliberation produce this intention?

An idealized experiment independently records whether the person's reason-guided
route was used. Compare that log to an authorship report at the decision.
The route takes a clear assessment when available, otherwise one disputed input.
An overwrite replaces the answer. A cue can suggest authorship regardless of the route.
These are stipulations for testing an inference from experience, not neural findings.

## Main statements

* `calibration` separates two explanations of a correct passive report.
* `production_without_leeway` separates an active route from an overwrite even
  when the content is fixed on every replay in each setting.
* `route_accuracy_leaves_source_open` gives two tables with different exact-choice
  verdicts on a tie. Both have perfect route reports, identical reason responsiveness on
  clear questions and identical observations under every adaptive plan in the menu.
-/

@[expose] public section

namespace Ex.FreeWill.Agency

open Evidence

/-- A clear reason favors one answer, or the reasons leave a tie. The investigator
can force an answer and independently vary a cue suggesting that it was the person's.
The final flag requests the intervention studied in `Agency.Intervention`. -/
structure Inquiry where
  assessment : Option Bool := none
  overwrite : Option Bool := none
  cue : Bool := true
  inhibit : Bool := false

/-- Record the decision, an independently verified route log, and a first-person
report of having formed this decision. There is no later execution or feedback. -/
structure Reading where
  decision : Bool
  usedReasoning : Bool
  feelsActive : Bool
  deriving DecidableEq

/-- When the intervention reaches the mechanism it disables the deliberative route.
A disabled route defaults to false. An explicit overwrite takes priority in either case.
The report either tracks the route or relies entirely on the cue. -/
def readout (susceptible tracks : Bool) (test : Inquiry) (tie : Bool) : Reading :=
  let disabled := susceptible && test.inhibit
  let active := test.overwrite.isNone && !disabled
  let answer := if disabled then false else test.assessment.getD tie
  ⟨test.overwrite.getD answer, active, if tracks then active else test.cue⟩

/-- With a positive cue the two reports agree in ordinary decisions. Overwriting
the decision with the same answer tests the report without changing the answer.
Changing the cue alone supplies an independent cross-check. -/
theorem calibration (d : Bool) :
    readout false true {} d = readout false false {} d ∧
    readout false true { overwrite := some d } d = ⟨d, false, false⟩ ∧
    readout false false { overwrite := some d } d = ⟨d, false, true⟩ ∧
    readout false true { cue := false } d = ⟨d, true, true⟩ ∧
    readout false false { cue := false } d = ⟨d, true, false⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- In this clear case the person's reasoning is used, and recognized as such.
The imposed case has the same answer. Both lack any alternative at fixed assessment.
The example makes no inference from uniqueness to causation by previous events. -/
theorem production_without_leeway (d : Bool) (select : Inputs → Bool) :
    let active := fun x => readout false true { assessment := some d } (select x)
    let imposed := fun x =>
      readout false true { assessment := some d, overwrite := some d } (select x)
    (∀ x, active x = ⟨d, true, true⟩ ∧ imposed x = ⟨d, false, false⟩) ∧
      ∀ x, ¬ Choice.ExactChoice (Reading.decision ∘ active) Prod.fst Prod.snd x ∧
        ¬ Choice.ExactChoice (Reading.decision ∘ imposed) Prod.fst Prod.snd x := by
  intro active imposed
  have blocked : ∀ x : Inputs, ¬ Choice.ExactChoice (fun _ => d) Prod.fst Prod.snd x := by
    rintro _ ⟨⟨_, _, diff⟩, _⟩
    exact diff rfl
  exact ⟨fun _ => ⟨rfl, rfl⟩, fun x => ⟨blocked x, blocked x⟩⟩

/-- Each test can change the distribution of both disputed bits, giving them
the same law. The two copy programs pass one of the bits to the active route
to break ties. The report tracks the route throughout. -/
noncomputable def observations (p : Record Inquiry Reading → Inquiry → PMF Bool)
    (select : Inputs → Bool) (susceptible : Bool) : Law Inquiry Reading :=
  fun h t => (copies (p h t)).map (readout susceptible true t ∘ select)

/-- A perfect report about *which route* was used can leave the origin of its tie
breaker entirely open. The proof permits changes of the test based on earlier reports.
Both mechanisms have the same susceptibility to the attempted intervention. -/
theorem route_accuracy_leaves_source_open (p : Record Inquiry Reading → Inquiry → PMF Bool)
    (susceptible : Bool) :
    let answer := fun f (x : Inputs) => (readout susceptible true {} (f x)).decision
    (∀ t d, (readout susceptible true t d).feelsActive =
      (readout susceptible true t d).usedReasoning) ∧
    (∀ reason tie, readout susceptible true { assessment := some reason } tie =
      ⟨reason, true, true⟩) ∧
    (∀ x, Choice.ExactChoice (answer Prod.fst) Prod.fst Prod.snd x ∧
      ¬ Choice.ExactChoice (answer Prod.snd) Prod.fst Prod.snd x) ∧
    ∀ plan : Plan Inquiry Reading Bool,
      plan.run (observations p Prod.fst susceptible) [] =
        plan.run (observations p Prod.snd susceptible) [] := by
  intro answer
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro reason tie
    cases susceptible <;> rfl
  · intro x
    cases susceptible <;> exact opposed_credit x
  · apply (adaptive_iff _ _).mpr
    intro h _ t
    obtain ⟨first, second⟩ := copies_marginals (p h t)
    rw [observations, observations, ← PMF.map_comp, ← PMF.map_comp, first, second]

/--
info: 'Ex.FreeWill.Agency.calibration' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms calibration

/--
info: 'Ex.FreeWill.Agency.production_without_leeway' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms production_without_leeway

/--
info: 'Ex.FreeWill.Agency.route_accuracy_leaves_source_open' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms route_accuracy_leaves_source_open

end Ex.FreeWill.Agency
