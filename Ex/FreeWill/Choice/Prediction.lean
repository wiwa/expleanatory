module

public import Ex.FreeWill.Choice.Model

/-!
# A fixed selector, hidden state and an announced prediction

A perfect passive prediction is a function of the specified information that agrees with
every permitted decision. There is no time or computability bound here. A selector supplied
as part of the law can specify that function even if an observer lacks the law or its index.
An announced prediction becomes a new input to the decision.

## Main statements

* `predictor_iff` gives the exact information requirement for a single-valued replay.
* `fixed_selector_excludes_alternatives` fixes both the selection rule and its index.
* `hidden_bit_defeats_public_prediction` uses a deterministic state computation.
* `contrary_decision_defeats_announcement` tests a different prediction protocol.
-/

namespace Ex.FreeWill.Choice

universe u v w

variable {History : Type u} {Info : Type v} {Decision : Type w}

/-- The forecast is passive. Varying its output never changes the history supplied to the replay. -/
@[expose] public def Predicts (replay : Replay History Decision) (read : History → Info)
    (forecast : Info → Decision) : Prop :=
  ∀ h d, replay.possible h d → d = forecast (read h)

/-- Every history has a decision. A correct forecast therefore gives its exact singleton support. -/
public theorem Predicts.represents {replay : Replay History Decision} {read : History → Info}
    {forecast : Info → Decision} (correct : Predicts replay read forecast) :
    Represents replay read (Choose := Id) forecast (fun result d => d = result) := by
  intro h d
  refine ⟨correct h d, fun hd => ?_⟩
  obtain ⟨actual, possible⟩ := replay.hasChoice h
  have same : d = actual := hd.trans (correct h actual possible).symm
  exact same.symm ▸ possible

/-- A passive predictor exists exactly for deterministic decisions whose possibilities agree
on indistinguishable histories. Nonemptiness lets us define it even at unused inputs. -/
public theorem predictor_iff [Nonempty Decision] (replay : Replay History Decision)
    (read : History → Info) :
    (∃ forecast, Predicts replay read forecast) ↔
      replay.Deterministic ∧ Function.FactorsThrough replay.possible read := by
  constructor
  · rintro ⟨forecast, correct⟩
    exact ⟨fun h a b ha hb => (correct h a ha).trans (correct h b hb).symm,
      correct.represents.sufficient⟩
  · rintro ⟨unique, sufficient⟩
    obtain ⟨pick, possible⟩ := Classical.axiomOfChoice replay.hasChoice
    have factors : Function.FactorsThrough pick read := by
      intro h k same
      exact unique h (possible h) (by rw [sufficient same]; exact possible k)
    obtain ⟨forecast, spec⟩ := (Function.factorsThrough_iff _).mp factors
    refine ⟨forecast, fun h d hd => unique h hd ?_⟩
    simpa only [spec, Function.comp_apply] using possible h

/-- If each permitted decision must agree with a fixed function of a fixed index,
even a noncomputable or inaccessible selector excludes same-history alternatives. -/
public theorem fixed_selector_excludes_alternatives (replay : Replay History Decision)
    (index : History → Info) (selector : Info → Decision)
    (selected : ∀ h d, replay.possible h d → d = selector (index h)) (h : History) :
    ¬ replay.HasAlternatives h := by
  apply replay.not_hasAlternatives_of_deterministic _ h
  exact fun k a b ha hb => (selected k a ha).trans (selected k b hb).symm

/-- The public input is always empty. The returned computation reads a private bit. -/
@[expose] public def hiddenBit : Choice Unit (StateM Bool) Bool :=
  fun _ => get

/-- The complete history here consists of just the private bit. -/
@[expose] public def privateReplay : Replay Bool Bool :=
  Replay.ofPolicy fun bit => (hiddenBit ()).run' bit

/-- A fixed state calculation is deterministic, yet no forecast from the public input works.
Even the exact permission sets are unavailable from that input. -/
public theorem hidden_bit_defeats_public_prediction :
    privateReplay.Deterministic ∧ Predicts privateReplay id id ∧
      ¬ (∃ forecast, Predicts privateReplay (fun _ => ()) forecast) ∧
      ¬ (∃ program : Choice Unit Support Bool,
        Represents privateReplay (fun _ => ()) program id) := by
  have insufficient : ¬ Function.FactorsThrough privateReplay.possible (fun _ => ()) := by
    intro factors
    have impossible : privateReplay.possible true false := by
      rw [← factors (a := false) (b := true) rfl]
      rfl
    exact Bool.false_ne_true impossible
  exact ⟨Replay.deterministic_ofPolicy _, fun _ _ h => h,
    fun ⟨_, h⟩ => insufficient h.represents.sufficient, fun ⟨_, h⟩ => insufficient h.sufficient⟩

/-- The decision always contradicts the forecast it hears. Each announcement has a unique
response, which can be predicted passively once the announcement is known. -/
public theorem contrary_decision_defeats_announcement :
    let response := Replay.ofPolicy Bool.not
    response.Deterministic ∧ Predicts response id Bool.not ∧
      ¬ ∃ announced, response.possible announced announced := by
  refine ⟨Replay.deterministic_ofPolicy _, fun _ _ h => h, ?_⟩
  rintro ⟨p, hp⟩
  change p = !p at hp
  cases p <;> contradiction

/--
info: 'Ex.FreeWill.Choice.predictor_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms predictor_iff

/--
info: 'Ex.FreeWill.Choice.fixed_selector_excludes_alternatives' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_selector_excludes_alternatives

/--
info: 'Ex.FreeWill.Choice.hidden_bit_defeats_public_prediction' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hidden_bit_defeats_public_prediction

/--
info: 'Ex.FreeWill.Choice.contrary_decision_defeats_announcement' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms contrary_decision_defeats_announcement

end Ex.FreeWill.Choice
