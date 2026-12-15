module

public import Ex.FreeWill.Transfer.Record
public import Ex.FreeWill.Transfer.UntossedCoin

/-!
# Two readings of “no choice about”

If you have no choice about `p` and no choice about `p → q`, does it follow
that you have no choice about `q`? This is Rule Beta. On one reading a toss
defeats it. The toss can guarantee that the coin lands on a face without
guaranteeing which one. On a reading that excludes even possible falsification,
the inference holds for every menu.

The results concern one agent's fixed menu of actions. The Consequence Argument
also quantifies over agents and times.
[Arguments for Incompatibilism](https://plato.stanford.edu/entries/incompatibilism-arguments/)

## Main statements

* `untossed_coin_beta_counterexample` exhibits both premises and the failed
  conclusion of Beta. `beta_by_guarantee_fails` rules out the general inference
  on that menu.
* `beta_by_possibility` follows from `noChoiceByPossibility_and` using
  `beta_iff_agglomeration`, the equivalence for monotone operators.
* `beta_by_guarantee_iff` characterizes the menus where Beta holds, assuming
  each action that rules out the actual outcome has finitely many outcomes.
* `adding_heads_restores_beta` uses a menu where the agent can guarantee
  heads. `recording_toss_breaks_beta` distinguishes heads from the ordinary
  toss and heads from the device, using `beta_recording_action_iff`.
* `untossed_coin_guarantee_counterexample` and `untossed_coin_possibility_premises_fail`
  compare the readings on the original conjunction test.

McKay and Johnson use the untossed coin to challenge closure under conjunction.
Here we also test Beta directly and add the device.
[A Reconsideration of an Argument Against Compatibilism](https://doi.org/10.5840/philtopics199624219)
-/

namespace Ex.FreeWill.Transfer

universe u v

/-- In the untossed-coin model the agent cannot guarantee heads or guarantee tails separately,
but can guarantee that at least one face comes up. This refutes conjunction closure for this
reading of “no choice about.” -/
public theorem untossed_coin_guarantee_counterexample :
    untossedCoin.NoChoiceByGuarantee NotHeads ∧
      untossedCoin.NoChoiceByGuarantee NotTails ∧
      ¬ untossedCoin.NoChoiceByGuarantee (fun outcome => NotHeads outcome ∧ NotTails outcome) := by
  refine ⟨⟨nofun, ?_⟩, ⟨nofun, ?_⟩, ?_⟩
  · rintro ⟨action, forcesHeads⟩
    cases action with
    | leave => exact forcesHeads .untossed rfl nofun
    | toss => exact forcesHeads .tails nofun nofun
  · rintro ⟨action, forcesTails⟩
    cases action with
    | leave => exact forcesTails .untossed rfl nofun
    | toss => exact forcesTails .heads nofun nofun
  · rintro ⟨_, cannotFalsify⟩
    apply cannotFalsify
    refine ⟨.toss, fun outcome possible holds => ?_⟩
    cases outcome with
    | untossed => exact possible rfl
    | heads => exact holds.1 rfl
    | tails => exact holds.2 rfl

/-- Tossing might falsify each conjunct. Both premises of the guarantee counterexample fail
when “no choice about” rules out merely possible falsification. -/
public theorem untossed_coin_possibility_premises_fail :
    ¬ untossedCoin.NoChoiceByPossibility NotHeads ∧
      ¬ untossedCoin.NoChoiceByPossibility NotTails := by
  constructor
  · intro noChoice
    exact noChoice.2 ⟨.toss, .heads, nofun, fun h => h rfl⟩
  · intro noChoice
    exact noChoice.2 ⟨.toss, .tails, nofun, fun h => h rfl⟩

/-- Ruling out possible falsification of each conjunct rules out possible falsification of
their conjunction. This holds for any action and outcome model of this form. -/
public theorem noChoiceByPossibility_and {Action : Type u} {Outcome : Type v}
    (menu : Menu Action Outcome) {p q : Outcome → Prop}
    (hp : menu.NoChoiceByPossibility p) (hq : menu.NoChoiceByPossibility q) :
    menu.NoChoiceByPossibility (fun outcome => p outcome ∧ q outcome) := by
  refine ⟨⟨hp.1, hq.1⟩, ?_⟩
  rintro ⟨action, outcome, possible, hNotBoth⟩
  have hNotP : ¬ p outcome := fun hP =>
    hq.2 ⟨action, outcome, possible, fun hQ => hNotBoth ⟨hP, hQ⟩⟩
  exact hp.2 ⟨action, outcome, possible, hNotP⟩

/-- Falsifying the first claim takes heads. Falsifying the conditional takes
tails. A toss guarantees neither, yet rules out the conclusion that neither face lands. -/
public theorem untossed_coin_beta_counterexample :
    let N := untossedCoin.NoChoiceByGuarantee
    N NotHeads ∧ N (fun o => NotHeads o → NeitherFace o) ∧ ¬ N NeitherFace := by
  obtain ⟨heads, tails, fails⟩ := untossed_coin_guarantee_counterexample
  exact ⟨heads, noChoiceByGuarantee_mono untossedCoin (fun _ nt nh => ⟨nh, nt⟩) tails, fails⟩

/-- One fixed menu already refutes Beta under the guarantee reading. -/
public theorem beta_by_guarantee_fails : ¬ Beta untossedCoin.NoChoiceByGuarantee := by
  obtain ⟨hp, hpq, fails⟩ := untossed_coin_beta_counterexample
  exact fun beta => fails (beta NotHeads NeitherFace hp hpq)

/-- For any menu, a possible falsification of the conclusion would threaten
at least one premise. The proof uses closure under conjunction. -/
public theorem beta_by_possibility {Action : Type u} {Outcome : Type v}
    (menu : Menu Action Outcome) : Beta menu.NoChoiceByPossibility :=
  (beta_iff_agglomeration _ (noChoiceByPossibility_mono menu)).mpr
    (fun _ _ => noChoiceByPossibility_and menu)

/-- If propositions distinguish only the three end states, giving the agent
a way to force heads makes Beta valid. The two readings of “no choice”
still disagree about tails. -/
public theorem adding_heads_restores_beta :
    Beta coinWithHeads.NoChoiceByGuarantee ∧
      coinWithHeads.NoChoiceByGuarantee NotTails ∧
      ¬ coinWithHeads.NoChoiceByPossibility NotTails := by
  have alternative (action : ExtendedCoinAction) :
      coinWithHeads.possible action .untossed ∨ coinWithHeads.possible action .heads := by
    match action with
    | .ordinary .leave => exact .inl rfl
    | .ordinary .toss => exact .inr nofun
    | .forceHeads => exact .inr rfl
  refine ⟨beta_by_guarantee_of_refinement _ ?_, ⟨nofun, ?_⟩, ?_⟩
  · intro a changes
    exact ⟨.heads, (alternative a).resolve_left changes, .forceHeads, fun _ h => h⟩
  · rintro ⟨a, forcesTails⟩
    rcases alternative a with h | h
    · exact forcesTails .untossed h nofun
    · exact forcesTails .heads h nofun
  · exact fun h => h.2 ⟨.ordinary .toss, .tails, nofun, fun ht => ht rfl⟩

/-- The same device cannot guarantee heads *from the ordinary toss*.
Allowing propositions that mention the action undoes the previous result. -/
public theorem recording_toss_breaks_beta :
    ¬ Beta (recordAction coinWithHeads).NoChoiceByGuarantee := by
  intro beta
  have same := (beta_recording_action_iff coinWithHeads).mp beta
    (.ordinary .toss) nofun .heads .tails nofun nofun
  cases same

/--
info: 'Ex.FreeWill.Transfer.recording_toss_breaks_beta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recording_toss_breaks_beta

/--
info: 'Ex.FreeWill.Transfer.adding_heads_restores_beta' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms adding_heads_restores_beta

/--
info: 'Ex.FreeWill.Transfer.untossed_coin_beta_counterexample' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms untossed_coin_beta_counterexample

/--
info: 'Ex.FreeWill.Transfer.beta_by_guarantee_fails' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms beta_by_guarantee_fails

/--
info: 'Ex.FreeWill.Transfer.beta_by_possibility' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms beta_by_possibility

/--
info: 'Ex.FreeWill.Transfer.untossed_coin_guarantee_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms untossed_coin_guarantee_counterexample

/--
info: 'Ex.FreeWill.Transfer.untossed_coin_possibility_premises_fail' does not depend on any axioms
-/
#guard_msgs in
#print axioms untossed_coin_possibility_premises_fail

/-- info: 'Ex.FreeWill.Transfer.noChoiceByPossibility_and' does not depend on any axioms -/
#guard_msgs in
#print axioms noChoiceByPossibility_and

end Ex.FreeWill.Transfer
