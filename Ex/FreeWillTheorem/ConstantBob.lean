module

public import Ex.FreeWillTheorem.Forced

/-!
# Can Bob always report one?

Yes, if only forced answers have to agree across remote settings. In the
first model Alice can put her zero anywhere except the shared axis.
The second requires her to use the third slot whenever possible. Both
allow all setting pairs and satisfy SPIN, TWIN and the restricted
independence condition. They do not model quantum probabilities.

## Main statements

* `constant_bob_with_forced_agreement` checks the weaker assumptions and
  identifies which direction of possibility preservation fails.
* `all_settings` verifies coverage even off matches. `no_common_answer` shows
  why a single Alice answer need not work against all matching Bob settings.
* `alice_fixed_iff` describes exactly when Alice's answer is forced.
* `two_forced_matches` shows that the second version actually compares forced
  answers even when Bob measures two distinct axes in Alice's triple.
-/

namespace Ex.FreeWillTheorem.ConstantBob

/-- Bob's zero flag is always false. The optional restriction makes some of
Alice's answers unique while leaving the same settings available. -/
public structure Run (preferThird : Prop) where
  context : Context
  ray : Ray
  zero : ZeroSlot
  avoids : slot context zero ≠ some ray
  prefer : preferThird → slot context 2 ≠ some ray → zero = 2

/-- Only Alice's output varies. As in the table proof, a false zero flag
means that Bob's squared spin is one. -/
@[expose] public def experiment (preferThird : Prop) : Experiment (Run preferThird) where
  context := Run.context
  ray := Run.ray
  alice := Run.zero
  bob _ := false

variable {preferThird : Prop}

/-- Only one slot can match Bob, so even excluding one more slot leaves a choice. -/
public lemma another_slot (ctx : Context) (w : Ray) (z : ZeroSlot) :
    ∃ a, a ≠ z ∧ slot ctx a ≠ some w := by
  have two : ∀ k : ZeroSlot, ∃ i j : ZeroSlot, i ≠ k ∧ j ≠ k ∧ i ≠ j := by decide
  obtain ⟨i, j, hi, hj, ne⟩ := two z
  by_cases hit : slot ctx i = some w
  · exact ⟨j, hj, fun hit' => ne (match_unique ctx i j w hit hit')⟩
  · exact ⟨i, hi, hit⟩

/-- Both versions allow the full product of settings, even away from matches. -/
public theorem all_settings (preferThird : Prop) (ctx : Context) (w : Ray) :
    ∃ r : Run preferThird, r.context = ctx ∧ r.ray = w := by
  by_cases ok : slot ctx 2 ≠ some w
  · exact ⟨⟨ctx, w, 2, ok, fun _ _ => rfl⟩, rfl, rfl⟩
  · obtain ⟨z, _, misses⟩ := another_slot ctx w 2
    exact ⟨⟨ctx, w, z, misses, fun _ h => (ok h).elim⟩, rfl, rfl⟩

/-- Where the preference does not apply, a second position for the zero is possible. -/
public theorem alice_fixed_iff (r : Run preferThird) :
    let e := experiment preferThird
    e.FixedOnCell (fun _ => ()) () e.alice r ↔
      preferThird ∧ slot r.context 2 ≠ some r.ray := by
  constructor
  · intro fixed
    by_contra missing
    obtain ⟨a, different, misses⟩ := another_slot r.context r.ray r.zero
    let s : Run preferThird :=
      ⟨r.context, r.ray, a, misses, fun p ok => (missing ⟨p, ok⟩).elim⟩
    exact different (fixed s rfl rfl rfl).symm
  · rintro ⟨p, ok⟩ s _ ctx ray
    change r.context = s.context at ctx
    change r.ray = s.ray at ray
    exact (r.prefer p ok).trans (s.prefer p (by rwa [← ctx, ← ray])).symm

/-- In the first triple every proposed zero can be challenged by measuring
that very ray. Bob always reports one on it. -/
public theorem no_common_answer (preferThird : Prop) :
    ¬ (experiment preferThird).CommonAliceAnswer (fun _ => ()) () := by
  intro common
  let ctx : Context := .inl ⟨0, by decide⟩
  have listed : ∀ z, ∃ w, slot ctx z = some w := by decide +kernel
  obtain ⟨z, realize⟩ := common ctx
  obtain ⟨w, hit⟩ := listed z
  obtain ⟨r, _, hc, hw, hz⟩ := realize w ⟨z, hit⟩
  apply r.avoids
  change r.context = ctx at hc
  change r.ray = w at hw
  change r.zero = z at hz
  rwa [hc, hw, hz]

/-- Keeping Bob's answer possible as Alice changes settings is automatic.
Keeping Alice's answer possible as Bob changes settings is impossible. -/
public theorem constant_bob_with_forced_agreement (preferThird : Prop) :
    let e := experiment preferThird
    let bg : Run preferThird → Unit := fun _ => ()
    e.Twin ∧ e.CoversMatches bg () ∧
      e.LocalWhenForced bg () e.alice e.context ∧ e.LocalWhenForced bg () e.bob e.ray ∧
      (∀ r, e.bob r = false) ∧ e.CanChangeAlice bg () ∧ ¬ e.CanChangeBob bg () := by
  let e := experiment preferThird
  have twin : e.Twin := by
    intro r i hit
    have ne : i ≠ r.zero := by
      intro eq
      apply r.avoids
      rw [← eq]
      exact hit
    simp [experiment, e, isZero, ne]
  have move : e.CanChangeAlice (fun _ => ()) () := by
    intro r _ ctx
    obtain ⟨s, sc, sw⟩ := all_settings preferThird ctx r.ray
    exact ⟨s, rfl, sc, sw, rfl⟩
  refine ⟨twin, ?_, ?_, fun _ _ _ _ _ _ _ => rfl, fun _ => rfl, move, ?_⟩
  · intro ctx w _
    obtain ⟨r, hc, hw⟩ := all_settings preferThird ctx w
    exact ⟨r, hc, hw, rfl⟩
  · intro r s _ _ _ fixedR fixedS
    obtain ⟨p, hr⟩ := (alice_fixed_iff r).mp fixedR
    obtain ⟨_, hs⟩ := (alice_fixed_iff s).mp fixedS
    exact (r.prefer p hr).trans (s.prefer p hs).symm
  · intro change
    obtain ⟨r, _, _⟩ := all_settings preferThird (.inl ⟨0, by decide⟩) 0
    exact no_common_answer preferThird
      (e.common_alice_of_preservation (fun _ => ()) r move change)

/-- In the first listed triple, matching either of the first two axes forces
Alice's zero into the third slot. Changing Bob's setting really tests the rule. -/
public theorem two_forced_matches :
    let e := experiment True
    let fixed := e.FixedOnCell (fun _ => ()) () e.alice
    ∃ r s, r.context = s.context ∧ r.ray ≠ s.ray ∧
      Incident r.context r.ray ∧ Incident s.context s.ray ∧ fixed r ∧ fixed s := by
  let ctx : Context := .inl ⟨0, by decide⟩
  have axes : slot ctx 0 = some 0 ∧ slot ctx 1 = some 1 ∧ slot ctx 2 = some 2 := by
    decide +kernel
  have h₀ : slot ctx 2 ≠ some 0 := by rw [axes.2.2]; decide
  have h₁ : slot ctx 2 ≠ some 1 := by rw [axes.2.2]; decide
  let r : Run True := ⟨ctx, 0, 2, h₀, fun _ _ => rfl⟩
  let s : Run True := ⟨ctx, 1, 2, h₁, fun _ _ => rfl⟩
  exact ⟨r, s, rfl, (by decide : (0 : Ray) ≠ 1), ⟨0, axes.1⟩, ⟨1, axes.2.1⟩,
    (alice_fixed_iff r).mpr ⟨trivial, h₀⟩, (alice_fixed_iff s).mpr ⟨trivial, h₁⟩⟩

/--
info: 'Ex.FreeWillTheorem.ConstantBob.no_common_answer' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_common_answer

/--
info: 'Ex.FreeWillTheorem.ConstantBob.all_settings' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms all_settings

/--
info: 'Ex.FreeWillTheorem.ConstantBob.alice_fixed_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alice_fixed_iff

/--
info: 'Ex.FreeWillTheorem.ConstantBob.constant_bob_with_forced_agreement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constant_bob_with_forced_agreement

/--
info: 'Ex.FreeWillTheorem.ConstantBob.two_forced_matches' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_forced_matches

/--
info: 'Ex.FreeWillTheorem.ConstantBob.another_slot'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms another_slot

end Ex.FreeWillTheorem.ConstantBob
