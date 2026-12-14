module

public import Ex.FreeWill.Choice.Commitments

/-!
# What if we get to invent the source?

Require a response table to preserve the actual decision and exactly the possible
decisions at every history. If we are free to invent the inputs, every open choice admits
both an exact and a bypass explanation. The construction feeds a proposed decision into
one slot and ignores the other, replacing inadmissible proposals with a permitted default.
An empirical interpretation must justify the input and its admissible variations separately.

## Main statements

* `sensitivity_requires_alternative` applies to any specified source and residual types.
* `invented_sources_iff_alternatives` proves the converse with decision-valued inputs.
-/

namespace Ex.FreeWill.Choice.Trial

universe u v w z

variable {H : Type u} {A : Type v} {U : Type w} {D : Type z}

/-- Preserve the actual row's history and decision, and reproduce the replay everywhere. -/
@[expose] public def Matches (t : Trial H A U D) (replay : Replay H D) (h : H) (d : D) : Prop :=
  t.history = h ∧ t.actual = d ∧
    Represents replay id t.program (fun row result => ∃ inputs, result = row inputs)

/-- Either credit test that requires sensitivity needs a distinct decision at this history.
In particular a faithful explanation of a deterministic replay cannot meet that demand. -/
public theorem sensitivity_requires_alternative {t : Trial H A U D}
    {replay : Replay H D} {h : H} {d : D} (agrees : t.Matches replay h d)
    (sensitive : t.Sensitive) : replay.possible h d ∧ replay.HasAlternatives h := by
  obtain ⟨rfl, rfl, represents⟩ := agrees
  obtain ⟨a, different⟩ := sensitive
  have actual := (represents t.history t.actual).mpr ⟨(t.source, t.residual), rfl⟩
  have other := (represents t.history (t.response a t.residual)).mpr ⟨(a, t.residual), rfl⟩
  exact ⟨actual, _, _, other, actual, different⟩

/-- Use the candidate contribution, with equal actual values of the two inputs. -/
@[expose] public def viaSource (f : H → A → D) (h : H) (s : A) : Trial H A A D :=
  ⟨fun i inputs => f i inputs.1, h, s, s⟩

/-- Use the residual input in the same calculation. -/
@[expose] public def viaResidual (f : H → A → D) (h : H) (s : A) : Trial H A A D :=
  ⟨fun i inputs => f i inputs.2, h, s, s⟩

/-- For any permitted actual decision, openness is equivalent to being able to construct
two faithful models with opposed source judgments. The source slots can be copies of the
proposed decision itself, so their existence provides no independent evidence of authorship. -/
public theorem invented_sources_iff_alternatives (replay : Replay H D) (h : H) (d : D) :
    (∃ direct bypass : Trial H D D D, direct.Matches replay h d ∧ direct.SourceOnly ∧
      bypass.Matches replay h d ∧ bypass.SourceInvariant) ↔
    replay.possible h d ∧ replay.HasAlternatives h := by
  classical
  constructor
  · rintro ⟨_, _, matchesReplay, credit, _, _⟩
    exact sensitivity_requires_alternative matchesReplay credit.exact.1
  · rintro ⟨actual, x, y, hx, hy, different⟩
    obtain ⟨defaultChoice, allowed⟩ := Classical.axiomOfChoice replay.hasChoice
    let select (i : H) (proposed : D) :=
      if replay.possible i proposed then proposed else defaultChoice i
    have accepts (i : H) (z : D) (hz : replay.possible i z) : select i z = z := ite_eq_left hz
    have legal (i : H) (z : D) : replay.possible i (select i z) := by
      unfold select
      split
      · assumption
      · exact allowed i
    have varies : ∃ a, select h a ≠ select h d := by
      by_cases same : x = d
      · exact ⟨y, by rw [accepts _ _ hy, accepts _ _ actual, ← same]; exact different.symm⟩
      · exact ⟨x, by rw [accepts _ _ hx, accepts _ _ actual]; exact same⟩
    obtain ⟨alternative, changes⟩ := varies
    refine ⟨viaSource select h d, viaResidual select h d, ⟨rfl, accepts h d actual, ?_⟩,
      ⟨⟨alternative, d, d, d, changes⟩, fun _ _ _ => rfl⟩,
      ⟨rfl, accepts h d actual, ?_⟩, fun _ _ => rfl⟩
    · intro i z
      exact ⟨fun hz => ⟨(z, z), (accepts i z hz).symm⟩,
        fun ⟨p, eq⟩ => eq.symm ▸ legal i p.1⟩
    · intro i z
      exact ⟨fun hz => ⟨(z, z), (accepts i z hz).symm⟩,
        fun ⟨p, eq⟩ => eq.symm ▸ legal i p.2⟩

/--
info: 'Ex.FreeWill.Choice.Trial.sensitivity_requires_alternative' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms sensitivity_requires_alternative

/--
info: 'Ex.FreeWill.Choice.Trial.invented_sources_iff_alternatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms invented_sources_iff_alternatives

end Ex.FreeWill.Choice.Trial
