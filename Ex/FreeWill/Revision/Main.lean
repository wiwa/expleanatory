module

public import Ex.FreeWill.Evidence.Protocol

/-!
# Can every finite test be answered by a different revision?

Fix a benchmark and a family of rival predictions. Here a version gives one stable
answer to each exact question. An investigator may adaptively ask questions.
A revision chosen after the experiment must account for all its answers at once.

## Main statements

* `finite_test_iff` characterizes when one terminating investigation can rule out
  every revision if the benchmark is right. It suffices to examine the questions
  asked on the path actually taken under the benchmark.
* `every_finite_test_fits` gives an infinite family that can fit the answers of
  every deterministic benchmark on each adaptive plan. Each version is individually
  refutable by a benchmark that always says yes.
-/

@[expose] public section

namespace Ex.FreeWill.Revision

open Evidence
open scoped Classical

variable {T O H V : Type*}

/-- The report of a plan with deterministic replies. -/
def verdict (reply : T → O) : Plan T O V → V
  | .report v => v
  | .ask t next => verdict reply (next (reply t))

/-- All questions on this path, in order. Replies are recoverable from the given rule. -/
def asked (reply : T → O) : Plan T O V → List T
  | .report _ => []
  | .ask t next => t :: asked reply (next (reply t))

/-- Matching the benchmark on its own path reproduces that path and the result. -/
theorem same_path {base rival : T → O} (plan : Plan T O V)
    (matchAll : ∀ t ∈ asked base plan, rival t = base t) :
    asked rival plan = asked base plan ∧ verdict rival plan = verdict base plan := by
  induction plan with
  | report => exact ⟨rfl, rfl⟩
  | ask t next ih =>
    rw [asked] at matchAll
    have step := ih (base t) fun s h => matchAll s (List.mem_cons_of_mem _ h)
    rw [asked, asked, verdict, verdict, matchAll t (by simp), step.1, step.2]
    exact ⟨rfl, rfl⟩

/-- Report true if every comparison with the benchmark succeeds. -/
noncomputable def check (base : T → O) : List T → Plan T O Bool
  | [] => .report true
  | t :: rest => .ask t fun o => if o = base t then check base rest else .report false

theorem check_iff (base rival : T → O) (ts : List T) :
    verdict rival (check base ts) = true ↔ ∀ t ∈ ts, rival t = base t := by
  induction ts with
  | nil => simp [check, verdict]
  | cons t ts ih =>
    rw [check, verdict]
    by_cases same : rival t = base t
    · simp [same, ih]
    · simp [same, verdict]

/-- A finite set of questions must collectively expose all versions. The disclosing
question can differ by version. The benchmark and each rival answer deterministically. -/
theorem finite_test_iff (base : T → O) (rival : H → T → O) :
    (∃ plan : Plan T O Bool, verdict base plan = true ∧ ∀ i, verdict (rival i) plan = false) ↔
      ∃ tests : Finset T, ∀ i, ∃ t ∈ tests, rival i t ≠ base t := by
  constructor
  · rintro ⟨plan, success, fail⟩
    refine ⟨(asked base plan).toFinset, fun i => ?_⟩
    by_contra misses
    have agrees : ∀ t ∈ asked base plan, rival i t = base t :=
      fun t mem => Classical.byContradiction fun diff =>
        misses ⟨t, List.mem_toFinset.mpr mem, diff⟩
    exact Bool.false_ne_true (((fail i).symm.trans (same_path plan agrees).2).trans success)
  · rintro ⟨tests, hits⟩
    refine ⟨check base tests.toList, (check_iff _ _ _).mpr (fun _ _ => rfl), fun i => ?_⟩
    obtain ⟨t, mem, diff⟩ := hits i
    exact Bool.eq_false_iff.mpr fun yes =>
      diff ((check_iff _ _ _).mp yes t (Finset.mem_toList.mpr mem))

/-- A proposed signature can occur on any finite list of numbered tests but must
eventually be absent. A version fixes the *whole* response schedule. -/
abbrev Temporary := {g : ℕ → Bool // ∃ k, ∀ t ≥ k, g t = false}

/-- Even adaptive questioning can always be answered by some temporary schedule.
No single temporary schedule can match an unending positive signature. -/
theorem every_finite_test_fits :
    (∀ base : ℕ → Bool, ∀ plan : Plan ℕ Bool Bool,
      ∃ i : Temporary, (∀ t ∈ asked base plan, i.val t = base t) ∧
        asked i.val plan = asked base plan ∧ verdict i.val plan = verdict base plan) ∧
    (∀ i : Temporary, ∃ t, i.val t ≠ true) := by
  constructor
  · intro base plan
    let used := (asked base plan).toFinset
    let last := used.sup id
    let g := fun t => if t ≤ last then base t else false
    have eventually : ∃ k, ∀ t ≥ k, g t = false :=
      ⟨last + 1, fun _ ht => ite_eq_right (Nat.not_le.mpr ht)⟩
    have eq : ∀ t ∈ asked base plan, g t = base t := fun _ ht =>
      ite_eq_left (Finset.le_sup (s := used) (f := id) (List.mem_toFinset.mpr ht))
    exact ⟨⟨g, eventually⟩, eq, same_path plan eq⟩
  · intro i
    obtain ⟨k, later⟩ := i.property
    exact ⟨k, by rw [later k le_rfl]; decide⟩

/--
info: 'Ex.FreeWill.Revision.same_path' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms same_path

/--
info: 'Ex.FreeWill.Revision.finite_test_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finite_test_iff

/--
info: 'Ex.FreeWill.Revision.every_finite_test_fits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms every_finite_test_fits

end Ex.FreeWill.Revision
