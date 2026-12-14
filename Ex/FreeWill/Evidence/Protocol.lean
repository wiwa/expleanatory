module

public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Evidence from repeated tests

Each trial consists of a test and a discrete observation about the decision under study.
The hypothesis supplies a conditional probability mass function given earlier trials,
allowing memory and correlated observations. The investigator can choose the next test
or stop as a function of all earlier results. No model of the decision's execution is used.

## Main statements

* `likelihood_eq_iff` compares the probabilities of prescribed records to agreement
  after every positive-probability history. Zero-probability histories impose no constraint.
* `Plan.run_eq` gives identical distributions of every report from an adaptive plan.
  The converse is in `Evidence.Main`.
-/

@[expose] public section

namespace Ex.FreeWill.Evidence

open scoped ENNReal

universe u v w

/-- The most recent test and response come first. -/
abbrev Record (Test : Type u) (Observation : Type v) := List (Test × Observation)

/-- All tests in the specified menu are available after each earlier record.
Include any restrictions in the experiment design, for example by returning
a common refusal on an unavailable test. -/
abbrev Law (Test : Type u) (Observation : Type v) :=
  Record Test Observation → Test → PMF Observation

variable {T : Type u} {O : Type v} {V : Type w}

/-- Probability of observing these answers with the indicated tests prescribed.
The probability of an investigator choosing those tests is excluded. -/
noncomputable def likelihood (law : Law T O) : Record T O → ℝ≥0∞
  | [] => 1
  | (t, o) :: h => likelihood law h * law h t o

theorem likelihood_ne_top (law : Law T O) (h : Record T O) : likelihood law h ≠ ∞ := by
  induction h with
  | nil => exact ENNReal.one_ne_top
  | cons e h ih => exact ENNReal.mul_ne_top ih ((law h e.1).apply_ne_top e.2)

/-- Compare predictions after records reachable under the first law.
The equivalence below also establishes symmetry. -/
def Agree (p q : Law T O) : Prop :=
  ∀ h, likelihood p h ≠ 0 → ∀ t, p h t = q h t

/-- Equality of all prescribed record probabilities is equivalent to agreement
of the next-response laws on reachable histories. -/
theorem likelihood_eq_iff (p q : Law T O) :
    likelihood p = likelihood q ↔ Agree p q := by
  constructor
  · intro same h pos t
    refine PMF.ext fun o => (ENNReal.mul_right_inj pos (likelihood_ne_top p h)).mp ?_
    have step := congrFun same ((t, o) :: h)
    rw [likelihood, likelihood, ← same] at step
    exact step
  · intro agree
    funext h
    induction h with
    | nil => rfl
    | cons e h ih =>
      rw [likelihood, likelihood, ← ih]
      by_cases zero : likelihood p h = 0
      · rw [zero, zero_mul, zero_mul]
      · rw [agree h zero e.1]

/-- A well-founded decision tree for the investigator. Every path terminates,
though different paths can take different numbers of observations. -/
inductive Plan (Test : Type u) (Observation : Type v) (Verdict : Type w) where
  | report (value : Verdict)
  | ask (test : Test) (next : Observation → Plan Test Observation Verdict)

/-- Distribution of the final report when the experiment starts from a specified record. -/
noncomputable def Plan.run (law : Law T O) (h : Record T O) : Plan T O V → PMF V
  | .report v => PMF.pure v
  | .ask t next => (law h t).bind fun o => (next o).run law ((t, o) :: h)

variable {p q : Law T O}

/-- The two laws may disagree after a response of probability zero.
Such branches contribute zero to the report distribution. -/
theorem Plan.run_eq (plan : Plan T O V) (agree : Agree p q)
    (h : Record T O) (pos : likelihood p h ≠ 0) :
    plan.run p h = plan.run q h := by
  induction plan generalizing h with
  | report => rfl
  | ask t next ih =>
    rw [run, run, ← agree h pos t]
    refine PMF.ext fun v => tsum_congr fun o => ?_
    dsimp only
    by_cases zero : p h t o = 0
    · rw [zero, zero_mul, zero_mul]
    · rw [ih o ((t, o) :: h) (mul_ne_zero pos zero)]

/--
info: 'Ex.FreeWill.Evidence.likelihood_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms likelihood_eq_iff

/--
info: 'Ex.FreeWill.Evidence.Plan.run_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Plan.run_eq

end Ex.FreeWill.Evidence
