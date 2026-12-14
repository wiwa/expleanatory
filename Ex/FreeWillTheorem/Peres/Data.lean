/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore

Adapted by Codex (AI) from https://github.com/zblore/kochen-specker-lean/blob/a9f552a11188809b15ba14ef2db5a2a8ecd3c83b/KochenSpecker/Peres33.lean
This file retains the finite data, arithmetic, and certificate. The namespace is changed.
-/
module

public import Ex.FreeWillTheorem.Peres.Checker
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Basic

/-!
# The finite Peres data

Coordinates are pairs of integers representing `a + b √2`. The data and tree
below come from the linked upstream source and its `scripts/peres33.py`.
The certificate is checked independently of that generator.
True in the coloring represents the physical spin outcome zero.

## Main statements

* `no_coloring` rules out a coloring on the listed pairs and triples.
* `pair_orth`, `triad_orth` and `self_pos` verify the exact coordinate identities.
  A separate module interprets these as real dot products.
-/

@[expose] public section

namespace Ex.FreeWillTheorem.Peres

/-- Peres's 33 ray representatives. -/
def rays : List (Fin 3 → ℤ × ℤ) := [
  ![(0, 0), (0, 0), (1, 0)],
  ![(0, 0), (1, 0), (0, 0)],
  ![(1, 0), (0, 0), (0, 0)],
  ![(0, 0), (1, 0), (1, 0)],
  ![(0, 0), (1, 0), (-1, 0)],
  ![(1, 0), (0, 0), (1, 0)],
  ![(1, 0), (0, 0), (-1, 0)],
  ![(1, 0), (1, 0), (0, 0)],
  ![(1, 0), (-1, 0), (0, 0)],
  ![(0, 0), (1, 0), (0, 1)],
  ![(0, 0), (1, 0), (0, -1)],
  ![(0, 0), (0, 1), (1, 0)],
  ![(0, 0), (0, 1), (-1, 0)],
  ![(1, 0), (0, 0), (0, 1)],
  ![(1, 0), (0, 0), (0, -1)],
  ![(1, 0), (0, 1), (0, 0)],
  ![(1, 0), (0, -1), (0, 0)],
  ![(0, 1), (0, 0), (1, 0)],
  ![(0, 1), (0, 0), (-1, 0)],
  ![(0, 1), (1, 0), (0, 0)],
  ![(0, 1), (-1, 0), (0, 0)],
  ![(1, 0), (1, 0), (0, 1)],
  ![(1, 0), (1, 0), (0, -1)],
  ![(1, 0), (-1, 0), (0, 1)],
  ![(1, 0), (-1, 0), (0, -1)],
  ![(1, 0), (0, 1), (1, 0)],
  ![(1, 0), (0, 1), (-1, 0)],
  ![(1, 0), (0, -1), (1, 0)],
  ![(1, 0), (0, -1), (-1, 0)],
  ![(0, 1), (1, 0), (1, 0)],
  ![(0, 1), (1, 0), (-1, 0)],
  ![(0, 1), (-1, 0), (1, 0)],
  ![(0, 1), (-1, 0), (-1, 0)]
]

/-- The orthogonal pairs and triads of `rays`, by index. -/
def sys : Constraints where
  pairs := [(0, 1), (0, 2), (0, 7), (0, 8), (0, 15), (0, 16), (0, 19), (0, 20), (1, 2), (1, 5), (1,
    6), (1, 13), (1, 14), (1, 17), (1, 18), (2, 3), (2, 4), (2, 9), (2, 10), (2, 11), (2, 12), (3,
    4), (3, 30), (3, 31), (4, 29), (4, 32), (5, 6), (5, 26), (5, 28), (6, 25), (6, 27), (7, 8), (7,
    23), (7, 24), (8, 21), (8, 22), (9, 12), (9, 26), (9, 27), (10, 11), (10, 25), (10, 28), (11,
    22), (11, 23), (12, 21), (12, 24), (13, 18), (13, 30), (13, 32), (14, 17), (14, 29), (14, 31),
    (15, 20), (15, 31), (15, 32), (16, 19), (16, 29), (16, 30), (17, 22), (17, 24), (18, 21), (18,
    23), (19, 27), (19, 28), (20, 25), (20, 26), (21, 22), (23, 24), (25, 27), (26, 28), (29, 32),
    (30, 31)]
  triads := [(0, 1, 2), (0, 7, 8), (0, 15, 20), (0, 16, 19), (1, 5, 6), (1, 13, 18), (1, 14, 17),
    (2, 3, 4), (2, 9, 12), (2, 10, 11), (3, 30, 31), (4, 29, 32), (5, 26, 28), (6, 25, 27), (7, 23,
    24), (8, 21, 22)]

/-- A case-split refutation of every colouring of `sys`. -/
def cert : Refutation :=
  (.branch 0 (.branch 1 .close (.branch 2 .close (.branch 7 .close (.branch 8 .close (.branch 15
    .close (.branch 16 .close (.branch 19 .close (.branch 20 .close (.branch 3 (.branch 4 .close
    (.branch 30 .close (.branch 31 .close (.branch 5 (.branch 6 .close (.branch 26 .close (.branch
    28 .close (.branch 9 (.branch 12 .close (.branch 27 .close (.branch 25 (.branch 10 .close
    (.branch 11 (.branch 22 .close (.branch 23 .close (.branch 24 (.branch 17 .close (.branch 14
    (.branch 29 .close (.branch 32 (.branch 13 .close (.branch 18 (.branch 21 .close .close)
    .close)) .close)) .close)) .close))) .close)) .close))) (.branch 12 (.branch 21 .close (.branch
    24 .close (.branch 23 (.branch 11 .close (.branch 18 .close (.branch 13 (.branch 32 .close
    (.branch 10 (.branch 25 .close (.branch 29 (.branch 14 .close (.branch 17 (.branch 22 .close
    .close) .close)) .close)) .close)) .close))) .close))) .close))))) (.branch 6 (.branch 25 .close
    (.branch 27 .close (.branch 9 (.branch 12 .close (.branch 26 .close (.branch 28 (.branch 10
    .close (.branch 11 (.branch 22 .close (.branch 23 .close (.branch 24 (.branch 17 .close (.branch
    14 (.branch 29 .close (.branch 32 (.branch 13 .close (.branch 18 (.branch 21 .close .close)
    .close)) .close)) .close)) .close))) .close)) .close))) (.branch 12 (.branch 21 .close (.branch
    24 .close (.branch 23 (.branch 11 .close (.branch 18 .close (.branch 13 (.branch 32 .close
    (.branch 10 (.branch 28 .close (.branch 29 (.branch 14 .close (.branch 17 (.branch 22 .close
    .close) .close)) .close)) .close)) .close))) .close))) .close)))) .close))))) (.branch 4
    (.branch 29 .close (.branch 32 .close (.branch 5 (.branch 6 .close (.branch 26 .close (.branch
    28 .close (.branch 9 (.branch 12 .close (.branch 27 .close (.branch 25 (.branch 10 .close
    (.branch 11 (.branch 22 .close (.branch 23 .close (.branch 24 (.branch 17 .close (.branch 14
    (.branch 31 .close (.branch 30 (.branch 13 .close (.branch 18 (.branch 21 .close .close)
    .close)) .close)) .close)) .close))) .close)) .close))) (.branch 12 (.branch 21 .close (.branch
    24 .close (.branch 23 (.branch 11 .close (.branch 18 .close (.branch 13 (.branch 30 .close
    (.branch 10 (.branch 25 .close (.branch 31 (.branch 14 .close (.branch 17 (.branch 22 .close
    .close) .close)) .close)) .close)) .close))) .close))) .close))))) (.branch 6 (.branch 25 .close
    (.branch 27 .close (.branch 9 (.branch 12 .close (.branch 26 .close (.branch 28 (.branch 10
    .close (.branch 11 (.branch 22 .close (.branch 23 .close (.branch 24 (.branch 17 .close (.branch
    14 (.branch 31 .close (.branch 30 (.branch 13 .close (.branch 18 (.branch 21 .close .close)
    .close)) .close)) .close)) .close))) .close)) .close))) (.branch 12 (.branch 21 .close (.branch
    24 .close (.branch 23 (.branch 11 .close (.branch 18 .close (.branch 13 (.branch 30 .close
    (.branch 10 (.branch 28 .close (.branch 31 (.branch 14 .close (.branch 17 (.branch 22 .close
    .close) .close)) .close)) .close)) .close))) .close))) .close)))) .close)))) .close))))))))))
    (.branch 1 (.branch 2 .close (.branch 5 .close (.branch 6 .close (.branch 13 .close (.branch 14
    .close (.branch 17 .close (.branch 18 .close (.branch 3 (.branch 4 .close (.branch 30 .close
    (.branch 31 .close (.branch 7 (.branch 8 .close (.branch 23 .close (.branch 24 .close (.branch 9
    (.branch 12 .close (.branch 26 .close (.branch 27 .close (.branch 28 (.branch 10 .close (.branch
    19 .close (.branch 16 (.branch 29 .close (.branch 11 (.branch 22 .close (.branch 32 (.branch 15
    .close (.branch 20 (.branch 25 .close .close) .close)) .close)) .close)) .close))) .close))))
    (.branch 12 (.branch 21 .close (.branch 22 (.branch 11 .close (.branch 10 (.branch 25 .close
    (.branch 28 .close (.branch 26 (.branch 20 .close (.branch 15 (.branch 32 .close (.branch 29
    (.branch 16 .close (.branch 19 (.branch 27 .close .close) .close)) .close)) .close)) .close)))
    .close)) .close)) .close))))) (.branch 8 (.branch 21 .close (.branch 22 .close (.branch 9
    (.branch 12 .close (.branch 26 .close (.branch 27 .close (.branch 28 (.branch 10 .close (.branch
    19 .close (.branch 16 (.branch 29 .close (.branch 11 (.branch 23 .close (.branch 32 (.branch 15
    .close (.branch 20 (.branch 25 .close .close) .close)) .close)) .close)) .close))) .close))))
    (.branch 12 (.branch 24 .close (.branch 23 (.branch 11 .close (.branch 10 (.branch 25 .close
    (.branch 28 .close (.branch 26 (.branch 20 .close (.branch 15 (.branch 32 .close (.branch 29
    (.branch 16 .close (.branch 19 (.branch 27 .close .close) .close)) .close)) .close)) .close)))
    .close)) .close)) .close)))) .close))))) (.branch 4 (.branch 29 .close (.branch 32 .close
    (.branch 7 (.branch 8 .close (.branch 23 .close (.branch 24 .close (.branch 9 (.branch 12 .close
    (.branch 26 .close (.branch 27 .close (.branch 28 (.branch 10 .close (.branch 19 .close (.branch
    16 (.branch 30 .close (.branch 11 (.branch 22 .close (.branch 31 (.branch 15 .close (.branch 20
    (.branch 25 .close .close) .close)) .close)) .close)) .close))) .close)))) (.branch 12 (.branch
    21 .close (.branch 22 (.branch 11 .close (.branch 10 (.branch 25 .close (.branch 28 .close
    (.branch 26 (.branch 20 .close (.branch 15 (.branch 31 .close (.branch 30 (.branch 16 .close
    (.branch 19 (.branch 27 .close .close) .close)) .close)) .close)) .close))) .close)) .close))
    .close))))) (.branch 8 (.branch 21 .close (.branch 22 .close (.branch 9 (.branch 12 .close
    (.branch 26 .close (.branch 27 .close (.branch 28 (.branch 10 .close (.branch 19 .close (.branch
    16 (.branch 30 .close (.branch 11 (.branch 23 .close (.branch 31 (.branch 15 .close (.branch 20
    (.branch 25 .close .close) .close)) .close)) .close)) .close))) .close)))) (.branch 12 (.branch
    24 .close (.branch 23 (.branch 11 .close (.branch 10 (.branch 25 .close (.branch 28 .close
    (.branch 26 (.branch 20 .close (.branch 15 (.branch 31 .close (.branch 30 (.branch 16 .close
    (.branch 19 (.branch 27 .close .close) .close)) .close)) .close)) .close))) .close)) .close))
    .close)))) .close)))) .close))))))))) (.branch 2 (.branch 3 .close (.branch 4 .close (.branch 9
    .close (.branch 10 .close (.branch 11 .close (.branch 12 .close (.branch 5 (.branch 6 .close
    (.branch 26 .close (.branch 28 .close (.branch 7 (.branch 8 .close (.branch 23 .close (.branch
    24 .close (.branch 13 (.branch 18 .close (.branch 30 .close (.branch 32 .close (.branch 31
    (.branch 14 .close (.branch 15 .close (.branch 20 (.branch 25 .close (.branch 17 (.branch 22
    .close (.branch 29 (.branch 16 .close (.branch 19 (.branch 27 .close .close) .close)) .close))
    .close)) .close))) .close)))) (.branch 18 (.branch 21 .close (.branch 22 (.branch 17 .close
    (.branch 14 (.branch 29 .close (.branch 31 .close (.branch 30 (.branch 16 .close (.branch 19
    (.branch 27 .close (.branch 32 (.branch 15 .close (.branch 20 (.branch 25 .close .close)
    .close)) .close)) .close)) .close))) .close)) .close)) .close))))) (.branch 8 (.branch 21 .close
    (.branch 22 .close (.branch 13 (.branch 18 .close (.branch 30 .close (.branch 32 .close (.branch
    31 (.branch 14 .close (.branch 15 .close (.branch 20 (.branch 25 .close (.branch 17 (.branch 24
    .close (.branch 29 (.branch 16 .close (.branch 19 (.branch 27 .close .close) .close)) .close))
    .close)) .close))) .close)))) (.branch 18 (.branch 23 .close (.branch 24 (.branch 17 .close
    (.branch 14 (.branch 29 .close (.branch 31 .close (.branch 30 (.branch 16 .close (.branch 19
    (.branch 27 .close (.branch 32 (.branch 15 .close (.branch 20 (.branch 25 .close .close)
    .close)) .close)) .close)) .close))) .close)) .close)) .close)))) .close))))) (.branch 6
    (.branch 25 .close (.branch 27 .close (.branch 7 (.branch 8 .close (.branch 23 .close (.branch
    24 .close (.branch 13 (.branch 18 .close (.branch 30 .close (.branch 32 .close (.branch 31
    (.branch 14 .close (.branch 15 .close (.branch 20 (.branch 26 .close (.branch 17 (.branch 22
    .close (.branch 29 (.branch 16 .close (.branch 19 (.branch 28 .close .close) .close)) .close))
    .close)) .close))) .close)))) (.branch 18 (.branch 21 .close (.branch 22 (.branch 17 .close
    (.branch 14 (.branch 29 .close (.branch 31 .close (.branch 30 (.branch 16 .close (.branch 19
    (.branch 28 .close (.branch 32 (.branch 15 .close (.branch 20 (.branch 26 .close .close)
    .close)) .close)) .close)) .close))) .close)) .close)) .close))))) (.branch 8 (.branch 21 .close
    (.branch 22 .close (.branch 13 (.branch 18 .close (.branch 30 .close (.branch 32 .close (.branch
    31 (.branch 14 .close (.branch 15 .close (.branch 20 (.branch 26 .close (.branch 17 (.branch 24
    .close (.branch 29 (.branch 16 .close (.branch 19 (.branch 28 .close .close) .close)) .close))
    .close)) .close))) .close)))) (.branch 18 (.branch 23 .close (.branch 24 (.branch 17 .close
    (.branch 14 (.branch 29 .close (.branch 31 .close (.branch 30 (.branch 16 .close (.branch 19
    (.branch 28 .close (.branch 32 (.branch 15 .close (.branch 20 (.branch 26 .close .close)
    .close)) .close)) .close)) .close))) .close)) .close)) .close)))) .close)))) .close))))))))
    .close)))
-- END GENERATED

/-- The `n`-th ray. -/
def ray (n : ℕ) : Fin 3 → ℤ × ℤ := rays.getD n (fun _ => (0, 0))

/-- The inner product of two rays, as `(a, b)` meaning `a + b √2`. -/
def ipZ (x y : Fin 3 → ℤ × ℤ) : ℤ × ℤ :=
  ((x 0).1 * (y 0).1 + 2 * (x 0).2 * (y 0).2 + (x 1).1 * (y 1).1 + 2 * (x 1).2 * (y 1).2 +
      (x 2).1 * (y 2).1 + 2 * (x 2).2 * (y 2).2,
    (x 0).1 * (y 0).2 + (x 0).2 * (y 0).1 + (x 1).1 * (y 1).2 + (x 1).2 * (y 1).1 +
      (x 2).1 * (y 2).2 + (x 2).2 * (y 2).1)

theorem rays_length : rays.length = 33 := by decide

/-- Every listed pair is orthogonal. -/
theorem pair_orth : ∀ p ∈ sys.pairs, ipZ (ray p.1) (ray p.2) = (0, 0) := by decide

/-- Every listed triad is pairwise orthogonal. -/
theorem triad_orth : ∀ t ∈ sys.triads, ipZ (ray t.1) (ray t.2.1) = (0, 0) ∧
    ipZ (ray t.1) (ray t.2.2) = (0, 0) ∧ ipZ (ray t.2.1) (ray t.2.2) = (0, 0) := by decide

/-- Each ray has squared length a positive integer: `ipZ r r = (m, 0)` with `0 < m`. -/
theorem self_pos : ∀ n < 33, (ipZ (ray n) (ray n)).2 = 0 ∧ 0 < (ipZ (ray n) (ray n)).1 := by
  decide

/-- **No colouring of Peres's rays**, checked by the kernel. -/
theorem check_ok : refutes sys [] cert = true := by decide

theorem pair_lt : ∀ p ∈ sys.pairs, p.1 < 33 ∧ p.2 < 33 := by decide

theorem triad_lt : ∀ t ∈ sys.triads, t.1 < 33 ∧ t.2.1 < 33 ∧ t.2.2 < 33 := by decide

/-- The concrete system has no coloring. -/
theorem no_coloring : ¬ ∃ c, Colours sys c :=
  no_colouring_of_refutes sys cert check_ok

/--
info: 'Ex.FreeWillTheorem.Peres.rays_length'
depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms rays_length

/--
info: 'Ex.FreeWillTheorem.Peres.pair_orth'
depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms pair_orth

/--
info: 'Ex.FreeWillTheorem.Peres.triad_orth'
depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms triad_orth

/--
info: 'Ex.FreeWillTheorem.Peres.self_pos'
depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms self_pos

/--
info: 'Ex.FreeWillTheorem.Peres.check_ok'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms check_ok

/--
info: 'Ex.FreeWillTheorem.Peres.no_coloring'
depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_coloring

end Ex.FreeWillTheorem.Peres
