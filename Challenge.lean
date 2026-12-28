/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Palomar Challenge: Disproof of arXiv:2103.17140v1 Conjecture 4 (Even-Order Deeply Critical Oriented Cliques)

Self-contained zero-Mathlib Lean 4 specification matching `DeeplyCriticalOrientedClique/Defs.lean`
and matched by `Solution.lean` via `comparator.json`.

Source: Christopher Duffy, Pavan P D, R. B. Sandeep, and Sagnik Sen, *On Deeply Critical Oriented Cliques*,
arXiv:2103.17140v1 (2021), Section 1 and Conjecture 4.
-/

@[expose] public section

namespace DeeplyCriticalOrientedClique

/-- Evenness of a natural number (`∃ m, n = m + m`, definitionally identical to Mathlib `Even`). -/
def IsEven (n : Nat) : Prop :=
  ∃ m : Nat, n = m + m

/-- An irreflexive, anti-symmetric directed graph on `Fin n`. -/
def IsOrientedGraph {n : Nat} (A : Fin n → Fin n → Prop) : Prop :=
  (∀ x, ¬ A x x) ∧ (∀ x y, A x y → ¬ A y x)

/-- An oriented `k`-coloring of `(Fin n, A)`: adjacent vertices receive distinct colors,
and no two arcs induce opposite orientations between the same pair of color classes. -/
def IsOrientedColoring {n : Nat} (A : Fin n → Fin n → Prop) (k : Nat)
    (φ : Fin n → Fin k) : Prop :=
  (∀ x y, A x y → φ x ≠ φ y) ∧
  (∀ x y u v, A x y → A u v → φ x = φ v → φ y ≠ φ u)

/-- This predicate excludes oriented `k`-colorings for `k < n`. For an oriented graph
this is equivalent to having oriented chromatic number `n`. -/
def IsAbsoluteOrientedClique {n : Nat} (A : Fin n → Fin n → Prop) : Prop :=
  ∀ k, k < n → ¬ ∃ φ : Fin n → Fin k, IsOrientedColoring A k φ

/-- Deleting the single arc `(a, b)` from `A`. -/
def deleteArc {n : Nat} (A : Fin n → Fin n → Prop) (a b : Fin n) :
    Fin n → Fin n → Prop :=
  fun x y => A x y ∧ ¬ (x = a ∧ y = b)

/-- A deeply critical oriented clique: an oriented graph on `n` vertices that is an absolute
oriented clique (`χ_o(G) = n`) and whose oriented chromatic number drops by 2 upon deleting
any single arc (`χ_o(G - ab) = n - 2`; since deleting one arc can lower `χ_o` by at most 2,
admitting an oriented `(n - 2)`-coloring of `G - ab` is equivalent to `χ_o(G - ab) = n - 2`). -/
def IsDeeplyCriticalOrientedClique {n : Nat} (A : Fin n → Fin n → Prop) : Prop :=
  IsOrientedGraph A ∧
  IsAbsoluteOrientedClique A ∧
  (∀ a b, A a b → ∃ φ : Fin n → Fin (n - 2), IsOrientedColoring (deleteArc A a b) (n - 2) φ)

/-- The dicyclic Cayley digraph `G_k = Cay(Dic_{2k+1}, {r, r^2, ..., r^k, s})` of even order
`8 * k + 4`, with `M = 4 * k + 2` and `m = 2 * k + 1`: vertices `0, ..., M - 1` encode `r^i`
and vertices `M, ..., 2M - 1` encode `r^i s`. -/
def dicClique (k : Nat) (x y : Fin (8 * k + 4)) : Prop :=
  let M := 4 * k + 2
  let m := 2 * k + 1
  (x.val < M ∧ y.val < M ∧ ∃ t : Nat, 1 ≤ t ∧ t ≤ k ∧ y.val = (x.val + t) % M) ∨
  (x.val < M ∧ y.val = x.val + M) ∨
  (M ≤ x.val ∧ y.val < M ∧ y.val = (x.val + m) % M) ∨
  (M ≤ x.val ∧ M ≤ y.val ∧ ∃ t : Nat, 1 ≤ t ∧ t ≤ k ∧ x.val % M = (y.val + t) % M)

/-- The explicit 12-vertex counterexample digraph `dc12` (`u_i = i`, `v_i = 6 + i` for `i ∈ Z/6`,
with arcs `u_i → u_{i+1}`, `u_i → v_i`, `v_i → u_{i+3}`, and `v_{i+1} → v_i`). -/
def dc12 (x y : Fin 12) : Prop :=
  (x.val < 6 ∧ y.val < 6 ∧ y.val = (x.val + 1) % 6) ∨
  (x.val < 6 ∧ y.val = x.val + 6) ∨
  (6 ≤ x.val ∧ y.val < 6 ∧ y.val = (x.val + 3) % 6) ∨
  (6 ≤ x.val ∧ 6 ≤ y.val ∧ x.val % 6 = (y.val + 1) % 6)

/-- Conjecture 4 of Duffy, Pavan, Sandeep, and Sen (arXiv:2103.17140v1) is false:
not every even order `n ≥ 2` forbids deeply critical oriented cliques. -/
theorem not_no_even_deeply_critical_oriented_clique :
    ¬ (∀ (n : Nat), 2 ≤ n → IsEven n → ∀ (A : Fin n → Fin n → Prop),
      ¬ IsDeeplyCriticalOrientedClique A) := by
  sorry

/-- The explicit 12-vertex oriented graph `dc12` is a deeply critical oriented clique of even order 12. -/
theorem dc12_deeply_critical : IsDeeplyCriticalOrientedClique dc12 := by
  sorry

/-- Infinite even-order counterexample family: for every `k ≥ 1`, `dicClique k` is a deeply
critical oriented clique of even order `8 * k + 4` (`12, 20, 28, 36, ...`). -/
theorem dicClique_deeply_critical (k : Nat) (hk : 1 ≤ k) :
    IsDeeplyCriticalOrientedClique (dicClique k) := by
  sorry

/-- Vertex-for-vertex identification: `dc12` coincides with `dicClique 1`. -/
theorem dc12_iff_dicClique_one (x y : Fin 12) : dc12 x y ↔ dicClique 1 x y := by
  sorry

end DeeplyCriticalOrientedClique
