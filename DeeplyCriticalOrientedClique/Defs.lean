/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Definitions for `DeeplyCriticalOrientedClique`

Verbatim copy of the domain definitions in `Challenge.lean`.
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

/-- `(Fin n, A)` is an absolute oriented clique if its oriented chromatic number equals `n`,
i.e. it admits no oriented `k`-coloring for any `k < n`. -/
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

end DeeplyCriticalOrientedClique
