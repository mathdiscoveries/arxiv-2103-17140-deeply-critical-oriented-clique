/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DeeplyCriticalOrientedClique.Defs

/-!
# Pure-Kernel Disproof of arXiv:2103.17140v1 Conjecture 4

Zero-Mathlib Lean 4 proofs of all four compared theorems:
1. `dicClique_deeply_critical`: for every `k ≥ 1`, the dicyclic Cayley digraph
   `G_k = Cay(Dic_{2k+1}, {r, r^2, ..., r^k, s})` of even order `8 * k + 4` is a
   deeply critical oriented clique.
2. `dc12_iff_dicClique_one`: vertex-for-vertex identification `dc12 ↔ dicClique 1`.
3. `dc12_deeply_critical`: `dc12` is a deeply critical oriented clique of even order 12.
4. `not_no_even_deeply_critical_oriented_clique`: Conjecture 4 of Duffy, Pavan,
   Sandeep, and Sen (arXiv:2103.17140v1) is false.

Also exposes four public supporting lemmas (`orientedColoring_lift_deleteArc`,
`deleteArc_not_colorable_below`, `absolute_of_twoDipath`, `coloring_of_witness`).
-/

@[expose] public section

namespace DeeplyCriticalOrientedClique

/-! ### Finite Pigeonhole and Local-Witness `(n - 2)`-Coloring Compression -/

/-- Finite pigeonhole principle on `Fin` without Mathlib or `Classical.choice`. -/
private theorem exists_eq_of_lt : ∀ {n k : Nat} (f : Fin n → Fin k), k < n →
    ∃ x y : Fin n, x ≠ y ∧ f x = f y
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, f, _ => absurd (f ⟨0, Nat.zero_lt_succ _⟩).isLt (Nat.not_lt_zero _)
  | n + 1, k + 1, f, h => by
    cases hdec : (inferInstance : Decidable (∃ i : Fin n, f i.succ = f 0)) with
    | isTrue hex =>
      obtain ⟨i, hi⟩ := hex
      exact ⟨i.succ, 0, Fin.succ_ne_zero i, hi⟩
    | isFalse hno =>
      let c := (f 0).val
      let g : Fin n → Fin k := fun i =>
        if hlt : (f i.succ).val < c then
          ⟨(f i.succ).val, by have := (f 0).isLt; omega⟩
        else
          ⟨(f i.succ).val - 1, by
            have hne : (f i.succ).val ≠ c := fun hv => hno ⟨i, Fin.ext hv⟩
            have := (f i.succ).isLt
            omega⟩
      obtain ⟨x, y, hxy, hg⟩ := exists_eq_of_lt g (Nat.lt_of_succ_lt_succ h)
      refine ⟨x.succ, y.succ, fun hEq => hxy (Fin.succ_inj.mp hEq), ?_⟩
      apply Fin.ext
      have hxne : (f x.succ).val ≠ c := fun hv => hno ⟨x, Fin.ext hv⟩
      have hyne : (f y.succ).val ≠ c := fun hv => hno ⟨y, Fin.ext hv⟩
      have hgv : (g x).val = (g y).val := congrArg Fin.val hg
      by_cases hx : (f x.succ).val < c <;> by_cases hy : (f y.succ).val < c <;>
        simp [g, hx, hy] at hgv <;> omega

/-- An oriented graph where every pair of distinct vertices is adjacent or joined by a
2-dipath is an absolute oriented clique. -/
theorem absolute_of_twoDipath {n : Nat} (A : Fin n → Fin n → Prop)
    (h2d : ∀ p q : Fin n, p ≠ q →
      A p q ∨ A q p ∨ ∃ c : Fin n, (A p c ∧ A c q) ∨ (A q c ∧ A c p)) :
    IsAbsoluteOrientedClique A := by
  intro k hk ⟨φ, h1, h2⟩
  obtain ⟨p, q, hne, hpq⟩ := exists_eq_of_lt φ hk
  rcases h2d p q hne with h | h | ⟨c, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
  · exact h1 p q h hpq
  · exact h1 q p h hpq.symm
  · exact h2 p c c q ha hb hpq rfl
  · exact h2 q c c p ha hb hpq.symm rfl

/-- Injectively compress `Fin n \ {x, y}` into `Fin (n - 2)` without Mathlib or `Classical.choice`. -/
private def compressTwo {n : Nat} (x y : Fin n) (_hxy : x ≠ y) (v : Fin n)
    (hvx : v ≠ x) (hvy : v ≠ y) : Fin (n - 2) :=
  let lo := min x.val y.val
  let hi := max x.val y.val
  if h1 : v.val < lo then
    ⟨v.val, by have := x.isLt; have := y.isLt; omega⟩
  else if h2 : v.val < hi then
    ⟨v.val - 1, by
      have hne1 : v.val ≠ x.val := fun h => hvx (Fin.ext h)
      have hne2 : v.val ≠ y.val := fun h => hvy (Fin.ext h)
      have := x.isLt; have := y.isLt; omega⟩
  else
    ⟨v.val - 2, by
      have hne1 : v.val ≠ x.val := fun h => hvx (Fin.ext h)
      have hne2 : v.val ≠ y.val := fun h => hvy (Fin.ext h)
      have := v.isLt; have := x.isLt; have := y.isLt; omega⟩

private theorem compressTwo_inj {n : Nat} (x y : Fin n) (hxy : x ≠ y)
    {u v : Fin n} (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (heq : compressTwo x y hxy u hux huy = compressTwo x y hxy v hvx hvy) : u = v := by
  have hu1 : u.val ≠ x.val := fun h => hux (Fin.ext h)
  have hu2 : u.val ≠ y.val := fun h => huy (Fin.ext h)
  have hv1 : v.val ≠ x.val := fun h => hvx (Fin.ext h)
  have hv2 : v.val ≠ y.val := fun h => hvy (Fin.ext h)
  have hxyv : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hval := congrArg Fin.val heq
  unfold compressTwo at hval
  apply Fin.ext
  by_cases h1 : u.val < min x.val y.val <;> by_cases h2 : u.val < max x.val y.val <;>
    by_cases h3 : v.val < min x.val y.val <;> by_cases h4 : v.val < max x.val y.val <;>
    simp [h1, h2, h3, h4] at hval <;> omega

/-- Local deletion witnesses `(x, y)` for arc `a → b` yield an oriented `(n - 2)`-coloring
of `A - ab` by merging `x` into `a` and `y` into `b`. -/
theorem coloring_of_witness {n : Nat} (A : Fin n → Fin n → Prop)
    (hA : IsOrientedGraph A) {a b x y : Fin n} (hab : A a b)
    (hbx : A b x) (hnax : ¬ A a x) (hnxa : ¬ A x a)
    (huniq : ∀ c, A a c → A c x → c = b) (hin : ∀ c, ¬ (A x c ∧ A c a))
    (hya : A y a) (hnyb : ¬ A y b) (hnby : ¬ A b y)
    (huniq2 : ∀ c, A y c → A c b → c = a) (hin2 : ∀ c, ¬ (A b c ∧ A c y))
    (hnxy : ¬ A x y) :
    ∃ φ : Fin n → Fin (n - 2), IsOrientedColoring (deleteArc A a b) (n - 2) φ := by
  have hA1 := hA.1
  have hA2 := hA.2
  have hne : a ≠ b := fun h => hA1 _ (h ▸ hab)
  have hax : a ≠ x := fun h => hA2 _ _ hab (h ▸ hbx)
  have hbx' : b ≠ x := fun h => hA1 _ (h ▸ hbx)
  have hay : a ≠ y := fun h => hA1 _ (h ▸ hya)
  have hby : b ≠ y := fun h => hA2 _ _ hab (h ▸ hya)
  have hxy : x ≠ y := fun h => hnxa (h ▸ hya)
  let gv : Fin n → Fin n := fun v => if v = x then a else if v = y then b else v
  have hyx : y ≠ x := hxy.symm
  have hgx : ∀ v, gv v ≠ x := fun v => by
    dsimp [gv]; by_cases h1 : v = x
    · simp [h1, hax]
    · by_cases h2 : v = y <;> simp [h1, h2, hyx, hbx']
  have hgy : ∀ v, gv v ≠ y := fun v => by
    dsimp [gv]; by_cases h1 : v = x
    · simp [h1, hay]
    · by_cases h2 : v = y <;> simp [h1, h2, hyx, hby]
  let φ : Fin n → Fin (n - 2) := fun v => compressTwo x y hxy (gv v) (hgx v) (hgy v)
  have hφ : ∀ u v, φ u = φ v → gv u = gv v := fun u v h =>
    compressTwo_inj x y hxy (hgx u) (hgy u) (hgx v) (hgy v) h
  have key : ∀ u v, gv u = gv v → u = v ∨ (u = x ∧ v = a) ∨ (u = a ∧ v = x) ∨
      (u = y ∧ v = b) ∨ (u = b ∧ v = y) := by
    intro u v h
    dsimp [gv] at h
    by_cases hu : u = x
    · by_cases hv : v = x
      · exact Or.inl (hu.trans hv.symm)
      · by_cases hv' : v = y
        · simp [hu, hv', hyx] at h; exact absurd h hne
        · simp [hu, hv, hv'] at h; exact Or.inr (Or.inl ⟨hu, h.symm⟩)
    · by_cases hu' : u = y
      · by_cases hv : v = x
        · simp [hu', hv, hyx] at h; exact absurd h.symm hne
        · by_cases hv' : v = y
          · exact Or.inl (hu'.trans hv'.symm)
          · simp [hu', hv, hv', hyx] at h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu', h.symm⟩)))
      · by_cases hv : v = x
        · simp [hu, hu', hv] at h; exact Or.inr (Or.inr (Or.inl ⟨h, hv⟩))
        · by_cases hv' : v = y
          · simp [hu, hu', hv', hyx] at h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hv'⟩)))
          · simp [hu, hu', hv, hv'] at h; exact Or.inl h
  refine ⟨φ, ?_, ?_⟩
  · intro u v huv heq
    rcases key u v (hφ u v heq) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hA1 _ huv.1
    · exact hnxa huv.1
    · exact hnax huv.1
    · exact hnyb huv.1
    · exact hnby huv.1
  · intro p q r s hpq hrs h1 h2
    rcases key p s (hφ p s h1) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases key q r (hφ q r h2) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
      | exact hA1 _ hpq.1 | exact hA1 _ hrs.1 | exact hA2 _ _ hpq.1 hrs.1
      | exact hnax hpq.1 | exact hnax hrs.1 | exact hnxa hpq.1 | exact hnxa hrs.1
      | exact hnyb hpq.1 | exact hnyb hrs.1 | exact hnby hpq.1 | exact hnby hrs.1
      | exact hnxy hpq.1 | exact hnxy hrs.1
      | exact hA2 _ _ hbx hpq.1 | exact hA2 _ _ hbx hrs.1
      | exact hA2 _ _ hya hpq.1 | exact hA2 _ _ hya hrs.1
      | exact hA2 _ _ hab hpq.1 | exact hA2 _ _ hab hrs.1
      | exact hin _ ⟨hpq.1, hrs.1⟩ | exact hin _ ⟨hrs.1, hpq.1⟩
      | exact hin2 _ ⟨hpq.1, hrs.1⟩ | exact hin2 _ ⟨hrs.1, hpq.1⟩
      | exact hpq.2 ⟨rfl, rfl⟩ | exact hrs.2 ⟨rfl, rfl⟩
      | exact hrs.2 ⟨rfl, huniq _ hrs.1 hpq.1⟩ | exact hpq.2 ⟨rfl, huniq _ hpq.1 hrs.1⟩
      | exact hpq.2 ⟨huniq2 _ hrs.1 hpq.1, rfl⟩ | exact hrs.2 ⟨huniq2 _ hpq.1 hrs.1, rfl⟩

/-- Lifting an oriented `k`-coloring of `deleteArc A a b` to an oriented `(k + 2)`-coloring
of `A` by assigning fresh colors `k` and `k + 1` to `a` and `b`. -/
theorem orientedColoring_lift_deleteArc {n k : Nat} (A : Fin n → Fin n → Prop)
    (hA : IsOrientedGraph A) {a b : Fin n} (hab : A a b)
    (hcol : ∃ φ : Fin n → Fin k, IsOrientedColoring (deleteArc A a b) k φ) :
    ∃ ψ : Fin n → Fin (k + 2), IsOrientedColoring A (k + 2) ψ := by
  obtain ⟨φ, h1, h2⟩ := hcol
  have hab_ne : a ≠ b := fun h => hA.1 _ (h ▸ hab)
  have hba_ne : b ≠ a := hab_ne.symm
  let ψ : Fin n → Fin (k + 2) := fun v =>
    if v = a then ⟨k, by omega⟩
    else if v = b then ⟨k + 1, by omega⟩
    else ⟨(φ v).val, by have := (φ v).isLt; omega⟩
  have hψ_eq : ∀ u v, ψ u = ψ v →
      (u = a ∧ v = a) ∨ (u = b ∧ v = b) ∨
      (u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧ φ u = φ v) := by
    intro u v h
    have hv : (ψ u).val = (ψ v).val := congrArg Fin.val h
    have hφu : (φ u).val < k := (φ u).isLt
    have hφv : (φ v).val < k := (φ v).isLt
    by_cases hua : u = a
    · by_cases hva : v = a
      · exact Or.inl ⟨hua, hva⟩
      · by_cases hvb : v = b
        · simp [ψ, hba_ne, hua, hvb] at hv <;> omega
        · simp [ψ, hua, hva, hvb] at hv <;> omega
    · by_cases hub : u = b
      · by_cases hva : v = a
        · simp [ψ, hba_ne, hub, hva] at hv <;> omega
        · by_cases hvb : v = b
          · exact Or.inr (Or.inl ⟨hub, hvb⟩)
          · simp [ψ, hba_ne, hub, hva, hvb] at hv <;> omega
      · by_cases hva : v = a
        · simp [ψ, hua, hub, hva] at hv <;> omega
        · by_cases hvb : v = b
          · simp [ψ, hba_ne, hua, hub, hvb] at hv <;> omega
          · simp [ψ, hua, hub, hva, hvb] at hv
            exact Or.inr (Or.inr ⟨hua, hub, hva, hvb, Fin.ext hv⟩)
  refine ⟨ψ, ?_, ?_⟩
  · intro u v huv heq
    rcases hψ_eq u v heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hua, _, _, _, hφ⟩
    · exact hA.1 _ huv
    · exact hA.1 _ huv
    · exact h1 u v ⟨huv, fun ⟨h, _⟩ => hua h⟩ hφ
  · intro u v x y huv hxy h1eq h2eq
    rcases hψ_eq u y h1eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hua, _, _, hyb, hφ1⟩
    · rcases hψ_eq v x h2eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, hvb, hxa, _, hφ2⟩
      · exact hA.1 _ huv
      · exact hA.2 _ _ hab hxy
      · exact h2 _ _ _ _ ⟨huv, fun ⟨_, hb⟩ => hvb hb⟩ ⟨hxy, fun ⟨ha, _⟩ => hxa ha⟩ rfl hφ2
    · rcases hψ_eq v x h2eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hxa, _, hφ2⟩
      · exact hA.2 _ _ hab huv
      · exact hA.1 _ huv
      · exact h2 _ _ _ _ ⟨huv, fun ⟨ha, _⟩ => hba_ne ha⟩ ⟨hxy, fun ⟨ha, _⟩ => hxa ha⟩ rfl hφ2
    · rcases hψ_eq v x h2eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hxa, _, hφ2⟩
      · exact h2 _ _ _ _ ⟨huv, fun ⟨ha, _⟩ => hua ha⟩ ⟨hxy, fun ⟨_, hb⟩ => hyb hb⟩ hφ1 rfl
      · exact h2 _ _ _ _ ⟨huv, fun ⟨ha, _⟩ => hua ha⟩ ⟨hxy, fun ⟨ha, _⟩ => hba_ne ha⟩ hφ1 rfl
      · exact h2 _ _ _ _ ⟨huv, fun ⟨ha, _⟩ => hua ha⟩ ⟨hxy, fun ⟨ha, _⟩ => hxa ha⟩ hφ1 hφ2

/-- Deleting an arc from an absolute oriented clique on `n` vertices leaves oriented chromatic
number at least `n - 2`: `deleteArc A a b` admits no oriented `k`-coloring for `k < n - 2`. -/
theorem deleteArc_not_colorable_below {n : Nat} (A : Fin n → Fin n → Prop)
    (hA : IsOrientedGraph A) (habs : IsAbsoluteOrientedClique A)
    {a b : Fin n} (hab : A a b) :
    ∀ k, k < n - 2 → ¬ ∃ φ : Fin n → Fin k, IsOrientedColoring (deleteArc A a b) k φ := by
  intro k hk hcol
  exact habs (k + 2) (by omega) (orientedColoring_lift_deleteArc A hA hab hcol)

/-! ### Dicyclic Group `Dic_{2k+1}` Arithmetic and Cayley Automorphism -/

private def addMod (M a b : Nat) : Nat :=
  if a + b < M then a + b else a + b - M

private def subMod (M a b : Nat) : Nat :=
  if b ≤ a then a - b else a + M - b

private theorem addMod_lt {M a b : Nat} (ha : a < M) (hb : b < M) : addMod M a b < M := by
  unfold addMod; split <;> omega

private theorem subMod_lt {M a b : Nat} (ha : a < M) (hb : b < M) : subMod M a b < M := by
  unfold subMod; split <;> omega

private theorem addMod_eq_mod {M a b : Nat} (ha : a < M) (hb : b < M) :
    addMod M a b = (a + b) % M := by
  unfold addMod
  split
  · next h => exact (Nat.mod_eq_of_lt h).symm
  · next h =>
    have hlt : a + b - M < M := by omega
    have hEq : a + b = (a + b - M) + M := by omega
    have hmod : (a + b) % M = a + b - M :=
      calc (a + b) % M = ((a + b - M) + M) % M := congrArg (· % M) hEq
        _ = (a + b - M) % M := Nat.add_mod_right _ _
        _ = a + b - M := Nat.mod_eq_of_lt hlt
    exact hmod.symm

private theorem mod_add_M_eq {M a : Nat} (ha : a < M) : (M + a) % M = a := by
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt ha]

private theorem addMod_comm {M a b : Nat} : addMod M a b = addMod M b a := by
  unfold addMod; split <;> split <;> omega

private theorem addMod_assoc {M a b c : Nat} (ha : a < M) (hb : b < M) (hc : c < M) :
    addMod M (addMod M a b) c = addMod M a (addMod M b c) := by
  unfold addMod; split <;> split <;> split <;> split <;> omega

private theorem subMod_addMod {M a b c : Nat} (ha : a < M) (hb : b < M) (hc : c < M) :
    subMod M (subMod M a b) c = subMod M a (addMod M b c) := by
  unfold subMod addMod; split <;> split <;> split <;> split <;> omega

private theorem subMod_addMod_left {M a b c : Nat} (ha : a < M) (hb : b < M) (hc : c < M) :
    subMod M (addMod M a b) c = addMod M a (subMod M b c) := by
  unfold subMod addMod; split <;> split <;> split <;> split <;> omega

private theorem subMod_subMod {M a b c : Nat} (ha : a < M) (hb : b < M) (hc : c < M) :
    subMod M a (subMod M b c) = addMod M (subMod M a b) c := by
  unfold subMod addMod; split <;> split <;> split <;> split <;> omega

private theorem subMod_half_eq_addMod (k a : Nat) (ha : a < 4 * k + 2) :
    subMod (4 * k + 2) a (2 * k + 1) = addMod (4 * k + 2) a (2 * k + 1) := by
  unfold subMod addMod; split <;> split <;> omega

private theorem addMod_zero_right {M a : Nat} (ha : a < M) : addMod M a 0 = a := by
  unfold addMod; split <;> omega

private theorem subMod_zero_right {M a : Nat} : subMod M a 0 = a := by
  unfold subMod; split <;> omega

/-- Element of `Dic_{2k+1}` encoded as `(flag, idx)` with `false` = `r^idx` and `true` = `r^idx s`. -/
private abbrev DicElem (k : Nat) := Bool × Fin (4 * k + 2)

private def toDic (k : Nat) (x : Fin (8 * k + 4)) : DicElem k :=
  if h : x.val < 4 * k + 2 then
    (false, ⟨x.val, h⟩)
  else
    (true, ⟨x.val - (4 * k + 2), by have := x.isLt; omega⟩)

private def ofDic (k : Nat) (u : DicElem k) : Fin (8 * k + 4) :=
  match u with
  | (false, i) => ⟨i.val, by have := i.isLt; omega⟩
  | (true, i) => ⟨4 * k + 2 + i.val, by have := i.isLt; omega⟩

private theorem ofDic_toDic (k : Nat) (x : Fin (8 * k + 4)) : ofDic k (toDic k x) = x := by
  unfold toDic
  by_cases h : x.val < 4 * k + 2
  · simp [h, ofDic]
  · simp only [h, dite_false, ofDic]
    apply Fin.ext; dsimp; omega

private theorem toDic_ofDic (k : Nat) (u : DicElem k) : toDic k (ofDic k u) = u := by
  rcases u with ⟨b, i⟩
  cases b <;> unfold toDic ofDic
  · simp [i.isLt]
  · have hnot : ¬ (4 * k + 2 + i.val < 4 * k + 2) := by omega
    simp [hnot]

/-- Adjacency of `dicClique k` transported to `DicElem k`. -/
private def dicAdj (k : Nat) (u v : DicElem k) : Prop :=
  let M := 4 * k + 2
  let m := 2 * k + 1
  match u, v with
  | (false, i), (false, j) => ∃ t : Nat, 1 ≤ t ∧ t ≤ k ∧ j.val = addMod M i.val t
  | (false, i), (true, j) => j.val = i.val
  | (true, i), (false, j) => j.val = addMod M i.val m
  | (true, i), (true, j) => ∃ t : Nat, 1 ≤ t ∧ t ≤ k ∧ i.val = addMod M j.val t

private theorem dicClique_iff_dicAdj (k : Nat) (x y : Fin (8 * k + 4)) :
    dicClique k x y ↔ dicAdj k (toDic k x) (toDic k y) := by
  have hxlt := x.isLt
  have hylt := y.isLt
  by_cases hx : x.val < 4 * k + 2 <;> by_cases hy : y.val < 4 * k + 2
  · simp only [toDic, hx, hy, dite_true, dicAdj]
    unfold dicClique
    constructor
    · rintro (⟨_, _, t, ht1, ht2, heq⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact ⟨t, ht1, ht2, heq.trans (addMod_eq_mod hx (by omega)).symm⟩
      · omega
      · omega
      · omega
    · rintro ⟨t, ht1, ht2, heq⟩
      exact Or.inl ⟨hx, hy, t, ht1, ht2, heq.trans (addMod_eq_mod hx (by omega))⟩
  · simp only [toDic, hx, hy, dite_true, dite_false, dicAdj]
    unfold dicClique
    constructor
    · rintro (⟨_, h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
    · intro h; exact Or.inr (Or.inl ⟨hx, by omega⟩)
  · simp only [toDic, hx, hy, dite_true, dite_false, dicAdj]
    unfold dicClique
    have hx' : x.val - (4 * k + 2) < 4 * k + 2 := by omega
    have hmod : (x.val + (2 * k + 1)) % (4 * k + 2) =
        addMod (4 * k + 2) (x.val - (4 * k + 2)) (2 * k + 1) := by
      have hsplit : x.val + (2 * k + 1) = (4 * k + 2) + (x.val - (4 * k + 2) + (2 * k + 1)) := by omega
      rw [hsplit, Nat.add_mod_left, ← addMod_eq_mod hx' (by omega)]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, heq⟩ | ⟨_, h, _⟩)
      · omega
      · omega
      · exact heq.trans hmod
      · omega
    · intro heq
      exact Or.inr (Or.inr (Or.inl ⟨by omega, hy, heq.trans hmod.symm⟩))
  · simp only [toDic, hx, hy, dite_false, dicAdj]
    unfold dicClique
    have hx' : x.val - (4 * k + 2) < 4 * k + 2 := by omega
    have hy' : y.val - (4 * k + 2) < 4 * k + 2 := by omega
    have hxmod : x.val % (4 * k + 2) = x.val - (4 * k + 2) := by
      have hsplit : x.val = (4 * k + 2) + (x.val - (4 * k + 2)) := by omega
      have : ((4 * k + 2) + (x.val - (4 * k + 2))) % (4 * k + 2) = x.val - (4 * k + 2) :=
        mod_add_M_eq hx'
      rw [← hsplit] at this; exact this
    have hymod : ∀ t : Nat, t ≤ k → (y.val + t) % (4 * k + 2) =
        addMod (4 * k + 2) (y.val - (4 * k + 2)) t := by
      intro t ht
      have hsplit : y.val + t = (4 * k + 2) + (y.val - (4 * k + 2) + t) := by omega
      rw [hsplit, Nat.add_mod_left, ← addMod_eq_mod hy' (by omega)]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, t, ht1, ht2, heq⟩)
      · omega
      · omega
      · omega
      · rw [hxmod, hymod t ht2] at heq
        exact ⟨t, ht1, ht2, heq⟩
    · rintro ⟨t, ht1, ht2, heq⟩
      refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, t, ht1, ht2, ?_⟩))
      rw [hxmod, hymod t ht2]
      exact heq

/-- Group multiplication in `Dic_{2k+1}`. -/
private def dicMul (k : Nat) (a b : DicElem k) : DicElem k :=
  let M := 4 * k + 2
  let m := 2 * k + 1
  match a, b with
  | (false, i), (false, j) => (false, ⟨addMod M i.val j.val, addMod_lt i.isLt j.isLt⟩)
  | (false, i), (true, j)  => (true,  ⟨addMod M i.val j.val, addMod_lt i.isLt j.isLt⟩)
  | (true, i),  (false, j) => (true,  ⟨subMod M i.val j.val, subMod_lt i.isLt j.isLt⟩)
  | (true, i),  (true, j)  =>
      (false, ⟨addMod M (subMod M i.val j.val) m, addMod_lt (subMod_lt i.isLt j.isLt) (by omega)⟩)

/-- Group inverse in `Dic_{2k+1}`. -/
private def dicInv (k : Nat) (a : DicElem k) : DicElem k :=
  let M := 4 * k + 2
  let m := 2 * k + 1
  match a with
  | (false, i) => (false, ⟨subMod M 0 i.val, subMod_lt (by omega) i.isLt⟩)
  | (true, i)  => (true,  ⟨addMod M i.val m, addMod_lt i.isLt (by omega)⟩)

private def dicOne (k : Nat) : DicElem k :=
  (false, ⟨0, by omega⟩)

private theorem dicMul_one_left (k : Nat) (u : DicElem k) :
    dicMul k (dicOne k) u = u := by
  rcases u with ⟨b, i⟩
  cases b <;> simp only [dicMul, dicOne, Prod.mk.injEq, true_and] <;>
    apply Fin.ext <;> dsimp [addMod] <;> split <;> omega

private theorem dicMul_inv_left (k : Nat) (a : DicElem k) :
    dicMul k (dicInv k a) a = dicOne k := by
  rcases a with ⟨b, i⟩
  have hi := i.isLt
  cases b <;> simp only [dicMul, dicInv, dicOne, Prod.mk.injEq, true_and] <;>
    apply Fin.ext <;> dsimp [addMod, subMod] <;>
    (repeat' split) <;> omega

private theorem dicMul_inv_right (k : Nat) (a : DicElem k) :
    dicMul k a (dicInv k a) = dicOne k := by
  rcases a with ⟨b, i⟩
  have hi := i.isLt
  cases b <;> simp only [dicMul, dicInv, dicOne, Prod.mk.injEq, true_and] <;>
    apply Fin.ext <;> dsimp [addMod, subMod] <;>
    (repeat' split) <;> omega

private theorem dicMul_assoc (k : Nat) (a b c : DicElem k) :
    dicMul k (dicMul k a b) c = dicMul k a (dicMul k b c) := by
  rcases a with ⟨ba, ia⟩
  rcases b with ⟨bb, ib⟩
  rcases c with ⟨bc, ic⟩
  have hia := ia.isLt; have hib := ib.isLt; have hic := ic.isLt
  have hm : 2 * k + 1 < 4 * k + 2 := by omega
  cases ba <;> cases bb <;> cases bc <;>
    simp only [dicMul, Prod.mk.injEq, true_and] <;>
    apply Fin.ext <;> dsimp
  · exact addMod_assoc hia hib hic
  · exact addMod_assoc hia hib hic
  · exact subMod_addMod_left hia hib hic
  · rw [subMod_addMod_left hia hib hic, addMod_assoc hia (subMod_lt hib hic) hm]
  · exact subMod_addMod hia hib hic
  · rw [subMod_addMod hia hib hic]
  · rw [subMod_subMod hia hib hic, addMod_assoc (subMod_lt hia hib) hm hic,
      addMod_comm (a := 2 * k + 1), ← addMod_assoc (subMod_lt hia hib) hic hm]
  · rw [← subMod_addMod hia (subMod_lt hib hic) hm, subMod_subMod hia hib hic]
    have hsb := addMod_lt (subMod_lt hia hib) hic
    rw [subMod_half_eq_addMod k _ hsb, addMod_assoc (subMod_lt hia hib) hm hic,
      addMod_comm (a := 2 * k + 1), ← addMod_assoc (subMod_lt hia hib) hic hm]

private theorem dicMul_left_cancel {k : Nat} (a u v : DicElem k)
    (h : dicMul k a u = dicMul k a v) : u = v := by
  have h1 := congrArg (dicMul k (dicInv k a)) h
  rw [← dicMul_assoc, ← dicMul_assoc, dicMul_inv_left, dicMul_one_left, dicMul_one_left] at h1
  exact h1

/-- Right-Cayley characterization of `dicAdj k` with generating set `{r^1, ..., r^k, s}`. -/
private theorem dicAdj_iff_mul_gen (k : Nat) (u v : DicElem k) :
    dicAdj k u v ↔
      (∃ t : Nat, 1 ≤ t ∧ ∃ (_ht2 : t ≤ k), v = dicMul k u (false, ⟨t, by omega⟩)) ∨
      v = dicMul k u (true, ⟨0, by omega⟩) := by
  rcases u with ⟨bu, iu⟩
  rcases v with ⟨bv, iv⟩
  have hiu := iu.isLt; have hiv := iv.isLt
  cases bu <;> cases bv
  · simp only [dicAdj, dicMul, Prod.mk.injEq, true_and, Bool.false_eq_true, false_and, or_false]
    constructor
    · rintro ⟨t, ht1, ht2, heq⟩
      exact ⟨t, ht1, ht2, Fin.ext heq⟩
    · rintro ⟨t, ht1, ht2, heq⟩
      exact ⟨t, ht1, ht2, congrArg Fin.val heq⟩
  · simp only [dicAdj, dicMul, Prod.mk.injEq, Bool.true_eq_false, false_and, and_false,
      exists_false, false_or, true_and]
    constructor
    · intro h; apply Fin.ext; dsimp; rw [addMod_zero_right hiu]; exact h
    · intro h; have hv := congrArg Fin.val h; dsimp at hv; rw [addMod_zero_right hiu] at hv; exact hv
  · simp only [dicAdj, dicMul, Prod.mk.injEq, Bool.false_eq_true, false_and, and_false,
      exists_false, false_or, true_and]
    constructor
    · intro h; apply Fin.ext; dsimp; rw [subMod_zero_right]; exact h
    · intro h; have hv := congrArg Fin.val h; dsimp at hv; rw [subMod_zero_right] at hv; exact hv
  · simp only [dicAdj, dicMul, Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, or_false]
    constructor
    · rintro ⟨t, ht1, ht2, heq⟩
      refine ⟨t, ht1, ht2, Fin.ext ?_⟩
      dsimp; unfold addMod at heq; unfold subMod
      split at heq <;> split <;> omega
    · rintro ⟨t, ht1, ht2, heq⟩
      refine ⟨t, ht1, ht2, ?_⟩
      have hv := congrArg Fin.val heq; dsimp at hv
      unfold subMod at hv; unfold addMod
      split at hv <;> split <;> omega

/-- Left multiplication in `Dic_{2k+1}` is an automorphism of `dicAdj k`. -/
private theorem dicAdj_mul_left (k : Nat) (a u v : DicElem k) :
    dicAdj k (dicMul k a u) (dicMul k a v) ↔ dicAdj k u v := by
  rw [dicAdj_iff_mul_gen, dicAdj_iff_mul_gen]
  constructor
  · rintro (⟨t, ht1, ht2, heq⟩ | heq)
    · rw [dicMul_assoc] at heq
      exact Or.inl ⟨t, ht1, ht2, dicMul_left_cancel a v _ heq⟩
    · rw [dicMul_assoc] at heq
      exact Or.inr (dicMul_left_cancel a v _ heq)
  · rintro (⟨t, ht1, ht2, heq⟩ | heq)
    · exact Or.inl ⟨t, ht1, ht2, by rw [dicMul_assoc, ← heq]⟩
    · exact Or.inr (by rw [dicMul_assoc, ← heq])

/-! ### Orientedness, 2-Dipath Clique, and Local Witnesses for `dicAdj k` (`k ≥ 1`) -/

private theorem dicAdj_oriented (k : Nat) :
    (∀ u, ¬ dicAdj k u u) ∧ (∀ u v, dicAdj k u v → ¬ dicAdj k v u) := by
  constructor
  · intro u h
    have h0 : dicAdj k (dicOne k) (dicOne k) := by
      have := (dicAdj_mul_left k (dicInv k u) u u).mpr h
      rwa [dicMul_inv_left] at this
    rcases h0 with ⟨t, ht1, ht2, heq⟩
    unfold addMod at heq; split at heq <;> omega
  · intro u v huv hvu
    let w := dicMul k (dicInv k u) v
    have h1 : dicAdj k (dicOne k) w := by
      have := (dicAdj_mul_left k (dicInv k u) u v).mpr huv
      rwa [dicMul_inv_left] at this
    have h2 : dicAdj k w (dicOne k) := by
      have := (dicAdj_mul_left k (dicInv k u) v u).mpr hvu
      rwa [dicMul_inv_left] at this
    rcases w with ⟨bw, iw⟩
    have hiw := iw.isLt
    cases bw
    · rcases h1 with ⟨t1, ht1a, ht1b, heq1⟩
      rcases h2 with ⟨t2, ht2a, ht2b, heq2⟩
      dsimp [dicOne, addMod] at heq1 heq2
      split at heq1 <;> split at heq2 <;> omega
    · dsimp [dicAdj, dicOne, addMod] at h1 h2
      split at h2 <;> omega

private theorem dicAdj_twoDipath_from_one (k : Nat) (hk : 1 ≤ k) (v : DicElem k)
    (hne : dicOne k ≠ v) :
    dicAdj k (dicOne k) v ∨ dicAdj k v (dicOne k) ∨
      ∃ c : DicElem k, (dicAdj k (dicOne k) c ∧ dicAdj k c v) ∨
        (dicAdj k v c ∧ dicAdj k c (dicOne k)) := by
  rcases v with ⟨bv, ⟨j, hj⟩⟩
  cases bv
  · have hjpos : 1 ≤ j := by
      cases j with
      | zero => exact absurd rfl hne
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    by_cases h1 : j ≤ k
    · exact Or.inl ⟨j, hjpos, h1, by dsimp [dicOne, addMod]; split <;> omega⟩
    · by_cases h2 : j ≤ 2 * k
      · refine Or.inr (Or.inr ⟨(false, ⟨k, by omega⟩), Or.inl ⟨?_, ?_⟩⟩)
        · exact ⟨k, hk, Nat.le_refl k, by dsimp [dicOne, addMod]; split <;> omega⟩
        · exact ⟨j - k, by omega, by omega, by dsimp [addMod]; split <;> omega⟩
      · by_cases h3 : j = 2 * k + 1
        · refine Or.inr (Or.inr ⟨(true, ⟨0, by omega⟩), Or.inl ⟨rfl, ?_⟩⟩)
          dsimp [dicAdj, addMod]; split <;> omega
        · by_cases h4 : j ≤ 3 * k + 1
          · refine Or.inr (Or.inr ⟨(false, ⟨j + k, by omega⟩), Or.inr ⟨?_, ?_⟩⟩)
            · exact ⟨k, hk, Nat.le_refl k, by dsimp [addMod]; split <;> omega⟩
            · exact ⟨4 * k + 2 - (j + k), by omega, by omega,
                by dsimp [dicOne, addMod]; split <;> omega⟩
          · exact Or.inr (Or.inl ⟨4 * k + 2 - j, by omega, by omega,
              by dsimp [dicOne, addMod]; split <;> omega⟩)
  · by_cases h0 : j = 0
    · exact Or.inl h0
    · by_cases h1 : j ≤ k
      · refine Or.inr (Or.inr ⟨(false, ⟨j, hj⟩), Or.inl ⟨?_, rfl⟩⟩)
        exact ⟨j, by omega, h1, by dsimp [dicOne, addMod]; split <;> omega⟩
      · by_cases h2 : j ≤ 2 * k
        · refine Or.inr (Or.inr ⟨(false, ⟨j + (2 * k + 1), by omega⟩), Or.inr ⟨?_, ?_⟩⟩)
          · dsimp [dicAdj, addMod]; split <;> omega
          · exact ⟨4 * k + 2 - (j + (2 * k + 1)), by omega, by omega,
              by dsimp [dicOne, addMod]; split <;> omega⟩
        · by_cases h3 : j = 2 * k + 1
          · refine Or.inr (Or.inl ?_)
            dsimp [dicAdj, dicOne, addMod]; split <;> omega
          · by_cases h4 : j ≤ 3 * k + 1
            · refine Or.inr (Or.inr ⟨(true, ⟨2 * k + 1, by omega⟩), Or.inr ⟨?_, ?_⟩⟩)
              · exact ⟨j - (2 * k + 1), by omega, by omega, by dsimp [addMod]; split <;> omega⟩
              · dsimp [dicAdj, dicOne, addMod]; split <;> omega
            · refine Or.inr (Or.inr ⟨(true, ⟨0, by omega⟩), Or.inl ⟨rfl, ?_⟩⟩)
              exact ⟨4 * k + 2 - j, by omega, by omega, by dsimp [addMod]; split <;> omega⟩

private theorem dicAdj_twoDipath (k : Nat) (hk : 1 ≤ k) (u v : DicElem k) (hne : u ≠ v) :
    dicAdj k u v ∨ dicAdj k v u ∨
      ∃ c : DicElem k, (dicAdj k u c ∧ dicAdj k c v) ∨ (dicAdj k v c ∧ dicAdj k c u) := by
  let w := dicMul k (dicInv k u) v
  have hne' : dicOne k ≠ w := by
    intro h
    have h1 := congrArg (dicMul k u) h
    rw [← dicMul_assoc, dicMul_inv_right, dicMul_one_left] at h1
    have h2 : dicMul k u (dicOne k) = u := by
      rcases u with ⟨bu, iu⟩
      have hiu := iu.isLt
      cases bu <;> simp only [dicMul, dicOne, Prod.mk.injEq, true_and] <;>
        apply Fin.ext <;> dsimp [addMod, subMod] <;> split <;> omega
    exact hne (h2.symm.trans h1)
  have ht := dicAdj_twoDipath_from_one k hk w hne'
  have h1 : ∀ a b, dicAdj k (dicMul k u a) (dicMul k u b) ↔ dicAdj k a b := dicAdj_mul_left k u
  have hu1 : dicMul k u (dicOne k) = u := by
    rcases u with ⟨bu, iu⟩; have hiu := iu.isLt
    cases bu <;> simp only [dicMul, dicOne, Prod.mk.injEq, true_and] <;>
      apply Fin.ext <;> dsimp [addMod, subMod] <;> split <;> omega
  have huw : dicMul k u w = v := by
    dsimp [w]; rw [← dicMul_assoc, dicMul_inv_right, dicMul_one_left]
  rcases ht with h | h | ⟨c, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
  · exact Or.inl (by have := (h1 (dicOne k) w).mpr h; rwa [hu1, huw] at this)
  · exact Or.inr (Or.inl (by have := (h1 w (dicOne k)).mpr h; rwa [hu1, huw] at this))
  · refine Or.inr (Or.inr ⟨dicMul k u c, Or.inl ⟨?_, ?_⟩⟩)
    · have := (h1 (dicOne k) c).mpr ha; rwa [hu1] at this
    · have := (h1 c w).mpr hb; rwa [huw] at this
  · refine Or.inr (Or.inr ⟨dicMul k u c, Or.inr ⟨?_, ?_⟩⟩)
    · have := (h1 w c).mpr ha; rwa [huw] at this
    · have := (h1 c (dicOne k)).mpr hb; rwa [hu1] at this

/-- Closed-form local witnesses for every outgoing arc `dicOne k → g` in `dicAdj k`. -/
private theorem dicAdj_witness_at_one (k : Nat) (hk : 1 ≤ k) (g : DicElem k)
    (hg : dicAdj k (dicOne k) g) :
    ∃ x y : DicElem k,
      (dicAdj k g x ∧ ¬ dicAdj k (dicOne k) x ∧ ¬ dicAdj k x (dicOne k) ∧
        (∀ c, dicAdj k (dicOne k) c → dicAdj k c x → c = g) ∧
        (∀ c, ¬ (dicAdj k x c ∧ dicAdj k c (dicOne k)))) ∧
      (dicAdj k y (dicOne k) ∧ ¬ dicAdj k y g ∧ ¬ dicAdj k g y ∧
        (∀ c, dicAdj k y c → dicAdj k c g → c = dicOne k) ∧
        (∀ c, ¬ (dicAdj k g c ∧ dicAdj k c y))) ∧
      ¬ dicAdj k x y := by
  rcases g with ⟨bg, ⟨ig, hig⟩⟩
  cases bg
  · -- Case 1: g = (false, t) with 1 ≤ t ≤ k; x = (true, t), y = (true, 2k+1)
    rcases hg with ⟨t, ht1, ht2, htEq⟩
    have higt : t = ig := by
      dsimp [dicOne, addMod] at htEq; split at htEq <;> omega
    subst higt
    let x : DicElem k := (true, ⟨t, by omega⟩)
    let y : DicElem k := (true, ⟨2 * k + 1, by omega⟩)
    refine ⟨x, y, ⟨rfl, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · -- ¬ dicAdj 1 x
      dsimp [dicAdj, dicOne, x]; omega
    · -- ¬ dicAdj x 1
      dsimp [dicAdj, dicOne, x, addMod]; split <;> omega
    · -- ∀ c, 1 → c → x → c = g
      rintro ⟨bc, ⟨ic, hic⟩⟩ h1c hcx
      cases bc
      · rcases h1c with ⟨s, hs1, hs2, hse⟩
        dsimp [dicAdj, x] at hcx
        dsimp [dicOne, addMod] at hse
        split at hse <;> (apply Prod.ext; rfl; apply Fin.ext; dsimp; omega)
      · dsimp [dicAdj, dicOne] at h1c
        rcases hcx with ⟨s, hs1, hs2, hse⟩
        dsimp [x, addMod] at hse
        split at hse <;> omega
    · -- ∀ c, ¬ (x → c ∧ c → 1)
      rintro ⟨bc, ⟨ic, hic⟩⟩ ⟨hxc, hc1⟩
      cases bc
      · dsimp [dicAdj, x, addMod] at hxc
        rcases hc1 with ⟨s, hs1, hs2, hse⟩
        dsimp [dicOne, addMod] at hse
        split at hxc <;> split at hse <;> omega
      · rcases hxc with ⟨s, hs1, hs2, hse⟩
        dsimp [dicAdj, dicOne, x, addMod] at hse hc1
        split at hse <;> split at hc1 <;> omega
    · -- y → 1
      dsimp [dicAdj, dicOne, y, addMod]; split <;> omega
    · -- ¬ (y → g)
      dsimp [dicAdj, y, addMod]; split <;> omega
    · -- ¬ (g → y)
      dsimp [dicAdj, y]; omega
    · -- ∀ c, y → c → g → c = 1
      rintro ⟨bc, ⟨ic, hic⟩⟩ hyc hcg
      cases bc
      · dsimp [dicAdj, y, addMod] at hyc
        rcases hcg with ⟨s, hs1, hs2, hse⟩
        dsimp [addMod] at hse
        split at hyc <;> (apply Prod.ext; rfl; apply Fin.ext; dsimp [dicOne]; omega)
      · rcases hyc with ⟨s, hs1, hs2, hse⟩
        dsimp [dicAdj, y, addMod] at hse hcg
        split at hse <;> split at hcg <;> omega
    · -- ∀ c, ¬ (g → c ∧ c → y)
      rintro ⟨bc, ⟨ic, hic⟩⟩ ⟨hgc, hcy⟩
      cases bc
      · rcases hgc with ⟨s, hs1, hs2, hse⟩
        dsimp [dicAdj, y, addMod] at hse hcy
        split at hse <;> omega
      · dsimp [dicAdj] at hgc
        rcases hcy with ⟨s, hs1, hs2, hse⟩
        dsimp [y, addMod] at hse
        split at hse <;> omega
    · -- ¬ (x → y)
      rintro ⟨s, hs1, hs2, hse⟩
      dsimp [x, y, addMod] at hse
      split at hse <;> omega
  · -- Case 2: g = (true, 0); x = (true, 4k+1), y = (false, 4k+1)
    dsimp [dicAdj, dicOne] at hg
    subst hg
    let x : DicElem k := (true, ⟨4 * k + 1, by omega⟩)
    let y : DicElem k := (false, ⟨4 * k + 1, by omega⟩)
    refine ⟨x, y, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · -- g → x
      exact ⟨1, Nat.le_refl 1, hk, by dsimp [x, addMod]; split <;> omega⟩
    · -- ¬ (1 → x)
      dsimp [dicAdj, dicOne, x]; omega
    · -- ¬ (x → 1)
      dsimp [dicAdj, dicOne, x, addMod]; split <;> omega
    · -- ∀ c, 1 → c → x → c = g
      rintro ⟨bc, ⟨ic, hic⟩⟩ h1c hcx
      cases bc
      · rcases h1c with ⟨s, hs1, hs2, hse⟩
        dsimp [dicAdj, x] at hcx
        dsimp [dicOne, addMod] at hse
        split at hse <;> omega
      · dsimp [dicAdj, dicOne] at h1c
        apply Prod.ext; rfl; apply Fin.ext; dsimp; exact h1c
    · -- ∀ c, ¬ (x → c ∧ c → 1)
      rintro ⟨bc, ⟨ic, hic⟩⟩ ⟨hxc, hc1⟩
      cases bc
      · dsimp [dicAdj, x, addMod] at hxc
        rcases hc1 with ⟨s, hs1, hs2, hse⟩
        dsimp [dicOne, addMod] at hse
        split at hxc <;> split at hse <;> omega
      · rcases hxc with ⟨s, hs1, hs2, hse⟩
        dsimp [dicAdj, dicOne, x, addMod] at hse hc1
        split at hse <;> split at hc1 <;> omega
    · -- y → 1
      exact ⟨1, Nat.le_refl 1, hk, by dsimp [dicOne, y, addMod]; split <;> omega⟩
    · -- ¬ (y → g)
      dsimp [dicAdj, y]; omega
    · -- ¬ (g → y)
      dsimp [dicAdj, y, addMod]; split <;> omega
    · -- ∀ c, y → c → g → c = 1
      rintro ⟨bc, ⟨ic, hic⟩⟩ hyc hcg
      cases bc
      · rcases hyc with ⟨s, hs1, hs2, hse⟩
        dsimp [dicAdj] at hcg
        dsimp [y, addMod] at hse
        apply Prod.ext; rfl; apply Fin.ext; dsimp [dicOne]; omega
      · dsimp [dicAdj, y] at hyc
        rcases hcg with ⟨s, hs1, hs2, hse⟩
        dsimp [addMod] at hse
        split at hse <;> omega
    · -- ∀ c, ¬ (g → c ∧ c → y)
      rintro ⟨bc, ⟨ic, hic⟩⟩ ⟨hgc, hcy⟩
      cases bc
      · dsimp [dicAdj, addMod] at hgc
        rcases hcy with ⟨s, hs1, hs2, hse⟩
        dsimp [y, addMod] at hse
        split at hgc <;> split at hse <;> omega
      · rcases hgc with ⟨s, hs1, hs2, hse⟩
        dsimp [dicAdj, y, addMod] at hse hcy
        split at hse <;> split at hcy <;> omega
    · -- ¬ (x → y)
      dsimp [dicAdj, x, y, addMod]; split <;> omega

/-! ### Main Compared Theorems -/

/-- Infinite even-order counterexample family: for every `k ≥ 1`, `dicClique k` is a deeply
critical oriented clique of even order `8 * k + 4` (`12, 20, 28, 36, ...`). -/
theorem dicClique_deeply_critical (k : Nat) (hk : 1 ≤ k) :
    IsDeeplyCriticalOrientedClique (dicClique k) := by
  have hori_adj := dicAdj_oriented k
  have hori : IsOrientedGraph (dicClique k) := by
    constructor
    · intro x h; exact hori_adj.1 (toDic k x) ((dicClique_iff_dicAdj k x x).mp h)
    · intro x y h1 h2
      exact hori_adj.2 (toDic k x) (toDic k y)
        ((dicClique_iff_dicAdj k x y).mp h1) ((dicClique_iff_dicAdj k y x).mp h2)
  have habs : IsAbsoluteOrientedClique (dicClique k) := by
    apply absolute_of_twoDipath
    intro p q hne
    have hne' : toDic k p ≠ toDic k q := fun h => by
      have := congrArg (ofDic k) h
      rw [ofDic_toDic, ofDic_toDic] at this
      exact hne this
    rcases dicAdj_twoDipath k hk (toDic k p) (toDic k q) hne' with h | h | ⟨c, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · exact Or.inl ((dicClique_iff_dicAdj k p q).mpr h)
    · exact Or.inr (Or.inl ((dicClique_iff_dicAdj k q p).mpr h))
    · refine Or.inr (Or.inr ⟨ofDic k c, Or.inl ⟨?_, ?_⟩⟩)
      · exact (dicClique_iff_dicAdj k p (ofDic k c)).mpr (by rwa [toDic_ofDic])
      · exact (dicClique_iff_dicAdj k (ofDic k c) q).mpr (by rwa [toDic_ofDic])
    · refine Or.inr (Or.inr ⟨ofDic k c, Or.inr ⟨?_, ?_⟩⟩)
      · exact (dicClique_iff_dicAdj k q (ofDic k c)).mpr (by rwa [toDic_ofDic])
      · exact (dicClique_iff_dicAdj k (ofDic k c) p).mpr (by rwa [toDic_ofDic])
  refine ⟨hori, habs, ?_⟩
  intro a b hab
  let ua := toDic k a
  let ub := toDic k b
  let g := dicMul k (dicInv k ua) ub
  have hab_adj : dicAdj k ua ub := (dicClique_iff_dicAdj k a b).mp hab
  have hg_adj : dicAdj k (dicOne k) g := by
    have := (dicAdj_mul_left k (dicInv k ua) ua ub).mpr hab_adj
    rwa [dicMul_inv_left] at this
  obtain ⟨x0, y0, ⟨hbx0, hnax0, hnxa0, huniq0, hin0⟩,
    ⟨hya0, hnyb0, hnby0, huniq20, hin20⟩, hnxy0⟩ := dicAdj_witness_at_one k hk g hg_adj
  have hua1 : dicMul k ua (dicOne k) = ua := by
    rcases ua with ⟨ba, ia⟩; have hia := ia.isLt
    cases ba <;> simp only [dicMul, dicOne, Prod.mk.injEq, true_and] <;>
      apply Fin.ext <;> dsimp [addMod, subMod] <;> split <;> omega
  have huag : dicMul k ua g = ub := by
    dsimp [g]; rw [← dicMul_assoc, dicMul_inv_right, dicMul_one_left]
  let x : Fin (8 * k + 4) := ofDic k (dicMul k ua x0)
  let y : Fin (8 * k + 4) := ofDic k (dicMul k ua y0)
  have htr : ∀ u v : DicElem k, dicAdj k u v ↔ dicAdj k (dicMul k ua u) (dicMul k ua v) :=
    fun u v => (dicAdj_mul_left k ua u v).symm
  have hlift : ∀ u v : DicElem k, dicAdj k u v → dicClique k (ofDic k (dicMul k ua u)) (ofDic k (dicMul k ua v)) := by
    intro u v h
    rw [dicClique_iff_dicAdj, toDic_ofDic, toDic_ofDic]
    exact (htr u v).mp h
  have hnlift : ∀ u v : DicElem k, ¬ dicAdj k u v → ¬ dicClique k (ofDic k (dicMul k ua u)) (ofDic k (dicMul k ua v)) := by
    intro u v h h'
    rw [dicClique_iff_dicAdj, toDic_ofDic, toDic_ofDic] at h'
    exact h ((htr u v).mpr h')
  have hxa : ofDic k (dicMul k ua (dicOne k)) = a := by rw [hua1]; exact ofDic_toDic k a
  have hxb : ofDic k (dicMul k ua g) = b := by rw [huag]; exact ofDic_toDic k b
  refine coloring_of_witness (dicClique k) hori (x := x) (y := y) hab ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := hlift g x0 hbx0; rwa [hxb] at this
  · have := hnlift (dicOne k) x0 hnax0; rwa [hxa] at this
  · have := hnlift x0 (dicOne k) hnxa0; rwa [hxa] at this
  · intro c hac hcx
    let c0 := dicMul k (dicInv k ua) (toDic k c)
    have h1 : dicAdj k (dicOne k) c0 := by
      have := (dicAdj_mul_left k (dicInv k ua) ua (toDic k c)).mpr ((dicClique_iff_dicAdj k a c).mp hac)
      rwa [dicMul_inv_left] at this
    have h2 : dicAdj k c0 x0 := by
      have hx_adj : dicAdj k (toDic k c) (dicMul k ua x0) := by
        have := (dicClique_iff_dicAdj k c x).mp hcx; rwa [toDic_ofDic] at this
      have := (dicAdj_mul_left k (dicInv k ua) (toDic k c) (dicMul k ua x0)).mpr hx_adj
      rwa [← dicMul_assoc, dicMul_inv_left, dicMul_one_left] at this
    have hc0 : c0 = g := huniq0 c0 h1 h2
    have hcu : toDic k c = ub := by
      have := congrArg (dicMul k ua) hc0
      dsimp [c0] at this
      rw [← dicMul_assoc, dicMul_inv_right, dicMul_one_left, huag] at this
      exact this
    have := congrArg (ofDic k) hcu
    rwa [ofDic_toDic, ofDic_toDic] at this
  · intro c ⟨hxc, hca⟩
    let c0 := dicMul k (dicInv k ua) (toDic k c)
    have h1 : dicAdj k x0 c0 := by
      have hx_adj : dicAdj k (dicMul k ua x0) (toDic k c) := by
        have := (dicClique_iff_dicAdj k x c).mp hxc; rwa [toDic_ofDic] at this
      have := (dicAdj_mul_left k (dicInv k ua) (dicMul k ua x0) (toDic k c)).mpr hx_adj
      rwa [← dicMul_assoc, dicMul_inv_left, dicMul_one_left] at this
    have h2 : dicAdj k c0 (dicOne k) := by
      have := (dicAdj_mul_left k (dicInv k ua) (toDic k c) ua).mpr ((dicClique_iff_dicAdj k c a).mp hca)
      rwa [dicMul_inv_left] at this
    exact hin0 c0 ⟨h1, h2⟩
  · have := hlift y0 (dicOne k) hya0; rwa [hxa] at this
  · have := hnlift y0 g hnyb0; rwa [hxb] at this
  · have := hnlift g y0 hnby0; rwa [hxb] at this
  · intro c hyc hcb
    let c0 := dicMul k (dicInv k ua) (toDic k c)
    have h1 : dicAdj k y0 c0 := by
      have hy_adj : dicAdj k (dicMul k ua y0) (toDic k c) := by
        have := (dicClique_iff_dicAdj k y c).mp hyc; rwa [toDic_ofDic] at this
      have := (dicAdj_mul_left k (dicInv k ua) (dicMul k ua y0) (toDic k c)).mpr hy_adj
      rwa [← dicMul_assoc, dicMul_inv_left, dicMul_one_left] at this
    have h2 : dicAdj k c0 g := by
      exact (dicAdj_mul_left k (dicInv k ua) (toDic k c) ub).mpr ((dicClique_iff_dicAdj k c b).mp hcb)
    have hc0 : c0 = dicOne k := huniq20 c0 h1 h2
    have hcu : toDic k c = ua := by
      have := congrArg (dicMul k ua) hc0
      dsimp [c0] at this
      rw [← dicMul_assoc, dicMul_inv_right, dicMul_one_left, hua1] at this
      exact this
    have := congrArg (ofDic k) hcu
    rwa [ofDic_toDic, ofDic_toDic] at this
  · intro c ⟨hbc, hcy⟩
    let c0 := dicMul k (dicInv k ua) (toDic k c)
    have h1 : dicAdj k g c0 :=
      (dicAdj_mul_left k (dicInv k ua) ub (toDic k c)).mpr ((dicClique_iff_dicAdj k b c).mp hbc)
    have h2 : dicAdj k c0 y0 := by
      have hy_adj : dicAdj k (toDic k c) (dicMul k ua y0) := by
        have := (dicClique_iff_dicAdj k c y).mp hcy; rwa [toDic_ofDic] at this
      have := (dicAdj_mul_left k (dicInv k ua) (toDic k c) (dicMul k ua y0)).mpr hy_adj
      rwa [← dicMul_assoc, dicMul_inv_left, dicMul_one_left] at this
    exact hin20 c0 ⟨h1, h2⟩
  · exact hnlift x0 y0 hnxy0

/-- Vertex-for-vertex identification: `dc12` coincides with `dicClique 1`. -/
theorem dc12_iff_dicClique_one (x y : Fin 12) : dc12 x y ↔ dicClique 1 x y := by
  unfold dc12 dicClique
  constructor
  · rintro (⟨hx, hy, heq⟩ | ⟨hx, heq⟩ | ⟨hx, hy, heq⟩ | ⟨hx, hy, heq⟩)
    · exact Or.inl ⟨hx, hy, 1, Nat.le_refl 1, Nat.le_refl 1, heq⟩
    · exact Or.inr (Or.inl ⟨hx, heq⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hx, hy, heq⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hx, hy, 1, Nat.le_refl 1, Nat.le_refl 1, heq⟩))
  · rintro (⟨hx, hy, t, ht1, ht2, heq⟩ | ⟨hx, heq⟩ | ⟨hx, hy, heq⟩ | ⟨hx, hy, t, ht1, ht2, heq⟩)
    · have ht : t = 1 := by omega
      subst ht; exact Or.inl ⟨hx, hy, heq⟩
    · exact Or.inr (Or.inl ⟨hx, heq⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hx, hy, heq⟩))
    · have ht : t = 1 := by omega
      subst ht; exact Or.inr (Or.inr (Or.inr ⟨hx, hy, heq⟩))

/-- The explicit 12-vertex oriented graph `dc12` is a deeply critical oriented clique of even order 12. -/
theorem dc12_deeply_critical : IsDeeplyCriticalOrientedClique dc12 := by
  have heq : dc12 = dicClique 1 := by
    funext x y
    exact propext (dc12_iff_dicClique_one x y)
  rw [heq]
  exact dicClique_deeply_critical 1 (Nat.le_refl 1)

/-- Conjecture 4 of Duffy, Pavan, Sandeep, and Sen (arXiv:2103.17140v1) is false:
not every even order `n ≥ 2` forbids deeply critical oriented cliques. -/
theorem not_no_even_deeply_critical_oriented_clique :
    ¬ (∀ (n : Nat), 2 ≤ n → IsEven n → ∀ (A : Fin n → Fin n → Prop),
      ¬ IsDeeplyCriticalOrientedClique A) :=
  fun h => h 12 (by decide) ⟨6, rfl⟩ dc12 dc12_deeply_critical

end DeeplyCriticalOrientedClique
