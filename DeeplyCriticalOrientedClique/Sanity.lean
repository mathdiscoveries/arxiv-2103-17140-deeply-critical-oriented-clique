/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DeeplyCriticalOrientedClique

/-!
# Sanity Tests & Hypothesis-Satisfiability Witnesses (`DeeplyCriticalOrientedClique.Sanity`)

Affirmative and negative unit tests for every domain definition in `Challenge.lean`,
the `arXiv:2103.17140v1` Section 1 baseline checks (`dirC5` is a deeply critical oriented
clique; no order-2 deeply critical oriented clique exists; directed `C_3` is an absolute
oriented clique that is not deeply critical), and hypothesis-satisfiability witnesses for all
parameterized compared theorems.
-/

@[expose] public section

namespace DeeplyCriticalOrientedClique.Sanity

open DeeplyCriticalOrientedClique

/-! ### `IsEven` affirmative and negative tests -/

theorem isEven_twelve : IsEven 12 := ⟨6, rfl⟩

theorem not_isEven_five : ¬ IsEven 5 := by
  rintro ⟨m, hm⟩; omega

/-! ### `IsOrientedGraph`, `IsOrientedColoring`, `IsAbsoluteOrientedClique`, `deleteArc` tests -/

/-- The directed 5-cycle `C_5` (a deeply critical oriented clique, p. 2 of arXiv:2103.17140v1;
smallest among orders `n ≥ 2`, since orders 0 and 1 pass the predicate vacuously). -/
def dirC5 (x y : Fin 5) : Prop :=
  y.val = (x.val + 1) % 5

/-- The directed 3-cycle `C_3`: an absolute oriented clique that is not deeply critical. -/
def dirC3 (x y : Fin 3) : Prop :=
  y.val = (x.val + 1) % 3

/-- A graph with a self-loop on `Fin 2`. -/
def loopGraph2 (x y : Fin 2) : Prop :=
  x = 0 ∧ y = 0

/-- The empty directed graph on `Fin 5`. -/
def emptyGraph5 (_ _ : Fin 5) : Prop :=
  False

theorem isOrientedGraph_dirC5 : IsOrientedGraph dirC5 := by
  refine ⟨?_, ?_⟩
  · intro x h; unfold dirC5 at h; have := x.isLt; omega
  · intro x y h1 h2; unfold dirC5 at h1 h2; have := x.isLt; have := y.isLt; omega

theorem not_isOrientedGraph_loopGraph2 : ¬ IsOrientedGraph loopGraph2 :=
  fun h => h.1 0 ⟨rfl, rfl⟩

theorem isOrientedColoring_empty5 : IsOrientedColoring emptyGraph5 1 (fun _ => 0) :=
  ⟨fun _ _ h => False.elim h, fun _ _ _ _ h => False.elim h⟩

theorem not_isOrientedColoring_dirC3_const : ¬ IsOrientedColoring dirC3 1 (fun _ => 0) :=
  fun h => h.1 0 1 rfl rfl

theorem deleteArc_removes_target : ¬ deleteArc dirC5 0 1 0 1 :=
  fun h => h.2 ⟨rfl, rfl⟩

theorem deleteArc_keeps_other : deleteArc dirC5 0 1 1 2 :=
  ⟨rfl, fun h => by cases h.1⟩

/-- Helper: finite pigeonhole on `Fin 5 → Fin k` (`k < 5`) shows `dirC5` is an absolute oriented clique. -/
theorem isAbsoluteOrientedClique_dirC5 : IsAbsoluteOrientedClique dirC5 := by
  intro k hk ⟨φ, h1, h2⟩
  have hstep1 : ∀ a : Fin 5, φ a ≠ φ ⟨(a.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ :=
    fun a => h1 a ⟨(a.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ rfl
  have hstep2 : ∀ a : Fin 5, φ a ≠ φ ⟨(a.val + 2) % 5, Nat.mod_lt _ (by decide)⟩ := by
    intro a heq
    have hb : dirC5 a ⟨(a.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := rfl
    have hc : dirC5 ⟨(a.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
        ⟨(a.val + 2) % 5, Nat.mod_lt _ (by decide)⟩ := by
      dsimp [dirC5]; have := a.isLt; omega
    exact h2 a ⟨(a.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
      ⟨(a.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
      ⟨(a.val + 2) % 5, Nat.mod_lt _ (by decide)⟩ hb hc heq rfl
  have hinj : ∀ x y : Fin 5, φ x = φ y → x = y := by
    intro x y hxy
    have hx := x.isLt; have hy := y.isLt
    by_cases he : x = y
    · exact he
    · exfalso
      have hne : x.val ≠ y.val := fun h => he (Fin.ext h)
      have hsub : y = ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ ∨
          x = ⟨(y.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ ∨
          y = ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩ ∨
          x = ⟨(y.val + 2) % 5, Nat.mod_lt _ (by decide)⟩ := by
        by_cases h1d : y.val = (x.val + 1) % 5
        · exact Or.inl (Fin.ext h1d)
        · by_cases h2d : x.val = (y.val + 1) % 5
          · exact Or.inr (Or.inl (Fin.ext h2d))
          · by_cases h3d : y.val = (x.val + 2) % 5
            · exact Or.inr (Or.inr (Or.inl (Fin.ext h3d)))
            · refine Or.inr (Or.inr (Or.inr (Fin.ext ?_)))
              dsimp; omega
      rcases hsub with rfl | rfl | rfl | rfl
      · exact hstep1 x hxy
      · exact hstep1 y hxy.symm
      · exact hstep2 x hxy
      · exact hstep2 y hxy.symm
  -- 5 distinct values in Fin k with k < 5 is impossible
  have hc0 : (φ 0).val < k := (φ 0).isLt
  have hc1 : (φ 1).val < k := (φ 1).isLt
  have hc2 : (φ 2).val < k := (φ 2).isLt
  have hc3 : (φ 3).val < k := (φ 3).isLt
  have hc4 : (φ 4).val < k := (φ 4).isLt
  have h01 : (φ 0).val ≠ (φ 1).val := fun h => by cases hinj 0 1 (Fin.ext h)
  have h02 : (φ 0).val ≠ (φ 2).val := fun h => by cases hinj 0 2 (Fin.ext h)
  have h03 : (φ 0).val ≠ (φ 3).val := fun h => by cases hinj 0 3 (Fin.ext h)
  have h04 : (φ 0).val ≠ (φ 4).val := fun h => by cases hinj 0 4 (Fin.ext h)
  have h12 : (φ 1).val ≠ (φ 2).val := fun h => by cases hinj 1 2 (Fin.ext h)
  have h13 : (φ 1).val ≠ (φ 3).val := fun h => by cases hinj 1 3 (Fin.ext h)
  have h14 : (φ 1).val ≠ (φ 4).val := fun h => by cases hinj 1 4 (Fin.ext h)
  have h23 : (φ 2).val ≠ (φ 3).val := fun h => by cases hinj 2 3 (Fin.ext h)
  have h24 : (φ 2).val ≠ (φ 4).val := fun h => by cases hinj 2 4 (Fin.ext h)
  have h34 : (φ 3).val ≠ (φ 4).val := fun h => by cases hinj 3 4 (Fin.ext h)
  omega

theorem not_isAbsoluteOrientedClique_empty5 : ¬ IsAbsoluteOrientedClique emptyGraph5 :=
  fun h => h 1 (by decide) ⟨fun _ => 0, isOrientedColoring_empty5⟩

/-- Affirmative `IsDeeplyCriticalOrientedClique` test: `dirC5` is a deeply critical oriented clique
(matching the `n = 5` example on p. 2 of arXiv:2103.17140v1). -/
theorem dirC5_is_deeply_critical_oriented_clique :
    IsDeeplyCriticalOrientedClique dirC5 := by
  refine ⟨isOrientedGraph_dirC5, isAbsoluteOrientedClique_dirC5, ?_⟩
  intro a b hab
  have hb : b = ⟨(a.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext hab
  subst hb
  refine ⟨fun x : Fin 5 => ⟨((x.val + 5 - (a.val + 1) % 5) % 5) % 3, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
  · intro x y ⟨hxy, hne⟩ hEq
    have hy : y = ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext hxy
    have hxa : x.val ≠ a.val := fun h => hne ⟨Fin.ext h, by rw [hy]; apply Fin.ext; dsimp; rw [h]⟩
    have hxlt := x.isLt; have halt := a.isLt
    have hval := congrArg Fin.val hEq
    rw [hy] at hval; dsimp at hval; omega
  · intro x y u v ⟨hxy, hne1⟩ ⟨huv, hne2⟩ hxv hyu
    have hy : y = ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext hxy
    have hv : v = ⟨(u.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext huv
    have hxa : x.val ≠ a.val := fun h => hne1 ⟨Fin.ext h, by rw [hy]; apply Fin.ext; dsimp; rw [h]⟩
    have hua : u.val ≠ a.val := fun h => hne2 ⟨Fin.ext h, by rw [hv]; apply Fin.ext; dsimp; rw [h]⟩
    have hxlt := x.isLt; have hult := u.isLt; have halt := a.isLt
    have h1 := congrArg Fin.val hxv
    have h2 := congrArg Fin.val hyu
    rw [hv] at h1; rw [hy] at h2; dsimp at h1 h2; omega

/-- Negative `IsDeeplyCriticalOrientedClique` test: directed `C_3` is an absolute oriented clique
of order 3, but deleting an arc leaves a directed 2-path, which needs 3 colors (main.tex 51–52,
58), and even one remaining arc rules out `3 - 2 = 1` color. -/
theorem not_deeply_critical_dirC3 : ¬ IsDeeplyCriticalOrientedClique dirC3 := by
  intro ⟨_, _, hcrit⟩
  obtain ⟨φ, h1, _⟩ := hcrit 0 1 rfl
  have h12 : deleteArc dirC3 0 1 1 2 := ⟨rfl, fun h => by cases h.1⟩
  have hne : φ 1 ≠ φ 2 := h1 1 2 h12
  have h01 : (φ 1).val = 0 := by have := (φ 1).isLt; omega
  have h02 : (φ 2).val = 0 := by have := (φ 2).isLt; omega
  exact hne (Fin.ext (h01.trans h02.symm))

/-- Small-order sanity test (from frozen target): no deeply critical oriented clique of order 2 exists. -/
theorem no_order_two_deeply_critical_oriented_clique (A : Fin 2 → Fin 2 → Prop) :
    ¬ IsDeeplyCriticalOrientedClique A := by
  intro ⟨hori, hcliq, hcrit⟩
  have hno01 : ¬ A 0 1 := fun h => by obtain ⟨φ, _⟩ := hcrit 0 1 h; exact (φ 0).elim0
  have hno10 : ¬ A 1 0 := fun h => by obtain ⟨φ, _⟩ := hcrit 1 0 h; exact (φ 0).elim0
  apply hcliq 1 (by decide)
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro x y hxy
    have hx := x.isLt; have hy := y.isLt
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hori.1 0 hxy)
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (hno01 hxy)
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (hno10 hxy)
    | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hori.1 1 hxy)
  · intro x y _ _ hxy _ _
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hori.1 0 hxy)
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (hno01 hxy)
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (hno10 hxy)
    | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hori.1 1 hxy)

/-! ### `dc12` and `dicClique` affirmative & negative unit tests -/

theorem dc12_arc_0_1 : dc12 0 1 := Or.inl ⟨by decide, by decide, rfl⟩

theorem not_dc12_arc_1_0 : ¬ dc12 1 0 := by
  rintro (⟨_, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> simp at h

theorem dicClique_two_arc_0_2 : dicClique 2 ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  Or.inl ⟨by decide, by decide, 2, by decide, by decide, rfl⟩

theorem not_dicClique_two_arc_0_3 : ¬ dicClique 2 ⟨0, by decide⟩ ⟨3, by decide⟩ := by
  rintro (⟨_, _, t, ht1, ht2, heq⟩ | ⟨_, heq⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  · dsimp at heq; omega
  · dsimp at heq; omega
  · dsimp at h; omega
  · dsimp at h; omega

/-! ### Hypothesis-satisfiability witnesses and concrete instances of the compared theorems -/

/-- Hypothesis-satisfiability witness for `dicClique_deeply_critical`: `1 ≤ k` holds at `k = 1`. -/
theorem dicClique_deeply_critical_nonvacuous : ∃ (k : Nat) (_ : 1 ≤ k), True :=
  ⟨1, Nat.le_refl 1, trivial⟩

/-- Concrete instance of `dicClique_deeply_critical` at `k = 2` (even order 20). -/
theorem dicClique_two_deeply_critical : IsDeeplyCriticalOrientedClique (dicClique 2) :=
  dicClique_deeply_critical 2 (by decide)

/-- Binder-inhabitation witness for `dc12_iff_dicClique_one`: `Fin 12` is inhabited (`x = 0, y = 1`). -/
theorem dc12_iff_dicClique_one_nonvacuous : ∃ (_x _y : Fin 12), True :=
  ⟨0, 1, trivial⟩

/-! ### Concrete instantiation witnesses for the 4 public supporting lemmas -/

/-- Concrete instantiation witness for `orientedColoring_lift_deleteArc` on `dirC5`
at arc `0 → 1` (`k = 3`, lifting a 3-coloring of `dirC5 - (0, 1)` to a 5-coloring of `dirC5`). -/
theorem orientedColoring_lift_deleteArc_nonvacuous :
    ∃ (n k : Nat) (A : Fin n → Fin n → Prop) (_ : IsOrientedGraph A)
      (a b : Fin n) (_ : A a b)
      (_ : ∃ φ : Fin n → Fin k, IsOrientedColoring (deleteArc A a b) k φ),
      (∃ ψ : Fin n → Fin (k + 2), IsOrientedColoring A (k + 2) ψ) ∧ n = 5 :=
  ⟨5, 3, dirC5, isOrientedGraph_dirC5, 0, 1, rfl,
    dirC5_is_deeply_critical_oriented_clique.2.2 0 1 rfl,
    ⟨orientedColoring_lift_deleteArc dirC5 isOrientedGraph_dirC5 (a := 0) (b := 1) rfl
      (dirC5_is_deeply_critical_oriented_clique.2.2 0 1 rfl), rfl⟩⟩

/-- Concrete instantiation witness for `deleteArc_not_colorable_below` on `dirC5`
at arc `0 → 1` (`k = 2 < 5 - 2`): `dirC5 - (0, 1)` admits no oriented 2-coloring. -/
theorem deleteArc_not_colorable_below_nonvacuous :
    ∃ (n : Nat) (A : Fin n → Fin n → Prop) (_ : IsOrientedGraph A)
      (_ : IsAbsoluteOrientedClique A) (a b : Fin n) (_ : A a b)
      (k : Nat) (_ : k < n - 2),
      ¬ ∃ φ : Fin n → Fin k, IsOrientedColoring (deleteArc A a b) k φ :=
  ⟨5, dirC5, isOrientedGraph_dirC5, isAbsoluteOrientedClique_dirC5, 0, 1, rfl, 2, by decide,
    deleteArc_not_colorable_below dirC5 isOrientedGraph_dirC5 isAbsoluteOrientedClique_dirC5
      (a := 0) (b := 1) rfl 2 (by decide)⟩

/-- Concrete instantiation witness for `absolute_of_twoDipath` on `dirC5`:
every pair of distinct vertices in `dirC5` is adjacent or joined by a 2-dipath, so
`dirC5` is an absolute oriented clique. -/
theorem absolute_of_twoDipath_nonvacuous :
    ∃ (n : Nat) (A : Fin n → Fin n → Prop)
      (_ : ∀ p q : Fin n, p ≠ q →
        A p q ∨ A q p ∨ ∃ c : Fin n, (A p c ∧ A c q) ∨ (A q c ∧ A c p)),
      IsAbsoluteOrientedClique A := by
  have h2d : ∀ p q : Fin 5, p ≠ q →
      dirC5 p q ∨ dirC5 q p ∨ ∃ c : Fin 5, (dirC5 p c ∧ dirC5 c q) ∨ (dirC5 q c ∧ dirC5 c p) := by
    intro p q hpq
    have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    have hp := p.isLt; have hq := q.isLt
    by_cases h1 : q.val = (p.val + 1) % 5
    · exact Or.inl h1
    · by_cases h2 : p.val = (q.val + 1) % 5
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : q.val = (p.val + 2) % 5
        · refine Or.inr (Or.inr ⟨⟨(p.val + 1) % 5, Nat.mod_lt _ (by decide)⟩, Or.inl ⟨rfl, ?_⟩⟩)
          dsimp [dirC5]; omega
        · refine Or.inr (Or.inr ⟨⟨(q.val + 1) % 5, Nat.mod_lt _ (by decide)⟩, Or.inr ⟨rfl, ?_⟩⟩)
          dsimp [dirC5]; omega
  exact ⟨5, dirC5, h2d, absolute_of_twoDipath dirC5 h2d⟩

/-- Concrete instantiation witness for `coloring_of_witness` on `dirC5` at
arc `0 → 1` with witnesses `x = 2`, `y = 4`: `dirC5 - (0, 1)` admits an oriented 3-coloring. -/
theorem coloring_of_witness_nonvacuous :
    ∃ (n : Nat) (A : Fin n → Fin n → Prop) (_ : IsOrientedGraph A)
      (a b x y : Fin n) (_ : A a b)
      (_ : A b x) (_ : ¬ A a x) (_ : ¬ A x a)
      (_ : ∀ c, A a c → A c x → c = b) (_ : ∀ c, ¬ (A x c ∧ A c a))
      (_ : A y a) (_ : ¬ A y b) (_ : ¬ A b y)
      (_ : ∀ c, A y c → A c b → c = a) (_ : ∀ c, ¬ (A b c ∧ A c y))
      (_ : ¬ A x y),
      (∃ φ : Fin n → Fin (n - 2), IsOrientedColoring (deleteArc A a b) (n - 2) φ) ∧ n = 5 := by
  have hab : dirC5 0 1 := rfl
  have hbx : dirC5 1 2 := rfl
  have hnax : ¬ dirC5 0 2 := by intro h; change 2 = 1 at h; omega
  have hnxa : ¬ dirC5 2 0 := by intro h; change 0 = 3 at h; omega
  have huniq : ∀ c : Fin 5, dirC5 0 c → dirC5 c 2 → c = 1 :=
    fun _ h1 _ => Fin.ext h1
  have hin : ∀ c : Fin 5, ¬ (dirC5 2 c ∧ dirC5 c 0) := by
    intro c ⟨h1, h2⟩; change c.val = 3 at h1; change 0 = (c.val + 1) % 5 at h2; omega
  have hya : dirC5 4 0 := rfl
  have hnyb : ¬ dirC5 4 1 := by intro h; change 1 = 0 at h; omega
  have hnby : ¬ dirC5 1 4 := by intro h; change 4 = 2 at h; omega
  have huniq2 : ∀ c : Fin 5, dirC5 4 c → dirC5 c 1 → c = 0 :=
    fun _ h1 _ => Fin.ext h1
  have hin2 : ∀ c : Fin 5, ¬ (dirC5 1 c ∧ dirC5 c 4) := by
    intro c ⟨h1, h2⟩; change c.val = 2 at h1; change 4 = (c.val + 1) % 5 at h2; omega
  have hnxy : ¬ dirC5 2 4 := by intro h; change 4 = 3 at h; omega
  exact ⟨5, dirC5, isOrientedGraph_dirC5, 0, 1, 2, 4,
    hab, hbx, hnax, hnxa, huniq, hin, hya, hnyb, hnby, huniq2, hin2, hnxy,
    ⟨coloring_of_witness dirC5 isOrientedGraph_dirC5 hab hbx hnax hnxa huniq hin
      hya hnyb hnby huniq2 hin2 hnxy, rfl⟩⟩

/-! ### Closed-equality restatements of four tests above

Each theorem below restates one test above as an equality of propositions,
`P = True` or `P = False`, and is proved from that test. They add no new fact.
Lean finds no `Decidable` instance for any of these four propositions in
this package, so a computed `decide P = true` form is not available. -/

/-- `dirC5_is_deeply_critical_oriented_clique` as an equality: the directed 5-cycle is a
deeply critical oriented clique. -/
theorem dirC5_deeply_critical_eq_true :
    IsDeeplyCriticalOrientedClique dirC5 = True :=
  eq_true dirC5_is_deeply_critical_oriented_clique

/-- `not_deeply_critical_dirC3` as an equality: the directed 3-cycle is not a deeply
critical oriented clique. -/
theorem dirC3_deeply_critical_eq_false :
    IsDeeplyCriticalOrientedClique dirC3 = False :=
  eq_false not_deeply_critical_dirC3

/-- `dicClique_two_deeply_critical` as an equality: the dicyclic digraph at `k = 2`
(order 20) is a deeply critical oriented clique. -/
theorem dicClique_two_deeply_critical_eq_true :
    IsDeeplyCriticalOrientedClique (dicClique 2) = True :=
  eq_true dicClique_two_deeply_critical

/-- `isEven_twelve` as an equality: twelve is even. -/
theorem isEven_twelve_eq_true : IsEven 12 = True :=
  eq_true isEven_twelve

end DeeplyCriticalOrientedClique.Sanity
