import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.HoffmanRounding
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.Sec678Engine
import Conjectures.Erdos.P585.Sec6PathCoverHelpers
import Conjectures.Erdos.P585.LoopErasedWalk
import Conjectures.Erdos.P585.Lemma82Walk

/-!
# Section 8 Lemma 8.2 (Alternating Connections Attaching W to U)

Completes the formalization of Lemma 8.2 from Section 8 of `2612.05410v1.pdf`:
1. Independent `3τ`-step `Q`-bridges, exact marginals, collision bounds (Regimes A, B, C, D),
   and Asymmetric LLL (`exists_color_disjoint_bridges`).
2. Figure 8.1 alternating bridge exchange, degree invariants, fresh-right acyclicity,
   and `lemma82_of_lemma81 : Spec.Prop_Lemma81 → Spec.Prop_Lemma82`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators Classical

/-! ## Section 4: Independent Bridges, Collision Bounds, and Asymmetric LLL -/

section BridgesAndLLL

/-- Weierstrass lower bound: `1 - ∑_{i ∈ S} y_i ≤ ∏_{i ∈ S} (1 - y_i)` for `y_i ∈ [0, 1]`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (S : Finset ι) (y : ι → ℝ)
    (hy0 : ∀ i ∈ S, 0 ≤ y i) (hy1 : ∀ i ∈ S, y i ≤ 1) :
    1 - ∑ i ∈ S, y i ≤ ∏ i ∈ S, (1 - y i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ y a := hy0 a (Finset.mem_insert_self a s)
    have ha1 : y a ≤ 1 := hy1 a (Finset.mem_insert_self a s)
    have hs_ih : 1 - ∑ i ∈ s, y i ≤ ∏ i ∈ s, (1 - y i) :=
      ih (fun i hi => hy0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hy1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, y i :=
      Finset.sum_nonneg fun i hi => hy0 i (Finset.mem_insert_of_mem hi)
    have h1 : (1 - y a) * (1 - ∑ i ∈ s, y i) ≤ (1 - y a) * ∏ i ∈ s, (1 - y i) :=
      mul_le_mul_of_nonneg_left hs_ih (by linarith)
    nlinarith

/-- Length-`n` `Q`-bridge probability space from `a` to `b`. -/
noncomputable def bridgeSpace {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Matrix X X ℝ) (hQ : IsDoublyStochastic Q) (n : ℕ) (a b : X)
    (hZ : 0 < (Q ^ n) a b) : FinProbSpace (Fin (n + 1) → X) where
  w ω := if ω 0 = a ∧ ω (Fin.last n) = b then trajWeight Q n ω / (Q ^ n) a b else 0
  w_nonneg ω := by
    split_ifs
    · exact div_nonneg (trajWeight_nonneg hQ.1 n ω) (le_of_lt hZ)
    · exact le_rfl
  sum_w := by
    have h1 :
        (∑ ω : Fin (n + 1) → X,
          if ω 0 = a ∧ ω (Fin.last n) = b then trajWeight Q n ω / (Q ^ n) a b else 0) =
        (∑ ω : Fin (n + 1) → X,
          if ω 0 = a ∧ ω (Fin.last n) = b then trajWeight Q n ω else 0) / (Q ^ n) a b := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
    rw [h1, sum_trajWeight_eq_pow, div_self (ne_of_gt hZ)]

lemma bridgeSpace_w_pos {X : Type*} [Fintype X] [DecidableEq X]
    {Q : Matrix X X ℝ} {hQ : IsDoublyStochastic Q} {n : ℕ} {a b : X}
    {hZ : 0 < (Q ^ n) a b} {ω : Fin (n + 1) → X}
    (hpos : 0 < (bridgeSpace Q hQ n a b hZ).w ω) :
    ω 0 = a ∧ ω (Fin.last n) = b ∧ ∀ t : Fin n, 0 < Q (ω t.castSucc) (ω t.succ) := by
  dsimp only [bridgeSpace] at hpos
  split_ifs at hpos with h0
  · refine ⟨h0.1, h0.2, fun t => ?_⟩
    have htw : 0 < trajWeight Q n ω := by
      have := (div_pos_iff_of_pos_right hZ).mp hpos
      exact this
    rcases eq_or_lt_of_le (hQ.1 (ω t.castSucc) (ω t.succ)) with hq0 | hqpos
    · have : trajWeight Q n ω = 0 := Finset.prod_eq_zero (Finset.mem_univ t) hq0.symm
      linarith
    · exact hqpos
  · linarith

/-- Exact 1-point marginal of a `Q`-bridge at time `s`. -/
lemma bridgeSpace_prob_at {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Matrix X X ℝ) (hQ : IsDoublyStochastic Q) (n : ℕ) (a b : X)
    (hZ : 0 < (Q ^ n) a b) (s : Fin (n + 1)) (u : X) :
    (bridgeSpace Q hQ n a b hZ).prob (Finset.univ.filter (fun ω => ω s = u)) =
      (Q ^ s.1) a u * (Q ^ (n - s.1)) u b / (Q ^ n) a b := by
  unfold FinProbSpace.prob bridgeSpace
  rw [Finset.sum_filter]
  have hdiv :
      (∑ ω : Fin (n + 1) → X,
        if ω s = u then
          (if ω 0 = a ∧ ω (Fin.last n) = b then trajWeight Q n ω / (Q ^ n) a b else 0)
        else 0) =
      (∑ ω : Fin (n + 1) → X,
        if ω ⟨s.1, by omega⟩ = u then
          (if (fun i : Fin (s.1 + 1) => ω ⟨i.1, by omega⟩) 0 = a then (1 : ℝ) else 0) *
          (if (fun j : Fin (n - s.1 + 1) => ω ⟨s.1 + j.1, by omega⟩) (Fin.last (n - s.1)) = b
            then (1 : ℝ) else 0) * trajWeight Q n ω
        else 0) / (Q ^ n) a b := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only
    have hs_eq : ω ⟨s.1, by omega⟩ = ω s := congrArg ω (Fin.ext rfl)
    have h0_eq : ω ⟨(0 : Fin (s.1 + 1)).1, by omega⟩ = ω 0 := congrArg ω (Fin.ext rfl)
    have hlast_eq : ω ⟨s.1 + (Fin.last (n - s.1)).1, by omega⟩ = ω (Fin.last n) :=
      congrArg ω (Fin.ext (by simp [Fin.last]; omega))
    simp only [hs_eq, h0_eq, hlast_eq]
    by_cases hsu : ω s = u <;> by_cases h0 : ω 0 = a <;> by_cases hb : ω (Fin.last n) = b <;>
      simp [hsu, h0, hb]
  rw [hdiv]
  congr 1
  rw [sum_trajWeight_split Q (k := s.1) (m := n - s.1) (n := n)
    (Nat.add_sub_cancel' (Nat.le_of_lt_succ s.2)) u
    (g₁ := fun ω₁ => if ω₁ 0 = a then (1 : ℝ) else 0)
    (g₂ := fun ω₂ => if ω₂ (Fin.last (n - s.1)) = b then (1 : ℝ) else 0)]
  have h1 :
      (∑ ω₁ : Fin (s.1 + 1) → X,
        if ω₁ (Fin.last s.1) = u then (if ω₁ 0 = a then (1 : ℝ) else 0) * trajWeight Q s.1 ω₁
        else 0) = (Q ^ s.1) a u := by
    rw [← sum_trajWeight_eq_pow Q s.1 a u]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    by_cases h1 : ω₁ 0 = a <;> by_cases h2 : ω₁ (Fin.last s.1) = u <;> simp [h1, h2]
  have h2 :
      (∑ ω₂ : Fin (n - s.1 + 1) → X,
        if ω₂ 0 = u then
          (if ω₂ (Fin.last (n - s.1)) = b then (1 : ℝ) else 0) * trajWeight Q (n - s.1) ω₂
        else 0) = (Q ^ (n - s.1)) u b := by
    rw [← sum_trajWeight_eq_pow Q (n - s.1) u b]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    by_cases h1 : ω₂ 0 = u <;> by_cases h2 : ω₂ (Fin.last (n - s.1)) = b <;> simp [h1, h2]
  rw [h1, h2]

/-- Exact 2-point marginal of a `Q`-bridge at times `s₁ ≤ s₂`. -/
lemma bridgeSpace_prob_at2 {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Matrix X X ℝ) (hQ : IsDoublyStochastic Q) (n : ℕ) (a b : X)
    (hZ : 0 < (Q ^ n) a b) {s₁ s₂ : Fin (n + 1)} (h12 : s₁.1 ≤ s₂.1) (u v : X) :
    (bridgeSpace Q hQ n a b hZ).prob (Finset.univ.filter (fun ω => ω s₁ = u ∧ ω s₂ = v)) =
      (Q ^ s₁.1) a u * (Q ^ (s₂.1 - s₁.1)) u v * (Q ^ (n - s₂.1)) v b / (Q ^ n) a b := by
  unfold FinProbSpace.prob bridgeSpace
  rw [Finset.sum_filter]
  have hdiv :
      (∑ ω : Fin (n + 1) → X,
        if ω s₁ = u ∧ ω s₂ = v then
          (if ω 0 = a ∧ ω (Fin.last n) = b then trajWeight Q n ω / (Q ^ n) a b else 0)
        else 0) =
      (∑ ω : Fin (n + 1) → X,
        if ω ⟨s₂.1, by omega⟩ = v then
          (if (fun i : Fin (s₂.1 + 1) => ω ⟨i.1, by omega⟩) 0 = a ∧
              (fun i : Fin (s₂.1 + 1) => ω ⟨i.1, by omega⟩) ⟨s₁.1, by omega⟩ = u
            then (1 : ℝ) else 0) *
          (if (fun j : Fin (n - s₂.1 + 1) => ω ⟨s₂.1 + j.1, by omega⟩) (Fin.last (n - s₂.1)) = b
            then (1 : ℝ) else 0) * trajWeight Q n ω
        else 0) / (Q ^ n) a b := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only
    have h0_eq : ω ⟨(0 : Fin (s₂.1 + 1)).1, by omega⟩ = ω 0 := congrArg ω (Fin.ext rfl)
    have hs1_eq : ω ⟨s₁.1, by omega⟩ = ω s₁ := congrArg ω (Fin.ext rfl)
    have hs2_eq : ω ⟨s₂.1, by omega⟩ = ω s₂ := congrArg ω (Fin.ext rfl)
    have hlast_eq : ω ⟨s₂.1 + (Fin.last (n - s₂.1)).1, by omega⟩ = ω (Fin.last n) :=
      congrArg ω (Fin.ext (by simp [Fin.last]; omega))
    simp only [h0_eq, hs1_eq, hs2_eq, hlast_eq]
    by_cases h1 : ω s₁ = u <;> by_cases h2 : ω s₂ = v <;>
      by_cases h0 : ω 0 = a <;> by_cases hb : ω (Fin.last n) = b <;>
      simp [h1, h2, h0, hb]
  rw [hdiv]
  congr 1
  rw [sum_trajWeight_split Q (k := s₂.1) (m := n - s₂.1) (n := n)
    (Nat.add_sub_cancel' (Nat.le_of_lt_succ s₂.2)) v
    (g₁ := fun ω₁ => if ω₁ 0 = a ∧ ω₁ ⟨s₁.1, by omega⟩ = u then (1 : ℝ) else 0)
    (g₂ := fun ω₂ => if ω₂ (Fin.last (n - s₂.1)) = b then (1 : ℝ) else 0)]
  have hright :
      (∑ ω₂ : Fin (n - s₂.1 + 1) → X,
        if ω₂ 0 = v then
          (if ω₂ (Fin.last (n - s₂.1)) = b then (1 : ℝ) else 0) * trajWeight Q (n - s₂.1) ω₂
        else 0) = (Q ^ (n - s₂.1)) v b := by
    rw [← sum_trajWeight_eq_pow Q (n - s₂.1) v b]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    by_cases h1 : ω₂ 0 = v <;> by_cases h2 : ω₂ (Fin.last (n - s₂.1)) = b <;> simp [h1, h2]
  have hleft :
      (∑ ω₁ : Fin (s₂.1 + 1) → X,
        if ω₁ (Fin.last s₂.1) = v then
          (if ω₁ 0 = a ∧ ω₁ ⟨s₁.1, by omega⟩ = u then (1 : ℝ) else 0) * trajWeight Q s₂.1 ω₁
        else 0) = (Q ^ s₁.1) a u * (Q ^ (s₂.1 - s₁.1)) u v := by
    have hrew :
        (∑ ω₁ : Fin (s₂.1 + 1) → X,
          if ω₁ (Fin.last s₂.1) = v then
            (if ω₁ 0 = a ∧ ω₁ ⟨s₁.1, by omega⟩ = u then (1 : ℝ) else 0) * trajWeight Q s₂.1 ω₁
          else 0) =
        ∑ ω₁ : Fin (s₂.1 + 1) → X,
          if ω₁ ⟨s₁.1, by omega⟩ = u then
            (if (fun i : Fin (s₁.1 + 1) => ω₁ ⟨i.1, by omega⟩) 0 = a then (1 : ℝ) else 0) *
            (if (fun j : Fin (s₂.1 - s₁.1 + 1) => ω₁ ⟨s₁.1 + j.1, by omega⟩)
                (Fin.last (s₂.1 - s₁.1)) = v then (1 : ℝ) else 0) *
              trajWeight Q s₂.1 ω₁
          else 0 := by
      refine Finset.sum_congr rfl fun ω₁ _ => ?_
      dsimp only
      have h0_eq : ω₁ ⟨(0 : Fin (s₁.1 + 1)).1, by omega⟩ = ω₁ 0 := congrArg ω₁ (Fin.ext rfl)
      have hlast_eq : ω₁ ⟨s₁.1 + (Fin.last (s₂.1 - s₁.1)).1, by omega⟩ = ω₁ (Fin.last s₂.1) :=
        congrArg ω₁ (Fin.ext (by simp [Fin.last]; omega))
      simp only [h0_eq, hlast_eq]
      by_cases h1 : ω₁ (Fin.last s₂.1) = v <;> by_cases h2 : ω₁ 0 = a <;>
        by_cases h3 : ω₁ ⟨s₁.1, by omega⟩ = u <;> simp [h1, h2, h3]
    rw [hrew, sum_trajWeight_split Q (k := s₁.1) (m := s₂.1 - s₁.1) (n := s₂.1)
      (Nat.add_sub_cancel' h12) u
      (g₁ := fun ωa => if ωa 0 = a then (1 : ℝ) else 0)
      (g₂ := fun ωb => if ωb (Fin.last (s₂.1 - s₁.1)) = v then (1 : ℝ) else 0)]
    have ha :
        (∑ ωa : Fin (s₁.1 + 1) → X,
          if ωa (Fin.last s₁.1) = u then (if ωa 0 = a then (1 : ℝ) else 0) * trajWeight Q s₁.1 ωa
          else 0) = (Q ^ s₁.1) a u := by
      rw [← sum_trajWeight_eq_pow Q s₁.1 a u]
      refine Finset.sum_congr rfl fun ωa _ => ?_
      by_cases h1 : ωa 0 = a <;> by_cases h2 : ωa (Fin.last s₁.1) = u <;> simp [h1, h2]
    have hb :
        (∑ ωb : Fin (s₂.1 - s₁.1 + 1) → X,
          if ωb 0 = u then
            (if ωb (Fin.last (s₂.1 - s₁.1)) = v then (1 : ℝ) else 0) *
              trajWeight Q (s₂.1 - s₁.1) ωb
          else 0) = (Q ^ (s₂.1 - s₁.1)) u v := by
      rw [← sum_trajWeight_eq_pow Q (s₂.1 - s₁.1) u v]
      refine Finset.sum_congr rfl fun ωb _ => ?_
      by_cases h1 : ωb 0 = u <;> by_cases h2 : ωb (Fin.last (s₂.1 - s₁.1)) = v <;> simp [h1, h2]
    rw [ha, hb]
  rw [hleft, hright]

lemma sum_bridgeSpace_prob_at {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Matrix X X ℝ) (hQ : IsDoublyStochastic Q) (n : ℕ) (a b : X)
    (hZ : 0 < (Q ^ n) a b) (s : Fin (n + 1)) :
    ∑ u : X, (bridgeSpace Q hQ n a b hZ).prob (Finset.univ.filter (fun ω => ω s = u)) = 1 := by
  simp_rw [bridgeSpace_prob_at]
  rw [← Finset.sum_div, ← Matrix.mul_apply, ← pow_add,
    Nat.add_sub_cancel' (Nat.le_of_lt_succ s.2), div_self (ne_of_gt hZ)]

/-- Product-space probability of a single-coordinate event. -/
lemma pi_prob_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (B : ∀ i, FinProbSpace (Ω i)) (k : ι) (E : Finset (Ω k)) :
    (FinProbSpace.pi B).prob (Finset.univ.filter (fun f : ∀ i, Ω i => f k ∈ E)) =
      (B k).prob E := by
  rw [← FinProbSpace.expect_indicator, ← FinProbSpace.expect_indicator]
  have hfun : (fun f : ∀ i, Ω i =>
      if f ∈ Finset.univ.filter (fun g : ∀ i, Ω i => g k ∈ E) then (1 : ℝ) else 0) =
      (fun f : ∀ i, Ω i => if f k ∈ E then (1 : ℝ) else 0) := by
    funext f; simp
  rw [hfun]
  exact FinProbSpace.pi_expect_coord B k (fun x => if x ∈ E then (1 : ℝ) else 0)

/-- Product-space probability of a conjunction of two events on distinct coordinates. -/
lemma pi_prob_two_coords {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (B : ∀ i, FinProbSpace (Ω i)) {k₁ k₂ : ι} (hne : k₁ ≠ k₂)
    (E₁ : Finset (Ω k₁)) (E₂ : Finset (Ω k₂)) :
    (FinProbSpace.pi B).prob
      (Finset.univ.filter (fun f : ∀ i, Ω i => f k₁ ∈ E₁ ∧ f k₂ ∈ E₂)) =
      (B k₁).prob E₁ * (B k₂).prob E₂ := by
  let F₁ := Finset.univ.filter (fun f : ∀ i, Ω i => f k₁ ∈ E₁)
  let F₂ := Finset.univ.filter (fun f : ∀ i, Ω i => f k₂ ∈ E₂)
  have hinter : Finset.univ.filter (fun f : ∀ i, Ω i => f k₁ ∈ E₁ ∧ f k₂ ∈ E₂) = F₁ ∩ F₂ := by
    ext f; simp [F₁, F₂]
  rw [hinter]
  have hind := FinProbSpace.pi_prob_inter_of_disjoint_support B
    (U := ({k₁} : Finset ι)) (W := ({k₂} : Finset ι))
    (Finset.disjoint_singleton.mpr hne) (E := F₁) (F := F₂)
    (fun f₁ f₂ h => by simp [F₁, h k₁ (Finset.mem_singleton_self k₁)])
    (fun f₁ f₂ h => by simp [F₂, h k₂ (Finset.mem_singleton_self k₂)])
  rw [hind, pi_prob_coord, pi_prob_coord]

/-- **Core Asymmetric LLL Theorem for Lemma 8.2**:
produces a collection of `m` valid `3τ`-step `Q`-bridges from `a k` to `b k` such that ALL
`m * (3τ + 1)` visited states lie in pairwise distinct `P_base`-components! -/
theorem exists_color_disjoint_bridges {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {U : Finset V}
    {M P_base J : SimpleGraph U} {L R : Set V}
    (hMP : M ≤ P_base) (hPH : P_base ≤ Spec.induceFinset H U)
    (hJH : J ≤ Spec.induceFinset H U)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u, M.Adj u.1 (partner u).1)
    (Q : Matrix {u : U // u.1 ∈ L} {u : U // u.1 ∈ L} ℝ)
    (hQ : IsDoublyStochastic Q)
    (hQ_supp : ∀ i j, Q i j ≠ 0 → J.Adj (partner i).1 j.1)
    {ℓ τ C_col : ℕ} (hℓ : 1 ≤ ℓ) (hℓτ : ℓ ≤ τ)
    {β : ℝ} (hβ_nn : 0 ≤ β)
    (hβ : ∀ t : ℕ, ℓ ≤ t → ∀ i j : {u : U // u.1 ∈ L},
      (Q ^ t) i j ≤ β ∧ (Q.transpose ^ t) i j ≤ β)
    (hcol_card : ∀ i : {u : U // u.1 ∈ L},
      (Finset.univ.filter (fun j : {u : U // u.1 ∈ L} => P_base.Reachable i.1 j.1)).card ≤ C_col)
    (h62 : ∀ t : ℕ, τ ≤ t → ∀ i j : {u : U // u.1 ∈ L},
      (1 / 2 : ℝ) * (1 / (Fintype.card {u : U // u.1 ∈ L} : ℝ)) ≤ (Q ^ t) i j ∧
      (Q ^ t) i j ≤ (3 / 2 : ℝ) * (1 / (Fintype.card {u : U // u.1 ∈ L} : ℝ)))
    (hshort : ∀ (k : ℕ), k ≤ ℓ → ∀ (γ : Fin (k + 1) → {u : U // u.1 ∈ L}),
      (∀ t : Fin k, J.Adj (partner (γ t.castSucc)).1 (γ t.succ).1) →
      ∀ t₁ t₂ : Fin (k + 1), t₁ < t₂ → ¬ P_base.Reachable (γ t₁).1 (γ t₂).1)
    {m : ℕ} (xEnd yEnd : Fin m → V) (a b : Fin m → {u : U // u.1 ∈ L})
    (hxa : ∀ k, H.Adj (xEnd k) (a k).1.1)
    (hyb : ∀ k, H.Adj (yEnd k) (partner (b k)).1.1)
    (hD_xx : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (DSet H P_base ℓ (xEnd k₁)) (DSet H P_base ℓ (xEnd k₂)))
    (hD_yy : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (DSet H P_base ℓ (yEnd k₁)) (DSet H P_base ℓ (yEnd k₂)))
    (hD_xy : ∀ k₁ k₂, Disjoint (DSet H P_base ℓ (xEnd k₁)) (DSet H P_base ℓ (yEnd k₂)))
    (hnum : 12 * ((3 * τ + 1 : ℕ) : ℝ) ^ 2 * (C_col : ℝ) * β ≤ 1 / 8)
    [Nonempty {u : U // u.1 ∈ L}] :
    ∃ ω : Fin m → Fin (3 * τ + 1) → {u : U // u.1 ∈ L},
      (∀ k, ω k 0 = a k ∧ ω k (Fin.last (3 * τ)) = b k) ∧
      (∀ k (t : Fin (3 * τ)), J.Adj (partner (ω k t.castSucc)).1 (ω k t.succ).1) ∧
      (∀ k₁ k₂ t₁ t₂, (k₁, t₁) ≠ (k₂, t₂) → ¬ P_base.Reachable (ω k₁ t₁).1 (ω k₂ t₂).1) := by
  let X := {u : U // u.1 ∈ L}
  let n : ℕ := 3 * τ
  have hN_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hZ_pos : ∀ k : Fin m, 0 < (Q ^ n) (a k) (b k) := fun k => by
    have h := (h62 n (by omega) (a k) (b k)).1
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (1 / (Fintype.card X : ℝ)) := by positivity
    linarith
  have hratio3 : ∀ (t : ℕ), τ ≤ t → ∀ (i j : X) (k : Fin m),
      (Q ^ t) i j / (Q ^ n) (a k) (b k) ≤ 3 := by
    intro t ht i j k
    have hnum_le := (h62 t ht i j).2
    have hden_ge := (h62 n (by omega) (a k) (b k)).1
    rw [div_le_iff₀ (hZ_pos k)]
    linarith
  have hMH : ∀ {u v : U}, M.Adj u v → H.Adj u.1 v.1 := fun h => hPH (hMP h)
  have hJH' : ∀ {u v : U}, J.Adj u v → H.Adj u.1 v.1 := fun h => hJH h
  let B : Fin m → FinProbSpace (Fin (n + 1) → X) := fun k => bridgeSpace Q hQ n (a k) (b k) (hZ_pos k)
  let P : FinProbSpace (Fin m → Fin (n + 1) → X) := FinProbSpace.pi B
  let sameCol : X → X → Prop := fun u v => P_base.Reachable u.1 v.1
  let μ : Fin m → Fin (n + 1) → X → ℝ :=
    fun k t u => (B k).prob (Finset.univ.filter (fun γ => γ t = u))
  have hμ_eq : ∀ k t u, μ k t u = (Q ^ t.1) (a k) u * (Q ^ (n - t.1)) u (b k) / (Q ^ n) (a k) (b k) :=
    fun k t u => bridgeSpace_prob_at Q hQ n (a k) (b k) (hZ_pos k) t u
  have hμ_nn : ∀ k t u, 0 ≤ μ k t u := fun k t u => (B k).prob_nonneg _
  have hμ_sum : ∀ k t, ∑ u : X, μ k t u = 1 :=
    fun k t => sum_bridgeSpace_prob_at Q hQ n (a k) (b k) (hZ_pos k) t
  have hμ_pos_Q : ∀ k t u, 0 < μ k t u → 0 < (Q ^ t.1) (a k) u ∧ 0 < (Q ^ (n - t.1)) u (b k) := by
    intro k t u hpos
    rw [hμ_eq] at hpos
    have hmul : 0 < (Q ^ t.1) (a k) u * (Q ^ (n - t.1)) u (b k) :=
      (div_pos_iff_of_pos_right (hZ_pos k)).mp hpos
    have hnn1 : 0 ≤ (Q ^ t.1) (a k) u := (hQ.pow t.1).1 _ _
    have hnn2 : 0 ≤ (Q ^ (n - t.1)) u (b k) := (hQ.pow (n - t.1)).1 _ _
    constructor
    · rcases eq_or_lt_of_le hnn1 with h0 | hlt
      · rw [← h0, zero_mul] at hmul; linarith
      · exact hlt
    · rcases eq_or_lt_of_le hnn2 with h0 | hlt
      · rw [← h0, mul_zero] at hmul; linarith
      · exact hlt
  -- Event definitions
  let E_self : Fin m → Finset (Fin m → Fin (n + 1) → X) := fun k =>
    Finset.univ.filter (fun f => ∃ t₁ t₂ : Fin (n + 1), t₁ < t₂ ∧ sameCol (f k t₁) (f k t₂))
  let E_pair : Fin m → Fin m → Finset (Fin m → Fin (n + 1) → X) := fun k₁ k₂ =>
    Finset.univ.filter (fun f => ∃ t₁ t₂ : Fin (n + 1), sameCol (f k₁ t₁) (f k₂ t₂))
  let E_hit : Fin m → Fin m → Fin (n + 1) → Fin (n + 1) → Finset (Fin m → Fin (n + 1) → X) :=
    fun k₁ k₂ t₁ t₂ => Finset.univ.filter (fun f => sameCol (f k₁ t₁) (f k₂ t₂))
  have hhit_eq : ∀ {k₁ k₂ : Fin m}, k₁ ≠ k₂ → ∀ t₁ t₂,
      P.prob (E_hit k₁ k₂ t₁ t₂) =
        ∑ u : X, ∑ v : X, if sameCol u v then μ k₁ t₁ u * μ k₂ t₂ v else 0 := by
    intro k₁ k₂ hne t₁ t₂
    have hpart : E_hit k₁ k₂ t₁ t₂ =
        (Finset.univ.filter (fun p : X × X => sameCol p.1 p.2)).biUnion
          (fun p => Finset.univ.filter (fun f => f k₁ t₁ = p.1 ∧ f k₂ t₂ = p.2)) := by
      ext f
      simp only [E_hit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Prod.exists]
      constructor
      · intro h; exact ⟨f k₁ t₁, f k₂ t₂, h, rfl, rfl⟩
      · rintro ⟨u, v, huv, rfl, rfl⟩; exact huv
    have hdisj : Set.Pairwise (↑(Finset.univ.filter (fun p : X × X => sameCol p.1 p.2)) : Set (X × X))
        (Function.onFun Disjoint (fun p =>
          Finset.univ.filter (fun f : Fin m → Fin (n + 1) → X => f k₁ t₁ = p.1 ∧ f k₂ t₂ = p.2))) := by
      intro p₁ _ p₂ _ hne_p
      rw [Function.onFun, Finset.disjoint_left]
      intro f hf1 hf2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
      exact hne_p (Prod.ext (hf1.1.symm.trans hf2.1) (hf1.2.symm.trans hf2.2))
    rw [hpart]
    have hprob_biU :
        P.prob ((Finset.univ.filter (fun p : X × X => sameCol p.1 p.2)).biUnion
          (fun p => Finset.univ.filter (fun f => f k₁ t₁ = p.1 ∧ f k₂ t₂ = p.2))) =
        ∑ p ∈ Finset.univ.filter (fun p : X × X => sameCol p.1 p.2),
          P.prob (Finset.univ.filter (fun f => f k₁ t₁ = p.1 ∧ f k₂ t₂ = p.2)) := by
      unfold FinProbSpace.prob
      exact Finset.sum_biUnion hdisj
    rw [hprob_biU]
    have hterm : ∀ p : X × X,
        P.prob (Finset.univ.filter (fun f => f k₁ t₁ = p.1 ∧ f k₂ t₂ = p.2)) =
          μ k₁ t₁ p.1 * μ k₂ t₂ p.2 := by
      intro p
      have h := pi_prob_two_coords B hne
        (Finset.univ.filter (fun γ : Fin (n + 1) → X => γ t₁ = p.1))
        (Finset.univ.filter (fun γ : Fin (n + 1) → X => γ t₂ = p.2))
      simpa [P, μ] using h
    simp_rw [hterm]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  -- REGIME A: Self-collision bound for a fixed bridge k
  have hRegA : ∀ k : Fin m, P.prob (E_self k) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (3 * (C_col : ℝ) * β) := by
    intro k
    have hsub : E_self k ⊆ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).biUnion
        (fun p => if p.1 < p.2 then E_hit k k p.1 p.2 else ∅) := by
      intro f hf
      simp only [E_self, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨t₁, t₂, hlt, hcol⟩
      exact Finset.mem_biUnion.mpr ⟨(t₁, t₂), Finset.mem_univ _, by simp [hlt, E_hit, hcol]⟩
    have hpair_le : ∀ t₁ t₂ : Fin (n + 1), t₁ < t₂ →
        P.prob (E_hit k k t₁ t₂) ≤ 3 * (C_col : ℝ) * β := by
      intro t₁ t₂ hlt
      have hcoord : P.prob (E_hit k k t₁ t₂) =
          (B k).prob (Finset.univ.filter (fun γ => sameCol (γ t₁) (γ t₂))) := by
        simpa [P, E_hit] using pi_prob_coord B k
          (Finset.univ.filter (fun γ : Fin (n + 1) → X => sameCol (γ t₁) (γ t₂)))
      rw [hcoord]
      by_cases hgap_le : t₂.1 - t₁.1 ≤ ℓ
      · -- Distance ≤ ℓ: impossible along any positive-weight trajectory
        have hzero : (B k).prob (Finset.univ.filter (fun γ => sameCol (γ t₁) (γ t₂))) = 0 := by
          unfold FinProbSpace.prob
          refine Finset.sum_eq_zero fun γ hγ => ?_
          have hcol : sameCol (γ t₁) (γ t₂) := (Finset.mem_filter.mp hγ).2
          by_contra hne0
          have hpos : 0 < (B k).w γ :=
            lt_of_le_of_ne ((B k).w_nonneg γ) (Ne.symm hne0)
          have hvalid_all := (bridgeSpace_w_pos hpos).2.2
          let dlen : ℕ := t₂.1 - t₁.1
          let γ' : Fin (dlen + 1) → X := fun s => γ ⟨t₁.1 + s.1, by omega⟩
          have hvalid' : ∀ s : Fin dlen, J.Adj (partner (γ' s.castSucc)).1 (γ' s.succ).1 := by
            intro s
            have hq := hvalid_all ⟨t₁.1 + s.1, by omega⟩
            have h1 : (⟨t₁.1 + s.1, by omega⟩ : Fin n).castSucc = ⟨t₁.1 + s.castSucc.1, by omega⟩ := by
              ext; simp
            have h2 : (⟨t₁.1 + s.1, by omega⟩ : Fin n).succ = ⟨t₁.1 + s.succ.1, by omega⟩ := by
              ext; simp; omega
            rw [h1, h2] at hq
            exact hQ_supp _ _ (ne_of_gt hq)
          have h0_lt : (0 : Fin (dlen + 1)) < Fin.last dlen := by
            show (0 : ℕ) < dlen; omega
          have h0_eq : γ' 0 = γ t₁ := by simp [γ']
          have hlast_eq : γ' (Fin.last dlen) = γ t₂ := by
            simp only [γ', Fin.last]; congr 1; ext; dsimp; omega
          exact hshort dlen hgap_le γ' hvalid' 0 (Fin.last dlen) h0_lt (h0_eq ▸ hlast_eq ▸ hcol)
        rw [hzero]
        positivity
      · -- Gap > ℓ: expand via exact 2-point marginal
        have hgap_ge : ℓ ≤ t₂.1 - t₁.1 := by omega
        have hexpand :
            (B k).prob (Finset.univ.filter (fun γ => sameCol (γ t₁) (γ t₂))) =
              ∑ u : X, ∑ v : X, if sameCol u v then
                (Q ^ t₁.1) (a k) u * (Q ^ (t₂.1 - t₁.1)) u v * (Q ^ (n - t₂.1)) v (b k) /
                  (Q ^ n) (a k) (b k)
              else 0 := by
          have hpart : Finset.univ.filter (fun γ : Fin (n + 1) → X => sameCol (γ t₁) (γ t₂)) =
              (Finset.univ.filter (fun p : X × X => sameCol p.1 p.2)).biUnion
                (fun p => Finset.univ.filter (fun γ => γ t₁ = p.1 ∧ γ t₂ = p.2)) := by
            ext γ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Prod.exists]
            exact ⟨fun h => ⟨γ t₁, γ t₂, h, rfl, rfl⟩, by rintro ⟨u, v, h, rfl, rfl⟩; exact h⟩
          have hdisj : Set.Pairwise (↑(Finset.univ.filter (fun p : X × X => sameCol p.1 p.2)) : Set (X × X))
              (Function.onFun Disjoint (fun p =>
                Finset.univ.filter (fun γ : Fin (n + 1) → X => γ t₁ = p.1 ∧ γ t₂ = p.2))) := by
            intro p₁ _ p₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro γ h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
          rw [hpart]
          unfold FinProbSpace.prob
          rw [Finset.sum_biUnion hdisj]
          have hterm : ∀ p : X × X,
              ∑ γ ∈ Finset.univ.filter (fun γ => γ t₁ = p.1 ∧ γ t₂ = p.2), (B k).w γ =
                (Q ^ t₁.1) (a k) p.1 * (Q ^ (t₂.1 - t₁.1)) p.1 p.2 *
                  (Q ^ (n - t₂.1)) p.2 (b k) / (Q ^ n) (a k) (b k) :=
            fun p => bridgeSpace_prob_at2 Q hQ n (a k) (b k) (hZ_pos k) (le_of_lt hlt) p.1 p.2
          simp_rw [hterm, Finset.sum_filter, Fintype.sum_prod_type]
        rw [hexpand]
        have hcol_card_r : ∀ u : X,
            ((Finset.univ.filter (fun v : X => sameCol u v)).card : ℝ) ≤ (C_col : ℝ) :=
          fun u => by exact_mod_cast hcol_card u
        have hcol_symm : ∀ u v : X, sameCol u v ↔ sameCol v u :=
          fun u v => ⟨fun h => h.symm, fun h => h.symm⟩
        by_cases ht2 : t₂.1 ≤ 2 * τ
        · -- Prefix case: 3τ - t₂ ≥ τ
          calc
            ∑ u : X, ∑ v : X, (if sameCol u v then
                (Q ^ t₁.1) (a k) u * (Q ^ (t₂.1 - t₁.1)) u v *
                  (Q ^ (n - t₂.1)) v (b k) / (Q ^ n) (a k) (b k) else 0)
                ≤ ∑ u : X, (Q ^ t₁.1) (a k) u * ∑ v : X, (if sameCol u v then 3 * β else 0) := by
                  refine Finset.sum_le_sum fun u _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun v _ => ?_
                  split_ifs
                  · have h1 := (hβ (t₂.1 - t₁.1) hgap_ge u v).1
                    have h2 := hratio3 (n - t₂.1) (by omega) v (b k) k
                    have hnn1 : 0 ≤ (Q ^ t₁.1) (a k) u := (hQ.pow t₁.1).1 _ _
                    have hnn2 : 0 ≤ (Q ^ (t₂.1 - t₁.1)) u v := (hQ.pow (t₂.1 - t₁.1)).1 _ _
                    have hnn3 : 0 ≤ (Q ^ (n - t₂.1)) v (b k) / (Q ^ n) (a k) (b k) :=
                      div_nonneg ((hQ.pow (n - t₂.1)).1 _ _) (le_of_lt (hZ_pos k))
                    rw [mul_div_assoc]
                    have hprod : (Q ^ (t₂.1 - t₁.1)) u v *
                        ((Q ^ (n - t₂.1)) v (b k) / (Q ^ n) (a k) (b k)) ≤ β * 3 :=
                      mul_le_mul h1 h2 hnn3 hβ_nn
                    nlinarith
                  · simp
            _ ≤ ∑ u : X, (Q ^ t₁.1) (a k) u * (3 * (C_col : ℝ) * β) := by
                  refine Finset.sum_le_sum fun u _ =>
                    mul_le_mul_of_nonneg_left ?_ ((hQ.pow t₁.1).1 _ _)
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                  have hcc := hcol_card_r u
                  nlinarith
            _ = (∑ u : X, (Q ^ t₁.1) (a k) u) * (3 * (C_col : ℝ) * β) := (Finset.sum_mul _ _ _).symm
            _ = 3 * (C_col : ℝ) * β := by rw [(hQ.pow t₁.1).2.1 (a k), one_mul]
        · by_cases ht1 : τ ≤ t₁.1
          · -- Suffix case: t₁ ≥ τ
            rw [Finset.sum_comm]
            calc
              ∑ v : X, ∑ u : X, (if sameCol u v then
                  (Q ^ t₁.1) (a k) u * (Q ^ (t₂.1 - t₁.1)) u v *
                    (Q ^ (n - t₂.1)) v (b k) / (Q ^ n) (a k) (b k) else 0)
                  ≤ ∑ v : X, (Q ^ (n - t₂.1)) v (b k) * ∑ u : X, (if sameCol v u then 3 * β else 0) := by
                    refine Finset.sum_le_sum fun v _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_le_sum fun u _ => ?_
                    by_cases hc : sameCol u v
                    · have hc' : sameCol v u := (hcol_symm u v).mp hc
                      simp only [hc, hc', ↓reduceIte]
                      have h1 := (hβ (t₂.1 - t₁.1) hgap_ge u v).1
                      have h2 := hratio3 t₁.1 ht1 (a k) u k
                      have hnn2 : 0 ≤ (Q ^ (t₂.1 - t₁.1)) u v := (hQ.pow (t₂.1 - t₁.1)).1 _ _
                      have hnn3 : 0 ≤ (Q ^ (n - t₂.1)) v (b k) := (hQ.pow (n - t₂.1)).1 _ _
                      have hrew : (Q ^ t₁.1) (a k) u * (Q ^ (t₂.1 - t₁.1)) u v *
                          (Q ^ (n - t₂.1)) v (b k) / (Q ^ n) (a k) (b k) =
                          (Q ^ (n - t₂.1)) v (b k) *
                            (((Q ^ t₁.1) (a k) u / (Q ^ n) (a k) (b k)) * (Q ^ (t₂.1 - t₁.1)) u v) := by
                        ring
                      rw [hrew]
                      have hprod : ((Q ^ t₁.1) (a k) u / (Q ^ n) (a k) (b k)) *
                          (Q ^ (t₂.1 - t₁.1)) u v ≤ 3 * β :=
                        mul_le_mul h2 h1 hnn2 (by norm_num)
                      exact mul_le_mul_of_nonneg_left hprod hnn3
                    · have hc' : ¬ sameCol v u := fun h => hc ((hcol_symm u v).mpr h)
                      simp [hc, hc']
              _ ≤ ∑ v : X, (Q ^ (n - t₂.1)) v (b k) * (3 * (C_col : ℝ) * β) := by
                    refine Finset.sum_le_sum fun v _ =>
                      mul_le_mul_of_nonneg_left ?_ ((hQ.pow (n - t₂.1)).1 _ _)
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                    have hcc := hcol_card_r v
                    nlinarith
              _ = (∑ v : X, (Q ^ (n - t₂.1)) v (b k)) * (3 * (C_col : ℝ) * β) :=
                    (Finset.sum_mul _ _ _).symm
              _ = 3 * (C_col : ℝ) * β := by rw [(hQ.pow (n - t₂.1)).2.2 (b k), one_mul]
          · -- Product comparison case: t₁ < τ and t₂ > 2τ, so t₂ - t₁ ≥ τ
            have hgap_tau : τ ≤ t₂.1 - t₁.1 := by omega
            by_cases ht1_l : ℓ ≤ t₁.1
            · rw [Finset.sum_comm]
              calc
                ∑ v : X, ∑ u : X, (if sameCol u v then
                    (Q ^ t₁.1) (a k) u * (Q ^ (t₂.1 - t₁.1)) u v *
                      (Q ^ (n - t₂.1)) v (b k) / (Q ^ n) (a k) (b k) else 0)
                    ≤ ∑ v : X, (Q ^ (n - t₂.1)) v (b k) * ∑ u : X, (if sameCol v u then 3 * β else 0) := by
                      refine Finset.sum_le_sum fun v _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_le_sum fun u _ => ?_
                      by_cases hc : sameCol u v
                      · have hc' : sameCol v u := (hcol_symm u v).mp hc
                        simp only [hc, hc', ↓reduceIte]
                        have h1 := (hβ t₁.1 ht1_l (a k) u).1
                        have h2 := hratio3 (t₂.1 - t₁.1) hgap_tau u v k
                        have hnn1 : 0 ≤ (Q ^ t₁.1) (a k) u := (hQ.pow t₁.1).1 _ _
                        have hnn3 : 0 ≤ (Q ^ (n - t₂.1)) v (b k) := (hQ.pow (n - t₂.1)).1 _ _
                        have hrew : (Q ^ t₁.1) (a k) u * (Q ^ (t₂.1 - t₁.1)) u v *
                            (Q ^ (n - t₂.1)) v (b k) / (Q ^ n) (a k) (b k) =
                            (Q ^ (n - t₂.1)) v (b k) *
                              ((Q ^ t₁.1) (a k) u * ((Q ^ (t₂.1 - t₁.1)) u v / (Q ^ n) (a k) (b k))) := by
                          ring
                        rw [hrew]
                        have hprod : (Q ^ t₁.1) (a k) u *
                            ((Q ^ (t₂.1 - t₁.1)) u v / (Q ^ n) (a k) (b k)) ≤ β * 3 :=
                          mul_le_mul h1 h2 (div_nonneg ((hQ.pow (t₂.1 - t₁.1)).1 _ _) (le_of_lt (hZ_pos k))) hβ_nn
                        nlinarith
                      · have hc' : ¬ sameCol v u := fun h => hc ((hcol_symm u v).mpr h)
                        simp [hc, hc']
                _ ≤ ∑ v : X, (Q ^ (n - t₂.1)) v (b k) * (3 * (C_col : ℝ) * β) := by
                      refine Finset.sum_le_sum fun v _ =>
                        mul_le_mul_of_nonneg_left ?_ ((hQ.pow (n - t₂.1)).1 _ _)
                      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                      have hcc := hcol_card_r v
                      nlinarith
                _ = 3 * (C_col : ℝ) * β := by
                      rw [← Finset.sum_mul, (hQ.pow (n - t₂.1)).2.2 (b k), one_mul]
            · by_cases ht2_l : ℓ ≤ n - t₂.1
              · calc
                  ∑ u : X, ∑ v : X, (if sameCol u v then
                      (Q ^ t₁.1) (a k) u * (Q ^ (t₂.1 - t₁.1)) u v *
                        (Q ^ (n - t₂.1)) v (b k) / (Q ^ n) (a k) (b k) else 0)
                      ≤ ∑ u : X, (Q ^ t₁.1) (a k) u * ∑ v : X, (if sameCol u v then 3 * β else 0) := by
                        refine Finset.sum_le_sum fun u _ => ?_
                        rw [Finset.mul_sum]
                        refine Finset.sum_le_sum fun v _ => ?_
                        split_ifs
                        · have h1 := (hβ (n - t₂.1) ht2_l v (b k)).1
                          have h2 := hratio3 (t₂.1 - t₁.1) hgap_tau u v k
                          have hnn1 : 0 ≤ (Q ^ t₁.1) (a k) u := (hQ.pow t₁.1).1 _ _
                          have hnn3 : 0 ≤ (Q ^ (n - t₂.1)) v (b k) := (hQ.pow (n - t₂.1)).1 _ _
                          have hrew : (Q ^ t₁.1) (a k) u * (Q ^ (t₂.1 - t₁.1)) u v *
                              (Q ^ (n - t₂.1)) v (b k) / (Q ^ n) (a k) (b k) =
                              (Q ^ t₁.1) (a k) u *
                                (((Q ^ (t₂.1 - t₁.1)) u v / (Q ^ n) (a k) (b k)) *
                                  (Q ^ (n - t₂.1)) v (b k)) := by ring
                          rw [hrew]
                          have hprod : ((Q ^ (t₂.1 - t₁.1)) u v / (Q ^ n) (a k) (b k)) *
                              (Q ^ (n - t₂.1)) v (b k) ≤ 3 * β :=
                            mul_le_mul h2 h1 hnn3 (by norm_num)
                          exact mul_le_mul_of_nonneg_left hprod hnn1
                        · simp
                  _ ≤ ∑ u : X, (Q ^ t₁.1) (a k) u * (3 * (C_col : ℝ) * β) := by
                        refine Finset.sum_le_sum fun u _ =>
                          mul_le_mul_of_nonneg_left ?_ ((hQ.pow t₁.1).1 _ _)
                        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                        have hcc := hcol_card_r u
                        nlinarith
                  _ = 3 * (C_col : ℝ) * β := by
                        rw [← Finset.sum_mul, (hQ.pow t₁.1).2.1 (a k), one_mul]
              · -- Both near opposite ends xEnd k and yEnd k: every term is 0!
                have hzero :
                    ∑ u : X, ∑ v : X, (if sameCol u v then
                      (Q ^ t₁.1) (a k) u * (Q ^ (t₂.1 - t₁.1)) u v *
                        (Q ^ (n - t₂.1)) v (b k) / (Q ^ n) (a k) (b k) else 0) = 0 := by
                  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
                  split_ifs with hc
                  · by_contra hne0
                    have hpos : 0 < (Q ^ t₁.1) (a k) u * (Q ^ (t₂.1 - t₁.1)) u v *
                        (Q ^ (n - t₂.1)) v (b k) / (Q ^ n) (a k) (b k) :=
                      lt_of_le_of_ne (div_nonneg (mul_nonneg (mul_nonneg ((hQ.pow t₁.1).1 _ _)
                        ((hQ.pow (t₂.1 - t₁.1)).1 _ _)) ((hQ.pow (n - t₂.1)).1 _ _))
                        (le_of_lt (hZ_pos k))) (Ne.symm hne0)
                    have hmul := (div_pos_iff_of_pos_right (hZ_pos k)).mp hpos
                    have h1 : 0 < (Q ^ t₁.1) (a k) u := by
                      rcases eq_or_lt_of_le ((hQ.pow t₁.1).1 (a k) u) with h0 | hlt
                      · rw [← h0, zero_mul, zero_mul] at hmul; linarith
                      · exact hlt
                    have h3 : 0 < (Q ^ (n - t₂.1)) v (b k) := by
                      rcases eq_or_lt_of_le ((hQ.pow (n - t₂.1)).1 v (b k)) with h0 | hlt
                      · rw [← h0, mul_zero] at hmul; linarith
                      · exact hlt
                    have hx : v.1.1 ∈ DSet H P_base ℓ (xEnd k) :=
                      DSet_mem_of_near_start hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ (by omega)
                        (hxa k) h1 hc (Or.inl rfl)
                    have hy : v.1.1 ∈ DSet H P_base ℓ (yEnd k) :=
                      DSet_mem_of_near_end hMP hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ (by omega)
                        (hyb k) h3 (SimpleGraph.Reachable.refl _) (Or.inl rfl)
                    exact Finset.disjoint_left.mp (hD_xy k k) hx hy
                  · rfl
                rw [hzero]
                positivity
    calc
      P.prob (E_self k)
          ≤ P.prob ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).biUnion
              (fun p => if p.1 < p.2 then E_hit k k p.1 p.2 else ∅)) := P.prob_mono hsub
      _ ≤ ∑ p : Fin (n + 1) × Fin (n + 1),
            P.prob (if p.1 < p.2 then E_hit k k p.1 p.2 else ∅) := P.prob_biUnion_le _ _
      _ ≤ ∑ _p : Fin (n + 1) × Fin (n + 1), (3 * (C_col : ℝ) * β) := by
            refine Finset.sum_le_sum fun p _ => ?_
            split_ifs with hlt
            · exact hpair_le p.1 p.2 hlt
            · rw [P.prob_empty]; positivity
      _ = ((n + 1 : ℕ) : ℝ) ^ 2 * (3 * (C_col : ℝ) * β) := by
            simp [Finset.card_univ, sq]
  -- REGIME B: Middle position of another bridge k'
  have hmid_sum : ∀ (t₂ : Fin (n + 1)), ℓ ≤ t₂.1 → t₂.1 ≤ n - ℓ →
      ∀ v : X, ∑ k' : Fin m, μ k' t₂ v ≤ 3 * β := by
    intro t₂ ht2_lo ht2_hi v
    by_cases ht2_mid : t₂.1 ≤ 2 * τ
    · -- Prefix comparison
      have h1 : ∀ k' : Fin m, μ k' t₂ v ≤ 3 * (Q ^ t₂.1) (a k') v := by
        intro k'
        rw [hμ_eq, mul_div_assoc]
        have hr := hratio3 (n - t₂.1) (by omega) v (b k') k'
        have hnn := (hQ.pow t₂.1).1 (a k') v
        nlinarith
      have hsplit : ∀ k' : Fin m,
          (Q ^ t₂.1) (a k') v = ∑ y : X, (Q ^ ℓ) (a k') y * (Q ^ (t₂.1 - ℓ)) y v := by
        intro k'
        have hpow : Q ^ t₂.1 = Q ^ ℓ * Q ^ (t₂.1 - ℓ) := by
          rw [← pow_add, Nat.add_sub_cancel' ht2_lo]
        rw [hpow, Matrix.mul_apply]
      have hstep_l : ∀ y : X, ∑ k' : Fin m, (Q ^ ℓ) (a k') y ≤ β := by
        intro y
        by_cases hex : ∃ k₀ : Fin m, 0 < (Q ^ ℓ) (a k₀) y
        · rcases hex with ⟨k₀, hk₀⟩
          rw [Finset.sum_eq_single k₀]
          · exact (hβ ℓ le_rfl (a k₀) y).1
          · intro k' _ hne
            by_contra hne0
            have hk' : 0 < (Q ^ ℓ) (a k') y :=
              lt_of_le_of_ne ((hQ.pow ℓ).1 _ _) (Ne.symm hne0)
            have hD0 : y.1.1 ∈ DSet H P_base ℓ (xEnd k₀) :=
              DSet_mem_of_near_start hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ le_rfl
                (hxa k₀) hk₀ (SimpleGraph.Reachable.refl _) (Or.inl rfl)
            have hD' : y.1.1 ∈ DSet H P_base ℓ (xEnd k') :=
              DSet_mem_of_near_start hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ le_rfl
                (hxa k') hk' (SimpleGraph.Reachable.refl _) (Or.inl rfl)
            exact Finset.disjoint_left.mp (hD_xx k' k₀ hne) hD' hD0
          · intro h; exact absurd (Finset.mem_univ k₀) h
        · push Not at hex
          have h0 : ∑ k' : Fin m, (Q ^ ℓ) (a k') y ≤ 0 := Finset.sum_nonpos fun k' _ => hex k'
          linarith
      calc
        ∑ k' : Fin m, μ k' t₂ v ≤ ∑ k' : Fin m, 3 * (Q ^ t₂.1) (a k') v :=
          Finset.sum_le_sum fun k' _ => h1 k'
        _ = 3 * ∑ k' : Fin m, ∑ y : X, (Q ^ ℓ) (a k') y * (Q ^ (t₂.1 - ℓ)) y v := by
              rw [← Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun k' _ => hsplit k'
        _ ≤ 3 * β :=
              mul_le_mul_of_nonneg_left
                (doubly_stochastic_pointwise_sum_preserved (Q ^ (t₂.1 - ℓ)) (hQ.pow (t₂.1 - ℓ))
                  Finset.univ (fun k' y => (Q ^ ℓ) (a k') y) β hstep_l v) (by norm_num)
    · -- Reversed suffix comparison: t₂ > 2τ ≥ τ and n - t₂ ≥ ℓ
      have h1 : ∀ k' : Fin m, μ k' t₂ v ≤ 3 * (Q.transpose ^ (n - t₂.1)) (b k') v := by
        intro k'
        rw [hμ_eq]
        have htr : (Q.transpose ^ (n - t₂.1)) (b k') v = (Q ^ (n - t₂.1)) v (b k') := by
          rw [← Matrix.transpose_pow, Matrix.transpose_apply]
        rw [htr]
        have hr := hratio3 t₂.1 (by omega) (a k') v k'
        have hnn := (hQ.pow (n - t₂.1)).1 v (b k')
        have hrew : (Q ^ t₂.1) (a k') v * (Q ^ (n - t₂.1)) v (b k') / (Q ^ n) (a k') (b k') =
            ((Q ^ t₂.1) (a k') v / (Q ^ n) (a k') (b k')) * (Q ^ (n - t₂.1)) v (b k') := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hr hnn
      have hsplit : ∀ k' : Fin m,
          (Q.transpose ^ (n - t₂.1)) (b k') v =
            ∑ y : X, (Q.transpose ^ ℓ) (b k') y * (Q.transpose ^ (n - t₂.1 - ℓ)) y v := by
        intro k'
        have hpow : Q.transpose ^ (n - t₂.1) = Q.transpose ^ ℓ * Q.transpose ^ (n - t₂.1 - ℓ) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, Matrix.mul_apply]
      have hstep_l : ∀ y : X, ∑ k' : Fin m, (Q.transpose ^ ℓ) (b k') y ≤ β := by
        intro y
        by_cases hex : ∃ k₀ : Fin m, 0 < (Q.transpose ^ ℓ) (b k₀) y
        · rcases hex with ⟨k₀, hk₀⟩
          rw [Finset.sum_eq_single k₀]
          · exact (hβ ℓ le_rfl (b k₀) y).2
          · intro k' _ hne
            by_contra hne0
            have hk' : 0 < (Q.transpose ^ ℓ) (b k') y :=
              lt_of_le_of_ne ((hQ.transpose.pow ℓ).1 _ _) (Ne.symm hne0)
            have hk0' : 0 < (Q ^ ℓ) y (b k₀) := by
              rwa [← Matrix.transpose_pow, Matrix.transpose_apply] at hk₀
            have hk'' : 0 < (Q ^ ℓ) y (b k') := by
              rwa [← Matrix.transpose_pow, Matrix.transpose_apply] at hk'
            have hD0 : y.1.1 ∈ DSet H P_base ℓ (yEnd k₀) :=
              DSet_mem_of_near_end hMP hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ le_rfl
                (hyb k₀) hk0' (SimpleGraph.Reachable.refl _) (Or.inl rfl)
            have hD' : y.1.1 ∈ DSet H P_base ℓ (yEnd k') :=
              DSet_mem_of_near_end hMP hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ le_rfl
                (hyb k') hk'' (SimpleGraph.Reachable.refl _) (Or.inl rfl)
            exact Finset.disjoint_left.mp (hD_yy k' k₀ hne) hD' hD0
          · intro h; exact absurd (Finset.mem_univ k₀) h
        · push Not at hex
          have h0 : ∑ k' : Fin m, (Q.transpose ^ ℓ) (b k') y ≤ 0 :=
            Finset.sum_nonpos fun k' _ => hex k'
          linarith
      calc
        ∑ k' : Fin m, μ k' t₂ v ≤ ∑ k' : Fin m, 3 * (Q.transpose ^ (n - t₂.1)) (b k') v :=
          Finset.sum_le_sum fun k' _ => h1 k'
        _ = 3 * ∑ k' : Fin m, ∑ y : X,
              (Q.transpose ^ ℓ) (b k') y * (Q.transpose ^ (n - t₂.1 - ℓ)) y v := by
              rw [← Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun k' _ => hsplit k'
        _ ≤ 3 * β :=
              mul_le_mul_of_nonneg_left
                (doubly_stochastic_pointwise_sum_preserved
                  (Q.transpose ^ (n - t₂.1 - ℓ)) (hQ.transpose.pow (n - t₂.1 - ℓ))
                  Finset.univ (fun k' y => (Q.transpose ^ ℓ) (b k') y) β hstep_l v) (by norm_num)
  have hRegB_pt : ∀ (k : Fin m) (t₁ t₂ : Fin (n + 1)), ℓ ≤ t₂.1 → t₂.1 ≤ n - ℓ →
      ∑ k' ∈ Finset.univ.erase k, P.prob (E_hit k k' t₁ t₂) ≤ 3 * (C_col : ℝ) * β := by
    intro k t₁ t₂ ht2_lo ht2_hi
    have hsum_eq :
        ∑ k' ∈ Finset.univ.erase k, P.prob (E_hit k k' t₁ t₂) =
          ∑ u : X, μ k t₁ u * ∑ v : X,
            if sameCol u v then ∑ k' ∈ Finset.univ.erase k, μ k' t₂ v else 0 := by
      have h1 : ∀ k' ∈ Finset.univ.erase k,
          P.prob (E_hit k k' t₁ t₂) =
            ∑ u : X, ∑ v : X, if sameCol u v then μ k t₁ u * μ k' t₂ v else 0 :=
        fun k' hk' => hhit_eq (Ne.symm (Finset.ne_of_mem_erase hk')) t₁ t₂
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hc : sameCol u v
      · simp [hc, ← Finset.mul_sum]
      · simp [hc]
    rw [hsum_eq]
    calc
      ∑ u : X, μ k t₁ u * ∑ v : X,
          (if sameCol u v then ∑ k' ∈ Finset.univ.erase k, μ k' t₂ v else 0)
          ≤ ∑ u : X, μ k t₁ u * ∑ v : X, (if sameCol u v then 3 * β else 0) := by
            refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hμ_nn k t₁ u)
            refine Finset.sum_le_sum fun v _ => ?_
            split_ifs
            · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k _)
                (fun k' _ _ => hμ_nn k' t₂ v)) (hmid_sum t₂ ht2_lo ht2_hi v)
            · exact le_rfl
      _ ≤ ∑ u : X, μ k t₁ u * (3 * (C_col : ℝ) * β) := by
            refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hμ_nn k t₁ u)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcc : ((Finset.univ.filter (fun v : X => sameCol u v)).card : ℝ) ≤ (C_col : ℝ) := by
              exact_mod_cast hcol_card u
            nlinarith
      _ = (∑ u : X, μ k t₁ u) * (3 * (C_col : ℝ) * β) := (Finset.sum_mul _ _ _).symm
      _ = 3 * (C_col : ℝ) * β := by rw [hμ_sum k t₁, one_mul]
  -- REGIME C: Middle position of k vs near positions of all other bridges k' ≠ k
  have hRegC_helper : ∀ (k : Fin m) (t₁ : Fin (n + 1)) (S_near : Finset (Fin (n + 1)))
      (p_pre : X → ℝ) (K_step : X → X → ℝ),
      (∀ v, 0 ≤ p_pre v) → (∑ v, p_pre v = 1) →
      (∀ v w, 0 ≤ K_step v w ∧ K_step v w ≤ β) →
      (∀ w, μ k t₁ w ≤ 3 * ∑ v, p_pre v * K_step v w) →
      (∀ v : X, ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
        ¬ ((∃ t₂ ∈ S_near, ∃ i w, 0 < K_step v w ∧ 0 < μ k₁ t₂ i ∧ sameCol w i) ∧
           (∃ t₂ ∈ S_near, ∃ i w, 0 < K_step v w ∧ 0 < μ k₂ t₂ i ∧ sameCol w i))) →
      ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_near, P.prob (E_hit k k' t₁ t₂) ≤
        3 * (S_near.card : ℝ) * (C_col : ℝ) * β := by
    intro k t₁ S_near p_pre K_step hp_nn hp_sum hK hμ_le huniq
    have hstep1 :
        ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_near, P.prob (E_hit k k' t₁ t₂) ≤
          3 * ∑ v : X, p_pre v *
            ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_near, ∑ i : X,
              μ k' t₂ i * ∑ w : X, if sameCol w i then K_step v w else 0 := by
      have hrewrite :
          (3 * ∑ v : X, p_pre v *
              ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_near, ∑ i : X,
                μ k' t₂ i * ∑ w : X, (if sameCol w i then K_step v w else 0)) =
          ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_near, ∑ w : X, ∑ i : X,
            if sameCol w i then (3 * ∑ v : X, p_pre v * K_step v w) * μ k' t₂ i else 0 := by
        rw [Finset.mul_sum]
        calc
          ∑ v : X, 3 * (p_pre v * ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_near, ∑ i : X,
              μ k' t₂ i * ∑ w : X, if sameCol w i then K_step v w else 0)
              = ∑ v : X, ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_near, ∑ i : X, ∑ w : X,
                  if sameCol w i then 3 * (p_pre v * K_step v w) * μ k' t₂ i else 0 := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [← mul_assoc, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k' _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t₂ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← mul_assoc, Finset.mul_sum]
                refine Finset.sum_congr rfl fun w _ => ?_
                split_ifs <;> ring
          _ = ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_near, ∑ w : X, ∑ i : X,
                ∑ v : X, if sameCol w i then 3 * (p_pre v * K_step v w) * μ k' t₂ i else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k' _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t₂ _ => ?_
                rw [Finset.sum_comm]
                conv_lhs =>
                  arg 2; ext i
                  rw [Finset.sum_comm]
                rw [Finset.sum_comm]
          _ = ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_near, ∑ w : X, ∑ i : X,
                if sameCol w i then (3 * ∑ v : X, p_pre v * K_step v w) * μ k' t₂ i else 0 := by
                refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun t₂ _ =>
                  Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
                by_cases hc : sameCol w i
                · simp only [hc, ↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum]
                · simp [hc]
      rw [hrewrite]
      refine Finset.sum_le_sum fun k' hk' => Finset.sum_le_sum fun t₂ _ => ?_
      rw [hhit_eq (Ne.symm (Finset.ne_of_mem_erase hk')) t₁ t₂]
      refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right (hμ_le w) (hμ_nn k' t₂ i)
      · exact le_rfl
    have hinner : ∀ v : X,
        ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_near, ∑ i : X,
          μ k' t₂ i * ∑ w : X, (if sameCol w i then K_step v w else 0) ≤
          (S_near.card : ℝ) * (C_col : ℝ) * β := by
      intro v
      have hsingle : ∀ k' : Fin m,
          ∑ t₂ ∈ S_near, ∑ i : X, μ k' t₂ i * ∑ w : X, (if sameCol w i then K_step v w else 0) ≤
            (S_near.card : ℝ) * (C_col : ℝ) * β := by
        intro k'
        calc
          ∑ t₂ ∈ S_near, ∑ i : X, μ k' t₂ i * ∑ w : X, (if sameCol w i then K_step v w else 0)
              ≤ ∑ t₂ ∈ S_near, ∑ i : X, μ k' t₂ i * ((C_col : ℝ) * β) := by
                refine Finset.sum_le_sum fun t₂ _ => Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_left ?_ (hμ_nn k' t₂ i)
                calc
                  ∑ w : X, (if sameCol w i then K_step v w else 0)
                      ≤ ∑ w : X, (if sameCol i w then β else 0) := by
                        refine Finset.sum_le_sum fun w _ => ?_
                        by_cases hc : sameCol w i
                        · have hc' : sameCol i w := hc.symm
                          simp [hc, hc', (hK v w).2]
                        · have hc' : ¬ sameCol i w := fun h => hc h.symm
                          simp [hc, hc']
                  _ ≤ (C_col : ℝ) * β := by
                        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                        have hcc : ((Finset.univ.filter (fun w : X => sameCol i w)).card : ℝ) ≤
                            (C_col : ℝ) := by exact_mod_cast hcol_card i
                        exact mul_le_mul_of_nonneg_right hcc hβ_nn
          _ = ∑ _t₂ ∈ S_near, ((C_col : ℝ) * β) := by
                refine Finset.sum_congr rfl fun t₂ _ => ?_
                rw [← Finset.sum_mul, hμ_sum k' t₂, one_mul]
          _ = (S_near.card : ℝ) * (C_col : ℝ) * β := by simp [mul_assoc]
      by_cases hex : ∃ k₀ ∈ Finset.univ.erase k,
          ∃ t₂ ∈ S_near, ∃ i w : X, 0 < K_step v w ∧ 0 < μ k₀ t₂ i ∧ sameCol w i
      · rcases hex with ⟨k₀, hk₀, hact₀⟩
        rw [Finset.sum_eq_single k₀]
        · exact hsingle k₀
        · intro k' hk' hne
          refine Finset.sum_eq_zero fun t₂ ht₂ => Finset.sum_eq_zero fun i _ => ?_
          by_cases hμ0 : μ k' t₂ i = 0
          · simp [hμ0]
          · have hμpos : 0 < μ k' t₂ i := lt_of_le_of_ne (hμ_nn k' t₂ i) (Ne.symm hμ0)
            have hzero_w : ∑ w : X, (if sameCol w i then K_step v w else 0) = 0 := by
              refine Finset.sum_eq_zero fun w _ => ?_
              split_ifs with hc
              · by_contra hK0
                have hKpos : 0 < K_step v w := lt_of_le_of_ne (hK v w).1 (Ne.symm hK0)
                exact huniq v k' k₀ hne ⟨⟨t₂, ht₂, i, w, hKpos, hμpos, hc⟩, hact₀⟩
              · rfl
            rw [hzero_w, mul_zero]
        · intro h; exact absurd hk₀ h
      · have hzero :
            ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_near, ∑ i : X,
              μ k' t₂ i * ∑ w : X, (if sameCol w i then K_step v w else 0) = 0 := by
          refine Finset.sum_eq_zero fun k' hk' => Finset.sum_eq_zero fun t₂ ht₂ =>
            Finset.sum_eq_zero fun i _ => ?_
          by_cases hμ0 : μ k' t₂ i = 0
          · simp [hμ0]
          · have hμpos : 0 < μ k' t₂ i := lt_of_le_of_ne (hμ_nn k' t₂ i) (Ne.symm hμ0)
            have hzero_w : ∑ w : X, (if sameCol w i then K_step v w else 0) = 0 := by
              refine Finset.sum_eq_zero fun w _ => ?_
              split_ifs with hc
              · by_contra hK0
                have hKpos : 0 < K_step v w := lt_of_le_of_ne (hK v w).1 (Ne.symm hK0)
                exact hex ⟨k', hk', t₂, ht₂, i, w, hKpos, hμpos, hc⟩
              · rfl
            rw [hzero_w, mul_zero]
        rw [hzero]
        positivity
    calc
      ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_near, P.prob (E_hit k k' t₁ t₂)
          ≤ 3 * ∑ v : X, p_pre v * ((S_near.card : ℝ) * (C_col : ℝ) * β) :=
            le_trans hstep1 (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinner v) (hp_nn v))
              (by norm_num))
      _ = 3 * ((∑ v : X, p_pre v) * ((S_near.card : ℝ) * (C_col : ℝ) * β)) := by
            rw [Finset.sum_mul]
      _ = 3 * (S_near.card : ℝ) * (C_col : ℝ) * β := by rw [hp_sum, one_mul]; ring
  -- Instantiate Regime C for both near-start and near-end of k'
  let S_start : Finset (Fin (n + 1)) := Finset.univ.filter (fun t => t.1 < ℓ)
  let S_end : Finset (Fin (n + 1)) := Finset.univ.filter (fun t => n - ℓ < t.1)
  have hS_start_card : S_start.card ≤ ℓ := by
    have hsub : S_start.image Fin.val ⊆ Finset.range ℓ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    calc
      S_start.card = (S_start.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range ℓ).card := Finset.card_le_card hsub
      _ = ℓ := Finset.card_range ℓ
  have hS_end_card : S_end.card ≤ ℓ := by
    have hsub : S_end.image (fun t : Fin (n + 1) => n - t.1) ⊆ Finset.range ℓ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have h1 : n - ℓ < t.1 := (Finset.mem_filter.mp ht).2
      have h2 : t.1 ≤ n := Nat.le_of_lt_succ t.2
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (fun t : Fin (n + 1) => n - t.1) (S_end : Set (Fin (n + 1))) := by
      intro t₁ _ t₂ _ heq
      dsimp only at heq
      have h1 : t₁.1 ≤ n := Nat.le_of_lt_succ t₁.2
      have h2 : t₂.1 ≤ n := Nat.le_of_lt_succ t₂.2
      exact Fin.ext (by omega)
    calc
      S_end.card = (S_end.image (fun t : Fin (n + 1) => n - t.1)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ℓ).card := Finset.card_le_card hsub
      _ = ℓ := Finset.card_range ℓ
  have hRegC_pt : ∀ (k : Fin m) (t₁ : Fin (n + 1)), ℓ ≤ t₁.1 → t₁.1 ≤ n - ℓ →
      (∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_start, P.prob (E_hit k k' t₁ t₂)) +
      (∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂)) ≤
        6 * (ℓ : ℝ) * (C_col : ℝ) * β := by
    intro k t₁ ht1_lo ht1_hi
    by_cases ht1_mid : t₁.1 ≤ 2 * τ
    · let p_pre : X → ℝ := fun v => (Q ^ (t₁.1 - ℓ)) (a k) v
      let K_step : X → X → ℝ := fun v w => (Q ^ ℓ) v w
      have hp_nn : ∀ v, 0 ≤ p_pre v := fun v => (hQ.pow (t₁.1 - ℓ)).1 _ _
      have hp_sum : ∑ v, p_pre v = 1 := (hQ.pow (t₁.1 - ℓ)).2.1 (a k)
      have hK : ∀ v w, 0 ≤ K_step v w ∧ K_step v w ≤ β :=
        fun v w => ⟨(hQ.pow ℓ).1 v w, (hβ ℓ le_rfl v w).1⟩
      have hμ_le : ∀ w, μ k t₁ w ≤ 3 * ∑ v, p_pre v * K_step v w := by
        intro w
        have hpow : ∑ v, p_pre v * K_step v w = (Q ^ t₁.1) (a k) w := by
          simp only [p_pre, K_step, ← Matrix.mul_apply, ← pow_add, Nat.sub_add_cancel ht1_lo]
        rw [hpow, hμ_eq, mul_div_assoc]
        have hr := hratio3 (n - t₁.1) (by omega) w (b k) k
        have hnn := (hQ.pow t₁.1).1 (a k) w
        nlinarith
      have hStart : ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_start, P.prob (E_hit k k' t₁ t₂) ≤
          3 * (S_start.card : ℝ) * (C_col : ℝ) * β := by
        refine hRegC_helper k t₁ S_start p_pre K_step hp_nn hp_sum hK hμ_le ?_
        rintro v k₁ k₂ hne ⟨⟨t₂, ht₂, i₁, w₁, hK1, hμ1, hc1⟩, ⟨t₂', ht₂', i₂, w₂, hK2, hμ2, hc2⟩⟩
        have h1 := (hμ_pos_Q k₁ t₂ i₁ hμ1).1
        have h2 := (hμ_pos_Q k₂ t₂' i₂ hμ2).1
        have hD1 : v.1.1 ∈ DSet H P_base ℓ (xEnd k₁) :=
          DSet_mem_of_near_start hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ
            (le_of_lt (Finset.mem_filter.mp ht₂).2) (hxa k₁) h1 hc1.symm (Or.inr (Or.inl hK1))
        have hD2 : v.1.1 ∈ DSet H P_base ℓ (xEnd k₂) :=
          DSet_mem_of_near_start hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ
            (le_of_lt (Finset.mem_filter.mp ht₂').2) (hxa k₂) h2 hc2.symm (Or.inr (Or.inl hK2))
        exact Finset.disjoint_left.mp (hD_xx k₁ k₂ hne) hD1 hD2
      have hEnd : ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂) ≤
          3 * (S_end.card : ℝ) * (C_col : ℝ) * β := by
        refine hRegC_helper k t₁ S_end p_pre K_step hp_nn hp_sum hK hμ_le ?_
        rintro v k₁ k₂ hne ⟨⟨t₂, ht₂, i₁, w₁, hK1, hμ1, hc1⟩, ⟨t₂', ht₂', i₂, w₂, hK2, hμ2, hc2⟩⟩
        have h1 := (hμ_pos_Q k₁ t₂ i₁ hμ1).2
        have h2 := (hμ_pos_Q k₂ t₂' i₂ hμ2).2
        have ht2_le : n - t₂.1 ≤ ℓ := by have := (Finset.mem_filter.mp ht₂).2; omega
        have ht2'_le : n - t₂'.1 ≤ ℓ := by have := (Finset.mem_filter.mp ht₂').2; omega
        have hD1 : v.1.1 ∈ DSet H P_base ℓ (yEnd k₁) :=
          DSet_mem_of_near_end hMP hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ ht2_le
            (hyb k₁) h1 hc1.symm (Or.inr (Or.inl hK1))
        have hD2 : v.1.1 ∈ DSet H P_base ℓ (yEnd k₂) :=
          DSet_mem_of_near_end hMP hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ ht2'_le
            (hyb k₂) h2 hc2.symm (Or.inr (Or.inl hK2))
        exact Finset.disjoint_left.mp (hD_yy k₁ k₂ hne) hD1 hD2
      have hcs1 : (S_start.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hS_start_card
      have hcs2 : (S_end.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hS_end_card
      have hcb_nn : 0 ≤ (C_col : ℝ) * β := by positivity
      nlinarith
    · -- Suffix case: 2τ < t₁ ≤ n - ℓ
      let p_pre : X → ℝ := fun v => (Q.transpose ^ (n - t₁.1 - ℓ)) (b k) v
      let K_step : X → X → ℝ := fun v w => (Q.transpose ^ ℓ) v w
      have hp_nn : ∀ v, 0 ≤ p_pre v := fun v => (hQ.transpose.pow (n - t₁.1 - ℓ)).1 _ _
      have hp_sum : ∑ v, p_pre v = 1 := (hQ.transpose.pow (n - t₁.1 - ℓ)).2.1 (b k)
      have hK : ∀ v w, 0 ≤ K_step v w ∧ K_step v w ≤ β :=
        fun v w => ⟨(hQ.transpose.pow ℓ).1 v w, (hβ ℓ le_rfl v w).2⟩
      have hμ_le : ∀ w, μ k t₁ w ≤ 3 * ∑ v, p_pre v * K_step v w := by
        intro w
        have hpow : ∑ v, p_pre v * K_step v w = (Q ^ (n - t₁.1)) w (b k) := by
          have h1 : ∑ v, p_pre v * K_step v w = (Q.transpose ^ (n - t₁.1)) (b k) w := by
            simp only [p_pre, K_step, ← Matrix.mul_apply, ← pow_add,
              Nat.sub_add_cancel (show ℓ ≤ n - t₁.1 by omega)]
          rw [h1, ← Matrix.transpose_pow, Matrix.transpose_apply]
        rw [hpow, hμ_eq]
        have hr := hratio3 t₁.1 (by omega) (a k) w k
        have hnn := (hQ.pow (n - t₁.1)).1 w (b k)
        have hrew : (Q ^ t₁.1) (a k) w * (Q ^ (n - t₁.1)) w (b k) / (Q ^ n) (a k) (b k) =
            ((Q ^ t₁.1) (a k) w / (Q ^ n) (a k) (b k)) * (Q ^ (n - t₁.1)) w (b k) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hr hnn
      have hStart : ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_start, P.prob (E_hit k k' t₁ t₂) ≤
          3 * (S_start.card : ℝ) * (C_col : ℝ) * β := by
        refine hRegC_helper k t₁ S_start p_pre K_step hp_nn hp_sum hK hμ_le ?_
        rintro v k₁ k₂ hne ⟨⟨t₂, ht₂, i₁, w₁, hK1, hμ1, hc1⟩, ⟨t₂', ht₂', i₂, w₂, hK2, hμ2, hc2⟩⟩
        have h1 := (hμ_pos_Q k₁ t₂ i₁ hμ1).1
        have h2 := (hμ_pos_Q k₂ t₂' i₂ hμ2).1
        have hK1' : 0 < (Q ^ ℓ) w₁ v := by
          simpa [K_step, ← Matrix.transpose_pow, Matrix.transpose_apply] using hK1
        have hK2' : 0 < (Q ^ ℓ) w₂ v := by
          simpa [K_step, ← Matrix.transpose_pow, Matrix.transpose_apply] using hK2
        have hD1 : v.1.1 ∈ DSet H P_base ℓ (xEnd k₁) :=
          DSet_mem_of_near_start hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ
            (le_of_lt (Finset.mem_filter.mp ht₂).2) (hxa k₁) h1 hc1.symm (Or.inr (Or.inr hK1'))
        have hD2 : v.1.1 ∈ DSet H P_base ℓ (xEnd k₂) :=
          DSet_mem_of_near_start hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ
            (le_of_lt (Finset.mem_filter.mp ht₂').2) (hxa k₂) h2 hc2.symm (Or.inr (Or.inr hK2'))
        exact Finset.disjoint_left.mp (hD_xx k₁ k₂ hne) hD1 hD2
      have hEnd : ∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂) ≤
          3 * (S_end.card : ℝ) * (C_col : ℝ) * β := by
        refine hRegC_helper k t₁ S_end p_pre K_step hp_nn hp_sum hK hμ_le ?_
        rintro v k₁ k₂ hne ⟨⟨t₂, ht₂, i₁, w₁, hK1, hμ1, hc1⟩, ⟨t₂', ht₂', i₂, w₂, hK2, hμ2, hc2⟩⟩
        have h1 := (hμ_pos_Q k₁ t₂ i₁ hμ1).2
        have h2 := (hμ_pos_Q k₂ t₂' i₂ hμ2).2
        have hK1' : 0 < (Q ^ ℓ) w₁ v := by
          simpa [K_step, ← Matrix.transpose_pow, Matrix.transpose_apply] using hK1
        have hK2' : 0 < (Q ^ ℓ) w₂ v := by
          simpa [K_step, ← Matrix.transpose_pow, Matrix.transpose_apply] using hK2
        have ht2_le : n - t₂.1 ≤ ℓ := by have := (Finset.mem_filter.mp ht₂).2; omega
        have ht2'_le : n - t₂'.1 ≤ ℓ := by have := (Finset.mem_filter.mp ht₂').2; omega
        have hD1 : v.1.1 ∈ DSet H P_base ℓ (yEnd k₁) :=
          DSet_mem_of_near_end hMP hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ ht2_le
            (hyb k₁) h1 hc1.symm (Or.inr (Or.inr hK1'))
        have hD2 : v.1.1 ∈ DSet H P_base ℓ (yEnd k₂) :=
          DSet_mem_of_near_end hMP hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ ht2'_le
            (hyb k₂) h2 hc2.symm (Or.inr (Or.inr hK2'))
        exact Finset.disjoint_left.mp (hD_yy k₁ k₂ hne) hD1 hD2
      have hcs1 : (S_start.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hS_start_card
      have hcs2 : (S_end.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hS_end_card
      have hcb_nn : 0 ≤ (C_col : ℝ) * β := by positivity
      nlinarith
  -- REGIME D: Near-near collisions between distinct bridges have probability 0
  have hRegD : ∀ {k k' : Fin m}, k ≠ k' → ∀ {t₁ t₂ : Fin (n + 1)},
      (t₁ ∈ S_start ∨ t₁ ∈ S_end) → (t₂ ∈ S_start ∨ t₂ ∈ S_end) →
      P.prob (E_hit k k' t₁ t₂) = 0 := by
    intro k k' hne t₁ t₂ ht1 ht2
    rw [hhit_eq hne t₁ t₂]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    split_ifs with hc
    · by_contra hne0
      have hpos : 0 < μ k t₁ u * μ k' t₂ v :=
        lt_of_le_of_ne (mul_nonneg (hμ_nn k t₁ u) (hμ_nn k' t₂ v)) (Ne.symm hne0)
      have h1 : 0 < μ k t₁ u := by
        rcases eq_or_lt_of_le (hμ_nn k t₁ u) with h0 | hlt
        · rw [← h0, zero_mul] at hpos; linarith
        · exact hlt
      have h2 : 0 < μ k' t₂ v := by
        rcases eq_or_lt_of_le (hμ_nn k' t₂ v) with h0 | hlt
        · rw [← h0, mul_zero] at hpos; linarith
        · exact hlt
      have hD1 : v.1.1 ∈ DSet H P_base ℓ (xEnd k) ∨ v.1.1 ∈ DSet H P_base ℓ (yEnd k) := by
        rcases ht1 with hs | he
        · exact Or.inl (DSet_mem_of_near_start hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ
            (le_of_lt (Finset.mem_filter.mp hs).2) (hxa k) (hμ_pos_Q k t₁ u h1).1 hc (Or.inl rfl))
        · have hle : n - t₁.1 ≤ ℓ := by have := (Finset.mem_filter.mp he).2; omega
          exact Or.inr (DSet_mem_of_near_end hMP hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ hle
            (hyb k) (hμ_pos_Q k t₁ u h1).2 hc (Or.inl rfl))
      have hD2 : v.1.1 ∈ DSet H P_base ℓ (xEnd k') ∨ v.1.1 ∈ DSet H P_base ℓ (yEnd k') := by
        rcases ht2 with hs | he
        · exact Or.inl (DSet_mem_of_near_start hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ
            (le_of_lt (Finset.mem_filter.mp hs).2) (hxa k') (hμ_pos_Q k' t₂ v h2).1
            (SimpleGraph.Reachable.refl _) (Or.inl rfl))
        · have hle : n - t₂.1 ≤ ℓ := by have := (Finset.mem_filter.mp he).2; omega
          exact Or.inr (DSet_mem_of_near_end hMP hMH hJH' partner hpart Q hQ.1 hQ_supp hℓ hle
            (hyb k') (hμ_pos_Q k' t₂ v h2).2 (SimpleGraph.Reachable.refl _) (Or.inl rfl))
      rcases hD1 with hx1 | hy1 <;> rcases hD2 with hx2 | hy2
      · exact Finset.disjoint_left.mp (hD_xx k k' hne) hx1 hx2
      · exact Finset.disjoint_left.mp (hD_xy k k') hx1 hy2
      · exact Finset.disjoint_left.mp (hD_xy k' k) hx2 hy1
      · exact Finset.disjoint_left.mp (hD_yy k k' hne) hy1 hy2
    · rfl
  -- Total bad event probability sum involving a single bridge k
  let S_mid : Finset (Fin (n + 1)) := Finset.univ.filter (fun t => ℓ ≤ t.1 ∧ t.1 ≤ n - ℓ)
  have hbridge_sum : ∀ k : Fin m,
      P.prob (E_self k) + ∑ k' ∈ Finset.univ.erase k, P.prob (E_pair k k') ≤ 1 / 8 := by
    intro k
    have hpair_union : ∀ k' ∈ Finset.univ.erase k,
        P.prob (E_pair k k') ≤
          (∑ t₁ : Fin (n + 1), ∑ t₂ ∈ S_mid, P.prob (E_hit k k' t₁ t₂)) +
          (∑ t₁ ∈ S_mid, ∑ t₂ ∈ S_start, P.prob (E_hit k k' t₁ t₂)) +
          (∑ t₁ ∈ S_mid, ∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂)) := by
      intro k' hk'
      have hne : k ≠ k' := Ne.symm (Finset.ne_of_mem_erase hk')
      have hsub : E_pair k k' ⊆ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).biUnion
          (fun p => E_hit k k' p.1 p.2) := by
        intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨t₁, t₂, hc⟩
        exact Finset.mem_biUnion.mpr ⟨(t₁, t₂), Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
      have hle1 : P.prob (E_pair k k') ≤
          ∑ t₁ : Fin (n + 1), ∑ t₂ : Fin (n + 1), P.prob (E_hit k k' t₁ t₂) := by
        calc
          P.prob (E_pair k k')
              ≤ ∑ p : Fin (n + 1) × Fin (n + 1), P.prob (E_hit k k' p.1 p.2) :=
                le_trans (P.prob_mono hsub) (P.prob_biUnion_le _ _)
          _ = ∑ t₁ : Fin (n + 1), ∑ t₂ : Fin (n + 1), P.prob (E_hit k k' t₁ t₂) :=
                Fintype.sum_prod_type _
      have hsplit_t2 : ∀ t₁ : Fin (n + 1),
          ∑ t₂ : Fin (n + 1), P.prob (E_hit k k' t₁ t₂) ≤
            (∑ t₂ ∈ S_mid, P.prob (E_hit k k' t₁ t₂)) +
            (∑ t₂ ∈ S_start, P.prob (E_hit k k' t₁ t₂)) +
            (∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂)) := by
        intro t₁
        have huniv_sub : (Finset.univ : Finset (Fin (n + 1))) ⊆ S_mid ∪ S_start ∪ S_end := by
          intro t _
          simp only [Finset.mem_union, S_mid, S_start, S_end, Finset.mem_filter,
            Finset.mem_univ, true_and]
          omega
        have hsum_u : ∀ (A B : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℝ),
            (∀ x, 0 ≤ f x) → ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + (∑ x ∈ B, f x) := by
          intro A B f hf
          have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
          have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg fun x _ => hf x
          linarith
        calc
          ∑ t₂ : Fin (n + 1), P.prob (E_hit k k' t₁ t₂)
              ≤ ∑ t₂ ∈ S_mid ∪ S_start ∪ S_end, P.prob (E_hit k k' t₁ t₂) :=
                Finset.sum_le_sum_of_subset_of_nonneg huniv_sub (fun _ _ _ => P.prob_nonneg _)
          _ ≤ (∑ t₂ ∈ S_mid ∪ S_start, P.prob (E_hit k k' t₁ t₂)) +
              (∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂)) :=
                hsum_u (S_mid ∪ S_start) S_end _ (fun _ => P.prob_nonneg _)
          _ ≤ (∑ t₂ ∈ S_mid, P.prob (E_hit k k' t₁ t₂)) +
              (∑ t₂ ∈ S_start, P.prob (E_hit k k' t₁ t₂)) +
              (∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂)) := by
                have := hsum_u S_mid S_start (fun t₂ => P.prob (E_hit k k' t₁ t₂))
                  (fun _ => P.prob_nonneg _)
                linarith
      have hnear_drop : ∀ (S_n : Finset (Fin (n + 1))),
          (∀ t₂ ∈ S_n, t₂ ∈ S_start ∨ t₂ ∈ S_end) →
          ∑ t₁ : Fin (n + 1), ∑ t₂ ∈ S_n, P.prob (E_hit k k' t₁ t₂) =
            ∑ t₁ ∈ S_mid, ∑ t₂ ∈ S_n, P.prob (E_hit k k' t₁ t₂) := by
        intro S_n hSn
        rw [← Finset.sum_subset (Finset.subset_univ S_mid)]
        intro t₁ _ ht1_not
        refine Finset.sum_eq_zero fun t₂ ht₂ => hRegD hne ?_ (hSn t₂ ht₂)
        simp only [S_mid, S_start, S_end, Finset.mem_filter, Finset.mem_univ, true_and] at ht1_not ⊢
        omega
      calc
        P.prob (E_pair k k')
            ≤ ∑ t₁ : Fin (n + 1), ((∑ t₂ ∈ S_mid, P.prob (E_hit k k' t₁ t₂)) +
                (∑ t₂ ∈ S_start, P.prob (E_hit k k' t₁ t₂)) +
                (∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂))) :=
              le_trans hle1 (Finset.sum_le_sum fun t₁ _ => hsplit_t2 t₁)
        _ = (∑ t₁ : Fin (n + 1), ∑ t₂ ∈ S_mid, P.prob (E_hit k k' t₁ t₂)) +
            (∑ t₁ : Fin (n + 1), ∑ t₂ ∈ S_start, P.prob (E_hit k k' t₁ t₂)) +
            (∑ t₁ : Fin (n + 1), ∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂)) := by
              simp only [Finset.sum_add_distrib]
        _ = (∑ t₁ : Fin (n + 1), ∑ t₂ ∈ S_mid, P.prob (E_hit k k' t₁ t₂)) +
            (∑ t₁ ∈ S_mid, ∑ t₂ ∈ S_start, P.prob (E_hit k k' t₁ t₂)) +
            (∑ t₁ ∈ S_mid, ∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂)) := by
              rw [hnear_drop S_start (fun _ h => Or.inl h), hnear_drop S_end (fun _ h => Or.inr h)]
    have hsum_pair :
        ∑ k' ∈ Finset.univ.erase k, P.prob (E_pair k k') ≤
          ((n + 1 : ℕ) : ℝ) ^ 2 * (3 * (C_col : ℝ) * β) +
          ((n + 1 : ℕ) : ℝ) * (6 * (ℓ : ℝ) * (C_col : ℝ) * β) := by
      have h1 :
          ∑ k' ∈ Finset.univ.erase k, P.prob (E_pair k k') ≤
            (∑ t₁ : Fin (n + 1), ∑ t₂ ∈ S_mid, ∑ k' ∈ Finset.univ.erase k, P.prob (E_hit k k' t₁ t₂)) +
            ∑ t₁ ∈ S_mid,
              ((∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_start, P.prob (E_hit k k' t₁ t₂)) +
               (∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂))) := by
        calc
          ∑ k' ∈ Finset.univ.erase k, P.prob (E_pair k k')
              ≤ ∑ k' ∈ Finset.univ.erase k,
                  ((∑ t₁ : Fin (n + 1), ∑ t₂ ∈ S_mid, P.prob (E_hit k k' t₁ t₂)) +
                   (∑ t₁ ∈ S_mid, ∑ t₂ ∈ S_start, P.prob (E_hit k k' t₁ t₂)) +
                   (∑ t₁ ∈ S_mid, ∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂))) :=
                Finset.sum_le_sum hpair_union
          _ = (∑ k' ∈ Finset.univ.erase k, ∑ t₁ : Fin (n + 1), ∑ t₂ ∈ S_mid, P.prob (E_hit k k' t₁ t₂)) +
              ((∑ k' ∈ Finset.univ.erase k, ∑ t₁ ∈ S_mid, ∑ t₂ ∈ S_start, P.prob (E_hit k k' t₁ t₂)) +
               (∑ k' ∈ Finset.univ.erase k, ∑ t₁ ∈ S_mid, ∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂))) := by
                simp only [Finset.sum_add_distrib, add_assoc]
          _ = (∑ t₁ : Fin (n + 1), ∑ t₂ ∈ S_mid, ∑ k' ∈ Finset.univ.erase k, P.prob (E_hit k k' t₁ t₂)) +
              ∑ t₁ ∈ S_mid,
                ((∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_start, P.prob (E_hit k k' t₁ t₂)) +
                 (∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂))) := by
                congr 1
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm
                · rw [Finset.sum_add_distrib, Finset.sum_comm,
                    Finset.sum_comm (s := Finset.univ.erase k)]
      have hB_tot :
          ∑ t₁ : Fin (n + 1), ∑ t₂ ∈ S_mid, ∑ k' ∈ Finset.univ.erase k, P.prob (E_hit k k' t₁ t₂) ≤
            ((n + 1 : ℕ) : ℝ) ^ 2 * (3 * (C_col : ℝ) * β) := by
        calc
          ∑ t₁ : Fin (n + 1), ∑ t₂ ∈ S_mid, ∑ k' ∈ Finset.univ.erase k, P.prob (E_hit k k' t₁ t₂)
              ≤ ∑ _t₁ : Fin (n + 1), ∑ _t₂ ∈ S_mid, (3 * (C_col : ℝ) * β) :=
                Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ ht₂ =>
                  hRegB_pt k t₁ t₂ (Finset.mem_filter.mp ht₂).2.1 (Finset.mem_filter.mp ht₂).2.2
          _ = ((n + 1 : ℕ) : ℝ) * (S_mid.card : ℝ) * (3 * (C_col : ℝ) * β) := by
                simp [mul_assoc]
          _ ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (3 * (C_col : ℝ) * β) := by
                have hsm : (S_mid.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
                  have hle : S_mid.card ≤ (Finset.univ : Finset (Fin (n + 1))).card :=
                    Finset.card_le_card (Finset.subset_univ _)
                  simpa using (Nat.cast_le (α := ℝ).mpr hle)
                have hcb : 0 ≤ 3 * (C_col : ℝ) * β := by positivity
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsm (Nat.cast_nonneg _)) hcb
          _ = ((n + 1 : ℕ) : ℝ) ^ 2 * (3 * (C_col : ℝ) * β) := by ring
      have hC_tot :
          ∑ t₁ ∈ S_mid,
              ((∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_start, P.prob (E_hit k k' t₁ t₂)) +
               (∑ k' ∈ Finset.univ.erase k, ∑ t₂ ∈ S_end, P.prob (E_hit k k' t₁ t₂))) ≤
            ((n + 1 : ℕ) : ℝ) * (6 * (ℓ : ℝ) * (C_col : ℝ) * β) := by
        calc
          _ ≤ ∑ _t₁ ∈ S_mid, (6 * (ℓ : ℝ) * (C_col : ℝ) * β) :=
            Finset.sum_le_sum fun t₁ ht₁ =>
              hRegC_pt k t₁ (Finset.mem_filter.mp ht₁).2.1 (Finset.mem_filter.mp ht₁).2.2
          _ = (S_mid.card : ℝ) * (6 * (ℓ : ℝ) * (C_col : ℝ) * β) := by simp
          _ ≤ ((n + 1 : ℕ) : ℝ) * (6 * (ℓ : ℝ) * (C_col : ℝ) * β) := by
                have hsm : (S_mid.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
                  have hle : S_mid.card ≤ (Finset.univ : Finset (Fin (n + 1))).card :=
                    Finset.card_le_card (Finset.subset_univ _)
                  simpa using (Nat.cast_le (α := ℝ).mpr hle)
                exact mul_le_mul_of_nonneg_right hsm (by positivity)
      exact le_trans h1 (add_le_add hB_tot hC_tot)
    have hA := hRegA k
    have hℓ_le : (ℓ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show ℓ ≤ n + 1 by omega)
    have hcb_nn : 0 ≤ (C_col : ℝ) * β := by positivity
    have h6 : ((n + 1 : ℕ) : ℝ) * (6 * (ℓ : ℝ) * (C_col : ℝ) * β) ≤
        ((n + 1 : ℕ) : ℝ) ^ 2 * (6 * (C_col : ℝ) * β) := by
      have : ((n + 1 : ℕ) : ℝ) * (ℓ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith
    have htot : P.prob (E_self k) + ∑ k' ∈ Finset.univ.erase k, P.prob (E_pair k k') ≤
        12 * ((n + 1 : ℕ) : ℝ) ^ 2 * (C_col : ℝ) * β := by linarith
    exact le_trans htot hnum
  -- Apply Asymmetric LLL
  let PairIdx := {p : Fin m × Fin m // p.1 < p.2}
  let ι := Fin m ⊕ PairIdx
  let A : ι → Finset (Fin m → Fin (n + 1) → X)
    | Sum.inl k => E_self k
    | Sum.inr p => E_pair p.1.1 p.1.2
  let supp : ι → Finset (Fin m)
    | Sum.inl k => {k}
    | Sum.inr p => {p.1.1, p.1.2}
  let Γ : ι → Finset ι := fun i => Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (supp i) (supp j))
  have hsupp_A : ∀ (i : ι) (f₁ f₂ : Fin m → Fin (n + 1) → X),
      (∀ k ∈ supp i, f₁ k = f₂ k) → (f₁ ∈ A i ↔ f₂ ∈ A i) := by
    intro i f₁ f₂ hagree
    cases i with
    | inl k =>
      have hk := hagree k (Finset.mem_singleton_self k)
      simp [A, E_self, hk]
    | inr p =>
      have h1 := hagree p.1.1 (Finset.mem_insert_self _ _)
      have h2 := hagree p.1.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp [A, E_pair, h1, h2]
  have hΓ_disj : ∀ i j : ι, j ∉ insert i (Γ i) → Disjoint (supp i) (supp j) := by
    intro i j hj
    simp only [Finset.mem_insert, Γ, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    by_contra hnd
    exact hj.2 ⟨hj.1, hnd⟩
  have hind := pi_lll_indep B A supp Γ hsupp_A hΓ_disj
  -- Bound ∑ j ∈ Γ i, P.prob (A j) ≤ 1 / 4 via per-coordinate sum ≤ 1 / 8
  have hcoord_sum : ∀ k : Fin m,
      ∑ j ∈ Finset.univ.filter (fun j : ι => k ∈ supp j), P.prob (A j) ≤ 1 / 8 := by
    intro k
    let S_k := Finset.univ.filter (fun j : ι => k ∈ supp j)
    let S_inl := S_k.filter (fun j : ι => j = Sum.inl k)
    let S_inr := S_k.filter (fun j : ι => j ≠ Sum.inl k)
    have hsplit : ∑ j ∈ S_k, P.prob (A j) =
        (∑ j ∈ S_inl, P.prob (A j)) + (∑ j ∈ S_inr, P.prob (A j)) :=
      (Finset.sum_filter_add_sum_filter_not S_k (fun j => j = Sum.inl k) (fun j => P.prob (A j))).symm
    have h1 : ∑ j ∈ S_inl, P.prob (A j) = P.prob (E_self k) := by
      have hS : S_inl = {Sum.inl k} := by
        ext j
        simp only [S_inl, S_k, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨by simp [supp], rfl⟩
      rw [hS, Finset.sum_singleton]
    have h2 : ∑ j ∈ S_inr, P.prob (A j) = ∑ k' ∈ Finset.univ.erase k, P.prob (E_pair k k') := by
      refine Finset.sum_bij (fun j _ => match j with
          | Sum.inl _ => k
          | Sum.inr p => if p.1.1 = k then p.1.2 else p.1.1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [S_inr, S_k, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        cases j with
        | inl k₁ =>
          simp only [supp, Finset.mem_singleton] at hj
          exact absurd (congrArg Sum.inl hj.1.symm) hj.2
        | inr p =>
          simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hj
          dsimp only
          rcases hj.1 with h1 | h2
          · simp only [h1.symm, ↓reduceIte]
            exact Finset.mem_erase.mpr ⟨ne_of_gt (h1 ▸ p.2), Finset.mem_univ _⟩
          · have hne : p.1.1 ≠ k := ne_of_lt (h2 ▸ p.2)
            simp only [hne, ↓reduceIte]
            exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [S_inr, S_k, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        cases j₁ with
        | inl k₁ =>
          simp only [supp, Finset.mem_singleton] at hj₁
          exact absurd (congrArg Sum.inl hj₁.1.symm) hj₁.2
        | inr p₁ =>
          cases j₂ with
          | inl k₂ =>
            simp only [supp, Finset.mem_singleton] at hj₂
            exact absurd (congrArg Sum.inl hj₂.1.symm) hj₂.2
          | inr p₂ =>
            simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hj₁ hj₂
            dsimp only at heq
            congr 1; apply Subtype.ext
            rcases hj₁.1 with h1a | h1b <;> rcases hj₂.1 with h2a | h2b
            · simp only [h1a.symm, h2a.symm, ↓reduceIte] at heq
              exact Prod.ext (h1a.symm.trans h2a) heq
            · have hne2 : p₂.1.1 ≠ k := ne_of_lt (h2b ▸ p₂.2)
              simp only [h1a.symm, hne2, ↓reduceIte] at heq
              exact absurd (lt_trans (h1a ▸ p₁.2) (heq.symm ▸ h2b ▸ p₂.2)) (lt_irrefl _)
            · have hne1 : p₁.1.1 ≠ k := ne_of_lt (h1b ▸ p₁.2)
              simp only [hne1, h2a.symm, ↓reduceIte] at heq
              exact absurd (lt_trans (h2a ▸ p₂.2) (heq ▸ h1b ▸ p₁.2)) (lt_irrefl _)
            · have hne1 : p₁.1.1 ≠ k := ne_of_lt (h1b ▸ p₁.2)
              have hne2 : p₂.1.1 ≠ k := ne_of_lt (h2b ▸ p₂.2)
              simp only [hne1, hne2, ↓reduceIte] at heq
              exact Prod.ext heq (h1b.symm.trans h2b)
      · intro k' hk'
        have hne : k' ≠ k := Finset.ne_of_mem_erase hk'
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨Sum.inr ⟨(k', k), hlt⟩, ?_, ?_⟩
          · simp [S_inr, S_k, supp]
          · simp [hne]
        · refine ⟨Sum.inr ⟨(k, k'), hgt⟩, ?_, ?_⟩
          · simp [S_inr, S_k, supp]
          · simp
      · intro j hj
        simp only [S_inr, S_k, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        cases j with
        | inl k₁ =>
          simp only [supp, Finset.mem_singleton] at hj
          exact absurd (congrArg Sum.inl hj.1.symm) hj.2
        | inr p =>
          simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hj
          dsimp only [A]
          rcases hj.1 with h1 | h2
          · simp only [h1.symm, ↓reduceIte]
          · have hne : p.1.1 ≠ k := ne_of_lt (h2 ▸ p.2)
            simp only [hne, ↓reduceIte, ← h2]
            congr 1
            ext f
            simp only [E_pair, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨t₁, t₂, hc⟩ => ⟨t₂, t₁, hc.symm⟩, fun ⟨t₁, t₂, hc⟩ => ⟨t₂, t₁, hc.symm⟩⟩
    rw [hsplit, h1, h2]
    exact hbridge_sum k
  let x : ι → ℝ := fun i => 2 * P.prob (A i)
  have hx0 : ∀ i, 0 ≤ x i := fun i => mul_nonneg (by norm_num) (P.prob_nonneg _)
  have hx_le_quarter : ∀ i, x i ≤ 1 / 4 := by
    intro i
    have hmem_k : ∃ k : Fin m, k ∈ supp i := by
      cases i with
      | inl k => exact ⟨k, Finset.mem_singleton_self k⟩
      | inr p => exact ⟨p.1.1, Finset.mem_insert_self _ _⟩
    rcases hmem_k with ⟨k, hk⟩
    have hle : P.prob (A i) ≤ ∑ j ∈ Finset.univ.filter (fun j : ι => k ∈ supp j), P.prob (A j) :=
      Finset.single_le_sum (fun j _ => P.prob_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    have hc := hcoord_sum k
    simp only [x]
    linarith
  have hx1 : ∀ i, x i < 1 := fun i => lt_of_le_of_lt (hx_le_quarter i) (by norm_num)
  have hbound : ∀ i : ι, P.prob (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j) := by
    intro i
    have hsum_Γ : ∑ j ∈ Γ i, P.prob (A j) ≤ 1 / 4 := by
      have hsub : Γ i ⊆ (supp i).biUnion (fun k => Finset.univ.filter (fun j : ι => k ∈ supp j)) := by
        intro j hj
        have hnd : ¬ Disjoint (supp i) (supp j) := (Finset.mem_filter.mp hj).2.2
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨k, hki, hkj⟩
        exact Finset.mem_biUnion.mpr ⟨k, hki, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩⟩
      have hcard_supp : (supp i).card ≤ 2 := by
        cases i with
        | inl _ => simp [supp]
        | inr _ => exact Finset.card_le_two
      calc
        ∑ j ∈ Γ i, P.prob (A j)
            ≤ ∑ j ∈ (supp i).biUnion (fun k => Finset.univ.filter (fun j : ι => k ∈ supp j)),
                P.prob (A j) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => P.prob_nonneg _)
        _ ≤ ∑ k ∈ supp i, ∑ j ∈ Finset.univ.filter (fun j : ι => k ∈ supp j), P.prob (A j) :=
              sum_biUnion_le_of_nonneg (supp i)
                (fun k => Finset.univ.filter (fun j : ι => k ∈ supp j))
                (fun j => P.prob (A j)) (fun j => P.prob_nonneg (A j))
        _ ≤ ∑ _k ∈ supp i, (1 / 8 : ℝ) := Finset.sum_le_sum fun k _ => hcoord_sum k
        _ = ((supp i).card : ℝ) * (1 / 8 : ℝ) := by simp
        _ ≤ 2 * (1 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_supp) (by norm_num)
        _ = 1 / 4 := by norm_num
    have hprod_ge : (1 / 2 : ℝ) ≤ ∏ j ∈ Γ i, (1 - x j) := by
      have hw := one_sub_sum_le_prod_one_sub (Γ i) x (fun j _ => hx0 j)
        (fun j _ => le_of_lt (hx1 j))
      have hsum_x : ∑ j ∈ Γ i, x j = 2 * ∑ j ∈ Γ i, P.prob (A j) := by
        simp only [x, Finset.mul_sum]
      linarith
    have hnn := P.prob_nonneg (A i)
    simp only [x]
    nlinarith
  obtain ⟨ω, hω_avoid, hω_pos⟩ := asymmetric_lll_exists P A Γ x hx0 hx1 hind hbound
  have hcoord_pos : ∀ k : Fin m, 0 < (B k).w (ω k) := by
    intro k
    rcases eq_or_lt_of_le ((B k).w_nonneg (ω k)) with h0 | hlt
    · have : P.w ω = 0 := Finset.prod_eq_zero (Finset.mem_univ k) h0.symm
      linarith
    · exact hlt
  refine ⟨ω, fun k => ⟨(bridgeSpace_w_pos (hcoord_pos k)).1, (bridgeSpace_w_pos (hcoord_pos k)).2.1⟩,
    fun k t => hQ_supp _ _ (ne_of_gt ((bridgeSpace_w_pos (hcoord_pos k)).2.2 t)), ?_⟩
  intro k₁ k₂ t₁ t₂ hne hreach
  rw [mem_avoid] at hω_avoid
  by_cases hk : k₁ = k₂
  · subst hk
    have ht_ne : t₁ ≠ t₂ := fun h => hne (by rw [h])
    have hnot := hω_avoid (Sum.inl k₁) (Finset.mem_univ _)
    simp only [A, E_self, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · exact hnot ⟨t₁, t₂, hlt, hreach⟩
    · exact hnot ⟨t₂, t₁, hgt, hreach.symm⟩
  · rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hnot := hω_avoid (Sum.inr ⟨(k₁, k₂), hlt⟩) (Finset.mem_univ _)
      simp only [A, E_pair, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact hnot ⟨t₁, t₂, hreach⟩
    · have hnot := hω_avoid (Sum.inr ⟨(k₂, k₁), hgt⟩) (Finset.mem_univ _)
      simp only [A, E_pair, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact hnot ⟨t₂, t₁, hreach.symm⟩

end BridgesAndLLL

end Conjectures.Erdos.P585
