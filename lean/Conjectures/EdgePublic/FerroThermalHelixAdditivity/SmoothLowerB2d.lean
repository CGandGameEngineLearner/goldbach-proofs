import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB2c

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap hiding R X tip V card_X R_pos

/-!
Window lower bound Case B2, Part 4:
exact rank-1 singlet factorization (`singlet_pair_factor`),
Schur diagonal / off-diagonal-by-1 bounds (`schur_diag_le`, `schur_offdiag1_le`),
and `site_block_proj_W_lower`: the complete energy + norm lower bound for the
smoothly twisted `mkSlabPart` family in the regime `R^{3/5} ≤ β ≤ C' * R^{4/5}`.
-/

namespace FerroHelix

section LowerB2d

/-! ### 1. Schur diagonal and off-diagonal-by-1 bounds for complex states -/

private lemma card_sdiff_bound {B : Type*} [Fintype B] [DecidableEq B]
    {k : ℕ} (A : Finset B) (hA : A.card = k) (r : ℕ) :
    (Finset.univ.filter fun S : Finset B => S.card = k ∧ (S \ A).card = r).card ≤
      Fintype.card B ^ r * k.choose r := by
  let P1 := A.powersetCard r
  let P2 := Finset.univ.filter fun T : Finset B => T.card = r
  have h1 : (Finset.univ.filter fun S : Finset B => S.card = k ∧ (S \ A).card = r).card ≤ (P1 ×ˢ P2).card :=
    Finset.card_le_card_of_injOn (fun S => (A \ S, S \ A))
      (fun S hS => by
        obtain ⟨hSc, hSr⟩ := (Finset.mem_filter.mp hS).2
        have hAS : (A \ S).card = r := by
          have := Finset.card_sdiff_add_card_inter A S
          have h2 := Finset.card_sdiff_add_card_inter S A
          rw [Finset.inter_comm] at h2; omega
        exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hAS⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSr⟩⟩)
      (fun S1 _ S2 _ he => by
        have e1 := congrArg Prod.fst he; have e2 := congrArg Prod.snd he
        ext x; by_cases hx : x ∈ A
        · have := Finset.ext_iff.mp e1 x; simp [hx] at this; exact not_iff_not.mp this
        · have := Finset.ext_iff.mp e2 x; simp [hx] at this; exact this)
  have hP1 : P1.card = k.choose r := by dsimp [P1]; rw [Finset.card_powersetCard, hA]
  have hP2 : P2.card ≤ Fintype.card B ^ r := by
    have hsub : P2 ⊆ (Finset.univ : Finset (Fin r → B)).image (fun f => Finset.univ.image f) := by
      intro T hT; let eq : Fin r ≃ T := (Fintype.equivFinOfCardEq (by simp [(Finset.mem_filter.mp hT).2])).symm
      exact Finset.mem_image.mpr ⟨fun i => (eq i).1, Finset.mem_univ _, by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eq i).2, fun hx => ⟨eq.symm ⟨x, hx⟩, by simp⟩⟩⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq (by simp)
  rw [Finset.card_product, hP1, mul_comm] at h1
  exact h1.trans (Nat.mul_le_mul_right _ hP2)

private lemma card_sdiff_shift1_row {B : Type*} [Fintype B] [DecidableEq B]
    {k : ℕ} (hk : 1 ≤ k) (A' : Finset B) (hA' : A'.card = k - 1) (r : ℕ) :
    (Finset.univ.filter fun A : Finset B => A.card = k ∧ (A' \ A).card = r).card ≤
      Fintype.card B ^ (r + 1) * (k - 1).choose r := by
  let P1 := A'.powersetCard r
  let P2 := Finset.univ.filter fun T : Finset B => T.card = r + 1
  have h1 : (Finset.univ.filter fun A : Finset B => A.card = k ∧ (A' \ A).card = r).card ≤ (P1 ×ˢ P2).card :=
    Finset.card_le_card_of_injOn (fun A => (A' \ A, A \ A'))
      (fun A hA => by
        obtain ⟨hAc, hAr⟩ := (Finset.mem_filter.mp hA).2
        have hAA' : (A \ A').card = r + 1 := by
          have := Finset.card_sdiff_add_card_inter A' A
          have h2 := Finset.card_sdiff_add_card_inter A A'
          rw [Finset.inter_comm] at h2; omega
        exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hAr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAA'⟩⟩)
      (fun A1 _ A2 _ he => by
        have e1 := congrArg Prod.fst he; have e2 := congrArg Prod.snd he
        ext x; by_cases hx : x ∈ A'
        · have := Finset.ext_iff.mp e1 x; simp [hx] at this; exact not_iff_not.mp this
        · have := Finset.ext_iff.mp e2 x; simp [hx] at this; exact this)
  have hP1 : P1.card = (k - 1).choose r := by dsimp [P1]; rw [Finset.card_powersetCard, hA']
  have hP2 : P2.card ≤ Fintype.card B ^ (r + 1) := by
    have hsub : P2 ⊆ (Finset.univ : Finset (Fin (r + 1) → B)).image (fun f => Finset.univ.image f) := by
      intro T hT; let eq : Fin (r + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [(Finset.mem_filter.mp hT).2])).symm
      exact Finset.mem_image.mpr ⟨fun i => (eq i).1, Finset.mem_univ _, by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eq i).2, fun hx => ⟨eq.symm ⟨x, hx⟩, by simp⟩⟩⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq (by simp)
  rw [Finset.card_product, hP1, mul_comm] at h1
  exact h1.trans (Nat.mul_le_mul_right _ hP2)

private lemma card_sdiff_shift1_col {B : Type*} [Fintype B] [DecidableEq B]
    {k : ℕ} (hk : 1 ≤ k) (A : Finset B) (hA : A.card = k) (r : ℕ) :
    (Finset.univ.filter fun A' : Finset B => A'.card = k - 1 ∧ (A' \ A).card = r).card ≤
      k * (k - 1).choose r * Fintype.card B ^ r := by
  let P1 := A.powersetCard (r + 1)
  let P2 := Finset.univ.filter fun T : Finset B => T.card = r
  have h1 : (Finset.univ.filter fun A' : Finset B => A'.card = k - 1 ∧ (A' \ A).card = r).card ≤ (P1 ×ˢ P2).card :=
    Finset.card_le_card_of_injOn (fun A' => (A \ A', A' \ A))
      (fun A' hA' => by
        obtain ⟨hA'c, hA'r⟩ := (Finset.mem_filter.mp hA').2
        have hAA' : (A \ A').card = r + 1 := by
          have := Finset.card_sdiff_add_card_inter A' A
          have h2 := Finset.card_sdiff_add_card_inter A A'
          rw [Finset.inter_comm] at h2; omega
        exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hAA'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'r⟩⟩)
      (fun A1 _ A2 _ he => by
        have e1 := congrArg Prod.fst he; have e2 := congrArg Prod.snd he
        ext x; by_cases hx : x ∈ A
        · have := Finset.ext_iff.mp e1 x; simp [hx] at this; exact not_iff_not.mp this
        · have := Finset.ext_iff.mp e2 x; simp [hx] at this; exact this)
  have hP1 : P1.card ≤ k * (k - 1).choose r := by
    dsimp [P1]; rw [Finset.card_powersetCard, hA]
    have h := Nat.add_one_mul_choose_eq (k - 1) r
    rw [show k - 1 + 1 = k by omega] at h
    have : k.choose (r + 1) ≤ k.choose (r + 1) * (r + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
    linarith
  have hP2 : P2.card ≤ Fintype.card B ^ r := by
    have hsub : P2 ⊆ (Finset.univ : Finset (Fin r → B)).image (fun f => Finset.univ.image f) := by
      intro T hT; let eq : Fin r ≃ T := (Fintype.equivFinOfCardEq (by simp [(Finset.mem_filter.mp hT).2])).symm
      exact Finset.mem_image.mpr ⟨fun i => (eq i).1, Finset.mem_univ _, by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eq i).2, fun hx => ⟨eq.symm ⟨x, hx⟩, by simp⟩⟩⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq (by simp)
  rw [Finset.card_product] at h1
  exact h1.trans (Nat.mul_le_mul hP1 hP2)

private lemma hMat_prod_norm_le {B : Type*} [Fintype B] [DecidableEq B]
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ω : B → ℂ) (hω : ∀ u, ‖ω u‖ = 1)
    {α β γ : ℝ} (hv : vNorm α β ≤ 1 / 2)
    (A' A : Finset B) :
    ‖∏ u : B, hMat x (ω u) α β γ (indB A' u) (indB A u)‖ ≤
      (∏ u : B, ‖polyF x (ω u) α β γ‖) * (2 * vNorm α β) ^ ((A' \ A).card + (A \ A').card) := by
  have hpt : ∀ u : B, ‖hMat x (ω u) α β γ (indB A' u) (indB A u)‖ ≤
      ‖polyF x (ω u) α β γ‖ * (if u ∈ A' \ A ∪ A \ A' then 2 * vNorm α β else 1) := fun u => by
    have ha_ge := polyF_norm_ge_half (γ := γ) hx0 hx1 (hω u) hv
    by_cases h1 : u ∈ A' <;> by_cases h2 : u ∈ A
    · simp [indB, h1, h2, hMat_11 hx0 hx1 (hω u)]
    · simp only [indB, h1, h2, ite_true, ite_false, Finset.mem_union, Finset.mem_sdiff,
        not_false_eq_true, and_self, true_or, hMat_10 hx0 hx1 (hω u), norm_neg, norm_star]
      nlinarith [hMat_01_norm_le hx0 hx1 (hω u) α β γ, ha_ge, vNorm_nonneg α β]
    · simp only [indB, h1, h2, ite_true, ite_false, Finset.mem_union, Finset.mem_sdiff,
        not_false_eq_true, and_self, or_true]
      nlinarith [hMat_01_norm_le hx0 hx1 (hω u) α β γ, ha_ge, vNorm_nonneg α β]
    · simp [indB, h1, h2, hMat_00]
  rw [norm_prod]
  refine (prod_le_prod_nn Finset.univ _ _ (fun _ _ => norm_nonneg _) fun u _ => hpt u).trans_eq ?_
  rw [Finset.prod_mul_distrib]; congr 1
  rw [← Finset.prod_compl_mul_prod (A' \ A ∪ A \ A')]
  have h1 : ∏ u ∈ (A' \ A ∪ A \ A')ᶜ, (if u ∈ A' \ A ∪ A \ A' then 2 * vNorm α β else 1) = 1 :=
    Finset.prod_eq_one fun u hu => by simp [Finset.mem_compl.mp hu]
  have h2 : ∏ u ∈ A' \ A ∪ A \ A', (if u ∈ A' \ A ∪ A \ A' then 2 * vNorm α β else 1) =
      (2 * vNorm α β) ^ (A' \ A ∪ A \ A').card := by
    rw [Finset.prod_congr rfl fun u hu => ite_eq_left hu, Finset.prod_const]
  rw [h1, one_mul, h2, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1)]

/-- Schur diagonal bound for ANY complex state `u` supported on `card = k`. -/
lemma schur_diag_le {B : Type*} [Fintype B] [DecidableEq B]
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ω : B → ℂ) (hω : ∀ u, ‖ω u‖ = 1)
    {k : ℕ} (u : Finset B → ℂ) (hsupp : ∀ S, S.card ≠ k → u S = 0)
    {α β γ : ℝ} (hv : vNorm α β ≤ 1 / 2) :
    ‖cinnerB u (actSiteAll (fun a => hMat x (ω a) α β γ) u)‖ ≤
      (∏ a : B, ‖polyF x (ω a) α β γ‖) * (1 + 4 * (Fintype.card B : ℝ) * vNorm α β ^ 2) ^ k *
        ∑ S : Finset B, ‖u S‖ ^ 2 := by
  set pa : ℝ := ∏ a : B, ‖polyF x (ω a) α β γ‖
  set v : ℝ := vNorm α β
  set Sk : Finset (Finset B) := Finset.univ.filter fun S : Finset B => S.card = k
  have hpa_nn : 0 ≤ pa := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hsum_eq : cinnerB u (actSiteAll (fun a => hMat x (ω a) α β γ) u) =
      ∑ A' ∈ Sk, ∑ A ∈ Sk, star (u A') * u A * ∏ a : B, hMat x (ω a) α β γ (indB A' a) (indB A a) := by
    unfold cinnerB actSiteAll
    rw [← Finset.sum_subset (Finset.subset_univ Sk) fun A' _ hn => by
      simp [hsupp A' fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]]
    refine Finset.sum_congr rfl fun A' _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ Sk) fun A _ hn => by
      simp [hsupp A fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum_eq]
  have hcard_eq : ∀ A' A : Finset B, A'.card = k → A.card = k → (A' \ A).card = (A \ A').card := fun A' A h1 h2 => by
    have ha := Finset.card_sdiff_add_card_inter A' A
    have hb := Finset.card_sdiff_add_card_inter A A'
    rw [Finset.inter_comm] at hb; omega
  have htri : ‖∑ A' ∈ Sk, ∑ A ∈ Sk, star (u A') * u A * ∏ a, hMat x (ω a) α β γ (indB A' a) (indB A a)‖ ≤
      pa * ∑ A' ∈ Sk, ∑ A ∈ Sk, ((‖u A'‖ ^ 2 + ‖u A‖ ^ 2) / 2) * (4 * v ^ 2) ^ (A' \ A).card := by
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A' hA' => ?_)
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A hA => ?_)
    rw [norm_mul, norm_mul, norm_star]
    have hbd := hMat_prod_norm_le (γ := γ) hx0 hx1 ω hω hv A' A
    rw [← hcard_eq A' A (Finset.mem_filter.mp hA').2 (Finset.mem_filter.mp hA).2, ← two_mul, pow_mul,
      show (2 * v) ^ 2 = 4 * v ^ 2 by ring] at hbd
    have ham : ‖u A'‖ * ‖u A‖ ≤ (‖u A'‖ ^ 2 + ‖u A‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖u A'‖ - ‖u A‖)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left rfl.le (by positivity) |>.trans ham) hbd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hsym : ∑ A' ∈ Sk, ∑ A ∈ Sk, ((‖u A'‖ ^ 2 + ‖u A‖ ^ 2) / 2) * (4 * v ^ 2) ^ (A' \ A).card =
      ∑ A' ∈ Sk, ‖u A'‖ ^ 2 * ∑ A ∈ Sk, (4 * v ^ 2) ^ (A' \ A).card := by
    simp_rw [add_div, add_mul, Finset.sum_add_distrib]
    have hsw : ∑ A' ∈ Sk, ∑ A ∈ Sk, (‖u A‖ ^ 2 / 2) * (4 * v ^ 2) ^ (A' \ A).card =
        ∑ A' ∈ Sk, ∑ A ∈ Sk, (‖u A'‖ ^ 2 / 2) * (4 * v ^ 2) ^ (A' \ A).card := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun A' hA' => by
        rw [hcard_eq A' A (Finset.mem_filter.mp hA').2 (Finset.mem_filter.mp hA).2]
    rw [hsw, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A' _ => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hrow : ∀ A' ∈ Sk, ∑ A ∈ Sk, (4 * v ^ 2) ^ (A' \ A).card ≤ (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ k := fun A' hA' => by
    have hfib : ∑ A ∈ Sk, (4 * v ^ 2) ^ (A' \ A).card =
        ∑ r ∈ Finset.range (k + 1), ((Sk.filter fun A => (A \ A').card = r).card : ℝ) * (4 * v ^ 2) ^ r := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 1)) (g := fun A => (A \ A').card)
        (fun A hA => Finset.mem_range.mpr (by
          have h1 : (A \ A').card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
          have h2 : A.card = k := (Finset.mem_filter.mp hA).2; omega))]
      refine Finset.sum_congr rfl fun r _ => by
        rw [Finset.sum_congr rfl fun A hA => by
          rw [hcard_eq A' A (Finset.mem_filter.mp hA').2 (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2,
            (Finset.mem_filter.mp hA).2], Finset.sum_const, nsmul_eq_mul]
    rw [hfib, add_comm 1, add_pow]
    refine Finset.sum_le_sum fun r _ => ?_
    simp only [one_pow, mul_one]
    have hcb : (Sk.filter fun A => (A \ A').card = r).card ≤ Fintype.card B ^ r * k.choose r := by
      have : Sk.filter (fun A => (A \ A').card = r) = Finset.univ.filter (fun S => S.card = k ∧ (S \ A').card = r) := by
        ext S; simp [Sk]
      rw [this]; exact card_sdiff_bound A' (Finset.mem_filter.mp hA').2 r
    have hcr : ((Sk.filter fun A => (A \ A').card = r).card : ℝ) ≤ (Fintype.card B : ℝ) ^ r * (k.choose r : ℝ) := by
      exact_mod_cast hcb
    calc ((Sk.filter fun A => (A \ A').card = r).card : ℝ) * (4 * v ^ 2) ^ r
        ≤ ((Fintype.card B : ℝ) ^ r * (k.choose r : ℝ)) * (4 * v ^ 2) ^ r :=
            mul_le_mul_of_nonneg_right hcr (by positivity)
      _ = (4 * (Fintype.card B : ℝ) * v ^ 2) ^ r * (k.choose r : ℝ) := by
            rw [mul_pow, mul_pow, mul_pow]; ring
  refine htri.trans ((mul_le_mul_of_nonneg_left ?_ hpa_nn).trans_eq (mul_assoc _ _ _).symm)
  rw [hsym]
  calc _ ≤ ∑ A' ∈ Sk, ‖u A'‖ ^ 2 * (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ k :=
          Finset.sum_le_sum fun A' hA' => mul_le_mul_of_nonneg_left (hrow A' hA') (sq_nonneg _)
    _ = (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ k * ∑ A' ∈ Sk, ‖u A'‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _) (by positivity)

/-- Schur off-diagonal-by-1 bound: `u` on `card = k`, `w` on `card = k - 1`. -/
lemma schur_offdiag1_le {B : Type*} [Fintype B] [DecidableEq B]
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ω : B → ℂ) (hω : ∀ u, ‖ω u‖ = 1)
    {k : ℕ} (hk : 1 ≤ k)
    (u w : Finset B → ℂ)
    (hu : ∀ S, S.card ≠ k → u S = 0)
    (hw : ∀ S, S.card ≠ k - 1 → w S = 0)
    {α β γ : ℝ} (hv : vNorm α β ≤ 1 / 2) :
    ‖cinnerB w (actSiteAll (fun a => hMat x (ω a) α β γ) u)‖ ≤
      (∏ a : B, ‖polyF x (ω a) α β γ‖) *
        (2 * vNorm α β * Real.sqrt ((k : ℝ) * (Fintype.card B : ℝ)) *
          (1 + 4 * (Fintype.card B : ℝ) * vNorm α β ^ 2) ^ k) *
        Real.sqrt (∑ S : Finset B, ‖u S‖ ^ 2) * Real.sqrt (∑ S : Finset B, ‖w S‖ ^ 2) := by
  set pa : ℝ := ∏ a : B, ‖polyF x (ω a) α β γ‖
  set v : ℝ := vNorm α β
  set Nu : ℝ := Real.sqrt (∑ S : Finset B, ‖u S‖ ^ 2)
  set Nw : ℝ := Real.sqrt (∑ S : Finset B, ‖w S‖ ^ 2)
  have hpa_nn : 0 ≤ pa := Finset.prod_nonneg fun _ _ => norm_nonneg _
  by_cases hNu0 : Nu = 0
  · have hu0 : u = 0 := funext fun S => by
      have hs0 : ∑ T : Finset B, ‖u T‖ ^ 2 = 0 := by
        have := congrArg (· ^ 2) hNu0
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), zero_pow (by decide)] at this
      have := le_antisymm ((Finset.single_le_sum (fun T _ => sq_nonneg ‖u T‖) (Finset.mem_univ S)).trans_eq hs0) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    rw [hNu0, hu0]; unfold cinnerB actSiteAll; simp
  by_cases hNw0 : Nw = 0
  · have hw0 : w = 0 := funext fun S => by
      have hs0 : ∑ T : Finset B, ‖w T‖ ^ 2 = 0 := by
        have := congrArg (· ^ 2) hNw0
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), zero_pow (by decide)] at this
      have := le_antisymm ((Finset.single_le_sum (fun T _ => sq_nonneg ‖w T‖) (Finset.mem_univ S)).trans_eq hs0) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    rw [hNw0, hw0]; unfold cinnerB; simp
  have hNu_pos : 0 < Nu := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hNu0)
  have hNw_pos : 0 < Nw := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hNw0)
  have hBp : 0 < (Fintype.card B : ℝ) := by
    by_contra h0; push Not at h0
    have hB0 : Fintype.card B = 0 := by exact_mod_cast (le_antisymm h0 (Nat.cast_nonneg _))
    have hu0 : u = 0 := funext fun S => hu S (by have := Finset.card_le_univ S; omega)
    exact hNu0 (by dsimp [Nu]; rw [hu0]; simp)
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  set Sk : Finset (Finset B) := Finset.univ.filter fun S : Finset B => S.card = k
  set Sk1 : Finset (Finset B) := Finset.univ.filter fun S : Finset B => S.card = k - 1
  have hsum_eq : cinnerB w (actSiteAll (fun a => hMat x (ω a) α β γ) u) =
      ∑ A' ∈ Sk1, ∑ A ∈ Sk, star (w A') * u A * ∏ a : B, hMat x (ω a) α β γ (indB A' a) (indB A a) := by
    unfold cinnerB actSiteAll
    rw [← Finset.sum_subset (Finset.subset_univ Sk1) fun A' _ hn => by
      simp [hw A' fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]]
    refine Finset.sum_congr rfl fun A' _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ Sk) fun A _ hn => by
      simp [hu A fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum_eq]
  set t : ℝ := Real.sqrt ((k : ℝ) / (Fintype.card B : ℝ)) * (Nu / Nw)
  have ht_pos : 0 < t := by positivity
  have htri : ‖∑ A' ∈ Sk1, ∑ A ∈ Sk, star (w A') * u A * ∏ a, hMat x (ω a) α β γ (indB A' a) (indB A a)‖ ≤
      pa * (2 * v) * ∑ A' ∈ Sk1, ∑ A ∈ Sk,
        ((t * ‖w A'‖ ^ 2 + t⁻¹ * ‖u A‖ ^ 2) / 2) * (4 * v ^ 2) ^ (A' \ A).card := by
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A' hA' => ?_)
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A hA => ?_)
    rw [norm_mul, norm_mul, norm_star]
    have hbd := hMat_prod_norm_le (γ := γ) hx0 hx1 ω hω hv A' A
    have hAA' : (A \ A').card = (A' \ A).card + 1 := by
      have h1 : A'.card = k - 1 := (Finset.mem_filter.mp hA').2
      have h2 : A.card = k := (Finset.mem_filter.mp hA).2
      have ha := Finset.card_sdiff_add_card_inter A' A
      have hb := Finset.card_sdiff_add_card_inter A A'
      rw [Finset.inter_comm] at hb; omega
    rw [hAA', show (A' \ A).card + ((A' \ A).card + 1) = 2 * (A' \ A).card + 1 by omega,
      pow_succ, pow_mul, show (2 * v) ^ 2 = 4 * v ^ 2 by ring] at hbd
    have ham : ‖w A'‖ * ‖u A‖ ≤ (t * ‖w A'‖ ^ 2 + t⁻¹ * ‖u A‖ ^ 2) / 2 := by
      have hsq : 0 ≤ (Real.sqrt t * ‖w A'‖ - (Real.sqrt t)⁻¹ * ‖u A‖) ^ 2 := sq_nonneg _
      have ht1 := Real.sq_sqrt ht_pos.le
      have ht2 : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, ht1]
      have hcancel : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne'
      rw [sub_sq, mul_pow, mul_pow, ht1, ht2] at hsq
      have hmid : 2 * (Real.sqrt t * ‖w A'‖) * ((Real.sqrt t)⁻¹ * ‖u A‖) = 2 * (‖w A'‖ * ‖u A‖) := by
        rw [show 2 * (Real.sqrt t * ‖w A'‖) * ((Real.sqrt t)⁻¹ * ‖u A‖) =
            2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (‖w A'‖ * ‖u A‖) by ring, hcancel, mul_one]
      linarith only [hsq, hmid]
    exact (mul_le_mul ham hbd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hrow : ∀ A' ∈ Sk1, ∑ A ∈ Sk, (4 * v ^ 2) ^ (A' \ A).card ≤
      (Fintype.card B : ℝ) * (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ k := fun A' hA' => by
    have hfib : ∑ A ∈ Sk, (4 * v ^ 2) ^ (A' \ A).card =
        ∑ r ∈ Finset.range k, ((Finset.univ.filter fun A : Finset B => A.card = k ∧ (A' \ A).card = r).card : ℝ) * (4 * v ^ 2) ^ r := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range k) (g := fun A => (A' \ A).card)
        (fun A _ => Finset.mem_range.mpr (by
          have h1 : (A' \ A).card ≤ A'.card := Finset.card_le_card Finset.sdiff_subset
          have h2 : A'.card = k - 1 := (Finset.mem_filter.mp hA').2; omega))]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hcard_r : (Sk.filter fun A => (A' \ A).card = r).card =
          (Finset.univ.filter fun A : Finset B => A.card = k ∧ (A' \ A).card = r).card := by
        congr 1; ext S; simp [Sk]
      rw [Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2], Finset.sum_const, nsmul_eq_mul, hcard_r]
    rw [hfib]
    calc _ ≤ ∑ r ∈ Finset.range k, ((Fintype.card B : ℝ) ^ (r + 1) * ((k - 1).choose r : ℝ)) * (4 * v ^ 2) ^ r :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_sdiff_shift1_row hk A' (Finset.mem_filter.mp hA').2 r) (by positivity)
      _ = (Fintype.card B : ℝ) * (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ (k - 1) := by
            rw [show k = (k - 1) + 1 by omega]
            rw [add_comm 1, add_pow, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by simp only [one_pow, mul_one, mul_pow, pow_succ]; ring
      _ ≤ (Fintype.card B : ℝ) * (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [show 0 ≤ 4 * (Fintype.card B : ℝ) * v ^ 2 by positivity]) (Nat.sub_le k 1)) hBp.le
  have hcol : ∀ A ∈ Sk, ∑ A' ∈ Sk1, (4 * v ^ 2) ^ (A' \ A).card ≤
      (k : ℝ) * (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ k := fun A hA => by
    have hfib : ∑ A' ∈ Sk1, (4 * v ^ 2) ^ (A' \ A).card =
        ∑ r ∈ Finset.range k, ((Finset.univ.filter fun A' : Finset B => A'.card = k - 1 ∧ (A' \ A).card = r).card : ℝ) * (4 * v ^ 2) ^ r := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range k) (g := fun A' => (A' \ A).card)
        (fun A' hA' => Finset.mem_range.mpr (by
          have h1 : (A' \ A).card ≤ A'.card := Finset.card_le_card Finset.sdiff_subset
          have h2 : A'.card = k - 1 := (Finset.mem_filter.mp hA').2; omega))]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hcard_r : (Sk1.filter fun A' => (A' \ A).card = r).card =
          (Finset.univ.filter fun A' : Finset B => A'.card = k - 1 ∧ (A' \ A).card = r).card := by
        congr 1; ext S; simp [Sk1]
      rw [Finset.sum_congr rfl fun A' hA' => by rw [(Finset.mem_filter.mp hA').2], Finset.sum_const, nsmul_eq_mul, hcard_r]
    rw [hfib]
    calc _ ≤ ∑ r ∈ Finset.range k, ((k : ℝ) * ((k - 1).choose r : ℝ) * (Fintype.card B : ℝ) ^ r) * (4 * v ^ 2) ^ r :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_sdiff_shift1_col hk A (Finset.mem_filter.mp hA).2 r) (by positivity)
      _ = (k : ℝ) * (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ (k - 1) := by
            rw [show k = (k - 1) + 1 by omega]
            rw [add_comm 1, add_pow, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by simp only [one_pow, mul_one, mul_pow]; ring
      _ ≤ (k : ℝ) * (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [show 0 ≤ 4 * (Fintype.card B : ℝ) * v ^ 2 by positivity]) (Nat.sub_le k 1)) hkp.le
  set P1 : ℝ := (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ k
  have hS1 : ∑ A' ∈ Sk1, ∑ A ∈ Sk, (t * ‖w A'‖ ^ 2) * (4 * v ^ 2) ^ (A' \ A).card ≤
      t * (Fintype.card B : ℝ) * P1 * Nw ^ 2 := by
    calc _ = ∑ A' ∈ Sk1, (t * ‖w A'‖ ^ 2) * ∑ A ∈ Sk, (4 * v ^ 2) ^ (A' \ A).card :=
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ A' ∈ Sk1, (t * ‖w A'‖ ^ 2) * ((Fintype.card B : ℝ) * P1) :=
            Finset.sum_le_sum fun A' hA' => mul_le_mul_of_nonneg_left (hrow A' hA') (by positivity)
      _ = t * (Fintype.card B : ℝ) * P1 * ∑ A' ∈ Sk1, ‖w A'‖ ^ 2 := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ t * (Fintype.card B : ℝ) * P1 * Nw ^ 2 := by
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _) (by positivity)
  have hS2 : ∑ A' ∈ Sk1, ∑ A ∈ Sk, (t⁻¹ * ‖u A‖ ^ 2) * (4 * v ^ 2) ^ (A' \ A).card ≤
      t⁻¹ * (k : ℝ) * P1 * Nu ^ 2 := by
    rw [Finset.sum_comm]
    calc _ = ∑ A ∈ Sk, (t⁻¹ * ‖u A‖ ^ 2) * ∑ A' ∈ Sk1, (4 * v ^ 2) ^ (A' \ A).card :=
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ A ∈ Sk, (t⁻¹ * ‖u A‖ ^ 2) * ((k : ℝ) * P1) :=
            Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (hcol A hA) (by positivity)
      _ = t⁻¹ * (k : ℝ) * P1 * ∑ A ∈ Sk, ‖u A‖ ^ 2 := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ t⁻¹ * (k : ℝ) * P1 * Nu ^ 2 := by
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _) (by positivity)
  have hcomb : t * (Fintype.card B : ℝ) * Nw ^ 2 = Real.sqrt ((k : ℝ) * (Fintype.card B : ℝ)) * Nu * Nw := by
    have hsB : Real.sqrt (Fintype.card B : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hBp).ne'
    calc t * (Fintype.card B : ℝ) * Nw ^ 2
        = Real.sqrt (k : ℝ) * ((Fintype.card B : ℝ) / Real.sqrt (Fintype.card B : ℝ)) * Nu * (Nw ^ 2 / Nw) := by
            dsimp [t]; rw [Real.sqrt_div hkp.le]; ring
      _ = Real.sqrt (k : ℝ) * Real.sqrt (Fintype.card B : ℝ) * Nu * Nw := by
            rw [show (Fintype.card B : ℝ) / Real.sqrt (Fintype.card B : ℝ) = Real.sqrt (Fintype.card B : ℝ) by
                  rw [div_eq_iff hsB, Real.mul_self_sqrt hBp.le],
                show Nw ^ 2 / Nw = Nw by field_simp [hNw_pos.ne']]
      _ = Real.sqrt ((k : ℝ) * (Fintype.card B : ℝ)) * Nu * Nw := by rw [Real.sqrt_mul hkp.le]
  have hcomb2 : t⁻¹ * (k : ℝ) * Nu ^ 2 = Real.sqrt ((k : ℝ) * (Fintype.card B : ℝ)) * Nu * Nw := by
    have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkp).ne'
    calc t⁻¹ * (k : ℝ) * Nu ^ 2
        = Real.sqrt (Fintype.card B : ℝ) * ((k : ℝ) / Real.sqrt (k : ℝ)) * (Nu ^ 2 / Nu) * Nw := by
            dsimp [t]; rw [mul_inv, Real.sqrt_div hkp.le, inv_div, inv_div]; ring
      _ = Real.sqrt (k : ℝ) * Real.sqrt (Fintype.card B : ℝ) * Nu * Nw := by
            rw [show (k : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) by
                  rw [div_eq_iff hsk, Real.mul_self_sqrt hkp.le],
                show Nu ^ 2 / Nu = Nu by field_simp [hNu_pos.ne']]; ring
      _ = Real.sqrt ((k : ℝ) * (Fintype.card B : ℝ)) * Nu * Nw := by rw [Real.sqrt_mul hkp.le]
  have hsum_split : ∑ A' ∈ Sk1, ∑ A ∈ Sk, ((t * ‖w A'‖ ^ 2 + t⁻¹ * ‖u A‖ ^ 2) / 2) * (4 * v ^ 2) ^ (A' \ A).card ≤
      Real.sqrt ((k : ℝ) * (Fintype.card B : ℝ)) * P1 * Nu * Nw := by
    have heq : ∑ A' ∈ Sk1, ∑ A ∈ Sk, ((t * ‖w A'‖ ^ 2 + t⁻¹ * ‖u A‖ ^ 2) / 2) * (4 * v ^ 2) ^ (A' \ A).card =
        ((∑ A' ∈ Sk1, ∑ A ∈ Sk, (t * ‖w A'‖ ^ 2) * (4 * v ^ 2) ^ (A' \ A).card) +
         (∑ A' ∈ Sk1, ∑ A ∈ Sk, (t⁻¹ * ‖u A‖ ^ 2) * (4 * v ^ 2) ^ (A' \ A).card)) / 2 := by
      simp_rw [add_div, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [heq]
    have h1 : t * (Fintype.card B : ℝ) * P1 * Nw ^ 2 = Real.sqrt ((k : ℝ) * (Fintype.card B : ℝ)) * P1 * Nu * Nw := by
      rw [show t * (Fintype.card B : ℝ) * P1 * Nw ^ 2 = (t * (Fintype.card B : ℝ) * Nw ^ 2) * P1 by ring, hcomb]; ring
    have h2 : t⁻¹ * (k : ℝ) * P1 * Nu ^ 2 = Real.sqrt ((k : ℝ) * (Fintype.card B : ℝ)) * P1 * Nu * Nw := by
      rw [show t⁻¹ * (k : ℝ) * P1 * Nu ^ 2 = (t⁻¹ * (k : ℝ) * Nu ^ 2) * P1 by ring, hcomb2]; ring
    linarith only [hS1, hS2, h1, h2]
  have hpref_nn : 0 ≤ pa * (2 * v) := mul_nonneg hpa_nn (mul_nonneg (by norm_num) (vNorm_nonneg α β))
  exact htri.trans ((mul_le_mul_of_nonneg_left hsum_split hpref_nn).trans_eq (by ring))

/-! ### 2. Exact rank-1 singlet factorization for `P_{u1, u2} = (1/2)(I - swap_{u1, u2})` -/

/-- The 2-qubit singlet coefficient `q(r1, r2) = ⟨r1, r2 | R(x,ω1)ᴴ ⊗ R(x,ω2)ᴴ | s⟩`. -/
noncomputable def qVec (x : ℝ) (ω1 ω2 : ℂ) : Fin 2 → Fin 2 → ℂ
  | 0, 0 => (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt (x * (1 - x)) : ℂ) * (star ω1 - star ω2)
  | 1, 1 => (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt (x * (1 - x)) : ℂ) * (ω1 - ω2)
  | 1, 0 => (Real.sqrt 2 : ℂ)⁻¹ * (((1 - x : ℝ) : ℂ) + (x : ℂ) * ω1 * star ω2)
  | 0, 1 => -(Real.sqrt 2 : ℂ)⁻¹ * (((1 - x : ℝ) : ℂ) + (x : ℂ) * star ω1 * ω2)

/-- Standard 2-qubit singlet `|s⟩ = (1/√2)(|10⟩ - |01⟩)`. -/
noncomputable def sKet : Fin 2 → Fin 2 → ℂ
  | 1, 0 => (Real.sqrt 2 : ℂ)⁻¹
  | 0, 1 => -(Real.sqrt 2 : ℂ)⁻¹
  | _, _ => 0

lemma qVec_eq_rot_sKet {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ω1 ω2 : ℂ) (r1 r2 : Fin 2) :
    ∑ b1 : Fin 2, ∑ b2 : Fin 2,
      star (rotMat x ω1 b1 r1) * star (rotMat x ω2 b2 r2) * sKet b1 b2 = qVec x ω1 ω2 r1 r2 := by
  have h1 : (Real.sqrt (1 - x) : ℂ) ^ 2 = ((1 - x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have h2 : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx0]
  have hsq : (Real.sqrt x : ℂ) * (Real.sqrt (1 - x) : ℂ) = (Real.sqrt (x * (1 - x)) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.sqrt_mul hx0]
  have h1' : (Real.sqrt (1 - x) : ℂ) * (Real.sqrt (1 - x) : ℂ) = 1 - (x : ℂ) := by
    rw [← sq, h1]; push_cast; rfl
  have h2' : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by rw [← sq, h2]
  fin_cases r1 <;> fin_cases r2 <;>
    simp [Fin.sum_univ_two, sKet, qVec, rotMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Matrix.cons_val_fin_one, map_neg, map_mul,
      Complex.conj_ofReal, starRingEnd_self_apply]
  · rw [← hsq]; ring
  · linear_combination -((Real.sqrt 2 : ℂ)⁻¹) * h1' - ((Real.sqrt 2 : ℂ)⁻¹ * (starRingEnd ℂ) ω1 * ω2) * h2'
  · linear_combination ((Real.sqrt 2 : ℂ)⁻¹) * h1' + ((Real.sqrt 2 : ℂ)⁻¹ * ω1 * (starRingEnd ℂ) ω2) * h2'
  · rw [← hsq]; ring

lemma qVec_norm_sq_00 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ω1 ω2 : ℂ) :
    ‖qVec x ω1 ω2 0 0‖ ^ 2 = (1 / 2 : ℝ) * x * (1 - x) * ‖ω1 - ω2‖ ^ 2 := by
  unfold qVec
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show star ω1 - star ω2 = star (ω1 - ω2) from (star_sub ω1 ω2).symm, norm_star,
    mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by nlinarith : 0 ≤ x * (1 - x))]
  ring

lemma qVec_norm_sq_11 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ω1 ω2 : ℂ) :
    ‖qVec x ω1 ω2 1 1‖ ^ 2 = (1 / 2 : ℝ) * x * (1 - x) * ‖ω1 - ω2‖ ^ 2 := by
  unfold qVec
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by nlinarith : 0 ≤ x * (1 - x))]
  ring

lemma qVec_norm_sq_10 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {ω1 ω2 : ℂ}
    (hω1 : ‖ω1‖ = 1) (hω2 : ‖ω2‖ = 1) :
    ‖qVec x ω1 ω2 1 0‖ ^ 2 = (1 / 2 : ℝ) - (1 / 2 : ℝ) * x * (1 - x) * ‖ω1 - ω2‖ ^ 2 := by
  unfold qVec
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hw1 : ω1.re ^ 2 + ω1.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hω1; rwa [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at this
  have hw2 : ω2.re ^ 2 + ω2.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hω2; rwa [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at this
  have hn1 : ‖((1 - x : ℝ) : ℂ) + (x : ℂ) * ω1 * star ω2‖ ^ 2 =
      (1 - x + x * (ω1.re * ω2.re + ω1.im * ω2.im)) ^ 2 + (x * (ω1.im * ω2.re - ω1.re * ω2.im)) ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hd : ‖ω1 - ω2‖ ^ 2 = 2 - 2 * (ω1.re * ω2.re + ω1.im * ω2.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    linarith [hw1, hw2, show (ω1.re - ω2.re) * (ω1.re - ω2.re) + (ω1.im - ω2.im) * (ω1.im - ω2.im) =
      (ω1.re ^ 2 + ω1.im ^ 2) + (ω2.re ^ 2 + ω2.im ^ 2) - 2 * (ω1.re * ω2.re + ω1.im * ω2.im) by ring]
  rw [hn1, hd]
  have hlag : (ω1.re * ω2.re + ω1.im * ω2.im) ^ 2 + (ω1.im * ω2.re - ω1.re * ω2.im) ^ 2 = 1 := by
    calc (ω1.re * ω2.re + ω1.im * ω2.im) ^ 2 + (ω1.im * ω2.re - ω1.re * ω2.im) ^ 2
        = (ω1.re ^ 2 + ω1.im ^ 2) * (ω2.re ^ 2 + ω2.im ^ 2) := by ring
      _ = 1 := by rw [hw1, hw2, mul_one]
  calc (2 : ℝ)⁻¹ * ((1 - x + x * (ω1.re * ω2.re + ω1.im * ω2.im)) ^ 2 + (x * (ω1.im * ω2.re - ω1.re * ω2.im)) ^ 2)
      = (1 / 2 : ℝ) * ((1 - x) ^ 2 + 2 * x * (1 - x) * (ω1.re * ω2.re + ω1.im * ω2.im) +
          x ^ 2 * ((ω1.re * ω2.re + ω1.im * ω2.im) ^ 2 + (ω1.im * ω2.re - ω1.re * ω2.im) ^ 2)) := by ring
    _ = (1 / 2 : ℝ) * ((1 - x) ^ 2 + 2 * x * (1 - x) * (ω1.re * ω2.re + ω1.im * ω2.im) + x ^ 2) := by rw [hlag, mul_one]
    _ = 1 / 2 - 1 / 2 * x * (1 - x) * (2 - 2 * (ω1.re * ω2.re + ω1.im * ω2.im)) := by ring

lemma qVec_norm_sq_01 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {ω1 ω2 : ℂ}
    (hω1 : ‖ω1‖ = 1) (hω2 : ‖ω2‖ = 1) :
    ‖qVec x ω1 ω2 0 1‖ ^ 2 = (1 / 2 : ℝ) - (1 / 2 : ℝ) * x * (1 - x) * ‖ω1 - ω2‖ ^ 2 := by
  have heq : qVec x ω1 ω2 0 1 = -star (qVec x ω1 ω2 1 0) := by
    unfold qVec; simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
      map_add, map_mul, starRingEnd_self_apply]; ring
  rw [heq, norm_neg, norm_star]; exact qVec_norm_sq_10 hx0 hx1 hω1 hω2

lemma qVec_st_decomp (l : ℕ) {x : ℝ} {ω1 ω2 : ℂ} (hω1 : ‖ω1‖ = 1) (hω2 : ‖ω2‖ = 1)
    (hrel : ω2 = ω1 * Complex.exp (Complex.I * (2 * Real.pi / R l : ℝ))) :
    let qs : ℂ := (Real.sqrt 2 : ℂ)⁻¹ * (qVec x ω1 ω2 1 0 - qVec x ω1 ω2 0 1)
    let qt : ℂ := (Real.sqrt 2 : ℂ)⁻¹ * (qVec x ω1 ω2 1 0 + qVec x ω1 ω2 0 1)
    qs = ((1 - x * FerroSpinGap.gap l : ℝ) : ℂ) ∧
    ‖qt‖ ^ 2 = x ^ 2 * Real.sin (2 * Real.pi / R l) ^ 2 := by
  intro qs qt
  set δ := 2 * Real.pi / R l
  have h12 : ω1 * star ω2 = Complex.exp (-Complex.I * (δ : ℂ)) := by
    rw [hrel, star_mul', Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    have hw : ω1 * starRingEnd ℂ ω1 = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω1]; simp
    calc ω1 * (starRingEnd ℂ ω1 * Complex.exp (-Complex.I * (δ : ℂ)))
        = (ω1 * starRingEnd ℂ ω1) * Complex.exp (-Complex.I * (δ : ℂ)) := by ring
      _ = _ := by rw [hw, one_mul]
  have h21 : star ω1 * ω2 = Complex.exp (Complex.I * (δ : ℂ)) := by
    rw [hrel]
    have hw : star ω1 * ω1 = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω1]; simp
    rw [← mul_assoc, hw, one_mul]
  have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have he1 : Complex.exp (-Complex.I * (δ : ℂ)) = (Real.cos δ : ℂ) - Complex.I * (Real.sin δ : ℂ) := by
    rw [show -Complex.I * (δ : ℂ) = ((-δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have he2 : Complex.exp (Complex.I * (δ : ℂ)) = (Real.cos δ : ℂ) + Complex.I * (Real.sin δ : ℂ) := by
    rw [show Complex.I * (δ : ℂ) = (δ : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  constructor
  · dsimp [qs, qVec]
    rw [mul_assoc (x : ℂ) ω1 ((starRingEnd ℂ) ω2), ← Complex.star_def, h12,
      mul_assoc (x : ℂ) (star ω1) ω2, h21, he1, he2]
    calc (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (((1 - x : ℝ) : ℂ) + (x : ℂ) * ((Real.cos δ : ℂ) - Complex.I * (Real.sin δ : ℂ))) -
            -(Real.sqrt 2 : ℂ)⁻¹ * (((1 - x : ℝ) : ℂ) + (x : ℂ) * ((Real.cos δ : ℂ) + Complex.I * (Real.sin δ : ℂ))))
        = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (2 * (((1 - x : ℝ) : ℂ) + (x : ℂ) * (Real.cos δ : ℂ))) := by ring
      _ = ((1 - x * (1 - Real.cos δ) : ℝ) : ℂ) := by rw [hsq2]; push_cast; ring
  · have hqt : qt = -Complex.I * ((x * Real.sin δ : ℝ) : ℂ) := by
      dsimp [qt, qVec]
      rw [mul_assoc (x : ℂ) ω1 ((starRingEnd ℂ) ω2), ← Complex.star_def, h12,
        mul_assoc (x : ℂ) (star ω1) ω2, h21, he1, he2]
      calc (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (((1 - x : ℝ) : ℂ) + (x : ℂ) * ((Real.cos δ : ℂ) - Complex.I * (Real.sin δ : ℂ))) +
              -(Real.sqrt 2 : ℂ)⁻¹ * (((1 - x : ℝ) : ℂ) + (x : ℂ) * ((Real.cos δ : ℂ) + Complex.I * (Real.sin δ : ℂ))))
          = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (-2 * Complex.I * ((x : ℂ) * (Real.sin δ : ℂ))) := by ring
        _ = -Complex.I * ((x * Real.sin δ : ℝ) : ℂ) := by rw [hsq2]; push_cast; ring
    rw [hqt, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, mul_pow]

private lemma b2_sKet_inv {g : Matrix (Fin 2) (Fin 2) ℂ} (hdet_g : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1)
    (c1 c2 : Fin 2) : ∑ a1 : Fin 2, ∑ a2 : Fin 2, g a1 c1 * g a2 c2 * sKet a1 a2 = sKet c1 c2 := by
  fin_cases c1 <;> fin_cases c2 <;>
    simp only [Fin.sum_univ_two, sKet, mul_zero, add_zero, zero_add, Fin.isValue, Fin.zero_eta, Fin.mk_one]
  · ring
  · rw [show g 0 0 * g 1 1 * -(Real.sqrt 2 : ℂ)⁻¹ + g 1 0 * g 0 1 * (Real.sqrt 2 : ℂ)⁻¹ =
        -(Real.sqrt 2 : ℂ)⁻¹ * (g 0 0 * g 1 1 - g 0 1 * g 1 0) by ring, hdet_g, mul_one]
  · rw [show g 0 1 * g 1 0 * -(Real.sqrt 2 : ℂ)⁻¹ + g 1 1 * g 0 0 * (Real.sqrt 2 : ℂ)⁻¹ =
        (Real.sqrt 2 : ℂ)⁻¹ * (g 0 0 * g 1 1 - g 0 1 * g 1 0) by ring, hdet_g, mul_one]
  · ring

private lemma b2_sKet_proj (a1 a2 b1 b2 : Fin 2) :
    (1 / 2 : ℂ) * ((if a1 = b1 ∧ a2 = b2 then 1 else 0) - (if a1 = b2 ∧ a2 = b1 then 1 else 0)) =
    sKet a1 a2 * star (sKet b1 b2) := by
  have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp only [sKet, star_neg, star_inv₀, Complex.star_def, Complex.conj_ofReal, star_zero,
      mul_zero, zero_mul, neg_mul, mul_neg, neg_neg, Fin.isValue, and_self, and_false, false_and,
      ite_true, ite_false, sub_self, sub_zero, zero_sub, mul_one, one_mul, Fin.zero_eta,
      Fin.mk_one, Fin.reduceEq, sq, hsq2] <;> ring

/-- Exact rank-1 singlet factorization for ANY finite site set `U`, `u1 ≠ u2 ∈ U`,
site rotations `rotMat x (ω u)`, and `g = su2 α β γ`! -/
lemma singlet_pair_factor {U : Type*} [Fintype U] [DecidableEq U]
    (u1 u2 : U) (h12 : u1 ≠ u2)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ω : U → ℂ) (hω : ∀ u, ‖ω u‖ = 1)
    (φ : Finset U → ℂ)
    (α β γ : ℝ) :
    let ψ : Finset U → ℂ := actSiteAll (fun u => rotMat x (ω u)) φ
    let U' := {u : U // u ≠ u1 ∧ u ≠ u2}
    let emb : Finset U' → Finset U := fun S => S.image Subtype.val
    let ξ : Finset U' → ℂ := fun S =>
      ∑ r1 : Fin 2, ∑ r2 : Fin 2, star (qVec x (ω u1) (ω u2) r1 r2) *
        φ ((if r1 = 1 then {u1} else ∅) ∪ (if r2 = 1 then {u2} else ∅) ∪ emb S)
    (1 / 2 : ℂ) * (cinnerB ψ (actAllB (su2 α β γ) ψ) -
        cinnerB ψ (actAllB (su2 α β γ) (swapStateB u1 u2 ψ))) =
      cinnerB ξ (actSiteAll (fun u : U' => hMat x (ω u.1) α β γ) ξ) := by
  intro ψ U' emb ξ
  let g := su2 α β γ
  have hdet_g : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := su2_det α β γ
  have hs_inv : ∀ c1 c2 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2, g c1 b1 * g c2 b2 * sKet b1 b2 = sKet c1 c2 :=
    fun c1 c2 => b2_sKet_inv (g := gᵀ) (by simp only [Matrix.transpose_apply]; linear_combination hdet_g) c1 c2
  have hs_proj : ∀ a1 a2 b1 b2 : Fin 2,
      (1 / 2 : ℂ) * ((if a1 = b1 ∧ a2 = b2 then 1 else 0) - (if a1 = b2 ∧ a2 = b1 then 1 else 0)) =
      sKet a1 a2 * star (sKet b1 b2) := b2_sKet_proj
  -- Canonical bijection `(Finset U' × Fin 2 × Fin 2) ≃ Finset U`.
  let mkSet : Finset U' → Fin 2 → Fin 2 → Finset U := fun S r1 r2 =>
    (if r1 = 1 then {u1} else ∅) ∪ (if r2 = 1 then {u2} else ∅) ∪ emb S
  let eU : (Finset U' × Fin 2 × Fin 2) ≃ Finset U :=
    { toFun := fun ⟨S, r1, r2⟩ => mkSet S r1 r2
      invFun := fun A => (Finset.univ.filter fun u : U' => u.1 ∈ A, indB A u1, indB A u2)
      left_inv := fun ⟨S, r1, r2⟩ => by
        have hS : Finset.univ.filter (fun u : U' => u.1 ∈ mkSet S r1 r2) = S := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkSet, emb,
            Finset.mem_union, Finset.mem_image]
          have hne1 : u.1 ≠ u1 := u.2.1; have hne2 : u.1 ≠ u2 := u.2.2
          fin_cases r1 <;> fin_cases r2 <;> simp [hne1, hne2, Subtype.ext_iff]
        have hr1 : indB (mkSet S r1 r2) u1 = r1 := by
          unfold indB; simp only [mkSet, emb, Finset.mem_union, Finset.mem_image]
          have hn : ¬ ∃ u : U', u ∈ S ∧ u.1 = u1 := fun ⟨u, _, he⟩ => u.2.1 he
          fin_cases r1 <;> fin_cases r2 <;> simp [h12, hn]
        have hr2 : indB (mkSet S r1 r2) u2 = r2 := by
          unfold indB; simp only [mkSet, emb, Finset.mem_union, Finset.mem_image]
          have hn : ¬ ∃ u : U', u ∈ S ∧ u.1 = u2 := fun ⟨u, _, he⟩ => u.2.2 he
          fin_cases r1 <;> fin_cases r2 <;> simp [h12.symm, hn]
        exact Prod.ext hS (Prod.ext hr1 hr2)
      right_inv := fun A => by
        ext u; simp only [mkSet, emb, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hu1 : u = u1
        · subst hu1; unfold indB; by_cases h1 : u ∈ A <;> by_cases h2 : u2 ∈ A <;> simp [h1, h2, h12]
        · by_cases hu2 : u = u2
          · subst hu2; unfold indB; by_cases h1 : u1 ∈ A <;> by_cases h2 : u ∈ A <;> simp [h1, h2, h12.symm]
          · unfold indB; by_cases h1 : u1 ∈ A <;> by_cases h2 : u2 ∈ A <;>
              simp [h1, h2, hu1, hu2] }
  have hind_mk : ∀ S r1 r2 (u : U'), indB (mkSet S r1 r2) u.1 = indB S u := fun S r1 r2 u => by
    unfold indB; simp only [mkSet, emb, Finset.mem_union, Finset.mem_image]
    fin_cases r1 <;> fin_cases r2 <;> simp [u.2.1, u.2.2, Subtype.ext_iff]
  have hind_mk1 : ∀ S r1 r2, indB (mkSet S r1 r2) u1 = r1 := fun S r1 r2 =>
    congrArg (fun t => t.2.1) (eU.left_inv (S, r1, r2))
  have hind_mk2 : ∀ S r1 r2, indB (mkSet S r1 r2) u2 = r2 := fun S r1 r2 =>
    congrArg (fun t => t.2.2) (eU.left_inv (S, r1, r2))
  have hprod_split : ∀ (f : U → ℂ), ∏ u : U, f u = f u1 * f u2 * ∏ u : U', f u.1 := fun f => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u1),
      ← Finset.mul_prod_erase (Finset.univ.erase u1) _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩)]
    rw [mul_assoc]; congr 2
    exact Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1, (Finset.mem_erase.mp hu).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2.2, Finset.mem_erase.mpr ⟨u.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
      (fun _ _ => rfl)
  -- Express `ψ (mkSet S b1 b2)` and the singlet projection `Pψ (mkSet S b1 b2)`.
  let Pψ : Finset U → ℂ := fun A => (1 / 2 : ℂ) * (ψ A - swapStateB u1 u2 ψ A)
  have hP_eq : ∀ S a1 a2, Pψ (mkSet S a1 a2) =
      sKet a1 a2 * ∑ b1 : Fin 2, ∑ b2 : Fin 2, star (sKet b1 b2) * ψ (mkSet S b1 b2) := fun S a1 a2 => by
    have hsw : swapStateB u1 u2 ψ (mkSet S a1 a2) = ψ (mkSet S a2 a1) := by
      unfold swapStateB; congr 1; ext u
      have : ∀ x : U, x ∈ mkSet S a1 a2 ↔ Equiv.swap u1 u2 x ∈ mkSet S a2 a1 := fun x => by
        by_cases hx1 : x = u1
        · subst hx1; rw [Equiv.swap_apply_left]; fin_cases a1 <;> fin_cases a2 <;> simp [mkSet, emb, h12, h12.symm]
        · by_cases hx2 : x = u2
          · subst hx2; rw [Equiv.swap_apply_right]; fin_cases a1 <;> fin_cases a2 <;> simp [mkSet, emb, h12, h12.symm]
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]; fin_cases a1 <;> fin_cases a2 <;> simp [mkSet, emb, hx1, hx2]
      simp only [Finset.mem_image]
      exact ⟨fun ⟨x, hx, he⟩ => by rw [← he]; exact (this x).mp hx,
             fun hu => ⟨Equiv.swap u1 u2 u,
               (this (Equiv.swap u1 u2 u)).mpr (by rw [Equiv.swap_apply_self]; exact hu),
               Equiv.swap_apply_self _ _ _⟩⟩
    have hsum : (1 / 2 : ℂ) * (ψ (mkSet S a1 a2) - ψ (mkSet S a2 a1)) =
        ∑ b1 : Fin 2, ∑ b2 : Fin 2, (1 / 2 : ℂ) * ((if a1 = b1 ∧ a2 = b2 then 1 else 0) - (if a1 = b2 ∧ a2 = b1 then 1 else 0)) *
          ψ (mkSet S b1 b2) := by
      fin_cases a1 <;> fin_cases a2 <;> simp [Fin.sum_univ_two] <;> ring
    dsimp [Pψ]; rw [hsw, hsum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b2 _ => by rw [hs_proj, Complex.star_def]; ring
  -- Compute `η S := ∑ b1 b2, star (sKet b1 b2) * ψ (mkSet S b1 b2) = actSiteAll (rot_U') ξ S`!
  let η : Finset U' → ℂ := fun S => ∑ b1 : Fin 2, ∑ b2 : Fin 2, star (sKet b1 b2) * ψ (mkSet S b1 b2)
  have hη_eq : η = actSiteAll (fun u : U' => rotMat x (ω u.1)) ξ := by
    funext S; dsimp [η, ψ, actSiteAll, ξ]
    simp only [← Complex.star_def]
    have hrew_l : ∀ b1 b2 : Fin 2,
        star (sKet b1 b2) * ∑ D : Finset U, (∏ u : U, rotMat x (ω u) (indB (mkSet S b1 b2) u) (indB D u)) * φ D =
        ∑ T, ∑ r1, ∑ r2, star (sKet b1 b2) *
          ((∏ u : U, rotMat x (ω u) (indB (mkSet S b1 b2) u) (indB (eU (T, r1, r2)) u)) * φ (eU (T, r1, r2))) := fun b1 b2 => by
      rw [← Equiv.sum_comp eU, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r1 _ => by rw [Finset.mul_sum]
    conv_lhs => arg 2; ext b1; arg 2; ext b2; rw [hrew_l b1 b2]
    have hsum_reorder : ∀ (f : Fin 2 → Fin 2 → Finset U' → Fin 2 → Fin 2 → ℂ),
        ∑ b1, ∑ b2, ∑ T, ∑ r1, ∑ r2, f b1 b2 T r1 r2 =
        ∑ T, ∑ r1, ∑ r2, ∑ b1, ∑ b2, f b1 b2 T r1 r2 := fun f => by
      conv_lhs => arg 2; ext b1; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T _ => ?_
      conv_lhs => arg 2; ext b1; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r1 _ => ?_
      conv_lhs => arg 2; ext b1; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    calc _ = ∑ T, ∑ r1, ∑ r2, (∏ u : U', rotMat x (ω u.1) (indB S u) (indB T u)) *
              (∑ b1, ∑ b2, star (sKet b1 b2) * rotMat x (ω u1) b1 r1 * rotMat x (ω u2) b2 r2) *
              φ (mkSet T r1 r2) := by
          rw [hsum_reorder]; refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun r1 _ =>
            Finset.sum_congr rfl fun r2 _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun b1 _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun b2 _ => ?_
          change star (sKet b1 b2) * ((∏ u : U, rotMat x (ω u) (indB (mkSet S b1 b2) u) (indB (mkSet T r1 r2) u)) * φ (mkSet T r1 r2)) = _
          rw [hprod_split, hind_mk1, hind_mk2, hind_mk1, hind_mk2]
          have hpr : ∏ u : U', rotMat x (ω u.1) (indB (mkSet S b1 b2) u.1) (indB (mkSet T r1 r2) u.1) =
              ∏ u : U', rotMat x (ω u.1) (indB S u) (indB T u) :=
            Finset.prod_congr rfl fun u _ => by rw [hind_mk, hind_mk]
          rw [hpr]; ring
      _ = ∑ T, ∑ r1, ∑ r2, (∏ u : U', rotMat x (ω u.1) (indB S u) (indB T u)) *
            (star (qVec x (ω u1) (ω u2) r1 r2) * φ (mkSet T r1 r2)) := by
          refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun r1 _ =>
            Finset.sum_congr rfl fun r2 _ => ?_
          have hq : ∑ b1, ∑ b2, star (sKet b1 b2) * rotMat x (ω u1) b1 r1 * rotMat x (ω u2) b2 r2 =
              star (qVec x (ω u1) (ω u2) r1 r2) := by
            rw [← qVec_eq_rot_sKet hx0 hx1 (ω u1) (ω u2) r1 r2, star_sum]
            refine Finset.sum_congr rfl fun b1 _ => by
              rw [star_sum]; exact Finset.sum_congr rfl fun b2 _ => by simp [star_mul']; ring
          rw [hq]; ring
  -- Evaluate LHS = `cinnerB ψ (actAllB g Pψ)` = `cinnerB η (actAllB g η)`!
  have hLHS_lin : (1 / 2 : ℂ) * (cinnerB ψ (actAllB g ψ) - cinnerB ψ (actAllB g (swapStateB u1 u2 ψ))) =
      cinnerB ψ (actAllB g Pψ) := by
    unfold cinnerB actAllB; dsimp [Pψ]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    calc (1 / 2 : ℂ) * (star (ψ A) * ∑ C, (∏ u, g (indB A u) (indB C u)) * ψ C -
            star (ψ A) * ∑ C, (∏ u, g (indB A u) (indB C u)) * swapStateB u1 u2 ψ C)
        = star (ψ A) * ((1 / 2 : ℂ) * ∑ C, ((∏ u, g (indB A u) (indB C u)) * ψ C -
            (∏ u, g (indB A u) (indB C u)) * swapStateB u1 u2 ψ C)) := by
            rw [← mul_sub, ← Finset.sum_sub_distrib]; ring
      _ = star (ψ A) * ∑ C, (∏ u, g (indB A u) (indB C u)) * ((1 / 2 : ℂ) * (ψ C - swapStateB u1 u2 ψ C)) := by
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun C _ => by ring
  rw [hLHS_lin]
  have hact_P : ∀ S a1 a2, actAllB g Pψ (mkSet S a1 a2) = sKet a1 a2 * actAllB g η S := fun S a1 a2 => by
    unfold actAllB
    rw [← Equiv.sum_comp eU, Fintype.sum_prod_type]
    conv_lhs => arg 2; ext T; rw [Fintype.sum_prod_type]
    have h1 : ∀ T, ∑ b1, ∑ b2, (∏ u : U, g (indB (mkSet S a1 a2) u) (indB (mkSet T b1 b2) u)) * Pψ (mkSet T b1 b2) =
        (∏ u : U', g (indB S u) (indB T u)) * (∑ b1, ∑ b2, g a1 b1 * g a2 b2 * sKet b1 b2) * η T := fun T => by
      conv_rhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b1 _ => ?_
      conv_rhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b2 _ => ?_
      rw [hP_eq T b1 b2, hprod_split, hind_mk1, hind_mk2, hind_mk1, hind_mk2]
      have hpr : ∏ u : U', g (indB (mkSet S a1 a2) u.1) (indB (mkSet T b1 b2) u.1) =
          ∏ u : U', g (indB S u) (indB T u) := Finset.prod_congr rfl fun u _ => by rw [hind_mk, hind_mk]
      rw [hpr]; dsimp [η]; ring
    change ∑ T, ∑ b1, ∑ b2, (∏ u : U, g (indB (mkSet S a1 a2) u) (indB (mkSet T b1 b2) u)) * Pψ (mkSet T b1 b2) = _
    rw [Finset.sum_congr rfl fun T _ => h1 T]
    conv_lhs => arg 2; ext T; rw [hs_inv a1 a2]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hcoll : cinnerB ψ (actAllB g Pψ) = cinnerB η (actAllB g η) := by
    unfold cinnerB; rw [← Equiv.sum_comp eU, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Fintype.sum_prod_type]
    change ∑ a1, ∑ a2, star (ψ (mkSet S a1 a2)) * actAllB g Pψ (mkSet S a1 a2) = _
    calc ∑ a1, ∑ a2, star (ψ (mkSet S a1 a2)) * actAllB g Pψ (mkSet S a1 a2)
        = ∑ a1, ∑ a2, (star (ψ (mkSet S a1 a2)) * sKet a1 a2) * actAllB g η S :=
            Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by
              rw [hact_P S a1 a2, mul_assoc]
      _ = (∑ a1, ∑ a2, star (ψ (mkSet S a1 a2)) * sKet a1 a2) * actAllB g η S := by
            simp_rw [← Finset.sum_mul]
      _ = star (η S) * actAllB g η S := by
            congr 1; dsimp [η]
            simp only [← Complex.star_def, star_sum, star_mul, star_star]
  have hmove : cinnerB (actSiteAll (fun u : U' => rotMat x (ω u.1)) ξ)
        (actAllB g (actSiteAll (fun u : U' => rotMat x (ω u.1)) ξ)) =
      cinnerB ξ (actSiteAll (fun u : U' => (rotMat x (ω u.1))ᴴ)
        (actAllB g (actSiteAll (fun u : U' => rotMat x (ω u.1)) ξ))) := by
    have := actSiteAll_conjTranspose_mul (fun u : U' => (rotMat x (ω u.1))ᴴ) ξ
      (actAllB g (actSiteAll (fun u : U' => rotMat x (ω u.1)) ξ))
    simpa only [Matrix.conjTranspose_conjTranspose] using this.symm
  rw [hcoll, hη_eq, hmove]
  change cinnerB ξ (actSiteAll _ (actSiteAll (fun _ : U' => g) (actSiteAll _ ξ))) = _
  rw [actSiteAll_mul, actSiteAll_mul]
  rfl

/-! ### 3. `mkSlabPartGen`, `schur_offdiag2_le`, and `site_block_proj_W_lower` -/

private lemma card_sdiff_shift2_row {B : Type*} [Fintype B] [DecidableEq B]
    {k : ℕ} (hk : 2 ≤ k) (A' : Finset B) (hA' : A'.card = k - 2) (r : ℕ) :
    (Finset.univ.filter fun A : Finset B => A.card = k ∧ (A' \ A).card = r).card ≤
      Fintype.card B ^ (r + 2) * (k - 2).choose r := by
  let P1 := A'.powersetCard r
  let P2 := Finset.univ.filter fun T : Finset B => T.card = r + 2
  have h1 : (Finset.univ.filter fun A : Finset B => A.card = k ∧ (A' \ A).card = r).card ≤ (P1 ×ˢ P2).card :=
    Finset.card_le_card_of_injOn (fun A => (A' \ A, A \ A'))
      (fun A hA => by
        obtain ⟨hAc, hAr⟩ := (Finset.mem_filter.mp hA).2
        have hAA' : (A \ A').card = r + 2 := by
          have := Finset.card_sdiff_add_card_inter A' A
          have h2 := Finset.card_sdiff_add_card_inter A A'
          rw [Finset.inter_comm] at h2; omega
        exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hAr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAA'⟩⟩)
      (fun A1 _ A2 _ he => by
        have e1 := congrArg Prod.fst he; have e2 := congrArg Prod.snd he
        ext x; by_cases hx : x ∈ A'
        · have := Finset.ext_iff.mp e1 x; simp [hx] at this; exact not_iff_not.mp this
        · have := Finset.ext_iff.mp e2 x; simp [hx] at this; exact this)
  have hP1 : P1.card = (k - 2).choose r := by dsimp [P1]; rw [Finset.card_powersetCard, hA']
  have hP2 : P2.card ≤ Fintype.card B ^ (r + 2) := by
    have hsub : P2 ⊆ (Finset.univ : Finset (Fin (r + 2) → B)).image (fun f => Finset.univ.image f) := by
      intro T hT; let eq : Fin (r + 2) ≃ T := (Fintype.equivFinOfCardEq (by simp [(Finset.mem_filter.mp hT).2])).symm
      exact Finset.mem_image.mpr ⟨fun i => (eq i).1, Finset.mem_univ _, by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eq i).2, fun hx => ⟨eq.symm ⟨x, hx⟩, by simp⟩⟩⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq (by simp)
  rw [Finset.card_product, hP1, mul_comm] at h1
  exact h1.trans (Nat.mul_le_mul_right _ hP2)

private lemma card_sdiff_shift2_col {B : Type*} [Fintype B] [DecidableEq B]
    {k : ℕ} (hk : 2 ≤ k) (A : Finset B) (hA : A.card = k) (r : ℕ) :
    (Finset.univ.filter fun A' : Finset B => A'.card = k - 2 ∧ (A' \ A).card = r).card ≤
      k ^ 2 * (k - 2).choose r * Fintype.card B ^ r := by
  let P1 := A.powersetCard (r + 2)
  let P2 := Finset.univ.filter fun T : Finset B => T.card = r
  have h1 : (Finset.univ.filter fun A' : Finset B => A'.card = k - 2 ∧ (A' \ A).card = r).card ≤ (P1 ×ˢ P2).card :=
    Finset.card_le_card_of_injOn (fun A' => (A \ A', A' \ A))
      (fun A' hA' => by
        obtain ⟨hA'c, hA'r⟩ := (Finset.mem_filter.mp hA').2
        have hAA' : (A \ A').card = r + 2 := by
          have := Finset.card_sdiff_add_card_inter A' A
          have h2 := Finset.card_sdiff_add_card_inter A A'
          rw [Finset.inter_comm] at h2; omega
        exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hAA'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'r⟩⟩)
      (fun A1 _ A2 _ he => by
        have e1 := congrArg Prod.fst he; have e2 := congrArg Prod.snd he
        ext x; by_cases hx : x ∈ A
        · have := Finset.ext_iff.mp e1 x; simp [hx] at this; exact not_iff_not.mp this
        · have := Finset.ext_iff.mp e2 x; simp [hx] at this; exact this)
  have hch : k.choose (r + 2) ≤ k ^ 2 * (k - 2).choose r := by
    have hstep1 : k.choose (r + 2) * (r + 2) = k * (k - 1).choose (r + 1) := by
      have h := Nat.add_one_mul_choose_eq (k - 1) (r + 1)
      rw [show k - 1 + 1 = k by omega] at h; linarith
    have hstep2 : (k - 1).choose (r + 1) * (r + 1) = (k - 1) * (k - 2).choose r := by
      have h := Nat.add_one_mul_choose_eq (k - 2) r
      rw [show k - 2 + 1 = k - 1 by omega] at h; linarith
    have hmul : k.choose (r + 2) * ((r + 2) * (r + 1)) = k * (k - 1) * (k - 2).choose r := by
      calc k.choose (r + 2) * ((r + 2) * (r + 1))
          = (k.choose (r + 2) * (r + 2)) * (r + 1) := by ring
        _ = k * ((k - 1).choose (r + 1) * (r + 1)) := by rw [hstep1]; ring
        _ = k * (k - 1) * (k - 2).choose r := by rw [hstep2]; ring
    have h1le : k.choose (r + 2) ≤ k.choose (r + 2) * ((r + 2) * (r + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    exact (h1le.trans_eq hmul).trans (Nat.mul_le_mul_right _ (by
      have hkm : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
      simpa only [sq] using hkm))
  have hP1 : P1.card = k.choose (r + 2) := by dsimp [P1]; rw [Finset.card_powersetCard, hA]
  have hP2 : P2.card ≤ Fintype.card B ^ r := by
    have hsub : P2 ⊆ (Finset.univ : Finset (Fin r → B)).image (fun f => Finset.univ.image f) := by
      intro T hT; let eq : Fin r ≃ T := (Fintype.equivFinOfCardEq (by simp [(Finset.mem_filter.mp hT).2])).symm
      exact Finset.mem_image.mpr ⟨fun i => (eq i).1, Finset.mem_univ _, by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eq i).2, fun hx => ⟨eq.symm ⟨x, hx⟩, by simp⟩⟩⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq (by simp)
  rw [Finset.card_product, hP1] at h1
  exact h1.trans (Nat.mul_le_mul hch hP2)

/-- Schur off-diagonal-by-2 bound: `u` on `card = k`, `w` on `card = k - 2`. -/
lemma schur_offdiag2_le {B : Type*} [Fintype B] [DecidableEq B]
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ω : B → ℂ) (hω : ∀ u, ‖ω u‖ = 1)
    {k : ℕ} (hk : 2 ≤ k)
    (u w : Finset B → ℂ)
    (hu : ∀ S, S.card ≠ k → u S = 0)
    (hw : ∀ S, S.card ≠ k - 2 → w S = 0)
    {α β γ : ℝ} (hv : vNorm α β ≤ 1 / 2) :
    ‖cinnerB w (actSiteAll (fun a => hMat x (ω a) α β γ) u)‖ ≤
      (∏ a : B, ‖polyF x (ω a) α β γ‖) *
        (4 * (k : ℝ) * (Fintype.card B : ℝ) * vNorm α β ^ 2 *
          (1 + 4 * (Fintype.card B : ℝ) * vNorm α β ^ 2) ^ k) *
        Real.sqrt (∑ S : Finset B, ‖u S‖ ^ 2) * Real.sqrt (∑ S : Finset B, ‖w S‖ ^ 2) := by
  set pa : ℝ := ∏ a : B, ‖polyF x (ω a) α β γ‖
  set v : ℝ := vNorm α β
  set Nu : ℝ := Real.sqrt (∑ S : Finset B, ‖u S‖ ^ 2)
  set Nw : ℝ := Real.sqrt (∑ S : Finset B, ‖w S‖ ^ 2)
  have hpa_nn : 0 ≤ pa := Finset.prod_nonneg fun _ _ => norm_nonneg _
  by_cases hNu0 : Nu = 0
  · have hu0 : u = 0 := funext fun S => by
      have hs0 : ∑ T : Finset B, ‖u T‖ ^ 2 = 0 := by
        have := congrArg (· ^ 2) hNu0
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), zero_pow (by decide)] at this
      have := le_antisymm ((Finset.single_le_sum (fun T _ => sq_nonneg ‖u T‖) (Finset.mem_univ S)).trans_eq hs0) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    rw [hu0, hNu0]; unfold cinnerB actSiteAll; simp
  by_cases hNw0 : Nw = 0
  · have hw0 : w = 0 := funext fun S => by
      have hs0 : ∑ T : Finset B, ‖w T‖ ^ 2 = 0 := by
        have := congrArg (· ^ 2) hNw0
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), zero_pow (by decide)] at this
      have := le_antisymm ((Finset.single_le_sum (fun T _ => sq_nonneg ‖w T‖) (Finset.mem_univ S)).trans_eq hs0) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    rw [hw0, hNw0]; unfold cinnerB actSiteAll; simp
  have hNu_pos : 0 < Nu := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hNu0)
  have hNw_pos : 0 < Nw := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hNw0)
  have hB_pos : 0 < Fintype.card B := by
    by_contra h0; push Not at h0
    haveI : IsEmpty B := Fintype.card_eq_zero_iff.mp (by omega)
    exact hNu0 (by
      have : ∀ S : Finset B, u S = 0 := fun S => hu S (by
        have hc : S.card = 0 := by simp [Finset.eq_empty_of_isEmpty S]
        omega)
      simp [Nu, this])
  set Sk : Finset (Finset B) := Finset.univ.filter fun S : Finset B => S.card = k
  set Sk2 : Finset (Finset B) := Finset.univ.filter fun S : Finset B => S.card = k - 2
  have hsum_eq : cinnerB w (actSiteAll (fun a => hMat x (ω a) α β γ) u) =
      ∑ A' ∈ Sk2, ∑ A ∈ Sk, star (w A') * u A * ∏ a : B, hMat x (ω a) α β γ (indB A' a) (indB A a) := by
    unfold cinnerB actSiteAll
    rw [← Finset.sum_subset (Finset.subset_univ Sk2) fun A' _ hn => by
      simp [hw A' fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]]
    refine Finset.sum_congr rfl fun A' _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ Sk) fun A _ hn => by
      simp [hu A fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum_eq]
  have hcard_sh : ∀ A' A : Finset B, A'.card = k - 2 → A.card = k → (A \ A').card = (A' \ A).card + 2 := fun A' A h1 h2 => by
    have ha := Finset.card_sdiff_add_card_inter A' A
    have hb := Finset.card_sdiff_add_card_inter A A'
    rw [Finset.inter_comm] at hb; omega
  set t : ℝ := ((k : ℝ) * Nu) / ((Fintype.card B : ℝ) * Nw)
  have ht_pos : 0 < t := by positivity
  have htri : ‖∑ A' ∈ Sk2, ∑ A ∈ Sk, star (w A') * u A * ∏ a, hMat x (ω a) α β γ (indB A' a) (indB A a)‖ ≤
      pa * (4 * v ^ 2) * ∑ A' ∈ Sk2, ∑ A ∈ Sk, ((t * ‖w A'‖ ^ 2 + t⁻¹ * ‖u A‖ ^ 2) / 2) * (4 * v ^ 2) ^ (A' \ A).card := by
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A' hA' => ?_)
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A hA => ?_)
    rw [norm_mul, norm_mul, norm_star]
    have hbd := hMat_prod_norm_le (γ := γ) hx0 hx1 ω hω hv A' A
    rw [hcard_sh A' A (Finset.mem_filter.mp hA').2 (Finset.mem_filter.mp hA).2,
      show (A' \ A).card + ((A' \ A).card + 2) = 2 * (A' \ A).card + 2 by ring,
      pow_add, pow_mul, show (2 * v) ^ 2 = 4 * v ^ 2 by ring] at hbd
    have ham : ‖w A'‖ * ‖u A‖ ≤ (t * ‖w A'‖ ^ 2 + t⁻¹ * ‖u A‖ ^ 2) / 2 := by
      have hs := sq_nonneg (Real.sqrt t * ‖w A'‖ - (Real.sqrt t)⁻¹ * ‖u A‖)
      have hst : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne'
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ht_pos.le, inv_pow, Real.sq_sqrt ht_pos.le] at hs
      have hmid : 2 * (Real.sqrt t * ‖w A'‖) * ((Real.sqrt t)⁻¹ * ‖u A‖) = 2 * (‖w A'‖ * ‖u A‖) := by
        calc _ = 2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (‖w A'‖ * ‖u A‖) := by ring
          _ = _ := by rw [hst, mul_one]
      linarith
    exact (mul_le_mul ham hbd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  set P1 : ℝ := (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ k
  have hP2_le : (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ (k - 2) ≤ P1 :=
    pow_le_pow_right₀ (by linarith [show 0 ≤ 4 * (Fintype.card B : ℝ) * v ^ 2 by positivity]) (by omega)
  have hrow : ∀ A' ∈ Sk2, ∑ A ∈ Sk, (4 * v ^ 2) ^ (A' \ A).card ≤ (Fintype.card B : ℝ) ^ 2 * P1 := fun A' hA' => by
    have hfib : ∑ A ∈ Sk, (4 * v ^ 2) ^ (A' \ A).card =
        ∑ r ∈ Finset.range (k - 1), ((Sk.filter fun A => (A' \ A).card = r).card : ℝ) * (4 * v ^ 2) ^ r := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k - 1)) (g := fun A => (A' \ A).card)
        (fun A _ => Finset.mem_range.mpr (by
          have h1 : (A' \ A).card ≤ A'.card := Finset.card_le_card Finset.sdiff_subset
          have h2 : A'.card = k - 2 := (Finset.mem_filter.mp hA').2; omega))]
      refine Finset.sum_congr rfl fun r _ => by
        rw [Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2], Finset.sum_const, nsmul_eq_mul]
    rw [hfib, show k - 1 = (k - 2) + 1 by omega]
    calc _ ≤ (Fintype.card B : ℝ) ^ 2 * ∑ r ∈ Finset.range ((k - 2) + 1),
              (4 * (Fintype.card B : ℝ) * v ^ 2) ^ r * 1 ^ (k - 2 - r) * ((k - 2).choose r : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
            have hcb : (Sk.filter fun A => (A' \ A).card = r).card ≤ Fintype.card B ^ (r + 2) * (k - 2).choose r := by
              have : Sk.filter (fun A => (A' \ A).card = r) = Finset.univ.filter (fun S => S.card = k ∧ (A' \ S).card = r) := by
                ext S; simp [Sk]
              rw [this]; exact card_sdiff_shift2_row hk A' (Finset.mem_filter.mp hA').2 r
            have hcr : ((Sk.filter fun A => (A' \ A).card = r).card : ℝ) ≤
                (Fintype.card B : ℝ) ^ (r + 2) * ((k - 2).choose r : ℝ) := by exact_mod_cast hcb
            refine (mul_le_mul_of_nonneg_right hcr (by positivity)).trans_eq ?_
            rw [pow_add, one_pow, mul_one, mul_pow, mul_pow]; ring
      _ = (Fintype.card B : ℝ) ^ 2 * (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ (k - 2) := by
            rw [add_comm 1, add_pow]
      _ ≤ (Fintype.card B : ℝ) ^ 2 * P1 := mul_le_mul_of_nonneg_left hP2_le (by positivity)
  have hcol : ∀ A ∈ Sk, ∑ A' ∈ Sk2, (4 * v ^ 2) ^ (A' \ A).card ≤ (k : ℝ) ^ 2 * P1 := fun A hA => by
    have hfib : ∑ A' ∈ Sk2, (4 * v ^ 2) ^ (A' \ A).card =
        ∑ r ∈ Finset.range (k - 1), ((Sk2.filter fun A' => (A' \ A).card = r).card : ℝ) * (4 * v ^ 2) ^ r := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k - 1)) (g := fun A' => (A' \ A).card)
        (fun A' hA' => Finset.mem_range.mpr (by
          have h1 : (A' \ A).card ≤ A'.card := Finset.card_le_card Finset.sdiff_subset
          have h2 : A'.card = k - 2 := (Finset.mem_filter.mp hA').2; omega))]
      refine Finset.sum_congr rfl fun r _ => by
        rw [Finset.sum_congr rfl fun A' hA' => by rw [(Finset.mem_filter.mp hA').2], Finset.sum_const, nsmul_eq_mul]
    rw [hfib, show k - 1 = (k - 2) + 1 by omega]
    calc _ ≤ (k : ℝ) ^ 2 * ∑ r ∈ Finset.range ((k - 2) + 1),
              (4 * (Fintype.card B : ℝ) * v ^ 2) ^ r * 1 ^ (k - 2 - r) * ((k - 2).choose r : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
            have hcb : (Sk2.filter fun A' => (A' \ A).card = r).card ≤ k ^ 2 * (k - 2).choose r * Fintype.card B ^ r := by
              have : Sk2.filter (fun A' => (A' \ A).card = r) = Finset.univ.filter (fun S => S.card = k - 2 ∧ (S \ A).card = r) := by
                ext S; simp [Sk2]
              rw [this]; exact card_sdiff_shift2_col hk A (Finset.mem_filter.mp hA).2 r
            have hcr : ((Sk2.filter fun A' => (A' \ A).card = r).card : ℝ) ≤
                (k : ℝ) ^ 2 * ((k - 2).choose r : ℝ) * (Fintype.card B : ℝ) ^ r := by exact_mod_cast hcb
            refine (mul_le_mul_of_nonneg_right hcr (by positivity)).trans_eq ?_
            rw [one_pow, mul_one, mul_pow, mul_pow]; ring
      _ = (k : ℝ) ^ 2 * (1 + 4 * (Fintype.card B : ℝ) * v ^ 2) ^ (k - 2) := by
            rw [add_comm 1, add_pow]
      _ ≤ (k : ℝ) ^ 2 * P1 := mul_le_mul_of_nonneg_left hP2_le (by positivity)
  have hS1 : ∑ A' ∈ Sk2, ∑ A ∈ Sk, (t * ‖w A'‖ ^ 2) * (4 * v ^ 2) ^ (A' \ A).card ≤
      t * Nw ^ 2 * ((Fintype.card B : ℝ) ^ 2 * P1) := by
    calc _ = ∑ A' ∈ Sk2, (t * ‖w A'‖ ^ 2) * ∑ A ∈ Sk, (4 * v ^ 2) ^ (A' \ A).card :=
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ A' ∈ Sk2, (t * ‖w A'‖ ^ 2) * ((Fintype.card B : ℝ) ^ 2 * P1) :=
            Finset.sum_le_sum fun A' hA' => mul_le_mul_of_nonneg_left (hrow A' hA') (by positivity)
      _ = t * (∑ A' ∈ Sk2, ‖w A'‖ ^ 2) * ((Fintype.card B : ℝ) ^ 2 * P1) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ t * (∑ A' : Finset B, ‖w A'‖ ^ 2) * ((Fintype.card B : ℝ) ^ 2 * P1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _) ht_pos.le) (by positivity)
      _ = t * Nw ^ 2 * ((Fintype.card B : ℝ) ^ 2 * P1) := by
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hS2 : ∑ A' ∈ Sk2, ∑ A ∈ Sk, (t⁻¹ * ‖u A‖ ^ 2) * (4 * v ^ 2) ^ (A' \ A).card ≤
      t⁻¹ * Nu ^ 2 * ((k : ℝ) ^ 2 * P1) := by
    rw [Finset.sum_comm]
    calc _ = ∑ A ∈ Sk, (t⁻¹ * ‖u A‖ ^ 2) * ∑ A' ∈ Sk2, (4 * v ^ 2) ^ (A' \ A).card :=
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ A ∈ Sk, (t⁻¹ * ‖u A‖ ^ 2) * ((k : ℝ) ^ 2 * P1) :=
            Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (hcol A hA) (by positivity)
      _ = t⁻¹ * (∑ A ∈ Sk, ‖u A‖ ^ 2) * ((k : ℝ) ^ 2 * P1) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ t⁻¹ * (∑ A : Finset B, ‖u A‖ ^ 2) * ((k : ℝ) ^ 2 * P1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _) (inv_nonneg.mpr ht_pos.le)) (by positivity)
      _ = t⁻¹ * Nu ^ 2 * ((k : ℝ) ^ 2 * P1) := by
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hcomb1 : t * Nw ^ 2 * (Fintype.card B : ℝ) ^ 2 = (k : ℝ) * (Fintype.card B : ℝ) * Nu * Nw := by
    dsimp [t]; field_simp [(Nat.cast_pos.mpr hB_pos).ne', hNw_pos.ne']
  have hcomb2 : t⁻¹ * Nu ^ 2 * (k : ℝ) ^ 2 = (k : ℝ) * (Fintype.card B : ℝ) * Nu * Nw := by
    dsimp [t]; field_simp [(show (k : ℝ) ≠ 0 by exact_mod_cast (by omega : k ≠ 0)), hNu_pos.ne']
  have hsum_split : ∑ A' ∈ Sk2, ∑ A ∈ Sk, ((t * ‖w A'‖ ^ 2 + t⁻¹ * ‖u A‖ ^ 2) / 2) * (4 * v ^ 2) ^ (A' \ A).card ≤
      (k : ℝ) * (Fintype.card B : ℝ) * P1 * Nu * Nw := by
    have heq : ∑ A' ∈ Sk2, ∑ A ∈ Sk, ((t * ‖w A'‖ ^ 2 + t⁻¹ * ‖u A‖ ^ 2) / 2) * (4 * v ^ 2) ^ (A' \ A).card =
        ((∑ A' ∈ Sk2, ∑ A ∈ Sk, (t * ‖w A'‖ ^ 2) * (4 * v ^ 2) ^ (A' \ A).card) +
         (∑ A' ∈ Sk2, ∑ A ∈ Sk, (t⁻¹ * ‖u A‖ ^ 2) * (4 * v ^ 2) ^ (A' \ A).card)) / 2 := by
      simp_rw [add_div, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [heq]
    have h1' : t * Nw ^ 2 * ((Fintype.card B : ℝ) ^ 2 * P1) = (k : ℝ) * (Fintype.card B : ℝ) * P1 * Nu * Nw := by
      rw [show t * Nw ^ 2 * ((Fintype.card B : ℝ) ^ 2 * P1) = (t * Nw ^ 2 * (Fintype.card B : ℝ) ^ 2) * P1 by ring, hcomb1]; ring
    have h2' : t⁻¹ * Nu ^ 2 * ((k : ℝ) ^ 2 * P1) = (k : ℝ) * (Fintype.card B : ℝ) * P1 * Nu * Nw := by
      rw [show t⁻¹ * Nu ^ 2 * ((k : ℝ) ^ 2 * P1) = (t⁻¹ * Nu ^ 2 * (k : ℝ) ^ 2) * P1 by ring, hcomb2]; ring
    linarith only [hS1, hS2, h1', h2']
  exact htri.trans ((mul_le_mul_of_nonneg_left hsum_split (by positivity)).trans_eq (by ring))

/-- General per-cube-degree slab partition `BlockPart l (z + r)`. -/
noncomputable def mkSlabPartGen (l m z r : ℕ) (hzm : z * m + r = l + 3) (hm : 1 ≤ m) (hz : 2 ≤ z)
    (deg : Fin z × Fin z × Fin z → ℕ) (hdeg_fit : ∀ j, 2 * deg j + 1 ≤ m ^ 3) :
    BlockPart l (z + r) :=
  let Rem := {x : X (torus l) // ∃ t : Fin 3, z * m ≤ (x t).val}
  let Cube := Fin z × Fin z × Fin z
  let toX : Cube → X (rectBox (fun _ => m)) → X (torus l) := fun ⟨j0, j1, j2⟩ u t =>
    (((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
  let hslab : ∀ (j0 : Fin z) (a0 : Fin m), j0.val * m + a0.val < z * m ∧ (j0.val * m + a0.val) / m = j0.val :=
    fun j0 a0 => by
      have hlt : j0.val * m + a0.val < z * m := by
        calc j0.val * m + a0.val < j0.val * m + m := Nat.add_lt_add_left a0.isLt _
          _ = (j0.val + 1) * m := by ring
          _ ≤ z * m := Nat.mul_le_mul_right m j0.isLt
      exact ⟨hlt, by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt a0.isLt, zero_add]⟩
  let htoX_val : ∀ (j : Cube) (u : X (rectBox (fun _ => m))) (t : Fin 3),
      (toX j u t).val = (if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) * m + (u t).val :=
    fun ⟨j0, j1, j2⟩ u t => by
      dsimp [toX]
      have hj : (if t = 0 then j0.val else if t = 1 then j1.val else j2.val) < z := by
        fin_cases t <;> simp [j0.isLt, j1.isLt, j2.isLt]
      have h1 := (hslab ⟨_, hj⟩ (u t)).1
      exact ZMod.val_natCast_of_lt (lt_of_lt_of_le h1 (by omega))
  let e : (Σ i : Cube ⊕ Rem, Sum.elim (fun _ => X (rectBox (fun _ => m))) (fun _ => Unit) i) ≃ X (torus l) :=
    { toFun := fun ⟨i, s⟩ => match i, s with
        | Sum.inl j, u => toX j u
        | Sum.inr x, _ => x.1
      invFun := fun x =>
        if h : ∃ t : Fin 3, z * m ≤ (x t).val then
          ⟨Sum.inr ⟨x, h⟩, ()⟩
        else
          ⟨Sum.inl (⟨(x 0).val / m, Nat.div_lt_of_lt_mul (by push Not at h; linarith [h 0])⟩,
                    ⟨(x 1).val / m, Nat.div_lt_of_lt_mul (by push Not at h; linarith [h 1])⟩,
                    ⟨(x 2).val / m, Nat.div_lt_of_lt_mul (by push Not at h; linarith [h 2])⟩),
           fun t => ⟨(x t).val % m, Nat.mod_lt _ hm⟩⟩
      left_inv := fun ⟨i, s⟩ => match i, s with
        | Sum.inl j, u => by
          have hno : ¬ ∃ t : Fin 3, z * m ≤ (toX j u t).val := by
            rintro ⟨t, ht⟩; rw [htoX_val j u t] at ht
            have hj : (if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) < z := by
              fin_cases t <;> simp [j.1.isLt, j.2.1.isLt, j.2.2.isLt]
            have h1 := (hslab ⟨_, hj⟩ (u t)).1
            exact not_lt_of_ge ht h1
          simp only [dite_eq_right hno]
          have hd0 : (toX j u 0).val / m = j.1.val := by
            rw [htoX_val j u 0]; have := (hslab j.1 (u 0)).2; simpa using this
          have hd1 : (toX j u 1).val / m = j.2.1.val := by
            rw [htoX_val j u 1]; have := (hslab j.2.1 (u 1)).2; simpa using this
          have hd2 : (toX j u 2).val / m = j.2.2.val := by
            rw [htoX_val j u 2]; have := (hslab j.2.2 (u 2)).2; simpa using this
          have hj_eq : (⟨(toX j u 0).val / m, Nat.div_lt_of_lt_mul (by push Not at hno; linarith [hno 0])⟩,
              ⟨(toX j u 1).val / m, Nat.div_lt_of_lt_mul (by push Not at hno; linarith [hno 1])⟩,
              ⟨(toX j u 2).val / m, Nat.div_lt_of_lt_mul (by push Not at hno; linarith [hno 2])⟩) = j := by
            cases j with | mk j0 j12 => cases j12 with | mk j1 j2 =>
            exact Prod.ext (Fin.ext hd0) (Prod.ext (Fin.ext hd1) (Fin.ext hd2))
          have hm_eq : (fun t : Fin 3 => (⟨(toX j u t).val % m, Nat.mod_lt _ hm⟩ : Fin m)) = u := funext fun t => by
            apply Fin.ext; change (toX j u t).val % m = (u t).val; rw [htoX_val j u t]
            fin_cases t <;> simp [Nat.add_mod, Nat.mod_eq_of_lt (u _).isLt]
          exact Sigma.ext (congrArg Sum.inl hj_eq) (by
            have hgen : ∀ (j' : Cube) (u' : X (rectBox (fun _ => m))), j' = j → u' = u →
                HEq (u' : Sum.elim (fun _ => X (rectBox (fun _ => m))) (fun _ => Unit) (Sum.inl j'))
                    (u : Sum.elim (fun _ => X (rectBox (fun _ => m))) (fun _ => Unit) (Sum.inl j)) := by
              rintro _ _ rfl rfl; rfl
            exact hgen _ _ hj_eq hm_eq)
        | Sum.inr x, () => by dsimp only; rw [dite_eq_left x.2]
      right_inv := fun x => by
        by_cases h : ∃ t : Fin 3, z * m ≤ (x t).val
        · dsimp only; rw [dite_eq_left h]
        · dsimp only; rw [dite_eq_right h]; funext t
          apply ZMod.val_injective
          let jx : Cube := (⟨(x 0).val / m, Nat.div_lt_of_lt_mul (by push Not at h; linarith [h 0])⟩,
              ⟨(x 1).val / m, Nat.div_lt_of_lt_mul (by push Not at h; linarith [h 1])⟩,
              ⟨(x 2).val / m, Nat.div_lt_of_lt_mul (by push Not at h; linarith [h 2])⟩)
          let ux : X (rectBox (fun _ => m)) := fun t => ⟨(x t).val % m, Nat.mod_lt _ hm⟩
          change (toX jx ux t).val = (x t).val
          rw [htoX_val jx ux t]
          have hq : (if t = 0 then jx.1.val else if t = 1 then jx.2.1.val else jx.2.2.val) = (x t).val / m := by
            fin_cases t <;> rfl
          rw [hq, mul_comm, Nat.div_add_mod] }
  { Idx := Cube ⊕ Rem
    fintypeIdx := inferInstance
    decEqIdx := inferInstance
    site := Sum.elim (fun _ => X (rectBox (fun _ => m))) (fun _ => Unit)
    fintypeSite := fun i => match i with
      | Sum.inl _ => (inferInstance : Fintype (X (rectBox (fun _ => m))))
      | Sum.inr _ => (inferInstance : Fintype Unit)
    decEqSite := fun i => match i with
      | Sum.inl _ => (inferInstance : DecidableEq (X (rectBox (fun _ => m))))
      | Sum.inr _ => (inferInstance : DecidableEq Unit)
    equiv := e
    slab := fun i => match i with
      | Sum.inl j => ⟨j.1.val, by omega⟩
      | Sum.inr x =>
        if h : (x.1 0).val < z * m then
          ⟨(x.1 0).val / m, by have := Nat.div_lt_of_lt_mul (show (x.1 0).val < m * z by linarith); omega⟩
        else
          ⟨z + ((x.1 0).val - z * m), by have := (x.1 0).val_lt; omega⟩
    deg := fun i => match i with | Sum.inl j => deg j | Sum.inr _ => 0
    hk := fun i => match i with
      | Sum.inl j => by
        change 2 * deg j + 1 ≤ Fintype.card (X (rectBox (fun _ => m)))
        have hc : Fintype.card (X (rectBox (fun _ => m))) = m ^ 3 := by
          rw [Conjectures.EdgePublic.FerroSingleDeficitEntropy.card_X]; simp [V, rectBox]
        rw [hc]; exact hdeg_fit j
      | Sum.inr _ => by simp }


end LowerB2d

end FerroHelix
