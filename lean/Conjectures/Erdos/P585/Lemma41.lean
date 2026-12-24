import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.Sec4Sampling
import Conjectures.Erdos.P585.Conc43
import Conjectures.Erdos.P585.Lemma41Aux
import Conjectures.Erdos.P585.Lemma41Conc

/-!
# Section 4 Lemma 4.1 (`Spec.Prop_Lemma41`, `2612.05410v1`, pp. 5-6)

This module proves **`lemma41_main : Spec.Prop_Lemma41`** unconditionally, assembling:
- Short-walk bound `(4.1)` and pointwise spectral localization `(4.2)` (`Lemma41Aux`),
- Four Matrix Bernstein concentration bounds `(4.3)` on `Spec.spectralSubspace H ν` (`Lemma41Conc`),
- Coupled LLL redraw and eligible-set union bound (`Lemma41Aux`),
- Spectral projection recovery of Condition `(P)` on `H[S]` (`Sec4Sampling` + `Lemma41Aux`).
-/

open scoped BigOperators
open Conjectures.Erdos.P585.Spec
open Conjectures.Erdos.P585.Lemma41

namespace Conjectures.Erdos.P585

/-- Pointwise spectral localization `localDirichlet H x g ≤ T⁻⁴ * dirichletEnergy H g` on
`spectralSubspace H ν` from `(4.1)` + `(4.2)` at walk length `i = ⌈10 ln T / ln 2⌉`. -/
private lemma lemma41_local_T4
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    {r : ℕ} (bp : BlockPartition H L R r)
    {c_deg C_deg ν C_P D T : ℝ}
    (hc_deg : 0 < c_deg) (hdeg_le : c_deg ≤ C_deg) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hD_pos : 0 < D) (hT3 : 3 ≤ T) (h4CP : 4 * C_P ≤ T ^ 2)
    (hD_walk : 16 * C_deg * (r : ℝ) / (c_deg ^ 2 * ν ^ 4) ≤ D)
    (hcycle : bp.SatisfiesCycleCond (Nat.ceil ((50 : ℝ) * Real.log T)))
    (hdeg : ∀ x : V, c_deg * D ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ C_deg * D)
    (hP : ConditionP H C_P T)
    (x : V) (g : V → ℝ) (hg : g ∈ spectralSubspace H ν) :
    localDirichlet H x g ≤ T ^ (-4 : ℤ) * dirichletEnergy H g := by
  have hT_pos : 0 < T := by linarith
  have hpos_deg : ∀ u : V, 0 < H.degree u := fun u => by
    have h1 : (0 : ℝ) < (H.degree u : ℝ) := lt_of_lt_of_le (mul_pos hc_deg hD_pos) (hdeg u).1
    exact_mod_cast h1
  let iw : ℕ := Nat.ceil (10 * Real.log T / Real.log 2)
  have hlogT_ge1 : 1 ≤ Real.log T := le_of_lt (lt_of_lt_of_le one_lt_log_three
    (Real.log_le_log (by norm_num) hT3))
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hiw_le : 2 * iw + 1 ≤ Nat.ceil ((50 : ℝ) * Real.log T) := by
    have h1 : 10 * Real.log T / Real.log 2 < 20 * Real.log T := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have h2 : (iw : ℝ) < 20 * Real.log T + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).trans (by linarith)
    have h3 : ((2 * iw + 1 : ℕ) : ℝ) ≤ 50 * Real.log T := by
      push_cast; linarith
    have h4 : ((2 * iw + 1 : ℕ) : ℝ) ≤ (Nat.ceil ((50 : ℝ) * Real.log T) : ℝ) :=
      h3.trans (Nat.le_ceil _)
    exact_mod_cast h4
  have hρ_ratio :
      ((2 * Real.sqrt C_deg / c_deg) * Real.sqrt ((r : ℝ) / D)) * ν⁻¹ ^ 2 ≤ 1 / 2 := by
    have hsq :
        (((2 * Real.sqrt C_deg / c_deg) * Real.sqrt ((r : ℝ) / D)) * ν⁻¹ ^ 2) ^ 2 ≤
          (1 / 2 : ℝ) ^ 2 := by
      have hC_nn : 0 ≤ C_deg := le_of_lt (lt_of_lt_of_le hc_deg hdeg_le)
      rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hC_nn,
        Real.sq_sqrt (by positivity), inv_pow]
      have hrew :
          2 ^ 2 * C_deg / c_deg ^ 2 * ((r : ℝ) / D) * (ν ^ 2)⁻¹ ^ 2 =
            (16 * C_deg * (r : ℝ) / (c_deg ^ 2 * ν ^ 4)) / (4 * D) := by
        field_simp [ne_of_gt hc_deg, ne_of_gt hD_pos, ne_of_gt hν0]
        ring
      rw [hrew, div_le_iff₀ (by positivity)]
      linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hwalk : ∀ u v : V,
      rwPow H iw u v ≤ ((2 * Real.sqrt C_deg / c_deg) * Real.sqrt ((r : ℝ) / D)) ^ iw :=
    fun u v => short_walk_bound_41 H L R bp hc_deg (le_of_lt (lt_of_lt_of_le hc_deg hdeg_le))
      hD_pos hdeg hiw_le hcycle u v
  have h42 := localDirichlet_le_of_short_walk H hpos_deg hν0 hν1
    (pow_nonneg (by positivity) iw) hP iw hwalk x g hg
  have hpow_comb :
      ((2 * Real.sqrt C_deg / c_deg) * Real.sqrt ((r : ℝ) / D)) ^ iw * ν⁻¹ ^ (2 * iw) ≤
        (1 / 2 : ℝ) ^ iw := by
    have hrew :
        ((2 * Real.sqrt C_deg / c_deg) * Real.sqrt ((r : ℝ) / D)) ^ iw * ν⁻¹ ^ (2 * iw) =
          (((2 * Real.sqrt C_deg / c_deg) * Real.sqrt ((r : ℝ) / D)) * ν⁻¹ ^ 2) ^ iw := by
      rw [pow_mul, ← mul_pow]
    rw [hrew]
    exact pow_le_pow_left₀ (by positivity) hρ_ratio iw
  have hhalf_le : (1 / 2 : ℝ) ^ iw ≤ T ^ (-10 : ℤ) := by
    have h1 : (1 / 2 : ℝ) ^ iw = Real.exp (- (iw : ℝ) * Real.log 2) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.exp_neg]
      congr 1; ring
    have h2 : T ^ (-10 : ℤ) = Real.exp (- 10 * Real.log T) := by
      rw [zpow_neg, show (10 : ℤ) = ((10 : ℕ) : ℤ) from rfl, zpow_natCast,
        ← Real.rpow_natCast, Real.rpow_def_of_pos hT_pos, ← Real.exp_neg]
      congr 1; ring
    rw [h1, h2]
    refine Real.exp_le_exp.mpr ?_
    have hceil := Nat.le_ceil (10 * Real.log T / Real.log 2)
    have hmul := mul_le_mul_of_nonneg_right hceil (le_of_lt (by linarith : (0 : ℝ) < Real.log 2))
    have hcancel : 10 * Real.log T / Real.log 2 * Real.log 2 = 10 * Real.log T :=
      div_mul_cancel₀ _ (ne_of_gt (by linarith : (0 : ℝ) < Real.log 2))
    linarith
  have hcoeff :
      4 * C_P * T ^ 2 * (((2 * Real.sqrt C_deg / c_deg) * Real.sqrt ((r : ℝ) / D)) ^ iw *
        ν⁻¹ ^ (2 * iw)) ≤ T ^ (-4 : ℤ) := by
    calc 4 * C_P * T ^ 2 *
          (((2 * Real.sqrt C_deg / c_deg) * Real.sqrt ((r : ℝ) / D)) ^ iw * ν⁻¹ ^ (2 * iw))
        ≤ (T ^ 2 * T ^ 2) * T ^ (-10 : ℤ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right h4CP (sq_nonneg T))
            (hpow_comb.trans hhalf_le) (by positivity) (by positivity)
      _ = T ^ (-6 : ℤ) := by
          rw [zpow_neg, zpow_neg, show (10 : ℤ) = ((10 : ℕ) : ℤ) from rfl,
            show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
          field_simp [ne_of_gt hT_pos]
      _ ≤ T ^ (-4 : ℤ) := by
          rw [zpow_neg, zpow_neg, show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl,
            show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos hT_pos 4) (pow_le_pow_right₀ (by linarith) (by norm_num))
  exact h42.trans (mul_le_mul_of_nonneg_right hcoeff (dirichletEnergy_nonneg H g))

/-- **Section 4 Lemma 4.1 (`Spec.Prop_Lemma41`, `2612.05410v1`, p. 6)**:
Unconditional zero-gap proof of vertex sampling with coupled LLL redraw and spectral
projection recovery of `(P)`. -/
theorem lemma41_main : Spec.Prop_Lemma41 := by
  classical
  intro c_deg C_deg p₀ ν C_P r hc_deg hdeg_le hp₀ hp₀_le hν0 hν_lt hC_P hr1
  let C_P' : ℝ := (16 / p₀ ^ 2) * C_P
  refine ⟨C_P', by positivity, ?_⟩
  intro c_row C_row K_row hc_row hrow_le hK_row
  let c_min : ℝ := min c_deg c_row
  let C_max : ℝ := max C_deg C_row
  let K_max : ℝ := C_deg + K_row
  have hc_min : 0 < c_min := lt_min hc_deg hc_row
  have hC_max : 0 < C_max := lt_of_lt_of_le hc_deg (hdeg_le.trans (le_max_left _ _))
  have hK_max : 0 < K_max := by dsimp only [K_max]; linarith only [hc_deg, hdeg_le, hK_row]
  let C_R : ℝ := 6 / (c_deg * p₀) + 2 / p₀
  have hC_R : 0 < C_R := by positivity
  let α₀ : ℝ := 3 / 4 - ν / p₀
  have hα₀ : 1 / 2 < α₀ := by
    have h1 : ν / p₀ < 1 / 4 := (div_lt_iff₀ hp₀).mpr (by linarith only [hν_lt])
    dsimp only [α₀]; linarith only [h1]
  obtain ⟨D₁, hD₁_16, hD₁_prop⟩ := exp_tail_for_D p₀ c_min C_max K_max hp₀ hc_min hC_max hK_max
  let D₀ : ℝ := max D₁ (max (4 / p₀) (max (8 * C_R / (p₀ * α₀))
    (16 * C_deg * (r : ℝ) / (c_deg ^ 2 * ν ^ 4))))
  refine ⟨D₀, le_trans hD₁_16 (le_max_left _ _), ?_⟩
  intro D hD
  have hD_D1 : D₁ ≤ D := le_trans (le_max_left _ _) hD
  have hD16 : 16 ≤ D := le_trans hD₁_16 hD_D1
  have hD_pos : 0 < D := by linarith only [hD16]
  have hD_4p0 : 4 / p₀ ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD)
  have hD_CR : 8 * C_R / (p₀ * α₀) ≤ D :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD))
  have hD_walk : 16 * C_deg * (r : ℝ) / (c_deg ^ 2 * ν ^ 4) ≤ D :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD))
  let δ : ℝ := D ^ (-(1 / 16 : ℝ))
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hD_pos _
  let M : ℕ := Nat.ceil (40 / δ)
  let M_row : ℕ := Nat.floor (C_max * D)
  let M_inc : ℕ := Nat.floor (K_max * D)
  obtain ⟨hδ_quarter, helig_D, hlll_D⟩ := hD₁_prop D hD_D1
  have hδ1 : δ ≤ 1 := by linarith only [hδ_quarter]
  let t1 := bernsteinThresh (4 * Nat.floor (C_deg * D) + 1) (1 / (2 * p₀ ^ 2)) 1 (1 / 4)
  let t2 := bernsteinThresh ((Nat.floor (C_deg * D)) ^ 2 + 1) (p₀⁻¹ ^ 2)
    (2 / (c_deg * p₀ * D)) (1 / (c_deg * p₀ * D))
  let t3 := bernsteinThresh ((1 + M_inc * M_row) ^ (2 * M + 2) + 1) 1
    (2 * D ^ (-3 : ℤ)) (D ^ (-2 : ℤ) / 2)
  let t4 := bernsteinThresh 1 1 2 p₀
  let T₀ : ℝ := max 3 (max (2 + 4 * C_P) (max (1 / Real.sqrt C_P + 2) (max t1 (max t2 (max t3 t4)))))
  refine ⟨50, T₀, by norm_num, le_trans (by norm_num : (2 : ℝ) ≤ 3) (le_max_left _ _), ?_⟩
  intro T hT V _ _ _ H _ L R _ _ bp p extraRows hV_card hcycle hdeg hP hp_bounds
    hextra_card hextra_inc
  have hT3 : 3 ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : 2 ≤ T := by linarith only [hT3]
  have h4CP : 4 * C_P ≤ T ^ 2 := by
    have h1 : 2 + 4 * C_P ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT)
    nlinarith only [h1, hT3]
  have hCPT_ge1 : 1 ≤ C_P * T ^ 2 := by
    have h1 : 1 / Real.sqrt C_P + 2 ≤ T :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT))
    have hsq : (1 / Real.sqrt C_P) ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [h1]) 2
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hC_P)] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt hC_P)
    rwa [mul_one_div_cancel (ne_of_gt hC_P)] at hmul
  have ht1 : t1 ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)))
  have ht2 : t2 ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT))))
  have ht3 : t3 ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)))))
  have ht4 : t4 ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)))))
  have hpos_deg : ∀ x : V, 0 < H.degree x := fun x => by
    have h1 : (0 : ℝ) < (H.degree x : ℝ) := lt_of_lt_of_le (mul_pos hc_deg hD_pos) (hdeg x).1
    exact_mod_cast h1
  let L_sub := spectralSubspace H ν
  have hloc_T4 : ∀ x : V, ∀ g ∈ L_sub, localDirichlet H x g ≤ T ^ (-4 : ℤ) * dirichletEnergy H g :=
    fun x g hg => lemma41_local_T4 H L R bp hc_deg hdeg_le hν0 (by linarith only [hν_lt, hp₀_le])
      hD_pos hT3 h4CP hD_walk hcycle hdeg hP x g hg
  -- Build the row family (include extraRows iff p is constant).
  let rows : Finset (Finset V) :=
    if ∃ θ : ℝ, ∀ x : V, p x = θ then
      (Finset.univ.image (fun x : V => H.neighborFinset x)) ∪ extraRows
    else
      Finset.univ.image (fun x : V => H.neighborFinset x)
  have hnbd_mem_rows : ∀ x : V, H.neighborFinset x ∈ rows := by
    intro x; dsimp only [rows]; split_ifs
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  have hrow_lo : ∀ A ∈ rows, c_min * D ≤ (A.card : ℝ) := by
    intro A hA; dsimp only [rows] at hA
    by_cases hconst : ∃ θ : ℝ, ∀ x : V, p x = θ
    · simp only [hconst, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hA
      rcases hA with ⟨x, rfl⟩ | hAex
      · rw [H.card_neighborFinset_eq_degree x]
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hD_pos)).trans (hdeg x).1
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hD_pos)).trans
          (hextra_card A hAex).1
    · simp only [hconst, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hA
      rcases hA with ⟨x, rfl⟩
      rw [H.card_neighborFinset_eq_degree x]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hD_pos)).trans (hdeg x).1
  have hrow_hi : ∀ A ∈ rows, A.card ≤ M_row := by
    intro A hA; refine Nat.le_floor ?_; dsimp only [rows] at hA
    by_cases hconst : ∃ θ : ℝ, ∀ x : V, p x = θ
    · simp only [hconst, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hA
      rcases hA with ⟨x, rfl⟩ | hAex
      · rw [H.card_neighborFinset_eq_degree x]
        exact (hdeg x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hD_pos))
      · exact (hextra_card A hAex).2.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hD_pos))
    · simp only [hconst, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hA
      rcases hA with ⟨x, rfl⟩
      rw [H.card_neighborFinset_eq_degree x]
      exact (hdeg x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hD_pos))
  have hrow_inc : ∀ x : V, (rows.filter (fun A => x ∈ A)).card ≤ M_inc := by
    intro x; refine Nat.le_floor ?_
    have hnbd_inc :
        (((Finset.univ.image (fun y : V => H.neighborFinset y)).filter (fun A => x ∈ A)).card : ℝ) ≤
          C_deg * D := by
      have hsub :
          (Finset.univ.image (fun y : V => H.neighborFinset y)).filter (fun A => x ∈ A) ⊆
            (H.neighborFinset x).image (fun y => H.neighborFinset y) := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAim, hxA⟩
        rcases Finset.mem_image.mp hAim with ⟨y, _, rfl⟩
        exact Finset.mem_image.mpr ⟨y, (H.mem_neighborFinset x y).mpr
          ((H.adj_comm y x).mp ((H.mem_neighborFinset y x).mp hxA)), rfl⟩
      have hcard :
          ((Finset.univ.image (fun y : V => H.neighborFinset y)).filter (fun A => x ∈ A)).card ≤
            H.degree x :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (H.card_neighborFinset_eq_degree x).le)
      exact (by exact_mod_cast hcard : _ ≤ (H.degree x : ℝ)).trans (hdeg x).2
    dsimp only [rows]; split_ifs
    · have hsub :
          ((Finset.univ.image (fun y : V => H.neighborFinset y) ∪ extraRows).filter (fun A => x ∈ A)).card ≤
            ((Finset.univ.image (fun y : V => H.neighborFinset y)).filter (fun A => x ∈ A)).card +
            (extraRows.filter (fun A => x ∈ A)).card := by
        rw [Finset.filter_union]; exact Finset.card_union_le _ _
      have hcast :
          (((Finset.univ.image (fun y : V => H.neighborFinset y) ∪ extraRows).filter (fun A => x ∈ A)).card : ℝ) ≤
            (((Finset.univ.image (fun y : V => H.neighborFinset y)).filter (fun A => x ∈ A)).card : ℝ) +
            ((extraRows.filter (fun A => x ∈ A)).card : ℝ) := by exact_mod_cast hsub
      have hex := hextra_inc x
      dsimp only [K_max]; linarith only [hcast, hnbd_inc, hex]
    · dsimp only [K_max]; nlinarith only [hnbd_inc, hK_row, hD_pos]
  -- Invoke the 4 modular concentration theorems and union-bound!
  let Q : V → FinProbSpace Bool :=
    fun x => FinProbSpace.bernoulli (p x) (le_trans (le_of_lt hp₀) (hp_bounds x).1) (hp_bounds x).2
  let P_init := FinProbSpace.pi Q
  let bad1 : Finset (V → Bool) := Finset.univ.filter (fun ω =>
    ∃ g ∈ L_sub, (1 / 4 : ℝ) * dirichletEnergy H g <
      |sampleEnergy H p (Finset.univ.filter (fun x => ω x = true)) g - dirichletEnergy H g|)
  let bad2 : Finset (V → Bool) := Finset.univ.filter (fun ω =>
    ∃ g ∈ L_sub, (3 / (c_deg * p₀ * D)) * dirichletEnergy H g <
      degreeNormSq H (sampleResidual H p (fun y => if ω y then 1 else 0) g))
  let bad3 : Finset (V → Bool) := Finset.univ.filter (fun ω =>
    ∃ g ∈ L_sub, D ^ (-2 : ℤ) * dirichletEnergy H g <
      ∑ x ∈ eligibleSet rows p δ M ω, localDirichlet H x g)
  let bad4 : Finset (V → Bool) := Finset.univ.filter (fun ω =>
    ∃ g ∈ L_sub, (∑ x : V, p x * localDirichlet H x g) + p₀ * dirichletEnergy H g <
      ∑ x ∈ Finset.univ.filter (fun x => ω x = true), localDirichlet H x g)
  have hprob1 : P_init.prob bad1 ≤ 1 / 8 :=
    lemma41_conc_sampleEnergy H L_sub hp₀ hT2 hV_card hpos_deg (fun x => (hdeg x).2)
      hP p hp_bounds hloc_T4 ht1
  have hprob2 : P_init.prob bad2 ≤ 1 / 8 :=
    lemma41_conc_residual H L_sub hc_deg hp₀ hp₀_le hD_pos hT2 hV_card hpos_deg hdeg
      hP p hp_bounds hloc_T4 ht2
  have hprob3 : P_init.prob bad3 ≤ 1 / 8 :=
    lemma41_conc_eligible H L_sub rows hp₀ hδ0 hc_min hD16 hT2 hV_card hpos_deg
      hP p hp_bounds hrow_lo hrow_hi hrow_inc helig_D hloc_T4 ht3
  have hprob4 : P_init.prob bad4 ≤ 1 / 8 :=
    lemma41_conc_vertexLocal H L_sub hp₀ hT2 hV_card hpos_deg hP p hp_bounds hloc_T4 ht4
  let badAll : Finset (V → Bool) := bad1 ∪ bad2 ∪ bad3 ∪ bad4
  have hbad_lt : P_init.prob badAll < 1 := by
    have h1 := FinProbSpace.prob_union_le P_init (bad1 ∪ bad2 ∪ bad3) bad4
    have h2 := FinProbSpace.prob_union_le P_init (bad1 ∪ bad2) bad3
    have h3 := FinProbSpace.prob_union_le P_init bad1 bad2
    linarith only [h1, h2, h3, hprob1, hprob2, hprob3, hprob4]
  have hgood_pos : 0 < P_init.prob (Finset.univ \ badAll) := by
    rw [FinProbSpace.prob_compl]; linarith only [hbad_lt]
  obtain ⟨ω₀, hω₀_good, _⟩ := FinProbSpace.exists_pos_of_prob_pos P_init hgood_pos
  have hω₀_not : ω₀ ∉ badAll := (Finset.mem_sdiff.mp hω₀_good).2
  let S₀ : Finset V := Finset.univ.filter (fun x => ω₀ x = true)
  let B : Finset V := eligibleSet rows p δ M ω₀
  have hgood1 : ∀ g ∈ L_sub, |sampleEnergy H p S₀ g - dirichletEnergy H g| ≤ (1 / 4 : ℝ) * dirichletEnergy H g := by
    intro g hg; by_contra hgt
    exact hω₀_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ω₀, ⟨g, hg, lt_of_not_ge hgt⟩⟩))))
  have hgood2 : ∀ g ∈ L_sub,
      degreeNormSq H (sampleResidual H p (fun y => if ω₀ y then 1 else 0) g) ≤
        (3 / (c_deg * p₀ * D)) * dirichletEnergy H g := by
    intro g hg; by_contra hgt
    exact hω₀_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ω₀, ⟨g, hg, lt_of_not_ge hgt⟩⟩))))
  have hgood3 : ∀ g ∈ L_sub, ∑ x ∈ B, localDirichlet H x g ≤ D ^ (-2 : ℤ) * dirichletEnergy H g := by
    intro g hg; by_contra hgt
    exact hω₀_not (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ω₀, ⟨g, hg, lt_of_not_ge hgt⟩⟩)))
  have hgood4 : ∀ g ∈ L_sub,
      ∑ x ∈ S₀, localDirichlet H x g ≤ (∑ x : V, p x * localDirichlet H x g) + p₀ * dirichletEnergy H g := by
    intro g hg; by_contra hgt
    exact hω₀_not (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ω₀, ⟨g, hg, lt_of_not_ge hgt⟩⟩))
  -- Apply coupled LLL redraw to ω₀!
  obtain ⟨ω₁, hagree_B, hrows_ok⟩ :=
    coupled_redraw_exists rows p p₀ δ (c_min * D) hp₀ hp_bounds hδ0 hδ1 (mul_pos hc_min hD_pos)
      hrow_lo hrow_hi hrow_inc hlll_D ω₀
  let S : Finset V := Finset.univ.filter (fun x => ω₁ x = true)
  have hS_agree : ∀ y : V, y ∉ B → (y ∈ S ↔ y ∈ S₀) := fun y hy => by
    simp [S, S₀, hagree_B y hy]
  have hrow_sum_eq : ∀ A : Finset V,
      ∑ y ∈ A, (if ω₁ y then (1 : ℝ) else 0) / p y = ∑ y ∈ A ∩ S, (1 : ℝ) / p y := by
    intro A
    have hpt : ∀ y : V, (if ω₁ y then (1 : ℝ) else 0) / p y =
        if y ∈ S then (1 : ℝ) / p y else 0 := fun y => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp
    simp_rw [hpt, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y; simp
  have hnbd_ok : ∀ x : V,
      |(∑ y ∈ H.neighborFinset x ∩ S, (1 : ℝ) / p y) - (H.degree x : ℝ)| ≤
        δ * (H.degree x : ℝ) := by
    intro x
    have h := hrows_ok (H.neighborFinset x) (hnbd_mem_rows x)
    rw [hrow_sum_eq, H.card_neighborFinset_eq_degree x] at h
    exact h
  -- Post-redraw bounds on F(g) and ‖R(g)‖_d^2.
  have hp0D2_4 : p₀⁻¹ ^ 2 * D ^ (-2 : ℤ) ≤ 1 / 4 := by
    have h1 : 4 ≤ p₀ * D := by
      have h := mul_le_mul_of_nonneg_left hD_4p0 (le_of_lt hp₀)
      rwa [mul_div_cancel₀ _ (ne_of_gt hp₀)] at h
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow, ← mul_inv]
    have h16 : 4 ≤ (p₀ * D) ^ 2 := by nlinarith only [h1]
    have hrew : p₀ ^ 2 * D ^ 2 = (p₀ * D) ^ 2 := by ring
    rw [hrew]
    calc ((p₀ * D) ^ 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h16
      _ = 1 / 4 := by norm_num
  have hFg_after : ∀ g ∈ L_sub,
      (1 / 2 : ℝ) * dirichletEnergy H g ≤ sampleEnergy H p S g ∧
      sampleEnergy H p S g ≤ 2 * dirichletEnergy H g := by
    intro g hg
    have hdiff := redraw_sampleEnergy_diff_le H p p₀ hp₀ (fun x => (hp_bounds x).1) S₀ S B hS_agree g
    have hB := hgood3 g hg
    have h1 := hgood1 g hg
    have hdiff_le : |sampleEnergy H p S g - sampleEnergy H p S₀ g| ≤ (1 / 4 : ℝ) * dirichletEnergy H g := by
      calc _ ≤ p₀⁻¹ ^ 2 * (D ^ (-2 : ℤ) * dirichletEnergy H g) :=
            hdiff.trans (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
        _ = (p₀⁻¹ ^ 2 * D ^ (-2 : ℤ)) * dirichletEnergy H g := by ring
        _ ≤ (1 / 4 : ℝ) * dirichletEnergy H g :=
            mul_le_mul_of_nonneg_right hp0D2_4 (dirichletEnergy_nonneg H g)
    rw [abs_le] at h1 hdiff_le
    constructor <;> linarith only [h1, hdiff_le, dirichletEnergy_nonneg H g]
  have hRg_after : ∀ g ∈ L_sub,
      degreeNormSq H (sampleResidual H p (fun x => if x ∈ S then 1 else 0) g) ≤
        C_R * D⁻¹ * dirichletEnergy H g := by
    intro g hg
    let X₀_ind : V → ℝ := fun x => if ω₀ x then 1 else 0
    let X₁_ind : V → ℝ := fun x => if x ∈ S then 1 else 0
    have htri :
        degreeNormSq H (sampleResidual H p X₁_ind g) ≤
          2 * degreeNormSq H (sampleResidual H p X₀_ind g) +
          2 * ∑ x : V, (H.degree x : ℝ) *
            (sampleResidual H p X₁_ind g x - sampleResidual H p X₀_ind g x) ^ 2 := by
      unfold degreeNormSq
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      set a := sampleResidual H p X₀_ind g x
      set b := sampleResidual H p X₁_ind g x
      have hsq : b ^ 2 ≤ 2 * a ^ 2 + 2 * (b - a) ^ 2 := by nlinarith only [sq_nonneg (a - (b - a))]
      have hd : (0 : ℝ) ≤ (H.degree x : ℝ) := Nat.cast_nonneg _
      nlinarith only [hsq, hd]
    have hdelta := redraw_residual_energy_transfer H p X₀_ind X₁_ind g B p₀ hp₀
      (fun y => (hp_bounds y).1)
      (fun y => by dsimp only [X₀_ind]; split_ifs <;> norm_num)
      (fun y => by dsimp only [X₁_ind]; split_ifs <;> norm_num)
      (fun y hy => by simp [X₀_ind, X₁_ind, S, hagree_B y hy])
    have hB_eq : ∑ y ∈ B, localEnergy H g y = ∑ y ∈ B, localDirichlet H y g := rfl
    rw [hB_eq] at hdelta
    have h2_le := hgood2 g hg
    have hB_le := hgood3 g hg
    have hterm2 : 2 * (p₀⁻¹ ^ 2 * D ^ (-2 : ℤ)) ≤ (2 / p₀) * D⁻¹ := by
      have h1 : 1 ≤ p₀ * D := by
        have h := mul_le_mul_of_nonneg_left hD_4p0 (le_of_lt hp₀)
        rw [mul_div_cancel₀ _ (ne_of_gt hp₀)] at h
        linarith only [h]
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow]
      have hrew : 2 * ((p₀ ^ 2)⁻¹ * (D ^ 2)⁻¹) = (2 / p₀) * D⁻¹ * (p₀ * D)⁻¹ := by
        field_simp [ne_of_gt hp₀, ne_of_gt hD_pos]
      rw [hrew]
      have hinv1 : (p₀ * D)⁻¹ ≤ 1 := (inv_le_one₀ (mul_pos hp₀ hD_pos)).mpr h1
      calc (2 / p₀) * D⁻¹ * (p₀ * D)⁻¹ ≤ (2 / p₀) * D⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hinv1 (by positivity)
        _ = (2 / p₀) * D⁻¹ := mul_one _
    have hdelta_E :
        2 * ∑ x : V, (H.degree x : ℝ) *
            (sampleResidual H p X₁_ind g x - sampleResidual H p X₀_ind g x) ^ 2 ≤
          (2 / p₀) * D⁻¹ * dirichletEnergy H g := by
      calc _ ≤ 2 * (p₀⁻¹ ^ 2 * (D ^ (-2 : ℤ) * dirichletEnergy H g)) :=
            mul_le_mul_of_nonneg_left (hdelta.trans (mul_le_mul_of_nonneg_left hB_le (sq_nonneg _)))
              (by norm_num)
        _ = (2 * (p₀⁻¹ ^ 2 * D ^ (-2 : ℤ))) * dirichletEnergy H g := by ring
        _ ≤ (2 / p₀) * D⁻¹ * dirichletEnergy H g :=
            mul_le_mul_of_nonneg_right hterm2 (dirichletEnergy_nonneg H g)
    have hCR_eq :
        2 * (3 / (c_deg * p₀ * D)) * dirichletEnergy H g + (2 / p₀) * D⁻¹ * dirichletEnergy H g =
          C_R * D⁻¹ * dirichletEnergy H g := by
      dsimp only [C_R]
      field_simp [ne_of_gt hc_deg, ne_of_gt hp₀, ne_of_gt hD_pos]
      ring
    linarith only [htri, h2_le, hdelta_E, hCR_eq]
  -- Assemble all four conclusions of Spec.Prop_Lemma41!
  refine ⟨S, ?_, hnbd_ok, ?_, ?_⟩
  · obtain ⟨x₀⟩ := ‹Nonempty V›
    have h := (abs_le.mp (hnbd_ok x₀)).1
    have hd_pos : (0 : ℝ) < (H.degree x₀ : ℝ) := Nat.cast_pos.mpr (hpos_deg x₀)
    have hsum_pos : 0 < ∑ y ∈ H.neighborFinset x₀ ∩ S, (1 : ℝ) / p y := by
      nlinarith only [h, hd_pos, hδ_quarter]
    have hne : (H.neighborFinset x₀ ∩ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum_pos
      linarith only [hsum_pos]
    rcases hne with ⟨y, hy⟩
    exact ⟨y, (Finset.mem_inter.mp hy).2⟩
  · intro fS
    let fV : V → ℝ := fun x => if hx : x ∈ S then fS ⟨x, hx⟩ else 0
    obtain ⟨g, hgL, hw_orth⟩ :=
      spectralSubspace_proj_on_S H L_sub S p (fun x => lt_of_lt_of_le hp₀ (hp_bounds x).1) fV
    let hV : V → ℝ := fun x => if x ∈ S then fV x - g x else 0
    have hL_inv : ∀ u ∈ L_sub, s4RwOp H u ∈ L_sub := fun u hu => by
      rw [s4RwOp_eq_rwOp]; exact spectralSubspace_rwOp_mem H ν hu
    have hα_ge : α₀ ≤ 1 - δ - ν / p₀ := by dsimp only [α₀]; linarith only [hδ_quarter]
    have hα_pos : 0 < 1 - δ - ν / p₀ := by linarith only [hα_ge, hα₀]
    have hsmall : 4 * C_R / (p₀ * D) ≤ (1 - δ - ν / p₀) / 2 := by
      have h1 : 4 * C_R / (p₀ * D) ≤ α₀ / 2 := by
        rw [div_le_iff₀ (mul_pos hp₀ hD_pos)]
        have hα0_pos : 0 < α₀ := by linarith only [hα₀]
        have hmul := mul_le_mul_of_nonneg_left hD_CR (mul_pos hp₀ hα0_pos).le
        have hcancel : p₀ * α₀ * (8 * C_R / (p₀ * α₀)) = 8 * C_R :=
          mul_div_cancel₀ _ (ne_of_gt (mul_pos hp₀ hα0_pos))
        linarith only [hmul, hcancel]
      linarith only [h1, hα_ge]
    have hdeg_lo : ∀ x ∈ S, (1 - δ) * (H.degree x : ℝ) ≤ ∑ y ∈ H.neighborFinset x ∩ S, (p y)⁻¹ := by
      intro x _; have h := (abs_le.mp (hnbd_ok x)).1; simp_rw [one_div] at h; linarith only [h]
    have hdeg_hi : ∀ x ∈ S, ∑ y ∈ H.neighborFinset x ∩ S, (p y)⁻¹ ≤ (1 + δ) * (H.degree x : ℝ) := by
      intro x _; have h := (abs_le.mp (hnbd_ok x)).2; simp_rw [one_div] at h; linarith only [h]
    have hgap :
        s4DegInner H (fun x => hV x / p x) (s4RwOp H (fun x => hV x / p x)) ≤
          ν * degreeNormSq H (fun x => hV x / p x) := by
      rw [s4DegInner_eq_degInner, s4RwOp_eq_rwOp, degreeNormSq_eq_degNormSq]
      exact (spectralSubspace_preimage_and_gap H hpos_deg hν0).2 (fun x => hV x / p x) hw_orth
    have hP_g : ∑ x : V, (H.degree x : ℝ) * (g x - degMean H g) ^ 2 ≤
        C_P * T ^ 2 * totalEnergy H g := by
      rw [totalEnergy_eq_dirichletEnergy, ← degNormSq_eq_sum_sq]
      exact (conditionP_iff_degMean H C_P T).mp hP g
    have hrec := (spectral_projection_recovers_P H hpos_deg L_sub hL_inv S p p₀ δ ν C_R D C_P T
      hp₀ hp_bounds (le_of_lt hδ0) (le_of_lt hν0) hα_pos hD_pos hsmall hdeg_lo hdeg_hi
      fV g hV hgL (fun x hx => by simp [hV, hx]) (fun x hx => by simp [hV, hx])
      (fun u hu => by rw [s4DegInner_eq_degInner]; exact hw_orth u hu)
      hgap (hFg_after g hgL).1 (hRg_after g hgL) (degMean H g) hP_g hCPT_ge1).2
    refine ⟨degMean H g, ?_⟩
    have hfS_eq : (fun x : S => fS x - degMean H g) = (fun x : S => fV x.1 - degMean H g) := by
      ext x; simp [fV, x.2]
    have hfS_eq' : fS = (fun x : S => fV x.1) := by ext x; simp [fV, x.2]
    rw [hfS_eq, induced_degNormSq_eq H S fV (degMean H g), hfS_eq', ← inducedEnergy_eq_dirichletEnergy]
    have hc0_eq : min (1 / 4 : ℝ) ((1 - δ - ν / p₀) / 2) = 1 / 4 :=
      min_eq_left (by linarith only [hα_ge, hα₀])
    rw [hc0_eq] at hrec
    have hconst_le :
        (2 * (1 + δ) / (p₀ ^ 2 * (1 / 4 : ℝ))) * (C_P * T ^ 2) ≤ C_P' * T ^ 2 := by
      dsimp only [C_P']
      have h1 : 2 * (1 + δ) / (p₀ ^ 2 * (1 / 4 : ℝ)) ≤ 16 / p₀ ^ 2 := by
        have hrew : 2 * (1 + δ) / (p₀ ^ 2 * (1 / 4 : ℝ)) = 8 * (1 + δ) / p₀ ^ 2 := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith only [hδ1]) (sq_nonneg p₀)
      calc (2 * (1 + δ) / (p₀ ^ 2 * (1 / 4 : ℝ))) * (C_P * T ^ 2)
          ≤ (16 / p₀ ^ 2) * (C_P * T ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (16 / p₀ ^ 2) * C_P * T ^ 2 := by ring
    have hind_nn : 0 ≤ inducedEnergy H S fV := by
      rw [inducedEnergy_eq_dirichletEnergy]; exact dirichletEnergy_nonneg _ _
    exact hrec.trans (mul_le_mul_of_nonneg_right hconst_le hind_nn)
  · intro θ hθ
    have hθ_ge : p₀ ≤ θ := by
      obtain ⟨x₀⟩ := ‹Nonempty V›
      rw [← hθ x₀]; exact (hp_bounds x₀).1
    have hθ_pos : 0 < θ := lt_of_lt_of_le hp₀ hθ_ge
    refine ⟨?_, ?_, ?_⟩
    · intro A hAex
      have hArows : A ∈ rows := by
        have hex : ∃ θ' : ℝ, ∀ x : V, p x = θ' := ⟨θ, hθ⟩
        simp only [rows, hex, ↓reduceIte]
        exact Finset.mem_union_right _ hAex
      have h := hrows_ok A hArows
      rw [hrow_sum_eq] at h
      have hsum_θ : ∑ y ∈ A ∩ S, (1 : ℝ) / p y = ∑ _y ∈ A ∩ S, (1 : ℝ) / θ :=
        Finset.sum_congr rfl fun y _ => by rw [hθ y]
      rw [hsum_θ] at h
      exact h
    · intro g hg
      have hS_sub : S ⊆ S₀ ∪ B := by
        intro x hx
        by_cases hxB : x ∈ B
        · exact Finset.mem_union_right _ hxB
        · exact Finset.mem_union_left _ ((hS_agree x hxB).mp hx)
      have hsum_split :
          ∑ x ∈ S, localDirichlet H x g ≤
            (∑ x ∈ S₀, localDirichlet H x g) + ∑ x ∈ B, localDirichlet H x g := by
        calc ∑ x ∈ S, localDirichlet H x g
            ≤ ∑ x ∈ S₀ ∪ B, localDirichlet H x g :=
              Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun x _ _ => localDirichlet_nonneg H x g
          _ ≤ (∑ x ∈ S₀, localDirichlet H x g) + ∑ x ∈ B, localDirichlet H x g := by
              have hu := Finset.sum_union_inter (s₁ := S₀) (s₂ := B) (f := fun x => localDirichlet H x g)
              have hi : 0 ≤ ∑ x ∈ S₀ ∩ B, localDirichlet H x g :=
                Finset.sum_nonneg fun x _ => localDirichlet_nonneg H x g
              linarith only [hu, hi]
      have h4 := hgood4 g hg
      have hmean_θ : ∑ x : V, p x * localDirichlet H x g = 2 * θ * dirichletEnergy H g := by
        simp_rw [hθ, ← Finset.mul_sum]; unfold dirichletEnergy; ring
      rw [hmean_θ] at h4
      have hB := hgood3 g hg
      have hD2_le : D ^ (-2 : ℤ) ≤ θ := by
        have h1 : D ^ (-2 : ℤ) ≤ p₀ := by
          have hp01 : p₀ ^ 2 ≤ p₀ := by nlinarith only [hp₀, hp₀_le]
          have h2 : p₀⁻¹ ^ 2 * D ^ (-2 : ℤ) ≤ 1 := by linarith only [hp0D2_4]
          have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg p₀)
          have hcancel : p₀ ^ 2 * (p₀⁻¹ ^ 2 * D ^ (-2 : ℤ)) = D ^ (-2 : ℤ) := by
            field_simp [ne_of_gt hp₀]
          linarith only [h3, hcancel, hp01]
        linarith only [h1, hθ_ge]
      have hBE : D ^ (-2 : ℤ) * dirichletEnergy H g ≤ θ * dirichletEnergy H g :=
        mul_le_mul_of_nonneg_right hD2_le (dirichletEnergy_nonneg H g)
      have hp0E : p₀ * dirichletEnergy H g ≤ θ * dirichletEnergy H g :=
        mul_le_mul_of_nonneg_right hθ_ge (dirichletEnergy_nonneg H g)
      linarith only [hsum_split, h4, hB, hBE, hp0E]
    · intro g hg
      rw [← inducedEnergy_eq_dirichletEnergy H S g]
      have hEq_θ : inducedEnergy H S g = θ ^ 2 * sampleEnergy H p S g := by
        unfold inducedEnergy sampleEnergy
        have hrew :
            ∑ x : V, ∑ y ∈ H.neighborFinset x,
                ((if x ∈ S then (1 : ℝ) else 0) * (if y ∈ S then (1 : ℝ) else 0) / (p x * p y)) *
                  (g x - g y) ^ 2 =
            (θ ^ 2)⁻¹ * ∑ x ∈ S, ∑ y ∈ H.neighborFinset x ∩ S, (g x - g y) ^ 2 := by
          have h1 : ∀ x : V,
              ∑ y ∈ H.neighborFinset x,
                  ((if x ∈ S then (1 : ℝ) else 0) * (if y ∈ S then (1 : ℝ) else 0) / (p x * p y)) *
                    (g x - g y) ^ 2 =
              if x ∈ S then (θ ^ 2)⁻¹ * ∑ y ∈ H.neighborFinset x ∩ S, (g x - g y) ^ 2 else 0 := by
            intro x
            by_cases hx : x ∈ S
            · simp only [hx, ↓reduceIte, Finset.mul_sum]
              have h2 : ∀ y ∈ H.neighborFinset x,
                  (1 * (if y ∈ S then (1 : ℝ) else 0) / (p x * p y)) * (g x - g y) ^ 2 =
                    if y ∈ S then (θ ^ 2)⁻¹ * (g x - g y) ^ 2 else 0 := by
                intro y _
                by_cases hy : y ∈ S
                · simp only [hy, ↓reduceIte, hθ x, hθ y]
                  field_simp [ne_of_gt hθ_pos]
                · simp [hy]
              rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext y; simp
            · simp [hx]
          simp_rw [h1, ← Finset.sum_filter, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x; simp
        rw [hrew]
        field_simp [ne_of_gt hθ_pos]
      rw [hEq_θ]
      calc θ ^ 2 * sampleEnergy H p S g
          ≤ θ ^ 2 * (2 * dirichletEnergy H g) :=
            mul_le_mul_of_nonneg_left (hFg_after g hg).2 (sq_nonneg θ)
        _ = 2 * θ ^ 2 * dirichletEnergy H g := by ring

end Conjectures.Erdos.P585
