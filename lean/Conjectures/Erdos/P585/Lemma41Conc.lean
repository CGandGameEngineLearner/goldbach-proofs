import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.Sec4Sampling
import Conjectures.Erdos.P585.Conc43
import Conjectures.Erdos.P585.Lemma41Aux

/-!
# Concentration Families for Section 4 Lemma 4.1 (`2612.05410v1`, p. 6)

This module instantiates `Conc43.concentration_on_L_43_of_conditionP` for the four
random quadratic-form families used in Lemma 4.1:
1. `lemma41_conc_sampleEnergy`: sampled Dirichlet energy `F(g)`,
2. `lemma41_conc_residual`: degree-weighted residual `∑_x d_x R_x(g)^2`,
3. `lemma41_conc_eligible`: eligible redraw energy `∑_{x ∈ B} E_x(g)`,
4. `lemma41_conc_vertexLocal`: sampled vertex energy `∑_x X_x E_x(g)`,
together with the elementary Bernstein tail, `D`-threshold, and redraw perturbation helpers.
-/

open scoped BigOperators
open Conjectures.Erdos.P585.Spec
open Conjectures.Erdos.P585.Lemma41

namespace Conjectures.Erdos.P585.Lemma41

/-! ## Section 1: Product-Space Disjoint-Support Independence and Tail Helpers -/

/-- Random objects on a product space `FinProbSpace.pi Q` with pairwise disjoint coordinate
supports are mutually independent in the joint-probability sense required by `Conc43`. -/
lemma pi_disjoint_supp_hindep {V ι α : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    [DecidableEq α]
    (Q : V → FinProbSpace Bool) (X : ι → (V → Bool) → α) (supp : ι → Finset V)
    (hsupp : ∀ j ω₁ ω₂, (∀ x ∈ supp j, ω₁ x = ω₂ x) → X j ω₁ = X j ω₂)
    (S : Finset ι)
    (hdisj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Disjoint (supp j₁) (supp j₂))
    (v : S → α) :
    (Finset.univ.filter (fun ω : V → Bool => ∀ j : S, X j.1 ω = v j)).sum (FinProbSpace.pi Q).w =
      ∏ j : S, (Finset.univ.filter (fun ω : V → Bool => X j.1 ω = v j)).sum (FinProbSpace.pi Q).w := by
  let v0 : ι → α := fun j => if h : j ∈ S then v ⟨j, h⟩ else X j (fun _ => false)
  have hv_eq : ∀ j : S, v j = v0 j.1 := fun j => by simp [v0, j.2]
  have hmain : ∀ T : Finset ι,
      (∀ j₁ ∈ T, ∀ j₂ ∈ T, j₁ ≠ j₂ → Disjoint (supp j₁) (supp j₂)) →
      (FinProbSpace.pi Q).prob (Finset.univ.filter (fun ω : V → Bool => ∀ j ∈ T, X j ω = v0 j)) =
        ∏ j ∈ T, (FinProbSpace.pi Q).prob (Finset.univ.filter (fun ω : V → Bool => X j ω = v0 j)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp [FinProbSpace.prob_univ]
    | @insert a T haT ih =>
      intro hdisjT
      let Ea : Finset (V → Bool) := Finset.univ.filter (fun ω => X a ω = v0 a)
      let FT : Finset (V → Bool) := Finset.univ.filter (fun ω => ∀ j ∈ T, X j ω = v0 j)
      have hinter :
          Finset.univ.filter (fun ω : V → Bool => ∀ j ∈ insert a T, X j ω = v0 j) = Ea ∩ FT := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_insert, forall_eq_or_imp, Ea, FT]
      have hdisj_aT : Disjoint (supp a) (T.biUnion supp) := by
        rw [Finset.disjoint_biUnion_right]
        intro j hjT
        exact hdisjT a (Finset.mem_insert_self a T) j (Finset.mem_insert_of_mem hjT)
          (fun heq => haT (heq ▸ hjT))
      have hEa : ∀ ω₁ ω₂, (∀ x ∈ supp a, ω₁ x = ω₂ x) → (ω₁ ∈ Ea ↔ ω₂ ∈ Ea) := by
        intro ω₁ ω₂ hag
        simp [Ea, hsupp a ω₁ ω₂ hag]
      have hFT : ∀ ω₁ ω₂, (∀ x ∈ T.biUnion supp, ω₁ x = ω₂ x) → (ω₁ ∈ FT ↔ ω₂ ∈ FT) := by
        intro ω₁ ω₂ hag
        have heq : ∀ j ∈ T, X j ω₁ = X j ω₂ := fun j hjT =>
          hsupp j ω₁ ω₂ (fun x hx => hag x (Finset.mem_biUnion.mpr ⟨j, hjT, hx⟩))
        simp only [FT, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h j hj => (heq j hj).symm.trans (h j hj),
          fun h j hj => (heq j hj).trans (h j hj)⟩
      rw [hinter, FinProbSpace.pi_prob_inter_of_disjoint_support Q hdisj_aT hEa hFT,
        Finset.prod_insert haT]
      congr 1
      exact ih (fun j₁ hj₁ j₂ hj₂ hne =>
        hdisjT j₁ (Finset.mem_insert_of_mem hj₁) j₂ (Finset.mem_insert_of_mem hj₂) hne)
  have h1 := hmain S hdisj
  have hL :
      (Finset.univ.filter (fun ω : V → Bool => ∀ j : S, X j.1 ω = v j)) =
        (Finset.univ.filter (fun ω : V → Bool => ∀ j ∈ S, X j ω = v0 j)) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall]
    exact ⟨fun h j hj => (h j hj).trans (hv_eq ⟨j, hj⟩),
      fun h j hj => (h j hj).trans (hv_eq ⟨j, hj⟩).symm⟩
  have hR :
      (∏ j : S, (Finset.univ.filter (fun ω : V → Bool => X j.1 ω = v j)).sum (FinProbSpace.pi Q).w) =
        ∏ j ∈ S, (FinProbSpace.pi Q).prob (Finset.univ.filter (fun ω : V → Bool => X j ω = v0 j)) := by
    rw [← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [FinProbSpace.prob, hv_eq j]
  change (FinProbSpace.pi Q).prob _ = _
  rw [hL, hR]
  exact h1

/-- Explicit threshold function for `bernstein_tail_le_eighth`. -/
noncomputable def bernsteinThresh (C_cls : ℕ) (M₀ C_mean ε : ℝ) : ℝ :=
  1 + (16 * (C_cls : ℝ) + 1) * (2 * M₀ * (C_mean + (ε / (C_cls : ℝ)) / 3)) /
    (ε / (C_cls : ℝ)) ^ 2

/-- Elementary tail bound for Equation `(4.3)`: once `T ≥ bernsteinThresh C_cls M₀ C_mean ε`,
the Matrix Bernstein bound with `M = M₀ * T⁻⁴` is `≤ 1 / 8`. -/
lemma bernstein_tail_le_eighth
    {N C_cls : ℕ} {T M₀ C_mean ε : ℝ}
    (hC_pos : 0 < C_cls) (hM₀ : 0 < M₀) (hC_mean : 0 ≤ C_mean) (hε : 0 < ε)
    (hT2 : 2 ≤ T) (hN : (N : ℝ) ≤ Real.exp T)
    (hT_large : bernsteinThresh C_cls M₀ C_mean ε ≤ T) :
    let M := M₀ * T ^ (-4 : ℤ)
    2 * (C_cls : ℝ) * (N : ℝ) *
      Real.exp (- (ε / (C_cls : ℝ)) ^ 2 / (2 * (M * C_mean + M * (ε / (C_cls : ℝ)) / 3))) ≤
      1 / 8 := by
  intro M
  have hT_pos : 0 < T := by linarith
  have hC_r : (0 : ℝ) < (C_cls : ℝ) := Nat.cast_pos.mpr hC_pos
  set t := ε / (C_cls : ℝ)
  have ht_pos : 0 < t := div_pos hε hC_r
  set Bv := 2 * M₀ * (C_mean + t / 3)
  have hBv_pos : 0 < Bv := by positivity
  have hM_eq : M = M₀ / T ^ 4 := by
    dsimp only [M]
    rw [zpow_neg, div_eq_mul_inv]
    rfl
  have hexp_eq :
      - t ^ 2 / (2 * (M * C_mean + M * t / 3)) = - (t ^ 2 / Bv) * T ^ 4 := by
    rw [hM_eq]
    dsimp only [Bv]
    have hT4 : T ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hT_pos)
    field_simp [hT4, ne_of_gt hBv_pos]
  rw [hexp_eq]
  have hκ_pos : 0 < t ^ 2 / Bv := div_pos (sq_pos_of_pos ht_pos) hBv_pos
  have hT_bound : (16 * (C_cls : ℝ) + 1) ≤ (t ^ 2 / Bv) * T := by
    have h1 : (16 * (C_cls : ℝ) + 1) * Bv / t ^ 2 ≤ T := by
      unfold bernsteinThresh at hT_large
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hκ_pos)
    have hcancel : (t ^ 2 / Bv) * ((16 * (C_cls : ℝ) + 1) * Bv / t ^ 2) = 16 * (C_cls : ℝ) + 1 := by
      field_simp [ne_of_gt (sq_pos_of_pos ht_pos), ne_of_gt hBv_pos]
    linarith
  have harg : 16 * (C_cls : ℝ) ≤ (t ^ 2 / Bv) * T ^ 4 - T := by
    have hT1 : 1 ≤ T := by linarith
    have hT2_le : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
    have h1 : (16 * (C_cls : ℝ) + 1) * T ≤ (t ^ 2 / Bv) * T ^ 2 := by
      calc (16 * (C_cls : ℝ) + 1) * T
          ≤ ((t ^ 2 / Bv) * T) * T := mul_le_mul_of_nonneg_right hT_bound (le_of_lt hT_pos)
        _ = (t ^ 2 / Bv) * T ^ 2 := by ring
    have h2 : (t ^ 2 / Bv) * T ^ 2 ≤ (t ^ 2 / Bv) * T ^ 4 :=
      mul_le_mul_of_nonneg_left hT2_le (le_of_lt hκ_pos)
    nlinarith
  have hexp_ge : 16 * (C_cls : ℝ) ≤ Real.exp ((t ^ 2 / Bv) * T ^ 4 - T) := by
    have h := Real.add_one_le_exp ((t ^ 2 / Bv) * T ^ 4 - T)
    linarith
  have hprod :
      2 * (C_cls : ℝ) * (N : ℝ) * Real.exp (- (t ^ 2 / Bv) * T ^ 4) ≤
        2 * (C_cls : ℝ) * Real.exp (T - (t ^ 2 / Bv) * T ^ 4) := by
    calc 2 * (C_cls : ℝ) * (N : ℝ) * Real.exp (- (t ^ 2 / Bv) * T ^ 4)
        ≤ 2 * (C_cls : ℝ) * Real.exp T * Real.exp (- (t ^ 2 / Bv) * T ^ 4) := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          exact mul_le_mul_of_nonneg_left hN (by positivity)
      _ = 2 * (C_cls : ℝ) * (Real.exp T * Real.exp (- (t ^ 2 / Bv) * T ^ 4)) := by ring
      _ = 2 * (C_cls : ℝ) * Real.exp (T - (t ^ 2 / Bv) * T ^ 4) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hinv_exp : Real.exp (T - (t ^ 2 / Bv) * T ^ 4) ≤ (16 * (C_cls : ℝ))⁻¹ := by
    have hneg : T - (t ^ 2 / Bv) * T ^ 4 = - ((t ^ 2 / Bv) * T ^ 4 - T) := by ring
    rw [hneg, Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp_ge
  calc 2 * (C_cls : ℝ) * (N : ℝ) * Real.exp (- (t ^ 2 / Bv) * T ^ 4)
      ≤ 2 * (C_cls : ℝ) * Real.exp (T - (t ^ 2 / Bv) * T ^ 4) := hprod
    _ ≤ 2 * (C_cls : ℝ) * (16 * (C_cls : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_exp (by positivity)
    _ = 1 / 8 := by field_simp [ne_of_gt hC_r]; ring

/-- Elementary threshold `D₁` yielding BOTH the eligible-redraw union bound `≤ D⁻³`
and the symmetric LLL condition for all `D ≥ D₁`. -/
lemma exp_tail_for_D (p₀ c_min C_max K_max : ℝ)
    (hp₀ : 0 < p₀) (hc : 0 < c_min) (hC : 0 < C_max) (hK : 0 < K_max) :
    ∃ D₁ : ℝ, 16 ≤ D₁ ∧
      ∀ D : ℝ, D₁ ≤ D →
        let δ := D ^ (-(1 / 16 : ℝ))
        let M := Nat.ceil (40 / δ)
        let M_row := Nat.floor (C_max * D)
        let M_inc := Nat.floor (K_max * D)
        δ ≤ 1 / 4 ∧
        2 * (M_inc : ℝ) * ((1 + M_inc * M_row : ℕ) : ℝ) ^ M *
          Real.exp (- p₀ ^ 2 * δ ^ 2 * (c_min * D) / 8) ≤ D ^ (-3 : ℤ) ∧
        Real.exp 1 * (2 * Real.exp (- p₀ ^ 2 * δ ^ 2 * (c_min * D) / 2)) *
          (((M_row * M_inc : ℕ) : ℝ) + 1) ≤ 1 := by
  let a : ℝ := p₀ ^ 2 * c_min / 8
  have ha : 0 < a := by positivity
  let Q : ℝ := 1 + K_max * C_max + K_max
  have hQ1 : 1 ≤ Q := by dsimp only [Q]; nlinarith
  let x₀ : ℝ := max 4 ((2 * Q + 64 + 41 * Q + 1312 + 20) / a + 1)
  have hx₀4 : 4 ≤ x₀ := le_max_left _ _
  refine ⟨x₀ ^ (16 : ℕ), ?_, ?_⟩
  · have h4 : (4 : ℝ) ^ (16 : ℕ) ≤ x₀ ^ (16 : ℕ) := pow_le_pow_left₀ (by norm_num) hx₀4 16
    have h16 : (16 : ℝ) ≤ (4 : ℝ) ^ (16 : ℕ) := by norm_num
    linarith
  · intro D hD δ M M_row M_inc
    have hD_pos : 0 < D := by
      have h4 : (0 : ℝ) < x₀ ^ (16 : ℕ) := pow_pos (by linarith) 16
      linarith
    set x : ℝ := D ^ ((1 : ℝ) / 16)
    have hx_ge : x₀ ≤ x := by
      have h1 : (x₀ ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) ≤ D ^ ((1 : ℝ) / 16) :=
        Real.rpow_le_rpow (pow_nonneg (by linarith) 16) hD (by norm_num)
      have h2 : (x₀ ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) = x₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      linarith
    have hx4 : 4 ≤ x := le_trans hx₀4 hx_ge
    have hx_pos : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hD_eq : D = x ^ (16 : ℕ) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hD_pos)]
      norm_num
    have hδ_eq : δ = x⁻¹ := by
      dsimp only [δ, x]
      rw [← Real.rpow_neg (le_of_lt hD_pos)]
    have hδ_le : δ ≤ 1 / 4 := by
      rw [hδ_eq]
      calc x⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hx4
        _ = 1 / 4 := by norm_num
    have hδ2D : δ ^ 2 * D = x ^ (14 : ℕ) := by
      rw [hδ_eq, hD_eq, show (16 : ℕ) = 2 + 14 from rfl, pow_add, inv_pow, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hx_pos)), one_mul]
    have hM_le : (M : ℝ) ≤ 41 * x := by
      have h40 : 40 / δ = 40 * x := by rw [hδ_eq, div_inv_eq_mul]
      have hceil : (M : ℝ) < 40 * x + 1 := by
        dsimp only [M]
        rw [h40]
        exact Nat.ceil_lt_add_one (by positivity)
      linarith
    have hMinc_le : (M_inc : ℝ) ≤ Q * x ^ (16 : ℕ) := by
      have h1 : (M_inc : ℝ) ≤ K_max * D := Nat.floor_le (by positivity)
      rw [hD_eq] at h1
      have hKQ : K_max ≤ Q := by dsimp only [Q]; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hKQ (pow_nonneg (le_of_lt hx_pos) 16))
    have hbase_le : ((1 + M_inc * M_row : ℕ) : ℝ) ≤ Q * x ^ (32 : ℕ) := by
      have h1 : (M_inc : ℝ) ≤ K_max * D := Nat.floor_le (by positivity)
      have h2 : (M_row : ℝ) ≤ C_max * D := Nat.floor_le (by positivity)
      have hmul : (M_inc : ℝ) * (M_row : ℝ) ≤ (K_max * C_max) * D ^ 2 := by
        calc (M_inc : ℝ) * (M_row : ℝ)
            ≤ (K_max * D) * (C_max * D) := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
          _ = (K_max * C_max) * D ^ 2 := by ring
      have hD2 : D ^ 2 = x ^ (32 : ℕ) := by rw [hD_eq, ← pow_mul]
      have hx32 : 1 ≤ x ^ (32 : ℕ) := one_le_pow₀ hx1
      push_cast
      rw [hD2] at hmul
      dsimp only [Q]
      nlinarith only [hmul, hx32, hK, hC]
    have hdom : 2 * (Q * x ^ (16 : ℕ)) * (Q * x ^ (32 : ℕ)) ^ M * x ^ (48 : ℕ) ≤
        Real.exp (a * x ^ (14 : ℕ)) := by
      have hx16_pos : 0 < x ^ (16 : ℕ) := pow_pos hx_pos 16
      have hx32_pos : 0 < x ^ (32 : ℕ) := pow_pos hx_pos 32
      have hx48_pos : 0 < x ^ (48 : ℕ) := pow_pos hx_pos 48
      have hQ_pos : 0 < Q := by linarith
      have hQx32_pos : 0 < Q * x ^ (32 : ℕ) := mul_pos hQ_pos hx32_pos
      have hposL : 0 < 2 * (Q * x ^ (16 : ℕ)) * (Q * x ^ (32 : ℕ)) ^ M * x ^ (48 : ℕ) :=
        mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos hQ_pos hx16_pos))
          (pow_pos hQx32_pos M)) hx48_pos
      rw [← Real.log_le_iff_le_exp hposL]
      have hlog_le : ∀ t : ℝ, 0 < t → Real.log t ≤ t := fun t ht =>
        (Real.log_le_sub_one_of_pos ht).trans (by linarith)
      have hrew :
          2 * (Q * x ^ (16 : ℕ)) * (Q * x ^ (32 : ℕ)) ^ M * x ^ (48 : ℕ) =
            ((2 * Q) * (x ^ (16 : ℕ) * x ^ (48 : ℕ))) * (Q * x ^ (32 : ℕ)) ^ M := by ring
      rw [hrew, Real.log_mul (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hQ_pos))
          (mul_ne_zero (ne_of_gt hx16_pos) (ne_of_gt hx48_pos))) (ne_of_gt (pow_pos hQx32_pos M)),
        Real.log_mul (mul_ne_zero (by norm_num) (ne_of_gt hQ_pos))
          (mul_ne_zero (ne_of_gt hx16_pos) (ne_of_gt hx48_pos)),
        Real.log_mul (ne_of_gt hx16_pos) (ne_of_gt hx48_pos),
        Real.log_pow, Real.log_pow, Real.log_pow]
      have hlog_Qx : Real.log (Q * x ^ (32 : ℕ)) = Real.log Q + (32 : ℕ) * Real.log x := by
        rw [Real.log_mul (ne_of_gt hQ_pos) (ne_of_gt hx32_pos), Real.log_pow]
      rw [hlog_Qx]
      have hl2Q : Real.log (2 * Q) ≤ 2 * Q := hlog_le (2 * Q) (by linarith)
      have hlQ : Real.log Q ≤ Q := hlog_le Q hQ_pos
      have hlx : Real.log x ≤ x := hlog_le x hx_pos
      have hlog_Q_x : Real.log Q + (32 : ℕ) * Real.log x ≤ Q + 32 * x := by
        push_cast
        linarith
      have hlog_nn : 0 ≤ Real.log Q + (32 : ℕ) * Real.log x := by
        have h1 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
        have h2 : 0 ≤ Real.log x := Real.log_nonneg hx1
        positivity
      have hM_prod :
          (M : ℝ) * (Real.log Q + (32 : ℕ) * Real.log x) ≤ (41 * x) * (Q + 32 * x) :=
        mul_le_mul hM_le hlog_Q_x hlog_nn (by positivity)
      have hax12 : 2 * Q + 64 + 41 * Q + 1312 + 20 ≤ a * x ^ (12 : ℕ) := by
        have hx_le_12 : x ≤ x ^ (12 : ℕ) := by
          have h := pow_le_pow_right₀ hx1 (by norm_num : 1 ≤ 12)
          simpa using h
        have hx0_bound : (2 * Q + 64 + 41 * Q + 1312 + 20) / a ≤ x := by
          have h1 : (2 * Q + 64 + 41 * Q + 1312 + 20) / a + 1 ≤ x₀ := le_max_right _ _
          linarith
        have hmul := mul_le_mul_of_nonneg_left (hx0_bound.trans hx_le_12) (le_of_lt ha)
        have hcancel : a * ((2 * Q + 64 + 41 * Q + 1312 + 20) / a) =
            2 * Q + 64 + 41 * Q + 1312 + 20 := mul_div_cancel₀ _ (ne_of_gt ha)
        linarith
      have hx14 : a * x ^ (14 : ℕ) = (a * x ^ (12 : ℕ)) * x ^ 2 := by
        rw [mul_assoc, ← pow_add]
      have hpoly :
          2 * Q + 64 * x + (41 * x) * (Q + 32 * x) ≤
            (2 * Q + 64 + 41 * Q + 1312) * x ^ 2 := by
        have hx2 : 1 ≤ x ^ 2 := by nlinarith only [hx1]
        have hxx2 : x ≤ x ^ 2 := by nlinarith only [hx1]
        nlinarith only [hx2, hxx2, hQ1]
      have h64 : ((16 : ℕ) : ℝ) * Real.log x + ((48 : ℕ) : ℝ) * Real.log x ≤ 64 * x := by
        push_cast; linarith only [hlx]
      have hfinal : (2 * Q + 64 + 41 * Q + 1312) * x ^ 2 ≤ a * x ^ (14 : ℕ) := by
        rw [hx14]
        exact mul_le_mul_of_nonneg_right (by linarith only [hax12]) (sq_nonneg x)
      linarith only [hl2Q, h64, hM_prod, hpoly, hfinal]
    refine ⟨hδ_le, ?_, ?_⟩
    · have hexp_eq : - p₀ ^ 2 * δ ^ 2 * (c_min * D) / 8 = - (a * x ^ (14 : ℕ)) := by
        have hrew : - p₀ ^ 2 * δ ^ 2 * (c_min * D) / 8 = - (p₀ ^ 2 * c_min / 8) * (δ ^ 2 * D) := by
          ring
        rw [hrew, hδ2D]
        dsimp only [a]
        ring
      rw [hexp_eq, Real.exp_neg, zpow_neg]
      have hD3_eq : D ^ (3 : ℤ) = x ^ (48 : ℕ) := by
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, hD_eq, ← pow_mul]
      rw [hD3_eq]
      have hnum_le :
          2 * (M_inc : ℝ) * ((1 + M_inc * M_row : ℕ) : ℝ) ^ M * x ^ (48 : ℕ) ≤
            Real.exp (a * x ^ (14 : ℕ)) := by
        calc 2 * (M_inc : ℝ) * ((1 + M_inc * M_row : ℕ) : ℝ) ^ M * x ^ (48 : ℕ)
            ≤ 2 * (Q * x ^ (16 : ℕ)) * (Q * x ^ (32 : ℕ)) ^ M * x ^ (48 : ℕ) := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hx_pos) 48)
              refine mul_le_mul (mul_le_mul_of_nonneg_left hMinc_le (by norm_num))
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase_le M)
                (pow_nonneg (Nat.cast_nonneg _) M)
                (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (pow_nonneg (le_of_lt hx_pos) 16)))
          _ ≤ Real.exp (a * x ^ (14 : ℕ)) := hdom
      have hdiv :
          2 * (M_inc : ℝ) * ((1 + M_inc * M_row : ℕ) : ℝ) ^ M ≤
            Real.exp (a * x ^ (14 : ℕ)) * (x ^ (48 : ℕ))⁻¹ := by
        have hx48 : 0 < x ^ (48 : ℕ) := pow_pos hx_pos 48
        rw [← div_eq_mul_inv, le_div_iff₀ hx48]
        exact hnum_le
      have hmul := mul_le_mul_of_nonneg_right hdiv
        (le_of_lt (inv_pos.mpr (Real.exp_pos (a * x ^ (14 : ℕ)))))
      have hcancel :
          Real.exp (a * x ^ (14 : ℕ)) * (x ^ (48 : ℕ))⁻¹ * (Real.exp (a * x ^ (14 : ℕ)))⁻¹ =
            (x ^ (48 : ℕ))⁻¹ := by
        field_simp [ne_of_gt (Real.exp_pos _)]
      rw [hcancel] at hmul
      exact hmul
    · have hexp_eq : - p₀ ^ 2 * δ ^ 2 * (c_min * D) / 2 = - (4 * (a * x ^ (14 : ℕ))) := by
        have hrew : - p₀ ^ 2 * δ ^ 2 * (c_min * D) / 2 = - 4 * (p₀ ^ 2 * c_min / 8) * (δ ^ 2 * D) := by
          ring
        rw [hrew, hδ2D]
        dsimp only [a]
        ring
      rw [hexp_eq, Real.exp_neg]
      have he3 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
      have hM_ge1 : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
      have hQx_ge1 : 1 ≤ Q * x ^ (32 : ℕ) := by
        have hx32 : 1 ≤ x ^ (32 : ℕ) := one_le_pow₀ hx1
        nlinarith
      have hQx_pow : Q * x ^ (32 : ℕ) ≤ (Q * x ^ (32 : ℕ)) ^ M := by
        have h := pow_le_pow_right₀ hQx_ge1 hM_ge1
        simpa using h
      have hfac_le :
          Real.exp 1 * 2 * (((M_row * M_inc : ℕ) : ℝ) + 1) ≤
            2 * (Q * x ^ (16 : ℕ)) * (Q * x ^ (32 : ℕ)) ^ M * x ^ (48 : ℕ) := by
        have h1 : (((M_row * M_inc : ℕ) : ℝ) + 1) ≤ Q * x ^ (32 : ℕ) := by
          have heq : (((M_row * M_inc : ℕ) : ℝ) + 1) = ((1 + M_inc * M_row : ℕ) : ℝ) := by
            push_cast; ring
          rw [heq]
          exact hbase_le
        have h2 : Real.exp 1 * 2 * (((M_row * M_inc : ℕ) : ℝ) + 1) ≤ 6 * (Q * x ^ (32 : ℕ)) := by
          nlinarith
        have h3 : 3 ≤ Q * x ^ (16 : ℕ) * x ^ (48 : ℕ) := by
          have hx16 : 4 ≤ x ^ (16 : ℕ) :=
            hx4.trans (by simpa using pow_le_pow_right₀ hx1 (by norm_num : 1 ≤ 16))
          have hx48 : 1 ≤ x ^ (48 : ℕ) := one_le_pow₀ hx1
          nlinarith
        nlinarith
      have hexp_mono : Real.exp (a * x ^ (14 : ℕ)) ≤ Real.exp (4 * (a * x ^ (14 : ℕ))) :=
        Real.exp_le_exp.mpr (by nlinarith [pow_nonneg (le_of_lt hx_pos) 14])
      have hle_exp :
          Real.exp 1 * 2 * (((M_row * M_inc : ℕ) : ℝ) + 1) ≤ Real.exp (4 * (a * x ^ (14 : ℕ))) :=
        hfac_le.trans (hdom.trans hexp_mono)
      calc Real.exp 1 * (2 * (Real.exp (4 * (a * x ^ (14 : ℕ))))⁻¹) *
            (((M_row * M_inc : ℕ) : ℝ) + 1)
          = (Real.exp 1 * 2 * (((M_row * M_inc : ℕ) : ℝ) + 1)) *
              (Real.exp (4 * (a * x ^ (14 : ℕ))))⁻¹ := by ring
        _ ≤ Real.exp (4 * (a * x ^ (14 : ℕ))) * (Real.exp (4 * (a * x ^ (14 : ℕ))))⁻¹ :=
            mul_le_mul_of_nonneg_right hle_exp (le_of_lt (inv_pos.mpr (Real.exp_pos _)))
        _ = 1 := mul_inv_cancel₀ (ne_of_gt (Real.exp_pos _))

/-- Redraw perturbation bound on `sampleEnergy`: changing vertices only inside `B` changes
`F(g)` by at most `p₀⁻² ∑_{x ∈ B} localDirichlet H x g`. -/
lemma redraw_sampleEnergy_diff_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : V → ℝ) (p₀ : ℝ) (hp₀ : 0 < p₀) (hp : ∀ x : V, p₀ ≤ p x)
    (S₀ S₁ B : Finset V) (hagree : ∀ y : V, y ∉ B → (y ∈ S₁ ↔ y ∈ S₀))
    (g : V → ℝ) :
    |sampleEnergy H p S₁ g - sampleEnergy H p S₀ g| ≤
      p₀⁻¹ ^ 2 * ∑ x ∈ B, localDirichlet H x g := by
  unfold sampleEnergy
  let X₀ : V → ℝ := fun x => if x ∈ S₀ then 1 else 0
  let X₁ : V → ℝ := fun x => if x ∈ S₁ then 1 else 0
  have hsub :
      ((1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, (X₁ x * X₁ y / (p x * p y)) * (g x - g y) ^ 2) -
      ((1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, (X₀ x * X₀ y / (p x * p y)) * (g x - g y) ^ 2) =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x,
        ((X₁ x * X₁ y - X₀ x * X₀ y) / (p x * p y)) * (g x - g y) ^ 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  change |_ - _| ≤ _
  rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hcoeff_bound : ∀ x y : V, |(X₁ x * X₁ y - X₀ x * X₀ y) / (p x * p y)| ≤ p₀⁻¹ ^ 2 := by
    intro x y
    have habs_num : |X₁ x * X₁ y - X₀ x * X₀ y| ≤ 1 := by
      rw [abs_le]
      have h1 : 0 ≤ X₁ x * X₁ y ∧ X₁ x * X₁ y ≤ 1 := by dsimp only [X₁]; split_ifs <;> norm_num
      have h0 : 0 ≤ X₀ x * X₀ y ∧ X₀ x * X₀ y ≤ 1 := by dsimp only [X₀]; split_ifs <;> norm_num
      constructor <;> linarith
    have hpx_pos : 0 < p x := lt_of_lt_of_le hp₀ (hp x)
    have hpy_pos : 0 < p y := lt_of_lt_of_le hp₀ (hp y)
    have hpxy_pos : 0 < p x * p y := mul_pos hpx_pos hpy_pos
    have hpxy : p₀ ^ 2 ≤ p x * p y := by have h1 := hp x; have h2 := hp y; nlinarith
    rw [abs_div, abs_of_pos hpxy_pos]
    calc |X₁ x * X₁ y - X₀ x * X₀ y| / (p x * p y)
        ≤ 1 / (p x * p y) := div_le_div_of_nonneg_right habs_num (le_of_lt hpxy_pos)
      _ = (p x * p y)⁻¹ := one_div _
      _ ≤ (p₀ ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hp₀) hpxy
      _ = p₀⁻¹ ^ 2 := (inv_pow p₀ 2).symm
  have hpt : ∀ x : V, ∀ y ∈ H.neighborFinset x,
      |((X₁ x * X₁ y - X₀ x * X₀ y) / (p x * p y)) * (g x - g y) ^ 2| ≤
        p₀⁻¹ ^ 2 * ((if x ∈ B then (g x - g y) ^ 2 else 0) + (if y ∈ B then (g x - g y) ^ 2 else 0)) := by
    intro x y _
    by_cases hxB : x ∈ B
    · rw [abs_mul, abs_of_nonneg (sq_nonneg (g x - g y))]
      have hge : (g x - g y) ^ 2 ≤ (if x ∈ B then (g x - g y) ^ 2 else 0) + (if y ∈ B then (g x - g y) ^ 2 else 0) := by
        simp only [hxB, ↓reduceIte]
        split_ifs <;> linarith [sq_nonneg (g x - g y)]
      calc |(X₁ x * X₁ y - X₀ x * X₀ y) / (p x * p y)| * (g x - g y) ^ 2
          ≤ p₀⁻¹ ^ 2 * (g x - g y) ^ 2 := mul_le_mul_of_nonneg_right (hcoeff_bound x y) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hge (sq_nonneg _)
    · by_cases hyB : y ∈ B
      · rw [abs_mul, abs_of_nonneg (sq_nonneg (g x - g y))]
        simp only [hxB, hyB, ↓reduceIte, zero_add]
        exact mul_le_mul_of_nonneg_right (hcoeff_bound x y) (sq_nonneg _)
      · have hxeq : X₁ x = X₀ x := by simp [X₁, X₀, hagree x hxB]
        have hyeq : X₁ y = X₀ y := by simp [X₁, X₀, hagree y hyB]
        simp [hxeq, hyeq, hxB, hyB]
  have hsum1 :
      ∑ x : V, ∑ y ∈ H.neighborFinset x, (if x ∈ B then (g x - g y) ^ 2 else 0) =
        ∑ x ∈ B, localDirichlet H x g := by
    have h1 : ∀ x : V,
        ∑ y ∈ H.neighborFinset x, (if x ∈ B then (g x - g y) ^ 2 else 0) =
          if x ∈ B then localDirichlet H x g else 0 := by
      intro x
      by_cases hx : x ∈ B <;> simp [hx, localDirichlet]
    simp_rw [h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp
  have hsum2 :
      ∑ x : V, ∑ y ∈ H.neighborFinset x, (if y ∈ B then (g x - g y) ^ 2 else 0) =
        ∑ x ∈ B, localDirichlet H x g := by
    have hconv : ∀ a : V → V → ℝ,
        ∑ x : V, ∑ y ∈ H.neighborFinset x, a x y =
          ∑ x : V, ∑ y : V, if H.Adj x y then a x y else 0 := by
      intro a
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [hconv, Finset.sum_comm]
    have hswap :
        ∑ y : V, ∑ x : V, (if H.Adj x y then if y ∈ B then (g x - g y) ^ 2 else 0 else 0) =
          ∑ y : V, ∑ x : V, (if H.Adj y x then if y ∈ B then (g y - g x) ^ 2 else 0 else 0) := by
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases hadj : H.Adj x y
      · have hba : H.Adj y x := (H.adj_comm x y).mp hadj
        simp only [hadj, hba, ↓reduceIte]
        by_cases hy : y ∈ B
        · simp only [hy, ↓reduceIte]; ring
        · simp [hy]
      · have hba : ¬ H.Adj y x := fun h => hadj ((H.adj_comm y x).mp h)
        simp [hadj, hba]
    rw [hswap, ← hconv, hsum1]
  have habs_sum :
      |∑ x : V, ∑ y ∈ H.neighborFinset x, ((X₁ x * X₁ y - X₀ x * X₀ y) / (p x * p y)) * (g x - g y) ^ 2| ≤
        2 * (p₀⁻¹ ^ 2 * ∑ x ∈ B, localDirichlet H x g) := by
    calc |∑ x : V, ∑ y ∈ H.neighborFinset x, ((X₁ x * X₁ y - X₀ x * X₀ y) / (p x * p y)) * (g x - g y) ^ 2|
        ≤ ∑ x : V, |∑ y ∈ H.neighborFinset x, ((X₁ x * X₁ y - X₀ x * X₀ y) / (p x * p y)) * (g x - g y) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : V, ∑ y ∈ H.neighborFinset x,
            |((X₁ x * X₁ y - X₀ x * X₀ y) / (p x * p y)) * (g x - g y) ^ 2| :=
          Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : V, ∑ y ∈ H.neighborFinset x,
            p₀⁻¹ ^ 2 * ((if x ∈ B then (g x - g y) ^ 2 else 0) + (if y ∈ B then (g x - g y) ^ 2 else 0)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy => hpt x y hy
      _ = p₀⁻¹ ^ 2 * (∑ x : V, ∑ y ∈ H.neighborFinset x, (if x ∈ B then (g x - g y) ^ 2 else 0) +
            ∑ x : V, ∑ y ∈ H.neighborFinset x, (if y ∈ B then (g x - g y) ^ 2 else 0)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * (p₀⁻¹ ^ 2 * ∑ x ∈ B, localDirichlet H x g) := by
          rw [hsum1, hsum2]; ring
  linarith

/-! ## Section 2: Four `SymQuadForm` Constructors -/

/-- Family 1: ordered-edge sampled Dirichlet term `(1/2) (X_u X_v / (p_u p_v)) (g_u - g_v)^2`. -/
noncomputable def edgeSampleForm {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : V → ℝ)
    (e : {q : V × V // H.Adj q.1 q.2}) (ω : V → Bool) : SymQuadForm V :=
  SymQuadForm.ofEdgeWeights (fun x y =>
    if x = e.1.1 ∧ y = e.1.2 then
      (1 / 2 : ℝ) * ((if ω e.1.1 then (1 : ℝ) else 0) * (if ω e.1.2 then (1 : ℝ) else 0) /
        (p e.1.1 * p e.1.2))
    else 0)

lemma edgeSampleForm_eval {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : V → ℝ)
    (e : {q : V × V // H.Adj q.1 q.2}) (ω : V → Bool) (g : V → ℝ) :
    (edgeSampleForm H p e ω).eval g =
      (1 / 2 : ℝ) * ((if ω e.1.1 then (1 : ℝ) else 0) * (if ω e.1.2 then (1 : ℝ) else 0) /
        (p e.1.1 * p e.1.2)) * (g e.1.1 - g e.1.2) ^ 2 := by
  simp only [edgeSampleForm, SymQuadForm.eval, SymQuadForm.ofEdgeWeights]
  have h1 : ∀ x : V,
      ∑ y : V, (if x = e.1.1 ∧ y = e.1.2 then
          (1 / 2 : ℝ) * ((if ω e.1.1 then (1 : ℝ) else 0) * (if ω e.1.2 then (1 : ℝ) else 0) /
            (p e.1.1 * p e.1.2))
        else 0) * (g x - g y) * (g x - g y) =
      if x = e.1.1 then
        (1 / 2 : ℝ) * ((if ω e.1.1 then (1 : ℝ) else 0) * (if ω e.1.2 then (1 : ℝ) else 0) /
          (p e.1.1 * p e.1.2)) * (g e.1.1 - g e.1.2) ^ 2
      else 0 := by
    intro x
    by_cases hx : x = e.1.1
    · subst hx
      simp only [true_and, ↓reduceIte]
      have h2 : ∀ y : V,
          (if y = e.1.2 then
              (1 / 2 : ℝ) * ((if ω e.1.1 then (1 : ℝ) else 0) * (if ω e.1.2 then (1 : ℝ) else 0) /
                (p e.1.1 * p e.1.2))
            else 0) * (g e.1.1 - g y) * (g e.1.1 - g y) =
          if y = e.1.2 then
            (1 / 2 : ℝ) * ((if ω e.1.1 then (1 : ℝ) else 0) * (if ω e.1.2 then (1 : ℝ) else 0) /
              (p e.1.1 * p e.1.2)) * (g e.1.1 - g e.1.2) ^ 2
          else 0 := by
        intro y
        by_cases hy : y = e.1.2
        · subst hy; simp only [↓reduceIte]; ring
        · simp [hy]
      simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp [hx]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Family 2: vertex residual squared form `d_x * (R_x(g))^2`. -/
noncomputable def residualForm {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : V → ℝ) (x : V) (ω : V → Bool) :
    SymQuadForm V where
  bilin f g :=
    (H.degree x : ℝ) *
      sampleResidual H p (fun y => if ω y then 1 else 0) f x *
      sampleResidual H p (fun y => if ω y then 1 else 0) g x
  symm f g := by ring
  map_add_left f₁ f₂ g := by
    have hadd :
        sampleResidual H p (fun y => if ω y then 1 else 0) (f₁ + f₂) x =
          sampleResidual H p (fun y => if ω y then 1 else 0) f₁ x +
          sampleResidual H p (fun y => if ω y then 1 else 0) f₂ x := by
      unfold sampleResidual
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun y _ => by simp only [Pi.add_apply]; ring
    rw [hadd]; ring
  map_smul_left r f g := by
    have hsmul :
        sampleResidual H p (fun y => if ω y then 1 else 0) (r • f) x =
          r * sampleResidual H p (fun y => if ω y then 1 else 0) f x := by
      unfold sampleResidual
      rw [← mul_assoc, mul_comm r, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsmul]; ring

lemma residualForm_isShiftInv {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : V → ℝ) (x : V) (ω : V → Bool) :
    (residualForm H p x ω).IsShiftInv := by
  intro g c
  simp only [SymQuadForm.eval, residualForm]
  have h1 :
      sampleResidual H p (fun y => if ω y then 1 else 0) (fun v => g v + c) x =
        sampleResidual H p (fun y => if ω y then 1 else 0) g x := by
    unfold sampleResidual
    congr 1
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1]

/-- Family 3 & 4 helper: indicator-weighted local Dirichlet energy `c * E_x(g)`. -/
noncomputable def scaledLocalForm {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (c : ℝ) : SymQuadForm V :=
  SymQuadForm.ofEdgeWeights (fun u v => if u = x ∧ H.Adj x v then c else 0)

lemma scaledLocalForm_eval {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) (c : ℝ) (g : V → ℝ) :
    (scaledLocalForm H x c).eval g = c * localDirichlet H x g := by
  simp only [scaledLocalForm, SymQuadForm.eval, SymQuadForm.ofEdgeWeights, localDirichlet]
  have h1 : ∀ u : V,
      ∑ v : V, (if u = x ∧ H.Adj x v then c else 0) * (g u - g v) * (g u - g v) =
        if u = x then c * ∑ v ∈ H.neighborFinset x, (g x - g v) ^ 2 else 0 := by
    intro u
    by_cases hu : u = x
    · subst hu
      simp only [true_and, ↓reduceIte, Finset.mul_sum]
      have h2 : ∀ v : V,
          (if H.Adj u v then c else 0) * (g u - g v) * (g u - g v) =
            if H.Adj u v then c * (g u - g v) ^ 2 else 0 := by
        intro v
        by_cases hadj : H.Adj u v
        · simp only [hadj, ↓reduceIte]; ring
        · simp [hadj]
      simp_rw [h2, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp [SimpleGraph.mem_neighborFinset]
    · simp [hu]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ## Section 3: Four Concentration Theorems (Each with Probability ≤ 1/8) -/

/-- **Concentration Family 1**: sampled Dirichlet energy `F(g)` concentrates within `(1/4) E(g)`. -/
theorem lemma41_conc_sampleEnergy
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L_sub : Submodule ℝ (V → ℝ))
    {C_deg p₀ D C_P T : ℝ}
    (hp₀ : 0 < p₀) (hT2 : 2 ≤ T)
    (hV_card : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hpos_deg : ∀ x : V, 0 < H.degree x)
    (hdeg_hi : ∀ x : V, (H.degree x : ℝ) ≤ C_deg * D)
    (hP : ConditionP H C_P T)
    (p : V → ℝ) (hp_bounds : ∀ x : V, p₀ ≤ p x ∧ p x ≤ 1)
    (hloc_T4 : ∀ x : V, ∀ g ∈ L_sub, localDirichlet H x g ≤ T ^ (-4 : ℤ) * dirichletEnergy H g)
    (hT_large : bernsteinThresh (4 * Nat.floor (C_deg * D) + 1) (1 / (2 * p₀ ^ 2)) 1 (1 / 4) ≤ T)
    [DecidablePred (fun ω : V → Bool =>
      ∃ g ∈ L_sub, (1 / 4 : ℝ) * dirichletEnergy H g <
        |sampleEnergy H p (Finset.univ.filter (fun x => ω x = true)) g - dirichletEnergy H g|)] :
    let Q : V → FinProbSpace Bool :=
      fun x => FinProbSpace.bernoulli (p x) (le_trans (le_of_lt hp₀) (hp_bounds x).1) (hp_bounds x).2
    (FinProbSpace.pi Q).prob
      (Finset.univ.filter (fun ω : V → Bool =>
        ∃ g ∈ L_sub, (1 / 4 : ℝ) * dirichletEnergy H g <
          |sampleEnergy H p (Finset.univ.filter (fun x => ω x = true)) g - dirichletEnergy H g|)) ≤
      1 / 8 := by
  classical
  intro Q
  let P_init := FinProbSpace.pi Q
  let J1 := {q : V × V // H.Adj q.1 q.2}
  let X1 : J1 → (V → Bool) → SymQuadForm V := fun e ω => edgeSampleForm H p e ω
  let supp1 : J1 → Finset V := fun e => {e.1.1, e.1.2}
  have hdeg1 : ∀ e : J1,
      (Finset.univ.filter (fun e' : J1 => e' ≠ e ∧ ¬ Disjoint (supp1 e) (supp1 e'))).card ≤
        4 * Nat.floor (C_deg * D) := by
    intro e
    let inc1 : Finset (V × V) :=
      ((H.neighborFinset e.1.1).map ⟨fun y => (e.1.1, y), fun _ _ h => (Prod.mk.inj h).2⟩) ∪
      ((H.neighborFinset e.1.1).map ⟨fun y => (y, e.1.1), fun _ _ h => (Prod.mk.inj h).1⟩) ∪
      ((H.neighborFinset e.1.2).map ⟨fun y => (e.1.2, y), fun _ _ h => (Prod.mk.inj h).2⟩) ∪
      ((H.neighborFinset e.1.2).map ⟨fun y => (y, e.1.2), fun _ _ h => (Prod.mk.inj h).1⟩)
    have hinj :
        (Finset.univ.filter (fun e' : J1 => e' ≠ e ∧ ¬ Disjoint (supp1 e) (supp1 e'))).card ≤
          inc1.card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro e' he'
      have hnd := (Finset.mem_filter.mp he').2.2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨z, hz1, hz2⟩
      simp only [supp1, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      have hadj : H.Adj e'.1.1 e'.1.2 := e'.2
      rcases hz1 with rfl | rfl <;> rcases hz2 with heq | heq
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
        rw [Finset.mem_map]
        exact ⟨e'.1.2, (H.mem_neighborFinset _ _).mpr (heq ▸ hadj), by ext <;> simp [heq]⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        rw [Finset.mem_map]
        exact ⟨e'.1.1, (H.mem_neighborFinset _ _).mpr ((H.adj_comm _ _).mp (heq ▸ hadj)),
          by ext <;> simp [heq]⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [Finset.mem_map]
        exact ⟨e'.1.2, (H.mem_neighborFinset _ _).mpr (heq ▸ hadj), by ext <;> simp [heq]⟩
      · refine Finset.mem_union_right _ ?_
        rw [Finset.mem_map]
        exact ⟨e'.1.1, (H.mem_neighborFinset _ _).mpr ((H.adj_comm _ _).mp (heq ▸ hadj)),
          by ext <;> simp [heq]⟩
    have hcard_inc : inc1.card ≤ 4 * Nat.floor (C_deg * D) := by
      have hdu : H.degree e.1.1 ≤ Nat.floor (C_deg * D) := Nat.le_floor (hdeg_hi e.1.1)
      have hdv : H.degree e.1.2 ≤ Nat.floor (C_deg * D) := Nat.le_floor (hdeg_hi e.1.2)
      have h1 := Finset.card_union_le
        (((H.neighborFinset e.1.1).map ⟨fun y => (e.1.1, y), fun _ _ h => (Prod.mk.inj h).2⟩) ∪
          ((H.neighborFinset e.1.1).map ⟨fun y => (y, e.1.1), fun _ _ h => (Prod.mk.inj h).1⟩) ∪
          ((H.neighborFinset e.1.2).map ⟨fun y => (e.1.2, y), fun _ _ h => (Prod.mk.inj h).2⟩))
        ((H.neighborFinset e.1.2).map ⟨fun y => (y, e.1.2), fun _ _ h => (Prod.mk.inj h).1⟩)
      have h2 := Finset.card_union_le
        (((H.neighborFinset e.1.1).map ⟨fun y => (e.1.1, y), fun _ _ h => (Prod.mk.inj h).2⟩) ∪
          ((H.neighborFinset e.1.1).map ⟨fun y => (y, e.1.1), fun _ _ h => (Prod.mk.inj h).1⟩))
        ((H.neighborFinset e.1.2).map ⟨fun y => (e.1.2, y), fun _ _ h => (Prod.mk.inj h).2⟩)
      have h3 := Finset.card_union_le
        ((H.neighborFinset e.1.1).map ⟨fun y => (e.1.1, y), fun _ _ h => (Prod.mk.inj h).2⟩)
        ((H.neighborFinset e.1.1).map ⟨fun y => (y, e.1.1), fun _ _ h => (Prod.mk.inj h).1⟩)
      simp only [Finset.card_map, H.card_neighborFinset_eq_degree] at h1 h2 h3
      dsimp only [inc1]
      omega
    exact hinj.trans hcard_inc
  obtain ⟨cls1, hcls1⟩ := exists_coloring_disjoint_supp supp1 (4 * Nat.floor (C_deg * D)) hdeg1
  have hX1_exp : ∀ (e : J1) (g : V → ℝ),
      ∑ ω : V → Bool, P_init.w ω * (X1 e ω).eval g = (1 / 2 : ℝ) * (g e.1.1 - g e.1.2) ^ 2 := by
    intro e g
    change P_init.expect (fun ω => (X1 e ω).eval g) = _
    simp_rw [X1, edgeSampleForm_eval]
    have hmul :
        (fun ω : V → Bool =>
          (1 / 2 : ℝ) * ((if ω e.1.1 then (1 : ℝ) else 0) * (if ω e.1.2 then (1 : ℝ) else 0) /
            (p e.1.1 * p e.1.2)) * (g e.1.1 - g e.1.2) ^ 2) =
        (fun ω => ((1 / 2 : ℝ) * (g e.1.1 - g e.1.2) ^ 2) *
          (((if ω e.1.1 then (1 : ℝ) else 0) / p e.1.1) *
            ((if ω e.1.2 then (1 : ℝ) else 0) / p e.1.2))) := by
      ext ω; ring
    rw [hmul, FinProbSpace.expect_smul]
    have hne : e.1.1 ≠ e.1.2 := H.ne_of_adj e.2
    have hind_uv := FinProbSpace.pi_expect_mul_of_disjoint_support Q
      (U := {e.1.1}) (W := {e.1.2}) (Finset.disjoint_singleton.mpr hne)
      (g₁ := fun ω => (if ω e.1.1 then (1 : ℝ) else 0) / p e.1.1)
      (g₂ := fun ω => (if ω e.1.2 then (1 : ℝ) else 0) / p e.1.2)
      (fun _ _ h => by rw [h e.1.1 (Finset.mem_singleton_self _)])
      (fun _ _ h => by rw [h e.1.2 (Finset.mem_singleton_self _)])
    have hcoord_one : ∀ u : V,
        P_init.expect (fun ω => (if ω u then (1 : ℝ) else 0) / p u) = 1 := by
      intro u
      have h1 : P_init.expect (fun ω => (if ω u then (1 : ℝ) else 0) / p u) =
          (Q u).expect (fun b : Bool => (p u)⁻¹ * (if b then (1 : ℝ) else 0)) := by
        have h := FinProbSpace.pi_expect_coord Q u (fun b : Bool => (if b then (1 : ℝ) else 0) / p u)
        rw [h]; congr 1; ext b; rw [div_eq_inv_mul]
      rw [h1, FinProbSpace.expect_smul, FinProbSpace.bernoulli_expect_ind]
      exact inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le hp₀ (hp_bounds u).1))
    rw [hind_uv, hcoord_one e.1.1, hcoord_one e.1.2, mul_one, mul_one]
  have hX1_sum_eval : ∀ (ω : V → Bool) (g : V → ℝ),
      ∑ e : J1, (X1 e ω).eval g =
        sampleEnergy H p (Finset.univ.filter (fun x => ω x = true)) g := by
    intro ω g
    simp_rw [X1, edgeSampleForm_eval]
    unfold sampleEnergy
    rw [Finset.mul_sum]
    have hrew :
        ∑ x : V, (1 / 2 : ℝ) * ∑ y ∈ H.neighborFinset x,
            ((if x ∈ Finset.univ.filter (fun z => ω z = true) then (1 : ℝ) else 0) *
              (if y ∈ Finset.univ.filter (fun z => ω z = true) then (1 : ℝ) else 0) /
                (p x * p y)) * (g x - g y) ^ 2 =
        ∑ q ∈ Finset.univ.filter (fun q : V × V => H.Adj q.1 q.2),
          (1 / 2 : ℝ) * ((if ω q.1 then (1 : ℝ) else 0) * (if ω q.2 then (1 : ℝ) else 0) /
            (p q.1 * p q.2)) * (g q.1 - g q.2) ^ 2 := by
      have h1 : ∀ x : V,
          (1 / 2 : ℝ) * ∑ y ∈ H.neighborFinset x,
              ((if x ∈ Finset.univ.filter (fun z => ω z = true) then (1 : ℝ) else 0) *
                (if y ∈ Finset.univ.filter (fun z => ω z = true) then (1 : ℝ) else 0) /
                  (p x * p y)) * (g x - g y) ^ 2 =
          ∑ y : V, if H.Adj x y then
              (1 / 2 : ℝ) * ((if ω x then (1 : ℝ) else 0) * (if ω y then (1 : ℝ) else 0) /
                (p x * p y)) * (g x - g y) ^ 2
            else 0 := by
        intro x
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun y _ => ?_
        · ext y; simp [SimpleGraph.mem_neighborFinset]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; ring
      simp_rw [h1]
      rw [← Finset.sum_product' (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V)),
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ⟨x, y⟩; simp
    rw [hrew]
    refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
    · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro q hq; exact ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hX1_sum_exp : ∀ g : V → ℝ,
      ∑ e : J1, ∑ ω : V → Bool, P_init.w ω * (X1 e ω).eval g = dirichletEnergy H g := by
    intro g
    simp_rw [hX1_exp]
    unfold dirichletEnergy localDirichlet
    rw [Finset.mul_sum]
    have hrew :
        ∑ x : V, (1 / 2 : ℝ) * ∑ y ∈ H.neighborFinset x, (g x - g y) ^ 2 =
          ∑ q ∈ Finset.univ.filter (fun q : V × V => H.Adj q.1 q.2),
            (1 / 2 : ℝ) * (g q.1 - g q.2) ^ 2 := by
      have h1 : ∀ x : V, (1 / 2 : ℝ) * ∑ y ∈ H.neighborFinset x, (g x - g y) ^ 2 =
          ∑ y : V, if H.Adj x y then (1 / 2 : ℝ) * (g x - g y) ^ 2 else 0 := by
        intro x
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y; simp [SimpleGraph.mem_neighborFinset]
      simp_rw [h1]
      rw [← Finset.sum_product' (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V)),
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ⟨x, y⟩; simp
    rw [hrew]
    refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
    · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro q hq; exact ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hconc := concentration_on_L_43_of_conditionP H L_sub hP hpos_deg
    P_init.w_nonneg P_init.sum_w X1
    (fun e ω => SymQuadForm.ofEdgeWeights_isShiftInv _)
    (fun e ω g _ => by
      rw [edgeSampleForm_eval]
      have hpx : 0 < p e.1.1 := lt_of_lt_of_le hp₀ (hp_bounds e.1.1).1
      have hpy : 0 < p e.1.2 := lt_of_lt_of_le hp₀ (hp_bounds e.1.2).1
      split_ifs <;> positivity)
    (Nat.succ_pos _) cls1
    (fun c v => pi_disjoint_supp_hindep Q X1 supp1
      (fun e ω₁ ω₂ hag => by
        have h1 : ω₁ e.1.1 = ω₂ e.1.1 := hag e.1.1 (Finset.mem_insert_self _ _)
        have h2 : ω₁ e.1.2 = ω₂ e.1.2 := hag e.1.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp [X1, edgeSampleForm, h1, h2])
      _ (fun j₁ hj₁ j₂ hj₂ hne =>
        hcls1 j₁ j₂ hne ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm)) v)
    (M := (1 / (2 * p₀ ^ 2)) * T ^ (-4 : ℤ)) (C_mean := 1) (ε := 1 / 4)
    (by positivity) (by norm_num) (by norm_num)
    (fun e ω g hg => by
      rw [edgeSampleForm_eval]
      have hpx : 0 < p e.1.1 := lt_of_lt_of_le hp₀ (hp_bounds e.1.1).1
      have hpy : 0 < p e.1.2 := lt_of_lt_of_le hp₀ (hp_bounds e.1.2).1
      have hpxy : p₀ ^ 2 ≤ p e.1.1 * p e.1.2 := by
        have h1 := (hp_bounds e.1.1).1; have h2 := (hp_bounds e.1.2).1; nlinarith
      have hnum : (if ω e.1.1 then (1 : ℝ) else 0) * (if ω e.1.2 then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      have hfac :
          (1 / 2 : ℝ) * ((if ω e.1.1 then (1 : ℝ) else 0) * (if ω e.1.2 then (1 : ℝ) else 0) /
            (p e.1.1 * p e.1.2)) ≤ 1 / (2 * p₀ ^ 2) := by
        have h1 : (if ω e.1.1 then (1 : ℝ) else 0) * (if ω e.1.2 then (1 : ℝ) else 0) /
            (p e.1.1 * p e.1.2) ≤ 1 / p₀ ^ 2 := by
          calc _ ≤ 1 / (p e.1.1 * p e.1.2) :=
                div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hpx hpy))
            _ ≤ 1 / p₀ ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hp₀) hpxy
        have h2 : (1 / 2 : ℝ) * (1 / p₀ ^ 2) = 1 / (2 * p₀ ^ 2) := by ring
        linarith
      have hsingle : (g e.1.1 - g e.1.2) ^ 2 ≤ localDirichlet H e.1.1 g := by
        unfold localDirichlet
        exact Finset.single_le_sum (f := fun y => (g e.1.1 - g y) ^ 2)
          (fun _ _ => sq_nonneg _) ((H.mem_neighborFinset _ _).mpr e.2)
      calc _ ≤ (1 / (2 * p₀ ^ 2)) * (g e.1.1 - g e.1.2) ^ 2 :=
            mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
        _ ≤ (1 / (2 * p₀ ^ 2)) * localDirichlet H e.1.1 g :=
            mul_le_mul_of_nonneg_left hsingle (by positivity)
        _ ≤ (1 / (2 * p₀ ^ 2)) * (T ^ (-4 : ℤ) * dirichletEnergy H g) :=
            mul_le_mul_of_nonneg_left (hloc_T4 e.1.1 g hg) (by positivity)
        _ = (1 / (2 * p₀ ^ 2)) * T ^ (-4 : ℤ) * dirichletEnergy H g := by ring)
    (fun g _ => by rw [hX1_sum_exp g, one_mul])
  have hsub_ev :
      Finset.univ.filter (fun ω : V → Bool =>
        ∃ g ∈ L_sub, (1 / 4 : ℝ) * dirichletEnergy H g <
          |sampleEnergy H p (Finset.univ.filter (fun x => ω x = true)) g - dirichletEnergy H g|) ⊆
      Finset.univ.filter (fun ω : V → Bool =>
        ∃ g ∈ L_sub, (1 / 4 : ℝ) * dirichletEnergy H g <
          |∑ e : J1, ((X1 e ω).eval g - ∑ ω' : V → Bool, P_init.w ω' * (X1 e ω').eval g)|) := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨g, hg, hlt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ⟨g, hg, ?_⟩⟩
    rw [Finset.sum_sub_distrib, hX1_sum_eval ω g, hX1_sum_exp g]
    exact hlt
  calc P_init.prob _
      ≤ P_init.prob _ := FinProbSpace.prob_mono P_init hsub_ev
    _ ≤ _ := hconc
    _ ≤ 1 / 8 := bernstein_tail_le_eighth (Nat.succ_pos _) (by positivity) (by norm_num)
        (by norm_num) hT2 hV_card hT_large

/-- **Concentration Family 2**: degree-weighted residual `∑_x d_x R_x(g)^2 ≤ (3 / (c_deg p₀ D)) E(g)`. -/
theorem lemma41_conc_residual
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L_sub : Submodule ℝ (V → ℝ))
    {c_deg C_deg p₀ D C_P T : ℝ}
    (hc_deg : 0 < c_deg) (hp₀ : 0 < p₀) (hp₀_le : p₀ ≤ 1) (hD_pos : 0 < D) (hT2 : 2 ≤ T)
    (hV_card : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hpos_deg : ∀ x : V, 0 < H.degree x)
    (hdeg : ∀ x : V, c_deg * D ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ C_deg * D)
    (hP : ConditionP H C_P T)
    (p : V → ℝ) (hp_bounds : ∀ x : V, p₀ ≤ p x ∧ p x ≤ 1)
    (hloc_T4 : ∀ x : V, ∀ g ∈ L_sub, localDirichlet H x g ≤ T ^ (-4 : ℤ) * dirichletEnergy H g)
    (hT_large : bernsteinThresh ((Nat.floor (C_deg * D)) ^ 2 + 1) (p₀⁻¹ ^ 2)
      (2 / (c_deg * p₀ * D)) (1 / (c_deg * p₀ * D)) ≤ T)
    [DecidablePred (fun ω : V → Bool =>
      ∃ g ∈ L_sub, (3 / (c_deg * p₀ * D)) * dirichletEnergy H g <
        degreeNormSq H (sampleResidual H p (fun y => if ω y then 1 else 0) g))] :
    let Q : V → FinProbSpace Bool :=
      fun x => FinProbSpace.bernoulli (p x) (le_trans (le_of_lt hp₀) (hp_bounds x).1) (hp_bounds x).2
    (FinProbSpace.pi Q).prob
      (Finset.univ.filter (fun ω : V → Bool =>
        ∃ g ∈ L_sub, (3 / (c_deg * p₀ * D)) * dirichletEnergy H g <
          degreeNormSq H (sampleResidual H p (fun y => if ω y then 1 else 0) g))) ≤
      1 / 8 := by
  classical
  intro Q
  let P_init := FinProbSpace.pi Q
  let X2 : V → (V → Bool) → SymQuadForm V := fun x ω => residualForm H p x ω
  let supp2 : V → Finset V := fun x => H.neighborFinset x
  have hdeg2 : ∀ x : V,
      (Finset.univ.filter (fun y : V => y ≠ x ∧ ¬ Disjoint (supp2 x) (supp2 y))).card ≤
        (Nat.floor (C_deg * D)) ^ 2 := by
    intro x
    have hsub :
        Finset.univ.filter (fun y : V => y ≠ x ∧ ¬ Disjoint (supp2 x) (supp2 y)) ⊆
          (H.neighborFinset x).biUnion (fun z => H.neighborFinset z) := by
      intro y hy
      have hnd := (Finset.mem_filter.mp hy).2.2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨z, hzx, hzy⟩
      exact Finset.mem_biUnion.mpr ⟨z, hzx, (H.mem_neighborFinset z y).mpr
        ((H.adj_comm y z).mp ((H.mem_neighborFinset y z).mp hzy))⟩
    calc _ ≤ ((H.neighborFinset x).biUnion (fun z => H.neighborFinset z)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ z ∈ H.neighborFinset x, (H.neighborFinset z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ H.neighborFinset x, Nat.floor (C_deg * D) :=
          Finset.sum_le_sum fun z _ => by
            rw [H.card_neighborFinset_eq_degree z]; exact Nat.le_floor (hdeg z).2
      _ = H.degree x * Nat.floor (C_deg * D) := by
          rw [Finset.sum_const, smul_eq_mul, H.card_neighborFinset_eq_degree x]
      _ ≤ Nat.floor (C_deg * D) * Nat.floor (C_deg * D) :=
          Nat.mul_le_mul_right _ (Nat.le_floor (hdeg x).2)
      _ = (Nat.floor (C_deg * D)) ^ 2 := (sq _).symm
  obtain ⟨cls2, hcls2⟩ := exists_coloring_disjoint_supp supp2 ((Nat.floor (C_deg * D)) ^ 2) hdeg2
  have hX2_exp : ∀ (x : V) (g : V → ℝ),
      ∑ ω : V → Bool, P_init.w ω * (X2 x ω).eval g ≤
        (1 / (c_deg * p₀ * D)) * localDirichlet H x g := by
    intro x g
    change P_init.expect (fun ω => (H.degree x : ℝ) *
      sampleResidual H p (fun y => if ω y then 1 else 0) g x *
      sampleResidual H p (fun y => if ω y then 1 else 0) g x) ≤ _
    have hd_pos : (0 : ℝ) < (H.degree x : ℝ) := Nat.cast_pos.mpr (hpos_deg x)
    have hd_ne : (H.degree x : ℝ) ≠ 0 := ne_of_gt hd_pos
    let Z : V → (V → Bool) → ℝ := fun y ω => ((if ω y then (1 : ℝ) else 0) / p y - 1) * (g x - g y)
    have hZ_mean0 : ∀ y : V, P_init.expect (Z y) = 0 := by
      intro y
      have h1 : P_init.expect (Z y) =
          (Q y).expect (fun b : Bool => ((if b then (1 : ℝ) else 0) / p y - 1) * (g x - g y)) :=
        FinProbSpace.pi_expect_coord Q y
          (fun b : Bool => ((if b then (1 : ℝ) else 0) / p y - 1) * (g x - g y))
      rw [h1]
      have h2 :
          (fun b : Bool => ((if b then (1 : ℝ) else 0) / p y - 1) * (g x - g y)) =
          (fun b => ((g x - g y) / p y) * (if b then (1 : ℝ) else 0) - (g x - g y)) := by
        ext b; ring
      rw [h2, FinProbSpace.expect_sub, FinProbSpace.expect_smul, FinProbSpace.bernoulli_expect_ind,
        FinProbSpace.expect_const]
      have hpy_ne : p y ≠ 0 := ne_of_gt (lt_of_lt_of_le hp₀ (hp_bounds y).1)
      field_simp [hpy_ne]
      ring
    have hZ_sq : ∀ y : V, P_init.expect (fun ω => Z y ω * Z y ω) ≤ p₀⁻¹ * (g x - g y) ^ 2 := by
      intro y
      have h1 : P_init.expect (fun ω => Z y ω * Z y ω) =
          (Q y).expect (fun b : Bool =>
            (((if b then (1 : ℝ) else 0) / p y - 1) * (g x - g y)) *
            (((if b then (1 : ℝ) else 0) / p y - 1) * (g x - g y))) :=
        FinProbSpace.pi_expect_coord Q y
          (fun b : Bool =>
            (((if b then (1 : ℝ) else 0) / p y - 1) * (g x - g y)) *
            (((if b then (1 : ℝ) else 0) / p y - 1) * (g x - g y)))
      rw [h1]
      have hpy_pos : 0 < p y := lt_of_lt_of_le hp₀ (hp_bounds y).1
      have hpy_ne : p y ≠ 0 := ne_of_gt hpy_pos
      have hcomp :
          (Q y).expect (fun b : Bool =>
            (((if b then (1 : ℝ) else 0) / p y - 1) * (g x - g y)) *
            (((if b then (1 : ℝ) else 0) / p y - 1) * (g x - g y))) =
          ((1 - p y) / p y) * (g x - g y) ^ 2 := by
        simp only [FinProbSpace.expect, Q, FinProbSpace.bernoulli, Fintype.sum_bool,
          ↓reduceIte, Bool.false_eq_true]
        field_simp [hpy_ne]
        ring
      rw [hcomp]
      have hfac : (1 - p y) / p y ≤ p₀⁻¹ := by
        calc (1 - p y) / p y ≤ 1 / p y :=
              div_le_div_of_nonneg_right (by linarith) (le_of_lt hpy_pos)
          _ = (p y)⁻¹ := one_div _
          _ ≤ p₀⁻¹ := inv_anti₀ hp₀ (hp_bounds y).1
      exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
    have hexpand :
        (fun ω : V → Bool => (H.degree x : ℝ) *
          sampleResidual H p (fun y => if ω y then 1 else 0) g x *
          sampleResidual H p (fun y => if ω y then 1 else 0) g x) =
        (fun ω => (H.degree x : ℝ)⁻¹ *
          ∑ y ∈ H.neighborFinset x, ∑ z ∈ H.neighborFinset x, Z y ω * Z z ω) := by
      ext ω
      unfold sampleResidual
      simp only [Z, Finset.sum_mul, Finset.mul_sum]
      field_simp [hd_ne]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hexpand, FinProbSpace.expect_smul, FinProbSpace.expect_sum]
    have hdiag : ∀ y ∈ H.neighborFinset x,
        P_init.expect (fun ω => ∑ z ∈ H.neighborFinset x, Z y ω * Z z ω) =
          P_init.expect (fun ω => Z y ω * Z y ω) := by
      intro y hy
      rw [FinProbSpace.expect_sum]
      refine Finset.sum_eq_single y (fun z _ hzy => ?_) (fun hny => False.elim (hny hy))
      have hind := FinProbSpace.pi_expect_mul_of_disjoint_support Q
        (U := {y}) (W := {z}) (Finset.disjoint_singleton.mpr hzy.symm)
        (g₁ := Z y) (g₂ := Z z)
        (fun _ _ h => by simp [Z, h y (Finset.mem_singleton_self y)])
        (fun _ _ h => by simp [Z, h z (Finset.mem_singleton_self z)])
      rw [hind, hZ_mean0 y, zero_mul]
    rw [Finset.sum_congr rfl hdiag]
    calc (H.degree x : ℝ)⁻¹ * ∑ y ∈ H.neighborFinset x, P_init.expect (fun ω => Z y ω * Z y ω)
        ≤ (H.degree x : ℝ)⁻¹ * ∑ y ∈ H.neighborFinset x, p₀⁻¹ * (g x - g y) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hZ_sq y) (by positivity)
      _ = ((H.degree x : ℝ)⁻¹ * p₀⁻¹) * localDirichlet H x g := by
          rw [← Finset.mul_sum]; unfold localDirichlet; ring
      _ ≤ (1 / (c_deg * p₀ * D)) * localDirichlet H x g := by
          refine mul_le_mul_of_nonneg_right ?_ (localDirichlet_nonneg H x g)
          have hinv : (H.degree x : ℝ)⁻¹ ≤ (c_deg * D)⁻¹ :=
            inv_anti₀ (mul_pos hc_deg hD_pos) (hdeg x).1
          calc (H.degree x : ℝ)⁻¹ * p₀⁻¹
              ≤ (c_deg * D)⁻¹ * p₀⁻¹ := mul_le_mul_of_nonneg_right hinv (by positivity)
            _ = 1 / (c_deg * p₀ * D) := by
                field_simp [ne_of_gt hc_deg, ne_of_gt hp₀, ne_of_gt hD_pos]
  have hconc := concentration_on_L_43_of_conditionP H L_sub hP hpos_deg
    P_init.w_nonneg P_init.sum_w X2
    (fun x ω => residualForm_isShiftInv H p x ω)
    (fun x ω g _ => by
      simp only [X2, SymQuadForm.eval, residualForm]
      have hrew :
          (H.degree x : ℝ) * sampleResidual H p (fun y => if ω y then 1 else 0) g x *
            sampleResidual H p (fun y => if ω y then 1 else 0) g x =
          (H.degree x : ℝ) * (sampleResidual H p (fun y => if ω y then 1 else 0) g x) ^ 2 := by
        ring
      rw [hrew]; positivity)
    (Nat.succ_pos _) cls2
    (fun c v => pi_disjoint_supp_hindep Q X2 supp2
      (fun x ω₁ ω₂ hag => by
        have hres : ∀ f : V → ℝ,
            sampleResidual H p (fun y => if ω₁ y then 1 else 0) f x =
              sampleResidual H p (fun y => if ω₂ y then 1 else 0) f x := fun f => by
          unfold sampleResidual
          congr 1
          exact Finset.sum_congr rfl fun y hy => by dsimp only; rw [hag y hy]
        have hbil : (residualForm H p x ω₁).bilin = (residualForm H p x ω₂).bilin := by
          funext f g
          simp only [residualForm, hres f, hres g]
        change residualForm H p x ω₁ = residualForm H p x ω₂
        cases h1 : residualForm H p x ω₁
        cases h2 : residualForm H p x ω₂
        rw [h1, h2] at hbil
        simp only at hbil
        subst hbil
        rfl)
      _ (fun j₁ hj₁ j₂ hj₂ hne =>
        hcls2 j₁ j₂ hne ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm)) v)
    (M := p₀⁻¹ ^ 2 * T ^ (-4 : ℤ)) (C_mean := 2 / (c_deg * p₀ * D)) (ε := 1 / (c_deg * p₀ * D))
    (by positivity) (by positivity) (by positivity)
    (fun x ω g hg => by
      simp only [X2, SymQuadForm.eval, residualForm]
      have hd_pos : (0 : ℝ) < (H.degree x : ℝ) := Nat.cast_pos.mpr (hpos_deg x)
      have hd_ne : (H.degree x : ℝ) ≠ 0 := ne_of_gt hd_pos
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq (H.neighborFinset x)
        (fun _ => (1 : ℝ))
        (fun y => ((if ω y then (1 : ℝ) else 0) / p y - 1) * (g x - g y))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
        H.card_neighborFinset_eq_degree x] at hCS
      have hterm :
          ∑ y ∈ H.neighborFinset x, (((if ω y then (1 : ℝ) else 0) / p y - 1) * (g x - g y)) ^ 2 ≤
            p₀⁻¹ ^ 2 * localDirichlet H x g := by
        unfold localDirichlet
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have habs : |((if ω y then (1 : ℝ) else 0) / p y - 1)| ≤ p₀⁻¹ := by
          rw [abs_le]
          have hinv : (p y)⁻¹ ≤ p₀⁻¹ := inv_anti₀ hp₀ (hp_bounds y).1
          have h1p₀ : 1 ≤ p₀⁻¹ := (one_le_inv₀ hp₀).mpr hp₀_le
          have hpy_pos : 0 < p y := lt_of_lt_of_le hp₀ (hp_bounds y).1
          have h1py : 1 ≤ (p y)⁻¹ := (one_le_inv₀ hpy_pos).mpr (hp_bounds y).2
          split_ifs
          · rw [one_div]; constructor <;> linarith
          · simp only [zero_div, zero_sub]; constructor <;> linarith
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg ((if ω y then (1 : ℝ) else 0) / p y - 1)]) habs
      have hrew :
          (H.degree x : ℝ) * sampleResidual H p (fun y => if ω y then 1 else 0) g x *
            sampleResidual H p (fun y => if ω y then 1 else 0) g x =
          (H.degree x : ℝ)⁻¹ *
            (∑ y ∈ H.neighborFinset x, ((if ω y then (1 : ℝ) else 0) / p y - 1) * (g x - g y)) ^ 2 := by
        unfold sampleResidual
        field_simp [hd_ne]
      rw [hrew]
      have hle_loc :
          (H.degree x : ℝ)⁻¹ *
            (∑ y ∈ H.neighborFinset x, ((if ω y then (1 : ℝ) else 0) / p y - 1) * (g x - g y)) ^ 2 ≤
            p₀⁻¹ ^ 2 * localDirichlet H x g := by
        calc _ ≤ (H.degree x : ℝ)⁻¹ * ((H.degree x : ℝ) * (p₀⁻¹ ^ 2 * localDirichlet H x g)) :=
              mul_le_mul_of_nonneg_left (hCS.trans (mul_le_mul_of_nonneg_left hterm (le_of_lt hd_pos)))
                (by positivity)
          _ = p₀⁻¹ ^ 2 * localDirichlet H x g := by field_simp [hd_ne]
      calc _ ≤ p₀⁻¹ ^ 2 * localDirichlet H x g := hle_loc
        _ ≤ p₀⁻¹ ^ 2 * (T ^ (-4 : ℤ) * dirichletEnergy H g) :=
            mul_le_mul_of_nonneg_left (hloc_T4 x g hg) (by positivity)
        _ = p₀⁻¹ ^ 2 * T ^ (-4 : ℤ) * dirichletEnergy H g := by ring)
    (fun g _ => by
      calc ∑ x : V, ∑ ω : V → Bool, P_init.w ω * (X2 x ω).eval g
          ≤ ∑ x : V, (1 / (c_deg * p₀ * D)) * localDirichlet H x g :=
            Finset.sum_le_sum fun x _ => hX2_exp x g
        _ = (1 / (c_deg * p₀ * D)) * ∑ x : V, localDirichlet H x g := (Finset.mul_sum _ _ _).symm
        _ = (2 / (c_deg * p₀ * D)) * dirichletEnergy H g := by unfold dirichletEnergy; ring)
  have hsub_ev :
      Finset.univ.filter (fun ω : V → Bool =>
        ∃ g ∈ L_sub, (3 / (c_deg * p₀ * D)) * dirichletEnergy H g <
          degreeNormSq H (sampleResidual H p (fun y => if ω y then 1 else 0) g)) ⊆
      Finset.univ.filter (fun ω : V → Bool =>
        ∃ g ∈ L_sub, (1 / (c_deg * p₀ * D)) * dirichletEnergy H g <
          |∑ x : V, ((X2 x ω).eval g - ∑ ω' : V → Bool, P_init.w ω' * (X2 x ω').eval g)|) := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨g, hg, hlt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ⟨g, hg, ?_⟩⟩
    rw [Finset.sum_sub_distrib]
    have hsum_eval :
        ∑ x : V, (X2 x ω).eval g =
          degreeNormSq H (sampleResidual H p (fun y => if ω y then 1 else 0) g) := by
      unfold degreeNormSq
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [X2, SymQuadForm.eval, residualForm]; ring
    have hsum_exp :
        ∑ x : V, ∑ ω' : V → Bool, P_init.w ω' * (X2 x ω').eval g ≤
          (2 / (c_deg * p₀ * D)) * dirichletEnergy H g := by
      calc ∑ x : V, ∑ ω' : V → Bool, P_init.w ω' * (X2 x ω').eval g
          ≤ ∑ x : V, (1 / (c_deg * p₀ * D)) * localDirichlet H x g :=
            Finset.sum_le_sum fun x _ => hX2_exp x g
        _ = (2 / (c_deg * p₀ * D)) * dirichletEnergy H g := by
            rw [← Finset.mul_sum]; unfold dirichletEnergy; ring
    rw [hsum_eval]
    have hge := le_abs_self (degreeNormSq H (sampleResidual H p (fun y => if ω y then 1 else 0) g) -
      ∑ x : V, ∑ ω' : V → Bool, P_init.w ω' * (X2 x ω').eval g)
    have h3 : (3 / (c_deg * p₀ * D)) * dirichletEnergy H g =
        (2 / (c_deg * p₀ * D)) * dirichletEnergy H g + (1 / (c_deg * p₀ * D)) * dirichletEnergy H g := by
      ring
    linarith
  calc P_init.prob _
      ≤ P_init.prob _ := FinProbSpace.prob_mono P_init hsub_ev
    _ ≤ _ := hconc
    _ ≤ 1 / 8 := bernstein_tail_le_eighth (Nat.succ_pos _) (by positivity) (by positivity)
        (by positivity) hT2 hV_card hT_large

/-- **Concentration Family 3**: eligible redraw energy `∑_{x ∈ B(ω)} E_x(g) ≤ D⁻² E(g)`. -/
theorem lemma41_conc_eligible
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L_sub : Submodule ℝ (V → ℝ))
    (rows : Finset (Finset V))
    {p₀ δ c_min D C_P T : ℝ} {M M_row M_inc : ℕ}
    (hp₀ : 0 < p₀) (hδ0 : 0 < δ) (hc_min : 0 < c_min) (hD16 : 16 ≤ D) (hT2 : 2 ≤ T)
    (hV_card : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hpos_deg : ∀ x : V, 0 < H.degree x)
    (hP : ConditionP H C_P T)
    (p : V → ℝ) (hp_bounds : ∀ x : V, p₀ ≤ p x ∧ p x ≤ 1)
    (hrow_lo : ∀ A ∈ rows, c_min * D ≤ (A.card : ℝ))
    (hrow_hi : ∀ A ∈ rows, A.card ≤ M_row)
    (hrow_inc : ∀ x : V, (rows.filter (fun A => x ∈ A)).card ≤ M_inc)
    (helig_D :
      2 * (M_inc : ℝ) * ((1 + M_inc * M_row : ℕ) : ℝ) ^ M *
        Real.exp (- p₀ ^ 2 * δ ^ 2 * (c_min * D) / 8) ≤ D ^ (-3 : ℤ))
    (hloc_T4 : ∀ x : V, ∀ g ∈ L_sub, localDirichlet H x g ≤ T ^ (-4 : ℤ) * dirichletEnergy H g)
    (hT_large : bernsteinThresh ((1 + M_inc * M_row) ^ (2 * M + 2) + 1) 1
      (2 * D ^ (-3 : ℤ)) (D ^ (-2 : ℤ) / 2) ≤ T)
    [DecidablePred (fun ω : V → Bool =>
      ∃ g ∈ L_sub, D ^ (-2 : ℤ) * dirichletEnergy H g <
        ∑ x ∈ eligibleSet rows p δ M ω, localDirichlet H x g)] :
    let Q : V → FinProbSpace Bool :=
      fun x => FinProbSpace.bernoulli (p x) (le_trans (le_of_lt hp₀) (hp_bounds x).1) (hp_bounds x).2
    (FinProbSpace.pi Q).prob
      (Finset.univ.filter (fun ω : V → Bool =>
        ∃ g ∈ L_sub, D ^ (-2 : ℤ) * dirichletEnergy H g <
          ∑ x ∈ eligibleSet rows p δ M ω, localDirichlet H x g)) ≤
      1 / 8 := by
  classical
  intro Q
  have hD_pos : 0 < D := by linarith
  let P_init := FinProbSpace.pi Q
  let X3 : V → (V → Bool) → SymQuadForm V := fun x ω =>
    scaledLocalForm H x (if x ∈ eligibleSet rows p δ M ω then 1 else 0)
  let supp3 : V → Finset V := fun x => rowBall rows x (M + 1)
  have hdeg3 : ∀ x : V,
      (Finset.univ.filter (fun y : V => y ≠ x ∧ ¬ Disjoint (supp3 x) (supp3 y))).card ≤
        (1 + M_inc * M_row) ^ (2 * M + 2) := by
    intro x
    have hsub :
        Finset.univ.filter (fun y : V => y ≠ x ∧ ¬ Disjoint (supp3 x) (supp3 y)) ⊆
          rowBall rows x (2 * M + 2) := by
      intro y hy
      have hnd := (Finset.mem_filter.mp hy).2.2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨z, hzx, hzy⟩
      have hyz : y ∈ rowBall rows z (M + 1) := (mem_rowBall_comm rows (M + 1) y z).mp hzy
      have hiter : ∀ (t : ℕ) (U₁ U₂ : Finset V), U₁ ⊆ U₂ →
          rowExpand rows t U₁ ⊆ rowExpand rows t U₂ := by
        intro t
        induction t with
        | zero => intro _ _ h; exact h
        | succ t' iht => intro U₁ U₂ h; exact rowStep_mono rows (iht U₁ U₂ h)
      have hadd : ∀ (a b : ℕ) (U : Finset V),
          rowExpand rows b (rowExpand rows a U) = rowExpand rows (a + b) U := by
        intro a b U
        induction b with
        | zero => rfl
        | succ b' ihb =>
          change rowStep rows (rowExpand rows b' (rowExpand rows a U)) =
            rowStep rows (rowExpand rows (a + b') U)
          rw [ihb]
      have hz_sub : {z} ⊆ rowBall rows x (M + 1) := Finset.singleton_subset_iff.mpr hzx
      have h1 := hiter (M + 1) {z} (rowBall rows x (M + 1)) hz_sub
      dsimp only [rowBall] at h1
      rw [hadd (M + 1) (M + 1) {x}] at h1
      have h2m : M + 1 + (M + 1) = 2 * M + 2 := by omega
      rw [h2m] at h1
      exact h1 hyz
    exact (Finset.card_le_card hsub).trans (rowBall_card_le rows hrow_hi hrow_inc x (2 * M + 2))
  obtain ⟨cls3, hcls3⟩ := exists_coloring_disjoint_supp supp3 ((1 + M_inc * M_row) ^ (2 * M + 2)) hdeg3
  have hX3_exp : ∀ (x : V) (g : V → ℝ),
      ∑ ω : V → Bool, P_init.w ω * (X3 x ω).eval g =
        P_init.prob (Finset.univ.filter (fun ω => x ∈ eligibleSet rows p δ M ω)) *
          localDirichlet H x g := by
    intro x g
    change P_init.expect (fun ω => (X3 x ω).eval g) = _
    simp_rw [X3, scaledLocalForm_eval]
    have hrew :
        (fun ω : V → Bool => (if x ∈ eligibleSet rows p δ M ω then (1 : ℝ) else 0) * localDirichlet H x g) =
        (fun ω => localDirichlet H x g *
          (if ω ∈ Finset.univ.filter (fun ω => x ∈ eligibleSet rows p δ M ω) then (1 : ℝ) else 0)) := by
      ext ω
      simp [mul_comm]
    rw [hrew, FinProbSpace.expect_smul, FinProbSpace.expect_indicator, mul_comm]
  have hel_le : ∀ x : V,
      P_init.prob (Finset.univ.filter (fun ω => x ∈ eligibleSet rows p δ M ω)) ≤ D ^ (-3 : ℤ) :=
    fun x => (eligibleSet_prob_le rows p p₀ δ (c_min * D) hp₀ hp_bounds hδ0 (mul_pos hc_min hD_pos)
      hrow_lo hrow_hi hrow_inc M x).trans helig_D
  have hconc := concentration_on_L_43_of_conditionP H L_sub hP hpos_deg
    P_init.w_nonneg P_init.sum_w X3
    (fun x ω => SymQuadForm.ofEdgeWeights_isShiftInv _)
    (fun x ω g _ => by
      rw [scaledLocalForm_eval]
      split_ifs <;> simp [localDirichlet_nonneg])
    (Nat.succ_pos _) cls3
    (fun c v => pi_disjoint_supp_hindep Q X3 supp3
      (fun x ω₁ ω₂ hag => by
        have hiff := eligibleSet_local_dependence rows p δ M x ω₁ ω₂ hag
        simp [X3, hiff])
      _ (fun j₁ hj₁ j₂ hj₂ hne =>
        hcls3 j₁ j₂ hne ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm)) v)
    (M := 1 * T ^ (-4 : ℤ)) (C_mean := 2 * D ^ (-3 : ℤ)) (ε := D ^ (-2 : ℤ) / 2)
    (by positivity) (by positivity) (by positivity)
    (fun x ω g hg => by
      rw [scaledLocalForm_eval]
      have h1 : (if x ∈ eligibleSet rows p δ M ω then (1 : ℝ) else 0) * localDirichlet H x g ≤
          localDirichlet H x g := by
        split_ifs
        · rw [one_mul]
        · rw [zero_mul]; exact localDirichlet_nonneg H x g
      simpa using h1.trans (hloc_T4 x g hg))
    (fun g _ => by
      simp_rw [hX3_exp]
      calc ∑ x : V, P_init.prob (Finset.univ.filter (fun ω => x ∈ eligibleSet rows p δ M ω)) *
              localDirichlet H x g
          ≤ ∑ x : V, D ^ (-3 : ℤ) * localDirichlet H x g :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hel_le x) (localDirichlet_nonneg H x g)
        _ = 2 * D ^ (-3 : ℤ) * dirichletEnergy H g := by
            rw [← Finset.mul_sum]; unfold dirichletEnergy; ring)
  have hsub_ev :
      Finset.univ.filter (fun ω : V → Bool =>
        ∃ g ∈ L_sub, D ^ (-2 : ℤ) * dirichletEnergy H g <
          ∑ x ∈ eligibleSet rows p δ M ω, localDirichlet H x g) ⊆
      Finset.univ.filter (fun ω : V → Bool =>
        ∃ g ∈ L_sub, (D ^ (-2 : ℤ) / 2) * dirichletEnergy H g <
          |∑ x : V, ((X3 x ω).eval g - ∑ ω' : V → Bool, P_init.w ω' * (X3 x ω').eval g)|) := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨g, hg, hlt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ⟨g, hg, ?_⟩⟩
    rw [Finset.sum_sub_distrib]
    have hsum_eval : ∑ x : V, (X3 x ω).eval g = ∑ x ∈ eligibleSet rows p δ M ω, localDirichlet H x g := by
      simp_rw [X3, scaledLocalForm_eval]
      have hpt : ∀ x : V,
          (if x ∈ eligibleSet rows p δ M ω then (1 : ℝ) else 0) * localDirichlet H x g =
            if x ∈ eligibleSet rows p δ M ω then localDirichlet H x g else 0 :=
        fun x => by split_ifs <;> ring
      simp_rw [hpt, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp
    have hsum_exp :
        ∑ x : V, ∑ ω' : V → Bool, P_init.w ω' * (X3 x ω').eval g ≤
          2 * D ^ (-3 : ℤ) * dirichletEnergy H g := by
      simp_rw [hX3_exp]
      calc _ ≤ ∑ x : V, D ^ (-3 : ℤ) * localDirichlet H x g :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hel_le x) (localDirichlet_nonneg H x g)
        _ = 2 * D ^ (-3 : ℤ) * dirichletEnergy H g := by
            rw [← Finset.mul_sum]; unfold dirichletEnergy; ring
    have h2D3 : 2 * D ^ (-3 : ℤ) ≤ D ^ (-2 : ℤ) / 2 := by
      rw [zpow_neg, zpow_neg]
      have hD3 : D ^ (3 : ℤ) = D * D ^ (2 : ℤ) := by
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
          zpow_natCast, zpow_natCast]; ring
      rw [hD3]
      have hD2 : (D ^ (2 : ℤ)) ≠ 0 := zpow_ne_zero 2 (ne_of_gt hD_pos)
      field_simp [ne_of_gt hD_pos, hD2]
      linarith
    have h2D3E : 2 * D ^ (-3 : ℤ) * dirichletEnergy H g ≤ (D ^ (-2 : ℤ) / 2) * dirichletEnergy H g :=
      mul_le_mul_of_nonneg_right h2D3 (dirichletEnergy_nonneg H g)
    rw [hsum_eval]
    have hge := le_abs_self ((∑ x ∈ eligibleSet rows p δ M ω, localDirichlet H x g) -
      ∑ x : V, ∑ ω' : V → Bool, P_init.w ω' * (X3 x ω').eval g)
    linarith
  calc P_init.prob _
      ≤ P_init.prob _ := FinProbSpace.prob_mono P_init hsub_ev
    _ ≤ _ := hconc
    _ ≤ 1 / 8 := bernstein_tail_le_eighth (Nat.succ_pos _) (by norm_num) (by positivity)
        (by positivity) hT2 hV_card hT_large

/-- **Concentration Family 4**: sampled vertex energy `∑_{x ∈ S₀} E_x(g)` concentrates within `p₀ E(g)`. -/
theorem lemma41_conc_vertexLocal
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L_sub : Submodule ℝ (V → ℝ))
    {p₀ C_P T : ℝ}
    (hp₀ : 0 < p₀) (hT2 : 2 ≤ T)
    (hV_card : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hpos_deg : ∀ x : V, 0 < H.degree x)
    (hP : ConditionP H C_P T)
    (p : V → ℝ) (hp_bounds : ∀ x : V, p₀ ≤ p x ∧ p x ≤ 1)
    (hloc_T4 : ∀ x : V, ∀ g ∈ L_sub, localDirichlet H x g ≤ T ^ (-4 : ℤ) * dirichletEnergy H g)
    (hT_large : bernsteinThresh 1 1 2 p₀ ≤ T)
    [DecidablePred (fun ω : V → Bool =>
      ∃ g ∈ L_sub, (∑ x : V, p x * localDirichlet H x g) + p₀ * dirichletEnergy H g <
        ∑ x ∈ Finset.univ.filter (fun x => ω x = true), localDirichlet H x g)] :
    let Q : V → FinProbSpace Bool :=
      fun x => FinProbSpace.bernoulli (p x) (le_trans (le_of_lt hp₀) (hp_bounds x).1) (hp_bounds x).2
    (FinProbSpace.pi Q).prob
      (Finset.univ.filter (fun ω : V → Bool =>
        ∃ g ∈ L_sub, (∑ x : V, p x * localDirichlet H x g) + p₀ * dirichletEnergy H g <
          ∑ x ∈ Finset.univ.filter (fun x => ω x = true), localDirichlet H x g)) ≤
      1 / 8 := by
  classical
  intro Q
  let P_init := FinProbSpace.pi Q
  let X4 : V → (V → Bool) → SymQuadForm V := fun x ω =>
    scaledLocalForm H x (if ω x then 1 else 0)
  let cls4 : V → Fin 1 := fun _ => ⟨0, Nat.succ_pos 0⟩
  have hX4_exp : ∀ (x : V) (g : V → ℝ),
      ∑ ω : V → Bool, P_init.w ω * (X4 x ω).eval g = p x * localDirichlet H x g := by
    intro x g
    change P_init.expect (fun ω => (X4 x ω).eval g) = _
    simp_rw [X4, scaledLocalForm_eval]
    have h1 : P_init.expect (fun ω => (if ω x then (1 : ℝ) else 0) * localDirichlet H x g) =
        (Q x).expect (fun b : Bool => localDirichlet H x g * (if b then (1 : ℝ) else 0)) := by
      have h := FinProbSpace.pi_expect_coord Q x
        (fun b : Bool => (if b then (1 : ℝ) else 0) * localDirichlet H x g)
      rw [h]; congr 1; ext b; ring
    rw [h1, FinProbSpace.expect_smul, FinProbSpace.bernoulli_expect_ind, mul_comm]
  have hconc := concentration_on_L_43_of_conditionP H L_sub hP hpos_deg
    P_init.w_nonneg P_init.sum_w X4
    (fun x ω => SymQuadForm.ofEdgeWeights_isShiftInv _)
    (fun x ω g _ => by
      rw [scaledLocalForm_eval]
      split_ifs <;> simp [localDirichlet_nonneg])
    (Nat.succ_pos 0) cls4
    (fun c v => pi_disjoint_supp_hindep Q X4 (fun x => {x})
      (fun x ω₁ ω₂ hag => by
        have hx := hag x (Finset.mem_singleton_self x)
        simp [X4, hx])
      _ (fun j₁ _ j₂ _ hne => Finset.disjoint_singleton.mpr hne) v)
    (M := 1 * T ^ (-4 : ℤ)) (C_mean := 2) (ε := p₀)
    (by positivity) (by norm_num) hp₀
    (fun x ω g hg => by
      rw [scaledLocalForm_eval]
      have h1 : (if ω x then (1 : ℝ) else 0) * localDirichlet H x g ≤ localDirichlet H x g := by
        split_ifs
        · rw [one_mul]
        · rw [zero_mul]; exact localDirichlet_nonneg H x g
      simpa using h1.trans (hloc_T4 x g hg))
    (fun g _ => by
      simp_rw [hX4_exp]
      calc ∑ x : V, p x * localDirichlet H x g
          ≤ ∑ x : V, 1 * localDirichlet H x g :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hp_bounds x).2 (localDirichlet_nonneg H x g)
        _ = 2 * dirichletEnergy H g := by simp only [one_mul]; unfold dirichletEnergy; ring)
  have hsub_ev :
      Finset.univ.filter (fun ω : V → Bool =>
        ∃ g ∈ L_sub, (∑ x : V, p x * localDirichlet H x g) + p₀ * dirichletEnergy H g <
          ∑ x ∈ Finset.univ.filter (fun x => ω x = true), localDirichlet H x g) ⊆
      Finset.univ.filter (fun ω : V → Bool =>
        ∃ g ∈ L_sub, p₀ * dirichletEnergy H g <
          |∑ x : V, ((X4 x ω).eval g - ∑ ω' : V → Bool, P_init.w ω' * (X4 x ω').eval g)|) := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨g, hg, hlt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ⟨g, hg, ?_⟩⟩
    rw [Finset.sum_sub_distrib]
    have hsum_eval :
        ∑ x : V, (X4 x ω).eval g =
          ∑ x ∈ Finset.univ.filter (fun x => ω x = true), localDirichlet H x g := by
      simp_rw [X4, scaledLocalForm_eval]
      have hpt : ∀ x : V,
          (if ω x then (1 : ℝ) else 0) * localDirichlet H x g =
            if ω x = true then localDirichlet H x g else 0 := fun x => by split_ifs <;> ring
      simp_rw [hpt, ← Finset.sum_filter]
    simp_rw [hX4_exp]
    rw [hsum_eval]
    have hge := le_abs_self ((∑ x ∈ Finset.univ.filter (fun x => ω x = true), localDirichlet H x g) -
      ∑ x : V, p x * localDirichlet H x g)
    linarith
  calc P_init.prob _
      ≤ P_init.prob _ := FinProbSpace.prob_mono P_init hsub_ev
    _ ≤ _ := hconc
    _ ≤ 1 / 8 := bernstein_tail_le_eighth (Nat.succ_pos 0) (by norm_num) (by norm_num)
        hp₀ hT2 hV_card hT_large

end Conjectures.Erdos.P585.Lemma41
