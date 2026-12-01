import New.Derivatives.Vacuum.ConjugateDatum
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.RatLevelSurj
import New.Derivatives.Vacuum.YuanZhangHeights
import New.Derivatives.Vacuum.YuanZhangHodgeBridge
import New.Derivatives.Vacuum.YuanZhangScaledBridge

/-!
# Degree-1 (`k = ℚ`) Geometric Faltings Height vs Chowla–Selberg (`ERH.ratFaltingsHeight`)

Connects the unconditional `k = ℚ` theta model `P.thetaModel_rat s` (`RatLevelSurj.lean`) and
Chowla–Selberg height `ERH.ratFaltingsHeight P` (`YuanZhangHeights.lean`) directly to the canonical
stage `ERH.canonicalCMStage P s` and the geometric bottom height
`New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P)` (`ERH.bottomCMModelFamily P`):

1. **`New.Space.norm_scale_eq_of_jetSeriesPi_eq`** &
   **`New.Space.norm_scale_eq_of_jetSeriesPi_map_conj_eq`:** entire-theta quadratic growth-rate
   uniqueness — if two nonzero finite-part vectors `F₁ ∈ V₁.finitePart` and `F₂ ∈ V₂.finitePart`
   satisfy `V₁.jetSeriesPi a₁ F₁ = (V₂.jetSeriesPi a₂ F₂).rename (Prod.map e.symm id)` (or with
   `.map (starRingEnd ℂ)` on the LHS) with nonzero scales `a₁, a₂`, then `‖a₁ w‖ = ‖a₂ (e w)‖` at
   EVERY infinite place `w`.
2. **`ERH.rawOneSidedCMThetaConjugation_rat_eq_neg_log_bigOmega`:** for ANY `P : New.Parameters ℚ`,
   ANY `s : ℕ`, and ANY `RawOneSidedCMThetaConjugation P s (fun _ ↦ P.jetScale s) F μ`, proves
   **unconditionally** that `μ ρ τ = -Real.log (P.bigOmega s)` at EVERY `ρ : F →ₐ[ℚ] ℂ` and
   EVERY `τ : P.Φ s`!
3. **`ERH.complexFaltingsHeight_bottomCMVariety_sub_ratFaltingsHeight_eq`:** rescaling
   `P.thetaModel_rat s` onto `ERH.canonicalCMStage P s`, proves **unconditionally** for EVERY
   `P : New.Parameters ℚ` and EVERY `s : ℕ` that `‖R.scale ρ τ‖ ^ 2 = (P.bigOmega s)⁻¹` at all
   `(ρ, τ)` AND
   ```
   complexFaltingsHeight (bottomCMVariety P) - ERH.ratFaltingsHeight P
     = (1 / ([P.E s : P.F] * [T : ℚ])) * Real.log |Nm_{T / ℚ}(∏ τ, β τ)|
   ```
   where `β τ` generates the `τ`-th coordinate line of `canonicalMarkedAxisLattice` over `T ≥ R.field`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space New.Arakelov
  ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical ComplexConjugate Topology

namespace New.Space

/-! ## §1. Entire-Theta Quadratic Growth-Rate Uniqueness for `Space.jetSeriesPi` -/

private lemma norm_realVac_eq_exp {ι : Type} [Fintype ι] (y : ι → ℂ) :
    ‖Fock.realVac y‖ = Real.exp (-(∑ i : ι, ‖y i‖ ^ 2) / 2) := by
  simp only [Fock.realVac, Complex.norm_exp]
  congr 1
  simp only [Complex.neg_re, Complex.div_ofNat_re, dotProduct, Complex.re_sum, Pi.star_apply,
    RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma norm_entireTheta_eq {E : Type} [Field E] [CMType E] [WeilData E]
    {V : Space E Unit 1} (f : 𝒮 V) (y : InfinitePlace E × Unit → ℂ) :
    ‖entireTheta f y‖ = ‖f (realVec y)‖ * Real.exp ((∑ p, ‖y p‖ ^ 2) / 2) := by
  rw [entireTheta, norm_div, norm_realVac_eq_exp, div_eq_mul_inv, ← Real.exp_neg, neg_div, neg_neg]

private lemma norm_apply_realVec_le {E : Type} [Field E] [CMType E] [WeilData E]
    {V : Space E Unit 1} (f : 𝒮 V) (y : InfinitePlace E × Unit → ℂ) :
    ‖f (realVec y)‖ ≤ ‖V.θ‖ * ‖f‖ := by
  rw [← V.theta_rho]
  calc ‖V.θ (V.ϱ (realVec y) f)‖ ≤ ‖V.θ‖ * ‖V.ϱ (realVec y) f‖ := V.θ.le_opNorm _
    _ = ‖V.θ‖ * ‖f‖ := by rw [V.heisenbergRep.norm_map]

private lemma vecAtPoint_eq_realVec_add_finVec {E : Type} [Field E] [CMType E] [WeilData E]
    {V : Space E Unit 1} [V.IsStd] (γ : Unit → E) :
    V.vecAtPoint γ = realVec (realImage γ) + finVec (finiteImage γ) := by
  funext i
  refine Prod.ext ?_ ?_
  · funext w
    have hne : ((WeilData.scaleIdele E).val.1 w : ℂ) ≠ 0 := by
      have h := congrFun (congrArg Prod.fst (WeilData.scaleIdele E).mul_inv) w
      exact left_ne_zero_of_mul_eq_one h
    simp [Space.vecAtPoint, Space.IsStd.point_eq_one, realVec, realImage, finVec,
      realCoord, toAdele, mul_div_cancel₀ _ hne]
    rfl
  · simp [Space.vecAtPoint, Space.IsStd.point_eq_one, realVec, finVec, finiteImage]

private lemma exists_nat_pos_norm_apply_realVec_add_nsmul
    {E : Type} [Field E] [CMType E] [WeilData E]
    {V : Space E Unit 1} [V.IsStd] {f : 𝒮 V} (hf : f ∈ V.finitePart) :
    ∃ N : ℕ, 0 < N ∧ ∀ (y : InfinitePlace E × Unit → ℂ) (γ : Unit → E),
      γ ∈ idealLattice E Unit → ∀ m : ℕ,
      ‖f (realVec (y + ((m * N : ℕ) : ℂ) • realImage γ))‖ = ‖f (realVec y)‖ := by
  have hlc : IsLocallyConstant fun x : Unit → 𝔸f E ↦ V.ϱ (finVec x) f :=
    isLocallyConstant_rho_finVec hf
  obtain ⟨N, hN_ne, hN_mem⟩ :=
    exists_natCast_smul_mem_of_isCompact E stdLattice.isCompact_stdLattice (hlc.eventually_eq 0)
  refine ⟨N, Nat.pos_of_ne_zero hN_ne, fun y γ hγ m ↦ ?_⟩
  let γ' : Unit → E := (m * N : ℕ) • γ
  have hfix : V.ϱ (finVec (finiteImage γ')) f = f := by
    have hmγ : m • γ ∈ idealLattice E Unit := (idealLattice E Unit).nsmul_mem hγ m
    have hsm : finiteImage γ' = (N : 𝔸f E) • finiteImage (m • γ) := by
      have hγ' : γ' = N • (m • γ) := by
        ext i; simp only [γ', Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul, Pi.mul_apply,
          Pi.natCast_apply]; ring
      rw [hγ', map_nsmul]
      ext i; simp [nsmul_eq_mul]
    rw [hsm]
    have hmem := hN_mem (finiteImage (m • γ)) (mem_idealLattice.1 hmγ)
    simpa [finVec_zero] using hmem
  have hreal_eq : realImage γ' = ((m * N : ℕ) : ℂ) • realImage γ := by
    ext p
    simp [γ', realImage, realCoord, toAdele, nsmul_eq_mul, mul_div_assoc]
  have hsum : V.vecAtPoint γ' + realVec y =
      realVec (y + ((m * N : ℕ) : ℂ) • realImage γ) + finVec (finiteImage γ') := by
    rw [vecAtPoint_eq_realVec_add_finVec, hreal_eq, map_add, add_comm (realVec y)]
    abel
  have h1 := V.apply_vecAtPoint_add (f := f) γ' (realVec y)
  have hnorm1 : ‖f (V.vecAtPoint γ' + realVec y)‖ = ‖f (realVec y)‖ := by
    have h := congrArg norm h1
    rw [norm_mul, Heisenberg.norm_eq_one, one_mul] at h
    exact h
  have h2 : ‖f (realVec (y + ((m * N : ℕ) : ℂ) • realImage γ) + finVec (finiteImage γ'))‖ =
      ‖f (realVec (y + ((m * N : ℕ) : ℂ) • realImage γ))‖ := by
    have hmul := V.heisenbergRep.mul
      (realVec (y + ((m * N : ℕ) : ℂ) • realImage γ)) (finVec (finiteImage γ')) f
    have hθ := congrArg (fun v ↦ ‖V.θ v‖) hmul
    simp only [V.theta_rho, map_smul, norm_smul, Heisenberg.norm_eq_one, one_mul, hfix] at hθ
    exact hθ.symm
  rw [← hnorm1, hsum, h2]

private lemma norm_le_of_norm_entireTheta_le
    {E₁ : Type} [Field E₁] [CMType E₁] [WeilData E₁]
    {V₁ : Space E₁ Unit 1} [V₁.IsStd]
    {F₁ : 𝒮 V₁} (hF₁ : F₁ ∈ V₁.finitePart) (hF₁_ne : F₁ ≠ 0)
    {a₁ b : InfinitePlace E₁ → ℂ} (ha₁ : ∀ w, a₁ w ≠ 0)
    {M₂ : ℝ} (hM₂_pos : 0 < M₂)
    (hbd : ∀ z : InfinitePlace E₁ × Unit → ℂ,
      ‖entireTheta F₁ (fun p ↦ a₁ p.1 * z p)‖ ≤
        M₂ * Real.exp ((∑ p : InfinitePlace E₁ × Unit, ‖b p.1 * z p‖ ^ 2) / 2)) :
    ∀ w : InfinitePlace E₁, ‖a₁ w‖ ≤ ‖b w‖ := by
  have hne_pt : ∃ y₀ : InfinitePlace E₁ × Unit → ℂ, F₁ (realVec y₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hF₁_ne (eq_zero_of_apply_realVec_eq_zero hall)
  obtain ⟨y₀, hy₀⟩ := hne_pt
  have hc₁ : 0 < ‖F₁ (realVec y₀)‖ := norm_pos_iff.2 hy₀
  obtain ⟨N, hN_pos, hN_per⟩ := exists_nat_pos_norm_apply_realVec_add_nsmul hF₁
  have hlat_le : ∀ l ∈ realLattice E₁ Unit,
      ∑ p : InfinitePlace E₁ × Unit, ‖l p‖ ^ 2 ≤
        ∑ p : InfinitePlace E₁ × Unit, (‖b p.1‖ / ‖a₁ p.1‖) ^ 2 * ‖l p‖ ^ 2 := by
    intro l hl
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hl
    let L : InfinitePlace E₁ × Unit → ℂ := realImage γ
    let ratio (p : InfinitePlace E₁ × Unit) : ℂ := b p.1 / a₁ p.1
    have hstep (m : ℕ) :
        Real.log ‖F₁ (realVec y₀)‖ +
          (∑ p : InfinitePlace E₁ × Unit, ‖y₀ p + ((m * N : ℕ) : ℂ) * L p‖ ^ 2) / 2 ≤
        Real.log M₂ +
          (∑ p : InfinitePlace E₁ × Unit,
            ‖ratio p * (y₀ p + ((m * N : ℕ) : ℂ) * L p)‖ ^ 2) / 2 := by
      let z_m : InfinitePlace E₁ × Unit → ℂ :=
        fun p ↦ (y₀ p + ((m * N : ℕ) : ℂ) * L p) / a₁ p.1
      have h1 := hbd z_m
      rw [norm_entireTheta_eq] at h1
      have ha1_z (p : InfinitePlace E₁ × Unit) :
          a₁ p.1 * z_m p = y₀ p + ((m * N : ℕ) : ℂ) * L p :=
        mul_div_cancel₀ _ (ha₁ p.1)
      have hF1_eq : ‖F₁ (realVec (fun p ↦ a₁ p.1 * z_m p))‖ = ‖F₁ (realVec y₀)‖ := by
        have harg : (fun p ↦ a₁ p.1 * z_m p) = y₀ + ((m * N : ℕ) : ℂ) • L := by
          ext p; exact ha1_z p
        rw [harg]
        exact hN_per y₀ γ hγ m
      have hsum1 : ∑ p : InfinitePlace E₁ × Unit, ‖a₁ p.1 * z_m p‖ ^ 2 =
          ∑ p : InfinitePlace E₁ × Unit, ‖y₀ p + ((m * N : ℕ) : ℂ) * L p‖ ^ 2 :=
        Finset.sum_congr rfl fun p _ ↦ by rw [ha1_z p]
      have hsum2 : ∑ p : InfinitePlace E₁ × Unit, ‖b p.1 * z_m p‖ ^ 2 =
          ∑ p : InfinitePlace E₁ × Unit, ‖ratio p * (y₀ p + ((m * N : ℕ) : ℂ) * L p)‖ ^ 2 :=
        Finset.sum_congr rfl fun p _ ↦ by congr 2; dsimp only [ratio, z_m]; ring
      rw [hF1_eq, hsum1, hsum2] at h1
      have hlog := Real.log_le_log (mul_pos hc₁ (Real.exp_pos _)) h1
      rwa [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul hM₂_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    by_contra hlt
    push Not at hlt
    let A : ℝ := ∑ p : InfinitePlace E₁ × Unit, ‖L p‖ ^ 2
    let B : ℝ := ∑ p : InfinitePlace E₁ × Unit, (‖b p.1‖ / ‖a₁ p.1‖) ^ 2 * ‖L p‖ ^ 2
    have hgap : 0 < A - B := sub_pos.2 hlt
    let K_lin : ℝ := ∑ p : InfinitePlace E₁ × Unit,
      (1 + ‖ratio p‖ ^ 2) * (2 * ‖y₀ p‖ * ‖L p‖ + ‖y₀ p‖ ^ 2)
    let C_const : ℝ := |Real.log M₂ - Real.log ‖F₁ (realVec y₀)‖| + K_lin / 2
    obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (2 * (C_const + 1) / (A - B)))
    have hm_pos : 0 < m := by
      have : (1 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
      exact_mod_cast (by linarith : (0 : ℝ) < m)
    have hmn_ge : (m : ℝ) ≤ ((m * N : ℕ) : ℝ) := by
      have : m ≤ m * N := Nat.le_mul_of_pos_right m hN_pos
      exact_mod_cast this
    have hmn_pos : (0 : ℝ) < ((m * N : ℕ) : ℝ) := lt_of_lt_of_le (Nat.cast_pos.2 hm_pos) hmn_ge
    have hmn_ge1 : (1 : ℝ) ≤ ((m * N : ℕ) : ℝ) := by
      have : 1 ≤ m * N := Nat.mul_pos hm_pos hN_pos
      exact_mod_cast this
    have hquad_lo (p : InfinitePlace E₁ × Unit) :
        ((m * N : ℕ) : ℝ) ^ 2 * ‖L p‖ ^ 2 -
          ((m * N : ℕ) : ℝ) * (2 * ‖y₀ p‖ * ‖L p‖ + ‖y₀ p‖ ^ 2) ≤
        ‖y₀ p + ((m * N : ℕ) : ℂ) * L p‖ ^ 2 := by
      have htri : ((m * N : ℕ) : ℝ) * ‖L p‖ - ‖y₀ p‖ ≤ ‖y₀ p + ((m * N : ℕ) : ℂ) * L p‖ := by
        have h1 := norm_sub_norm_le (((m * N : ℕ) : ℂ) * L p) (-y₀ p)
        simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_natCast] at h1
        rwa [add_comm] at h1
      have hsq : (((m * N : ℕ) : ℝ) * ‖L p‖ - ‖y₀ p‖) ^ 2 ≤
          ‖y₀ p + ((m * N : ℕ) : ℂ) * L p‖ ^ 2 := by
        by_cases hneg : 0 ≤ ((m * N : ℕ) : ℝ) * ‖L p‖ - ‖y₀ p‖
        · exact pow_le_pow_left₀ hneg htri 2
        · have h2 : 0 ≤ ‖y₀ p‖ - ((m * N : ℕ) : ℝ) * ‖L p‖ := by linarith
          have htri2 : ‖y₀ p‖ - ((m * N : ℕ) : ℝ) * ‖L p‖ ≤ ‖y₀ p + ((m * N : ℕ) : ℂ) * L p‖ := by
            have h1 := norm_sub_norm_le (y₀ p) (-(((m * N : ℕ) : ℂ) * L p))
            simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_natCast] at h1
            exact h1
          have h3 := pow_le_pow_left₀ h2 htri2 2
          linarith [show (‖y₀ p‖ - ((m * N : ℕ) : ℝ) * ‖L p‖) ^ 2 =
            (((m * N : ℕ) : ℝ) * ‖L p‖ - ‖y₀ p‖) ^ 2 by ring]
      nlinarith [sq_nonneg ‖y₀ p‖]
    have hquad_hi (p : InfinitePlace E₁ × Unit) :
        ‖y₀ p + ((m * N : ℕ) : ℂ) * L p‖ ^ 2 ≤
          ((m * N : ℕ) : ℝ) ^ 2 * ‖L p‖ ^ 2 +
            ((m * N : ℕ) : ℝ) * (2 * ‖y₀ p‖ * ‖L p‖ + ‖y₀ p‖ ^ 2) := by
      have htri : ‖y₀ p + ((m * N : ℕ) : ℂ) * L p‖ ≤ ‖y₀ p‖ + ((m * N : ℕ) : ℝ) * ‖L p‖ := by
        calc ‖y₀ p + ((m * N : ℕ) : ℂ) * L p‖ ≤ ‖y₀ p‖ + ‖((m * N : ℕ) : ℂ) * L p‖ := norm_add_le _ _
          _ = ‖y₀ p‖ + ((m * N : ℕ) : ℝ) * ‖L p‖ := by rw [norm_mul, Complex.norm_natCast]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg ‖y₀ p‖]
    have hS1 : ((m * N : ℕ) : ℝ) ^ 2 * A -
        ((m * N : ℕ) : ℝ) * ∑ p, (2 * ‖y₀ p‖ * ‖L p‖ + ‖y₀ p‖ ^ 2) ≤
        ∑ p, ‖y₀ p + ((m * N : ℕ) : ℂ) * L p‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun p _ ↦ hquad_lo p
    have hS2 : ∑ p, ‖ratio p * (y₀ p + ((m * N : ℕ) : ℂ) * L p)‖ ^ 2 ≤
        ((m * N : ℕ) : ℝ) ^ 2 * B +
          ((m * N : ℕ) : ℝ) * ∑ p, ‖ratio p‖ ^ 2 * (2 * ‖y₀ p‖ * ‖L p‖ + ‖y₀ p‖ ^ 2) := by
      have hrw : ∀ p, ‖ratio p * (y₀ p + ((m * N : ℕ) : ℂ) * L p)‖ ^ 2 =
          ‖ratio p‖ ^ 2 * ‖y₀ p + ((m * N : ℕ) : ℂ) * L p‖ ^ 2 := fun p ↦ by
        rw [norm_mul, mul_pow]
      simp_rw [hrw]
      have hB_eq : B = ∑ p, ‖ratio p‖ ^ 2 * ‖L p‖ ^ 2 :=
        Finset.sum_congr rfl fun p _ ↦ by simp [ratio]
      rw [hB_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (hquad_hi p) (sq_nonneg ‖ratio p‖)
      linarith
    have hK_eq : ∑ p, (2 * ‖y₀ p‖ * ‖L p‖ + ‖y₀ p‖ ^ 2) +
        ∑ p, ‖ratio p‖ ^ 2 * (2 * ‖y₀ p‖ * ‖L p‖ + ‖y₀ p‖ ^ 2) = K_lin := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hmain := hstep m
    have hcontra : ((m * N : ℕ) : ℝ) ^ 2 * (A - B) / 2 ≤
        Real.log M₂ - Real.log ‖F₁ (realVec y₀)‖ + ((m * N : ℕ) : ℝ) * K_lin / 2 := by
      have hmulK : ((m * N : ℕ) : ℝ) * (∑ p, (2 * ‖y₀ p‖ * ‖L p‖ + ‖y₀ p‖ ^ 2) +
          ∑ p, ‖ratio p‖ ^ 2 * (2 * ‖y₀ p‖ * ‖L p‖ + ‖y₀ p‖ ^ 2)) =
          ((m * N : ℕ) : ℝ) * K_lin := congrArg (((m * N : ℕ) : ℝ) * ·) hK_eq
      linarith [hmain, hS1, hS2, hmulK]
    have hdiv : ((m * N : ℕ) : ℝ) * ((A - B) / 2) ≤ C_const := by
      have h1 : ((m * N : ℕ) : ℝ) * ((A - B) / 2) ≤
          (Real.log M₂ - Real.log ‖F₁ (realVec y₀)‖) / ((m * N : ℕ) : ℝ) + K_lin / 2 := by
        have h2 := div_le_div_of_nonneg_right hcontra hmn_pos.le
        have hL : ((m * N : ℕ) : ℝ) ^ 2 * (A - B) / 2 / ((m * N : ℕ) : ℝ) =
            ((m * N : ℕ) : ℝ) * ((A - B) / 2) := by field_simp [hmn_pos.ne']
        have hR : (Real.log M₂ - Real.log ‖F₁ (realVec y₀)‖ + ((m * N : ℕ) : ℝ) * K_lin / 2) /
            ((m * N : ℕ) : ℝ) =
            (Real.log M₂ - Real.log ‖F₁ (realVec y₀)‖) / ((m * N : ℕ) : ℝ) + K_lin / 2 := by
          field_simp [hmn_pos.ne']
        rw [hL, hR] at h2
        exact h2
      have h3 : (Real.log M₂ - Real.log ‖F₁ (realVec y₀)‖) / ((m * N : ℕ) : ℝ) ≤
          |Real.log M₂ - Real.log ‖F₁ (realVec y₀)‖| := by
        calc (Real.log M₂ - Real.log ‖F₁ (realVec y₀)‖) / ((m * N : ℕ) : ℝ)
            ≤ |Real.log M₂ - Real.log ‖F₁ (realVec y₀)‖| / ((m * N : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (le_abs_self _) hmn_pos.le
          _ ≤ |Real.log M₂ - Real.log ‖F₁ (realVec y₀)‖| / 1 :=
              div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hmn_ge1
          _ = |Real.log M₂ - Real.log ‖F₁ (realVec y₀)‖| := div_one _
      dsimp only [C_const]
      linarith [h1, h3]
    have hm_gt : 2 * (C_const + 1) / (A - B) < ((m * N : ℕ) : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm) hmn_ge
    have hmul := mul_lt_mul_of_pos_right hm_gt (half_pos hgap)
    have hsimpl : 2 * (C_const + 1) / (A - B) * ((A - B) / 2) = C_const + 1 := by
      field_simp [hgap.ne']
    linarith
  have hrat_le : ∀ v ∈ Submodule.span ℚ (realLattice E₁ Unit : Set (InfinitePlace E₁ × Unit → ℂ)),
      ∑ p : InfinitePlace E₁ × Unit, ‖v p‖ ^ 2 ≤
        ∑ p : InfinitePlace E₁ × Unit, (‖b p.1‖ / ‖a₁ p.1‖) ^ 2 * ‖v p‖ ^ 2 := by
    intro v hv
    obtain ⟨n_den, hn_pos, l, hl, hEq⟩ :
        ∃ (n_den : ℕ) (_ : 0 < n_den) (l : InfinitePlace E₁ × Unit → ℂ),
          l ∈ realLattice E₁ Unit ∧ (n_den : ℂ) • v = l := by
      induction hv using Submodule.span_induction with
      | mem x hx => exact ⟨1, Nat.one_pos, x, hx, by simp⟩
      | zero => exact ⟨1, Nat.one_pos, 0, Submodule.zero_mem _, by simp⟩
      | add x y _ _ ihx ihy =>
        obtain ⟨nx, hnx, lx, hlx, hx⟩ := ihx
        obtain ⟨ny, hny, ly, hly, hy⟩ := ihy
        refine ⟨nx * ny, Nat.mul_pos hnx hny, (ny : ℤ) • lx + (nx : ℤ) • ly,
          Submodule.add_mem _ (Submodule.smul_mem _ _ hlx) (Submodule.smul_mem _ _ hly), ?_⟩
        ext p
        have hxp := congrFun hx p
        have hyp := congrFun hy p
        simp only [Pi.add_apply, Pi.smul_apply] at hxp hyp ⊢
        simp only [smul_eq_mul, zsmul_eq_mul, Nat.cast_mul, Int.cast_natCast] at hxp hyp ⊢
        linear_combination (ny : ℂ) * hxp + (nx : ℂ) * hyp
      | smul q x _ ihx =>
        obtain ⟨nx, hnx, lx, hlx, hx⟩ := ihx
        refine ⟨q.den * nx, Nat.mul_pos q.pos hnx, q.num • lx, Submodule.smul_mem _ _ hlx, ?_⟩
        ext p
        have hxp := congrFun hx p
        simp only [Pi.smul_apply] at hxp ⊢
        simp only [smul_eq_mul, zsmul_eq_mul, Nat.cast_mul, Rat.smul_def] at hxp ⊢
        have hq : (q.den : ℂ) * (q : ℂ) = (q.num : ℂ) := by
          have hqQ : (q.den : ℚ) * q = q.num := by rw [mul_comm]; exact Rat.mul_den_eq_num q
          exact_mod_cast hqQ
        calc ((q.den : ℂ) * (nx : ℂ)) * ((q : ℂ) * x p)
            = ((q.den : ℂ) * (q : ℂ)) * ((nx : ℂ) * x p) := by ring
          _ = (q.num : ℂ) * lx p := by rw [hq, hxp]
    have h1 := hlat_le l hl
    have hnorm_l (p : InfinitePlace E₁ × Unit) : ‖l p‖ ^ 2 = (n_den : ℝ) ^ 2 * ‖v p‖ ^ 2 := by
      have hp := congrFun hEq p
      simp only [Pi.smul_apply, smul_eq_mul] at hp
      rw [← hp, norm_mul, mul_pow, Complex.norm_natCast]
    simp_rw [hnorm_l, ← mul_assoc, mul_comm ((‖b _‖ / ‖a₁ _‖) ^ 2), mul_assoc, ← Finset.mul_sum] at h1
    exact le_of_mul_le_mul_left h1 (pow_pos (Nat.cast_pos.2 hn_pos) 2)
  have hdense : Dense (Submodule.span ℚ (realLattice E₁ Unit : Set (InfinitePlace E₁ × Unit → ℂ)) :
      Set (InfinitePlace E₁ × Unit → ℂ)) := by
    have htop : Submodule.span ℝ (realLattice E₁ Unit : Set (InfinitePlace E₁ × Unit → ℂ)) = ⊤ :=
      IsZLattice.span_top
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx : x ∈ Submodule.span ℝ (realLattice E₁ Unit : Set (InfinitePlace E₁ × Unit → ℂ)) := by
      rw [htop]; trivial
    rw [Submodule.mem_span_iff_exists_finset_subset] at hx
    obtain ⟨f, s_fin, hs_sub, -, rfl⟩ := hx
    by_cases hs_emp : s_fin = ∅
    · subst hs_emp; exact ⟨0, Submodule.zero_mem _, by simpa using hε⟩
    have hM_pos : 0 < ∑ y ∈ s_fin, (‖y‖ + 1) :=
      Finset.sum_pos (fun y _ ↦ by positivity) (Finset.nonempty_iff_ne_empty.2 hs_emp)
    have happrox (y : InfinitePlace E₁ × Unit → ℂ) :
        ∃ q : ℚ, |f y - (q : ℝ)| < ε / ∑ z ∈ s_fin, (‖z‖ + 1) := by
      have hpos : 0 < ε / ∑ z ∈ s_fin, (‖z‖ + 1) := div_pos hε hM_pos
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show f y - ε / ∑ z ∈ s_fin, (‖z‖ + 1) < f y by linarith)
      exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    choose q hq using happrox
    refine ⟨∑ y ∈ s_fin, (q y) • y, Submodule.sum_mem _ fun y hy ↦
      Submodule.smul_mem _ (q y) (Submodule.subset_span (hs_sub hy)), ?_⟩
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ y ∈ s_fin, (f y • y - q y • y)‖
        ≤ ∑ y ∈ s_fin, ‖f y • y - q y • y‖ := norm_sum_le _ _
      _ = ∑ y ∈ s_fin, |f y - (q y : ℝ)| * ‖y‖ := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [show (q y : ℚ) • y = (q y : ℝ) • y from Rat.cast_smul_eq_qsmul ℝ (q y) y,
            ← sub_smul, norm_smul, Real.norm_eq_abs]
      _ < ∑ y ∈ s_fin, (ε / ∑ z ∈ s_fin, (‖z‖ + 1)) * (‖y‖ + 1) := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.2 hs_emp) fun y _ ↦ ?_
          calc |f y - (q y : ℝ)| * ‖y‖
              ≤ |f y - (q y : ℝ)| * (‖y‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            _ < (ε / ∑ z ∈ s_fin, (‖z‖ + 1)) * (‖y‖ + 1) :=
                mul_lt_mul_of_pos_right (hq y) (by positivity)
      _ = ε := by rw [← Finset.mul_sum, div_mul_cancel₀ _ hM_pos.ne']
  have hall_le : ∀ v : InfinitePlace E₁ × Unit → ℂ,
      ∑ p : InfinitePlace E₁ × Unit, ‖v p‖ ^ 2 ≤
        ∑ p : InfinitePlace E₁ × Unit, (‖b p.1‖ / ‖a₁ p.1‖) ^ 2 * ‖v p‖ ^ 2 := by
    have hclosed : IsClosed {v : InfinitePlace E₁ × Unit → ℂ |
        ∑ p : InfinitePlace E₁ × Unit, ‖v p‖ ^ 2 ≤
          ∑ p : InfinitePlace E₁ × Unit, (‖b p.1‖ / ‖a₁ p.1‖) ^ 2 * ‖v p‖ ^ 2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    intro v
    exact hclosed.closure_subset_iff.2 hrat_le (hdense v)
  intro w
  have hw := hall_le (Pi.single (w, ()) 1)
  have hL : ∑ p : InfinitePlace E₁ × Unit,
      ‖(Pi.single (w, ()) (1 : ℂ) : InfinitePlace E₁ × Unit → ℂ) p‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (w, ())]
    · simp
    · intro p _ hp; simp [Pi.single_eq_of_ne hp]
    · simp
  have hR : ∑ p : InfinitePlace E₁ × Unit,
      (‖b p.1‖ / ‖a₁ p.1‖) ^ 2 *
        ‖(Pi.single (w, ()) (1 : ℂ) : InfinitePlace E₁ × Unit → ℂ) p‖ ^ 2 =
      (‖b w‖ / ‖a₁ w‖) ^ 2 := by
    rw [Finset.sum_eq_single (w, ())]
    · simp
    · intro p _ hp; simp [Pi.single_eq_of_ne hp]
    · simp
  rw [hL, hR] at hw
  have h1 : 1 ≤ ‖b w‖ / ‖a₁ w‖ := by
    nlinarith [div_nonneg (norm_nonneg (b w)) (norm_nonneg (a₁ w))]
  exact (one_le_div (norm_pos_iff.2 (ha₁ w))).1 h1

private lemma hasSum_coeff_taylorAtZero_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (taylorAtZero f)) (f 1) := by
  have hps : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 (2 : NNReal)) 0 (2 : NNReal) :=
    (hf.diffContOnCl (s := Metric.ball 0 (2 : NNReal))).hasFPowerSeriesOnBall (by norm_num)
  have hsum : HasSum (fun n : ℕ ↦ cauchyPowerSeries f 0 (2 : NNReal) n (fun _ ↦ (1 : ℂ)))
      (f (0 + 1)) :=
    hps.hasSum (by
      rw [Metric.mem_eball, edist_zero_right, eNorm_one]
      exact_mod_cast (by norm_num : (1 : NNReal) < 2))
  have hterm (n : ℕ) :
      cauchyPowerSeries f 0 (2 : NNReal) n (fun _ ↦ (1 : ℂ)) =
        PowerSeries.coeff n (taylorAtZero f) := by
    have h1 : iteratedDeriv n f 0 =
        (n.factorial : ℂ) * cauchyPowerSeries f 0 (2 : NNReal) n (fun _ ↦ 1) := by
      simpa [iteratedDeriv, nsmul_eq_mul] using (hps.factorial_smul 1 n).symm
    simp only [taylorAtZero, PowerSeries.coeff_mk, h1]
    exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))).symm
  simpa only [zero_add, hterm] using hsum

/-- **Entire-theta quadratic growth-rate uniqueness for `Space.jetSeriesPi`:**
if two nonzero finite-part vectors `F₁ ∈ V₁.finitePart` and `F₂ ∈ V₂.finitePart` on standard
rank-1 spaces satisfy `V₁.jetSeriesPi a₁ F₁ = (V₂.jetSeriesPi a₂ F₂).rename (Prod.map e.symm id)`
with nonzero scales `a₁, a₂`, then `‖a₁ w‖ = ‖a₂ (e w)‖` at EVERY infinite place `w`! -/
theorem norm_scale_eq_of_jetSeriesPi_eq
    {E₁ E₂ : Type} [Field E₁] [CMType E₁] [WeilData E₁] [Field E₂] [CMType E₂] [WeilData E₂]
    {V₁ : Space E₁ Unit 1} [V₁.IsStd] {V₂ : Space E₂ Unit 1} [V₂.IsStd]
    {F₁ : 𝒮 V₁} (hF₁ : F₁ ∈ V₁.finitePart) (hF₁_ne : F₁ ≠ 0)
    {F₂ : 𝒮 V₂} (hF₂ : F₂ ∈ V₂.finitePart) (hF₂_ne : F₂ ≠ 0)
    {e : InfinitePlace E₁ ≃ InfinitePlace E₂}
    {a₁ : InfinitePlace E₁ → ℂ} {a₂ : InfinitePlace E₂ → ℂ}
    (ha₁ : ∀ w, a₁ w ≠ 0) (ha₂ : ∀ w, a₂ w ≠ 0)
    (hjet : V₁.jetSeriesPi a₁ F₁ = (V₂.jetSeriesPi a₂ F₂).rename (Prod.map e.symm id)) :
    ∀ w : InfinitePlace E₁, ‖a₁ w‖ = ‖a₂ (e w)‖ := by
  have heq_fn (z : InfinitePlace E₁ × Unit → ℂ) :
      entireTheta F₁ (fun p ↦ a₁ p.1 * z p) =
        entireTheta F₂ (fun p ↦ a₂ p.1 * z (e.symm p.1, p.2)) := by
    let g₁ (t : ℂ) : ℂ := entireTheta F₁ (fun p ↦ a₁ p.1 * (t * z p))
    let g₂ (t : ℂ) : ℂ := entireTheta F₂ (fun p ↦ a₂ p.1 * (t * z (e.symm p.1, p.2)))
    have hg₁_diff : Differentiable ℂ g₁ := by
      have hd := V₁.differentiable_entireTheta rfl (projReal_eq_self_of_mem_finitePart hF₁)
      have hlin : Differentiable ℂ (fun t : ℂ ↦ fun p : InfinitePlace E₁ × Unit ↦ a₁ p.1 * (t * z p)) :=
        differentiable_pi.2 fun p ↦ (differentiable_id.mul_const _).const_mul _
      exact hd.comp hlin
    have hg₂_diff : Differentiable ℂ g₂ := by
      have hd := V₂.differentiable_entireTheta rfl (projReal_eq_self_of_mem_finitePart hF₂)
      have hlin : Differentiable ℂ (fun t : ℂ ↦ fun p : InfinitePlace E₂ × Unit ↦
          a₂ p.1 * (t * z (e.symm p.1, p.2))) :=
        differentiable_pi.2 fun p ↦ (differentiable_id.mul_const _).const_mul _
      exact hd.comp hlin
    have htay : taylorAtZero g₁ = taylorAtZero g₂ := by
      rw [V₁.taylor_line_eq_subst_jetSeriesPi hF₁ a₁ z,
        V₂.taylor_line_eq_subst_jetSeriesPi hF₂ a₂ (fun p ↦ z (e.symm p.1, p.2)), hjet]
      have ha : MvPowerSeries.HasSubst (fun p : InfinitePlace E₁ × Unit ↦
          linearSeries fun _ : Unit ↦ z p) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [linearSeries]
      rw [MvPowerSeries.rename_eq_subst,
        MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp (Prod.map e.symm id)) ha]
      congr 1; funext p
      exact MvPowerSeries.subst_X ha (Prod.map e.symm id p)
    have hs1 := hasSum_coeff_taylorAtZero_of_differentiable hg₁_diff
    have hs2 := hasSum_coeff_taylorAtZero_of_differentiable hg₂_diff
    rw [htay] at hs1
    simpa [g₁, g₂] using hs1.unique hs2
  have hle₁ := norm_le_of_norm_entireTheta_le hF₁ hF₁_ne ha₁
    (show 0 < ‖V₂.θ‖ * ‖F₂‖ + 1 by positivity) (b := fun w ↦ a₂ (e w)) fun z ↦ by
      rw [heq_fn z, norm_entireTheta_eq]
      have hsum : ∑ p : InfinitePlace E₂ × Unit, ‖a₂ p.1 * z (e.symm p.1, p.2)‖ ^ 2 =
          ∑ p : InfinitePlace E₁ × Unit, ‖a₂ (e p.1) * z p‖ ^ 2 := by
        refine (Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl Unit)) _ _ fun p ↦ ?_).symm
        simp
      rw [hsum]
      gcongr
      exact (norm_apply_realVec_le F₂ _).trans (by linarith)
  have hle₂ := norm_le_of_norm_entireTheta_le hF₂ hF₂_ne ha₂
    (show 0 < ‖V₁.θ‖ * ‖F₁‖ + 1 by positivity) (b := fun w ↦ a₁ (e.symm w)) fun z ↦ by
      have h := (heq_fn (fun p ↦ z (e p.1, p.2))).symm
      simp only [Equiv.apply_symm_apply] at h
      rw [h, norm_entireTheta_eq]
      have hsum : ∑ p : InfinitePlace E₁ × Unit, ‖a₁ p.1 * z (e p.1, p.2)‖ ^ 2 =
          ∑ p : InfinitePlace E₂ × Unit, ‖a₁ (e.symm p.1) * z p‖ ^ 2 := by
        refine Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl Unit)) _ _ fun p ↦ ?_
        change ‖a₁ p.1 * z (e p.1, p.2)‖ ^ 2 = ‖a₁ (e.symm (e p.1)) * z (e p.1, p.2)‖ ^ 2
        rw [Equiv.symm_apply_apply]
      rw [hsum]
      gcongr
      exact (norm_apply_realVec_le F₁ _).trans (by linarith)
  intro w
  exact le_antisymm (hle₁ w) (by simpa only [Equiv.symm_apply_apply] using hle₂ (e w))

/-- Complex-conjugate counterpart of `norm_scale_eq_of_jetSeriesPi_eq`: if
`(V₁.jetSeriesPi a₁ F₁).map (starRingEnd ℂ) = (V₂.jetSeriesPi a₂ F₂).rename (Prod.map e.symm id)`,
then `‖a₁ w‖ = ‖a₂ (e w)‖` at EVERY infinite place `w`. -/
theorem norm_scale_eq_of_jetSeriesPi_map_conj_eq
    {E₁ E₂ : Type} [Field E₁] [CMType E₁] [WeilData E₁] [Field E₂] [CMType E₂] [WeilData E₂]
    {V₁ : Space E₁ Unit 1} [V₁.IsStd] {V₂ : Space E₂ Unit 1} [V₂.IsStd]
    {F₁ : 𝒮 V₁} (hF₁ : F₁ ∈ V₁.finitePart) (hF₁_ne : F₁ ≠ 0)
    {F₂ : 𝒮 V₂} (hF₂ : F₂ ∈ V₂.finitePart) (hF₂_ne : F₂ ≠ 0)
    {e : InfinitePlace E₁ ≃ InfinitePlace E₂}
    {a₁ : InfinitePlace E₁ → ℂ} {a₂ : InfinitePlace E₂ → ℂ}
    (ha₁ : ∀ w, a₁ w ≠ 0) (ha₂ : ∀ w, a₂ w ≠ 0)
    (hjet : (V₁.jetSeriesPi a₁ F₁).map (starRingEnd ℂ) =
      (V₂.jetSeriesPi a₂ F₂).rename (Prod.map e.symm id)) :
    ∀ w : InfinitePlace E₁, ‖a₁ w‖ = ‖a₂ (e w)‖ := by
  have heq_fn (z : InfinitePlace E₁ × Unit → ℂ) :
      conj (entireTheta F₁ (fun p ↦ a₁ p.1 * conj (z p))) =
        entireTheta F₂ (fun p ↦ a₂ p.1 * z (e.symm p.1, p.2)) := by
    let h₁ (t : ℂ) : ℂ := entireTheta F₁ (fun p ↦ a₁ p.1 * (t * conj (z p)))
    let g₂ (t : ℂ) : ℂ := entireTheta F₂ (fun p ↦ a₂ p.1 * (t * z (e.symm p.1, p.2)))
    have hh₁_diff : Differentiable ℂ h₁ := by
      have hd := V₁.differentiable_entireTheta rfl (projReal_eq_self_of_mem_finitePart hF₁)
      have hlin : Differentiable ℂ (fun t : ℂ ↦ fun p : InfinitePlace E₁ × Unit ↦
          a₁ p.1 * (t * conj (z p))) :=
        differentiable_pi.2 fun p ↦ (differentiable_id.mul_const _).const_mul _
      exact hd.comp hlin
    have hg₂_diff : Differentiable ℂ g₂ := by
      have hd := V₂.differentiable_entireTheta rfl (projReal_eq_self_of_mem_finitePart hF₂)
      have hlin : Differentiable ℂ (fun t : ℂ ↦ fun p : InfinitePlace E₂ × Unit ↦
          a₂ p.1 * (t * z (e.symm p.1, p.2))) :=
        differentiable_pi.2 fun p ↦ (differentiable_id.mul_const _).const_mul _
      exact hd.comp hlin
    have hmap : (taylorAtZero h₁).map (starRingEnd ℂ) = taylorAtZero g₂ := by
      rw [V₁.taylor_line_eq_subst_jetSeriesPi hF₁ a₁ (fun p ↦ conj (z p)),
        V₂.taylor_line_eq_subst_jetSeriesPi hF₂ a₂ (fun p ↦ z (e.symm p.1, p.2))]
      have ha_conj : MvPowerSeries.HasSubst (fun p : InfinitePlace E₁ × Unit ↦
          linearSeries fun _ : Unit ↦ conj (z p)) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [linearSeries]
      have ha_z : MvPowerSeries.HasSubst (fun p : InfinitePlace E₁ × Unit ↦
          linearSeries fun _ : Unit ↦ z p) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [linearSeries]
      have hsub : ((V₁.jetSeriesPi a₁ F₁).subst fun p ↦ linearSeries fun _ : Unit ↦ conj (z p)).map
          (starRingEnd ℂ) =
          ((V₁.jetSeriesPi a₁ F₁).map (starRingEnd ℂ)).subst fun p ↦
            linearSeries fun _ : Unit ↦ z p := by
        rw [MvPowerSeries.map_subst ha_conj]
        congr 1; funext p
        simp only [linearSeries, map_sum, MvPowerSeries.smul_eq_C_mul, map_mul,
          MvPowerSeries.map_C, MvPowerSeries.map_X, starRingEnd_self_apply]
      change MvPowerSeries.map (starRingEnd ℂ) _ = _
      rw [show MvPowerSeries.map (starRingEnd ℂ)
            ((V₁.jetSeriesPi a₁ F₁).subst fun p ↦ linearSeries fun _ : Unit ↦ conj (z p)) =
            ((V₁.jetSeriesPi a₁ F₁).map (starRingEnd ℂ)).subst fun p ↦
              linearSeries fun _ : Unit ↦ z p from hsub, hjet,
        MvPowerSeries.rename_eq_subst,
        MvPowerSeries.subst_comp_subst_apply
          (MvPowerSeries.HasSubst.X_comp (Prod.map e.symm id)) ha_z]
      congr 1; funext p
      exact MvPowerSeries.subst_X ha_z (Prod.map e.symm id p)
    have hh_sum := hasSum_coeff_taylorAtZero_of_differentiable hh₁_diff
    have hg_sum := hasSum_coeff_taylorAtZero_of_differentiable hg₂_diff
    have hconj : HasSum (fun n : ℕ ↦ conj (PowerSeries.coeff n (taylorAtZero h₁))) (conj (h₁ 1)) := by
      have h1 := Complex.continuous_conj.continuousAt.tendsto.comp hh_sum
      have heq : (⇑(starRingEnd ℂ) ∘ fun s : Finset ℕ ↦
            ∑ n ∈ s, PowerSeries.coeff n (taylorAtZero h₁)) =
          fun s : Finset ℕ ↦ ∑ n ∈ s, conj (PowerSeries.coeff n (taylorAtZero h₁)) := by
        ext s; exact map_sum (starRingEnd ℂ) _ _
      rw [HasSum]
      rwa [heq] at h1
    have hcoeff (n : ℕ) :
        conj (PowerSeries.coeff n (taylorAtZero h₁)) = PowerSeries.coeff n (taylorAtZero g₂) := by
      have h := congrArg (PowerSeries.coeff n) hmap
      simpa [PowerSeries.coeff_map] using h
    simp_rw [hcoeff] at hconj
    simpa [h₁, g₂] using hconj.unique hg_sum
  have hle₁ := norm_le_of_norm_entireTheta_le hF₁ hF₁_ne ha₁
    (show 0 < ‖V₂.θ‖ * ‖F₂‖ + 1 by positivity) (b := fun w ↦ a₂ (e w)) fun z ↦ by
      have h := congrArg norm (heq_fn (fun p ↦ conj (z p)))
      simp only [Complex.norm_conj, starRingEnd_self_apply] at h
      rw [h, norm_entireTheta_eq]
      have hsum : ∑ p : InfinitePlace E₂ × Unit, ‖a₂ p.1 * conj (z (e.symm p.1, p.2))‖ ^ 2 =
          ∑ p : InfinitePlace E₁ × Unit, ‖a₂ (e p.1) * z p‖ ^ 2 := by
        refine (Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl Unit)) _ _ fun p ↦ ?_).symm
        change ‖a₂ (e p.1) * z p‖ ^ 2 = ‖a₂ (e p.1) * conj (z (e.symm (e p.1), p.2))‖ ^ 2
        rw [Equiv.symm_apply_apply, norm_mul, norm_mul, Complex.norm_conj]
      rw [hsum]
      gcongr
      exact (norm_apply_realVec_le F₂ _).trans (by linarith)
  have hle₂ := norm_le_of_norm_entireTheta_le hF₂ hF₂_ne ha₂
    (show 0 < ‖V₁.θ‖ * ‖F₁‖ + 1 by positivity) (b := fun w ↦ a₁ (e.symm w)) fun z ↦ by
      have h := (congrArg norm (heq_fn (fun p ↦ z (e p.1, p.2)))).symm
      simp only [Equiv.apply_symm_apply, Complex.norm_conj] at h
      rw [h, norm_entireTheta_eq]
      have hsum : ∑ p : InfinitePlace E₁ × Unit, ‖a₁ p.1 * conj (z (e p.1, p.2))‖ ^ 2 =
          ∑ p : InfinitePlace E₂ × Unit, ‖a₁ (e.symm p.1) * z p‖ ^ 2 := by
        refine Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl Unit)) _ _ fun p ↦ ?_
        change ‖a₁ p.1 * conj (z (e p.1, p.2))‖ ^ 2 = ‖a₁ (e.symm (e p.1)) * z (e p.1, p.2)‖ ^ 2
        rw [Equiv.symm_apply_apply, norm_mul, norm_mul, Complex.norm_conj]
      rw [hsum]
      gcongr
      exact (norm_apply_realVec_le F₁ _).trans (by linarith)
  intro w
  exact le_antisymm (hle₁ w) (by simpa only [Equiv.symm_apply_apply] using hle₂ (e w))

end New.Space

namespace ERH

/-! ## §2. Exact Scale Norm `‖R.scale ρ τ‖ ^ 2 = (P.bigOmega s)⁻¹` at `k = ℚ` -/

/-- **Unconditional exact scale evaluation for ANY `RawOneSidedCMThetaConjugation` on `P.jetScale s`
at `k = ℚ`:** comparing `IsRankOneVacuumJetConj` against `P.cmCurve` (`IsThetaProduct`) via
`New.Space.norm_scale_eq_of_jetSeriesPi_eq` / `_map_conj_eq` proves
`μ ρ τ = -Real.log (P.bigOmega s)` at EVERY `ρ : F →ₐ[ℚ] ℂ` and EVERY `τ : P.Φ s`! -/
theorem rawOneSidedCMThetaConjugation_rat_eq_neg_log_bigOmega
    (P : New.Parameters ℚ) (s : ℕ)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (h_raw : ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (fun _ ↦ P.jetScale s) F μ)
    (ρ : F →ₐ[ℚ] ℂ) (τ : P.Φ s) :
    μ ρ τ = -Real.log (P.bigOmega s) := by
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  have hV_ne : V₁.jetSeriesPi (fun _ ↦ P.jetScale s) V₁.vacElem ≠ 0 := fun h0 ↦
    V₁.entireTheta_vacElem_ne_zero <| by
      have h1 := eq_zero_of_jetSeries_eq_zero V₁.vacElem_mem_finitePart P.jetScale_ne_zero h0
      ext y
      simp [h1, entireTheta]
  -- Extend `ρ` to `σ : ℂ ≃+* ℂ`
  obtain ⟨σ, hσ_ext⟩ : ∃ σ : ℂ ≃+* ℂ, ∀ x : F, σ (F.val x) = ρ x :=
    New.exists_ringEquiv_extend rfl F.val.toRingHom ρ.toRingHom F.val.injective ρ.injective
  have hρ_eq : (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom = ρ :=
    AlgHom.ext fun x ↦ hσ_ext x
  obtain ⟨π₀, b₀, W_raw, -, -, -, -, -, t_raw, ht_raw_ne, hμ_raw, F_tgt, hF_tgt, hJ_tgt⟩ :=
    h_raw σ
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let : WeilData E' := W_raw
  let V' : Space E' Unit 1 := stdSpace E' Unit
  let e' : InfinitePlace (P.E s) ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
  have hF_tgt_ne : F_tgt ≠ 0 := by
    intro h0
    have h1 := hJ_tgt 0
    simp only [finVec_zero, h0, map_zero, Space.IsJetConjugateToPi] at h1
    change ((V₁.jetSeriesPi (fun _ ↦ P.jetScale s) (V₁.heisenbergRep.ρ 0 V₁.vacElem)).map
      (σ : ℂ →+* ℂ)) = 0 at h1
    rw [V₁.heisenbergRep.rho_zero_apply] at h1
    apply hV_ne
    ext α
    have h3 := congrArg (MvPowerSeries.coeff α) h1
    simp only [MvPowerSeries.coeff_map, map_zero] at h3
    exact (map_eq_zero_iff (σ : ℂ →+* ℂ) σ.injective).1 h3
  -- Build the `P.cmCurve` conjugate jet at a CM-type-preserving `σ₁` (either `σ` or `σ.trans starRingAut`)
  have h_cm_vac (σ₁ : ℂ ≃+* ℂ) (hσ₁ : P.PreservesCMType s σ₁) :
      ∃ (t_cm : ℂ) (F_rat' : 𝒮 V₁),
        t_cm ≠ 0 ∧ ‖t_cm‖ ^ 2 = (P.bigOmega s)⁻¹ ∧ F_rat' ∈ V₁.finitePart ∧ F_rat' ≠ 0 ∧
        (V₁.jetSeriesPi (fun _ ↦ P.jetScale s) V₁.vacElem).map (σ₁ : ℂ →+* ℂ) =
          (V₁.jetSeriesPi (fun _ ↦ t_cm) F_rat').rename
            (Prod.map (P.placePerm s σ₁ hσ₁).symm id) := by
    have hfix : σ₁ (Complex.I * Real.sqrt P.d) = Complex.I * Real.sqrt P.d := by
      have h1 : σ₁ (Φ (P.basePlaceE s) (algebraMap P.F (P.E s)
          ⟨Complex.I * Real.sqrt P.d, P.I_mul_sqrt_d_mem_F_rat⟩)) =
          Φ (P.placePerm s σ₁ hσ₁ (P.basePlaceE s)) (algebraMap P.F (P.E s)
            ⟨Complex.I * Real.sqrt P.d, P.I_mul_sqrt_d_mem_F_rat⟩) :=
        P.apply_Phi_eq_Phi_placePerm (hσ := hσ₁) _ _
      simpa only [P.phi_algebraMap_F_rat] using h1
    let C₁ : CMLattice P.d := P.cmCurve.galConjugateOfFix σ₁ hfix
    obtain ⟨Ω, β, h_area, ⟨e_mul, he_mul⟩, h_tr⟩ :=
      CMLattice.complex_multiplication_theta_principal P.d P.I_mul_sqrt_d_mem_F_rat
        P.finrank_rat_F σ₁ hfix
    choose U hU h_translate using h_tr
    set N : ℕ := P.q₁ s
    have hN_ne : N ≠ 0 := NeZero.ne (P.q₁ s)
    let w : Fin N → P.E s := fun p ↦ P.ζ s ^ p.val
    let m : Fin N → ℕ := 1
    have hw : IsTightFrame w m N := Parameters.isTightFrame_pow P.isPrimitiveRoot_zeta
    obtain ⟨F_cm, hF_cm⟩ : ∃ F : 𝒮 V₁, Parameters.IsThetaProduct V₁ P.cmCurve P.cmPeriod 1 w m N F :=
      P.exists_isThetaProduct_cmCurve V₁ hN_ne hw
    obtain ⟨F_cm', hF_cm'⟩ : ∃ F' : 𝒮 V₁, Parameters.IsThetaProduct V₁ C₁ Ω e_mul w m N F' :=
      P.exists_isThetaProduct V₁ hN_ne hw he_mul h_area
    let B₁ : 𝔸f (P.E s) := finAdeleIncl P.F (P.E s) β
    let t_cm : ℂ := σ₁ (P.periodFactor s) / Ω * P.areaScale
    have ht_sq : ‖t_cm‖ ^ 2 = (P.bigOmega s)⁻¹ :=
      P.norm_gal_periodFactor_div_mul_areaScale_sq (Module.finrank_self ℚ) s hfix h_area
    have ht_ne : t_cm ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at ht_sq
      exact (inv_pos.2 P.bigOmega_pos).ne' ht_sq.symm
    have hJ_cm (y : Unit → 𝔸f (P.E s)) :
        IsJetConjugate σ₁ (P.placePerm s σ₁ hσ₁) (P.jetScale s) t_cm
          (V₁.ϱ (finVec y) F_cm) (V₁.ϱ (finVec (B₁ • y)) F_cm') := by
      have h_lc : IsLocallyConstant
          fun x : Unit → 𝔸f (P.E s) ↦ (V₁.ϱ (finVec x) F_cm, V₁.ϱ (finVec (B₁ • x)) F_cm') :=
        (isLocallyConstant_rho_finVec hF_cm.mem_finitePart).prodMk
          ((isLocallyConstant_rho_finVec hF_cm'.mem_finitePart).comp_continuous (by fun_prop))
      refine denseRange_finiteImage.induction_on y
        ⟨h_lc {f | ¬IsJetConjugate σ₁ (P.placePerm s σ₁ hσ₁) (P.jetScale s) t_cm f.1 f.2}⟩ fun γ ↦ ?_
      obtain ⟨x₀, h_rational, h_coord⟩ : ∃ x₀ : P.F,
          V₁.ϱ (finVec (B₁ • finiteImage γ)) F_cm' = V₁.ϱ (finVec (finiteImage (x₀ • γ))) F_cm' ∧
          ∀ (p : Fin N) (i : Unit),
            ↑(x₀ * P.frameCoord s N (w p) (γ i)) ∈ U (P.frameCoord s N (w p) (γ i)) :=
        P.exists_rational_translate_eq hF_cm'.mem_finitePart w N hU γ
      rw [h_rational]
      refine hF_cm.isJetConjugate_of_map_taylorAtZero_eq hfix hσ₁ hF_cm' fun p j ↦ ?_
      rw [Parameters.frameCoordThetaTranslate, Parameters.frameCoordThetaTranslate, Pi.smul_apply,
        P.frameCoord_smul]
      exact h_translate _ _ (h_coord p j)
    obtain ⟨c, hc_ne, Γ, _, a, b, -, hvac_sum⟩ := hF_cm.exists_smul_vacElem_eq_sum hN_ne
    have hterm_smul (j : Γ) : ∃ cj : ℂ,
        V₁.finHeisenbergOp (a j) (V₁.ϱ (finVec b) F_cm) = cj • V₁.ϱ (finVec (a j + b)) F_cm := by
      let z_ad : 𝔸f (P.E s) :=
        stdLattice.traceOneAdele * stdLattice.half * star (a j) ⬝ᵥ (a j) +
          stdLattice.half * star b ⬝ᵥ (a j)
      refine ⟨stdLattice.selfDualAddChar (P.E s) z_ad, ?_⟩
      rw [Space.finHeisenbergOp, stdLattice.semichar, _root_.smul_apply, rho_finVec_rho_finVec,
        smul_smul, ← AddChar.map_add_eq_mul]
    choose cj hcj using hterm_smul
    let F_rat' : 𝒮 V₁ :=
      (σ₁ c)⁻¹ • ∑ j : Γ, (σ₁ (cj j)) • V₁.ϱ (finVec (B₁ • (a j + b))) F_cm'
    have hF_rat'_mem : F_rat' ∈ V₁.finitePart :=
      V₁.finitePart.smul_mem _ (Submodule.sum_mem _ fun j _ ↦
        V₁.finitePart.smul_mem _ (rho_finVec_mem_finitePart _ hF_cm'.mem_finitePart))
    have hmap_smul (r : ℂ) (g : MvPowerSeries (P.Φ s × Unit) ℂ) :
        (r • g).map (σ₁ : ℂ →+* ℂ) = σ₁ r • g.map (σ₁ : ℂ →+* ℂ) := by
      rw [MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C, ← MvPowerSeries.smul_eq_C_mul]
      rfl
    have hjet_vac :
        (V₁.jetSeriesPi (fun _ ↦ P.jetScale s) V₁.vacElem).map (σ₁ : ℂ →+* ℂ) =
          (V₁.jetSeriesPi (fun _ ↦ t_cm) F_rat').rename
            (Prod.map (P.placePerm s σ₁ hσ₁).symm id) := by
      have h1 : V₁.vacElem = c⁻¹ • ∑ j : Γ, cj j • V₁.ϱ (finVec (a j + b)) F_cm := by
        rw [← inv_smul_smul₀ hc_ne V₁.vacElem, hvac_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ hcj j
      rw [h1, map_smul, map_sum, hmap_smul, map_sum]
      simp only [F_rat', map_smul, map_sum, map_inv₀]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hmap_smul]
      congr 1
      have hjj := hJ_cm (a j + b)
      simpa [IsJetConjugate, jetSeries_eq_jetSeriesPi] using hjj
    have hF_rat'_ne : F_rat' ≠ 0 := by
      intro h0
      rw [h0, map_zero, map_zero] at hjet_vac
      apply hV_ne
      ext α
      have h3 := congrArg (MvPowerSeries.coeff α) hjet_vac
      simp only [MvPowerSeries.coeff_map, map_zero] at h3
      exact (map_eq_zero_iff (σ₁ : ℂ →+* ℂ) σ₁.injective).1 h3
    exact ⟨t_cm, F_rat', ht_ne, ht_sq, hF_rat'_mem, hF_rat'_ne, hjet_vac⟩
  -- Split on whether `σ` fixes `I * √P.d` (preserving `P.Φ s`) or flips it (`σ = starRingAut ∘ σ₁`).
  have h1 : (Complex.I * Real.sqrt P.d : ℂ) ^ 2 = -(P.d : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg P.d), neg_one_mul]
    simp
  have hsq : (σ (Complex.I * Real.sqrt P.d)) ^ 2 = (Complex.I * Real.sqrt P.d) ^ 2 := by
    rw [← map_pow, h1, map_neg, map_natCast]
  have hd_pos : 0 < Real.sqrt P.d := Real.sqrt_pos.2 (Nat.cast_pos.2 P.d_prime.pos)
  have hJ0_clean :
      (V₁.jetSeriesPi (fun _ ↦ P.jetScale s) V₁.vacElem).map (σ : ℂ →+* ℂ) =
        (V'.jetSeriesPi t_raw F_tgt).rename (Prod.map e'.symm id) := by
    have h := hJ_tgt 0
    simp only [Space.IsJetConjugateToPi, finVec_zero, Space.ϱ,
      Heisenberg.Rep.rho_zero_apply] at h
    have h0' : (finVec (0 : Unit → 𝔸f E') : Unit → 𝔸 E') = 0 := finVec_zero
    change (V₁.jetSeriesPi (fun _ ↦ P.jetScale s) V₁.vacElem).map (σ : ℂ →+* ℂ) =
      (V'.jetSeriesPi t_raw (V'.heisenbergRep.ρ (finVec (0 : Unit → 𝔸f E')) F_tgt)).rename
        (Prod.map e'.symm id) at h
    rwa [h0', Heisenberg.Rep.rho_zero_apply] at h
  have hnorm_t : ‖t_raw (e' τ)‖ ^ 2 = (P.bigOmega s)⁻¹ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
    · have hσ_cm : P.PreservesCMType s σ := fun v ↦ by
        rw [P.phi_rE_rat, hpos]; simpa using hd_pos
      obtain ⟨t_cm, F_rat', ht_ne, ht_sq, hF_rat'_mem, hF_rat'_ne, hjet_vac⟩ := h_cm_vac σ hσ_cm
      let e_cmp : InfinitePlace (P.E s) ≃ InfinitePlace E' :=
        (P.placePerm s σ hσ_cm).symm.trans e'
      have hcmp : V₁.jetSeriesPi (fun _ ↦ t_cm) F_rat' =
          (V'.jetSeriesPi t_raw F_tgt).rename (Prod.map e_cmp.symm id) := by
        have h_eq : (V₁.jetSeriesPi (fun _ ↦ t_cm) F_rat').rename
              (Prod.map (P.placePerm s σ hσ_cm).symm id) =
            (V'.jetSeriesPi t_raw F_tgt).rename (Prod.map e'.symm id) :=
          hjet_vac.symm.trans hJ0_clean
        have h_inv := congrArg (MvPowerSeries.rename (Prod.map (P.placePerm s σ hσ_cm) id)) h_eq
        rw [MvPowerSeries.rename_rename, MvPowerSeries.rename_rename] at h_inv
        have hcompL : Prod.map (P.placePerm s σ hσ_cm) (id : Unit → Unit) ∘
            Prod.map (P.placePerm s σ hσ_cm).symm (id : Unit → Unit) = id := by
          ext ⟨w, ⟨⟩⟩; simp
        have hcompR : Prod.map (P.placePerm s σ hσ_cm) (id : Unit → Unit) ∘
            Prod.map e'.symm (id : Unit → Unit) = Prod.map e_cmp.symm (id : Unit → Unit) := by
          ext ⟨w, ⟨⟩⟩; rfl
        simp only [hcompL, hcompR, MvPowerSeries.rename_id] at h_inv
        exact h_inv
      have hnorm_eq := New.Space.norm_scale_eq_of_jetSeriesPi_eq (e := e_cmp)
        hF_rat'_mem hF_rat'_ne hF_tgt hF_tgt_ne (fun _ ↦ ht_ne) ht_raw_ne hcmp
        (P.placePerm s σ hσ_cm τ)
      have he_at : e_cmp (P.placePerm s σ hσ_cm τ) = e' τ := by
        simp [e_cmp]
      rw [he_at] at hnorm_eq
      rw [← hnorm_eq, ht_sq]
    · let σ₁ : ℂ ≃+* ℂ := σ.trans starRingAut
      have hσ₁_cm : P.PreservesCMType s σ₁ := fun v ↦ by
        change 0 < (star (σ (Φ v (P.rE s)))).im
        rw [P.phi_rE_rat, hneg, star_neg, Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg]
        simpa using hd_pos
      obtain ⟨t_cm, F_rat', ht_ne, ht_sq, hF_rat'_mem, hF_rat'_ne, hjet_vac⟩ := h_cm_vac σ₁ hσ₁_cm
      have hσ_eq : (σ : ℂ →+* ℂ) = (starRingEnd ℂ).comp (σ₁ : ℂ →+* ℂ) := RingHom.ext fun z ↦ by
        simp [σ₁]
      have hmap_vac : (V₁.jetSeriesPi (fun _ ↦ P.jetScale s) V₁.vacElem).map (σ : ℂ →+* ℂ) =
          ((V₁.jetSeriesPi (fun _ ↦ t_cm) F_rat').map (starRingEnd ℂ)).rename
            (Prod.map (P.placePerm s σ₁ hσ₁_cm).symm id) := by
        rw [hσ_eq, ← MvPowerSeries.map_map, hjet_vac]
        ext α
        simp [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rename, map_sum]
      let e_cmp : InfinitePlace (P.E s) ≃ InfinitePlace E' :=
        (P.placePerm s σ₁ hσ₁_cm).symm.trans e'
      have hcmp : (V₁.jetSeriesPi (fun _ ↦ t_cm) F_rat').map (starRingEnd ℂ) =
          (V'.jetSeriesPi t_raw F_tgt).rename (Prod.map e_cmp.symm id) := by
        have h_eq : ((V₁.jetSeriesPi (fun _ ↦ t_cm) F_rat').map (starRingEnd ℂ)).rename
              (Prod.map (P.placePerm s σ₁ hσ₁_cm).symm id) =
            (V'.jetSeriesPi t_raw F_tgt).rename (Prod.map e'.symm id) :=
          hmap_vac.symm.trans hJ0_clean
        have h_inv := congrArg (MvPowerSeries.rename (Prod.map (P.placePerm s σ₁ hσ₁_cm) id)) h_eq
        rw [MvPowerSeries.rename_rename, MvPowerSeries.rename_rename] at h_inv
        have hcompL : Prod.map (P.placePerm s σ₁ hσ₁_cm) (id : Unit → Unit) ∘
            Prod.map (P.placePerm s σ₁ hσ₁_cm).symm (id : Unit → Unit) = id := by
          ext ⟨w, ⟨⟩⟩; simp
        have hcompR : Prod.map (P.placePerm s σ₁ hσ₁_cm) (id : Unit → Unit) ∘
            Prod.map e'.symm (id : Unit → Unit) = Prod.map e_cmp.symm (id : Unit → Unit) := by
          ext ⟨w, ⟨⟩⟩; rfl
        simp only [hcompL, hcompR, MvPowerSeries.rename_id] at h_inv
        exact h_inv
      have hnorm_eq := New.Space.norm_scale_eq_of_jetSeriesPi_map_conj_eq (e := e_cmp)
        hF_rat'_mem hF_rat'_ne hF_tgt hF_tgt_ne (fun _ ↦ ht_ne) ht_raw_ne hcmp
        (P.placePerm s σ₁ hσ₁_cm τ)
      have he_at : e_cmp (P.placePerm s σ₁ hσ₁_cm τ) = e' τ := by
        simp [e_cmp]
      rw [he_at] at hnorm_eq
      rw [← hnorm_eq, ht_sq]
  rw [← hρ_eq, ← hμ_raw τ, hnorm_t, Real.log_inv]

/-! ## §3. Unconditional `k = ℚ` Height-Difference Formula on `ERH.bottomCMModelFamily P` -/

/-- **Unconditional `k = ℚ` geometric-vs-Chowla–Selberg height identity on `ERH.bottomCMModelFamily P`:**
for EVERY `P : New.Parameters ℚ` and EVERY stage `s : ℕ`, rescaling `P.thetaModel_rat s` onto
`ERH.canonicalCMStage P s` produces an explicit `(L, TM, S, R, T, β)` with:
1. `‖R.scale ρ τ‖ ^ 2 = (P.bigOmega s)⁻¹` at EVERY complex embedding `ρ` and EVERY mark `τ`, and
2. `complexFaltingsHeight (bottomCMVariety P) - ERH.ratFaltingsHeight P = (1 / ([P.E s : P.F] * [T : ℚ])) * Real.log |Nm_{T / ℚ}(∏ τ, β τ)|`! -/
theorem complexFaltingsHeight_bottomCMVariety_sub_ratFaltingsHeight_eq
    (P : New.Parameters ℚ) (s : ℕ) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hFL : ERH.canonicalCMStageField P s ≤ L)
      (TM : ERH.ThetaModel P s) (hK : TM.K = L),
      let S := ERH.canonicalCMStageOver P s TM.K (hK ▸ hFL)
      let powers := ERH.canonicalCMStageOver_powers P s TM.K (hK ▸ hFL)
      ∃ (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac),
        let R := ERH.ConjugateHostEndpoint.canonicalScaledReciprocity (TM := TM) S powers hvac
        letI : NumberField R.field := R.numberField
        (∀ (ρ : R.field →ₐ[ℚ] ℂ) (τ : P.Φ s), ‖R.scale ρ τ‖ ^ 2 = (P.bigOmega s)⁻¹) ∧
        ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (hRF : R.field ≤ T) (β : P.Φ s → T),
          (∀ τ, β τ ≠ 0) ∧
          (∀ τ, Submodule.span (𝓞 T)
              ((IntermediateField.inclusion hRF) ''
                { c : R.field | Pi.single τ c ∈
                  ERH.ConjugateHostEndpoint.canonicalMarkedAxisLattice (TM := TM) S powers hvac }) =
              Submodule.span (𝓞 T) {β τ}) ∧
          New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) -
              ERH.ratFaltingsHeight P =
            (1 / ((Module.finrank P.F (P.E s) : ℝ) * (Module.finrank ℚ T : ℝ))) *
              Real.log |(Algebra.norm ℚ (∏ τ, β τ) : ℝ)| := by
  obtain ⟨L, hNFL, hFL, _, _, TM, -, hK, -, hs_up, -, -, hG_vac, -⟩ :=
    (P.thetaModel_rat s).exists_rescaled_matching_stage_of_v_eq_one_and_prim
      (P.thetaModel_rat_v s) (ERH.canonicalCMStage P s) (P.thetaModel_rat_primitive s)
  let hK_le : ERH.canonicalCMStageField P s ≤ TM.K := hK ▸ hFL
  let S := ERH.canonicalCMStageOver P s TM.K hK_le
  let powers := ERH.canonicalCMStageOver_powers P s TM.K hK_le
  have hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac :=
    (ERH.canonicalCMStageOver_sectionFunction_eq P s TM.K hK_le).symm.trans hG_vac
  let R := ERH.ConjugateHostEndpoint.canonicalScaledReciprocity (TM := TM) S powers hvac
  let : NumberField R.field := R.numberField
  have h_s_eq : TM.s_upper = fun _ ↦ P.jetScale s := hs_up
  have h_raw_rat : ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (fun _ ↦ P.jetScale s)
      R.field (fun η τ ↦ Real.log (‖R.scale η τ‖ ^ 2)) :=
    h_s_eq ▸ R.raw
  have h_log_eq (ρ : R.field →ₐ[ℚ] ℂ) (τ : P.Φ s) :
      Real.log (‖R.scale ρ τ‖ ^ 2) = -Real.log (P.bigOmega s) :=
    rawOneSidedCMThetaConjugation_rat_eq_neg_log_bigOmega P s h_raw_rat ρ τ
  have h_norm_sq (ρ : R.field →ₐ[ℚ] ℂ) (τ : P.Φ s) :
      ‖R.scale ρ τ‖ ^ 2 = (P.bigOmega s)⁻¹ := by
    have h1 := h_log_eq ρ τ
    rw [← Real.log_inv] at h1
    exact Real.log_injOn_pos (Set.mem_Ioi.2 (pow_pos (norm_pos_iff.2 (R.nonzero ρ τ)) 2))
      (Set.mem_Ioi.2 (inv_pos.2 P.bigOmega_pos)) h1
  obtain ⟨T, hNFT, hRF, β, hβ0, hβ_span, -, hsum_R, -⟩ :=
    ERH.MarkedCotangent.exists_scaledReciprocity_axisGenerators_detHeight S powers
      (ERH.ConjugateHostEndpoint.canonicalChart_isLieChart S powers) R
  -- Evaluate LHS of `hsum_R` via `h_log_eq` and `ERH.yuanZhangAveraged_rat P`!
  have h_lhs :
      ∑ τ : P.Φ s, avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)) =
        2 * (Module.finrank P.F (P.E s) : ℝ) * ERH.ratFaltingsHeight P +
          ERH.MarkedCotangent.stageDiscrCorrection P s := by
    have h_each (τ : P.Φ s) :
        avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)) =
          -Real.log (P.bigOmega s) := by
      simp_rw [h_log_eq]
      exact New.avgOverComplexEmbs_const R.field _
    simp_rw [h_each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_id := ERH.ConjugateDatum.two_mul_stageHeight_add_discrRatio_eq_card_mul_neg_log_bigOmega
      P s (ERH.yuanZhangAveraged_rat P)
    change (Core.numInfPlaces (P.E s) : ℝ) * (-Real.log (P.bigOmega s)) = _
    dsimp only [ERH.MarkedCotangent.stageDiscrCorrection]
    linarith [h_id]
  rw [h_lhs, ERH.bottomCMModelFamily_height_eq] at hsum_R
  have hdeg_pos : (0 : ℝ) < (Module.finrank P.F (P.E s) : ℝ) :=
    Nat.cast_pos.2 Module.finrank_pos
  have hT_pos : (0 : ℝ) < (Module.finrank ℚ T : ℝ) :=
    Nat.cast_pos.2 Module.finrank_pos
  refine ⟨L, hNFL, hFL, TM, hK, hvac, h_norm_sq, T, hNFT, hRF, β, hβ0, hβ_span, ?_⟩
  have hdiff :
      2 * (Module.finrank P.F (P.E s) : ℝ) *
          (New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) -
            ERH.ratFaltingsHeight P) =
        (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (∏ τ, β τ) : ℝ)| := by
    linarith
  field_simp [hdeg_pos.ne', hT_pos.ne'] at hdiff ⊢
  linarith

/-! ## §4. Degree-1 (`k = ℚ`) `C/END-19` (`hAvg`) Reduction on `ERH.bottomCMModelFamily P` -/

/-- If at ANY single stage `s` the rescaled `P.thetaModel_rat s` on `ERH.canonicalCMStage P s`
has unit-norm product of axis generators `|Nm_{T/ℚ}(∏ τ, β τ)| = 1` (equivalently, primitive
marked axes at `P.jetScale s`), then
`complexFaltingsHeight (bottomCMVariety P) = ERH.ratFaltingsHeight P` and
`ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height` holds unconditionally! -/
theorem complexFaltingsHeight_bottomCMVariety_eq_ratFaltingsHeight_of_norm_prod_eq_one
    (P : New.Parameters ℚ) (s : ℕ)
    (hunit :
      ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (hFL : ERH.canonicalCMStageField P s ≤ L)
        (TM : ERH.ThetaModel P s) (hK : TM.K = L),
        let S := ERH.canonicalCMStageOver P s TM.K (hK ▸ hFL)
        let powers := ERH.canonicalCMStageOver_powers P s TM.K (hK ▸ hFL)
        ∀ (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac),
          let R := ERH.ConjugateHostEndpoint.canonicalScaledReciprocity (TM := TM) S powers hvac
          letI : NumberField R.field := R.numberField
          (∀ (ρ : R.field →ₐ[ℚ] ℂ) (τ : P.Φ s), ‖R.scale ρ τ‖ ^ 2 = (P.bigOmega s)⁻¹) →
          ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (hRF : R.field ≤ T) (β : P.Φ s → T),
            (∀ τ, β τ ≠ 0) →
            (∀ τ, Submodule.span (𝓞 T)
                ((IntermediateField.inclusion hRF) ''
                  { c : R.field | Pi.single τ c ∈
                    ERH.ConjugateHostEndpoint.canonicalMarkedAxisLattice (TM := TM) S powers hvac }) =
                Submodule.span (𝓞 T) {β τ}) →
            |(Algebra.norm ℚ (∏ τ, β τ) : ℝ)| = 1) :
    New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) =
      ERH.ratFaltingsHeight P := by
  obtain ⟨L, hNFL, hFL, TM, hK, hvac, hscale, T, hNFT, hRF, β, hβ0, hβ_span, hdiff⟩ :=
    complexFaltingsHeight_bottomCMVariety_sub_ratFaltingsHeight_eq P s
  have h1 := hunit L hFL TM hK hvac hscale T hRF β hβ0 hβ_span
  rw [h1, Real.log_one, mul_zero] at hdiff
  linarith

/-- Degree-1 (`k = ℚ`) `C/END-19` (`hAvg`) reduction on `ERH.bottomCMModelFamily P` directly from
`complexFaltingsHeight_bottomCMVariety_eq_ratFaltingsHeight_of_norm_prod_eq_one` and
`ERH.ratFaltingsHeight_eq_colmez`. -/
theorem yuanZhangAveraged_bottomCMModelFamily_rat_of_complexFaltingsHeight_eq_rat
    (P : New.Parameters ℚ)
    (heq : New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) =
      ERH.ratFaltingsHeight P) :
    ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height := by
  refine ERH.yuanZhangAveraged_bottomCMModelFamily_of_uncompleted_complexFaltingsHeight_eq P ?_
  rw [heq, ERH.ratFaltingsHeight_eq_colmez P]
  have hdq : (NumberField.discr ℚ).natAbs = 1 := by simp
  have hdF : (NumberField.discr P.F).natAbs = P.d := by
    rw [P.natAbs_discr_F_eq, hdq]; ring
  rw [hdF, hdq, Nat.cast_one, div_one, one_mul]

end ERH
