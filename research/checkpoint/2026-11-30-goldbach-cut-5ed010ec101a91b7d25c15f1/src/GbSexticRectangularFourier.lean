import GbSexticBandKernel
import SexticRectangularBand

open scoped BigOperators Classical SchwartzMap
open OAI.EisensteinSchwartzPoisson (paperRadialFourier)
open OAI.FourierBridge (logPhase logPhase_norm)
open GoldbachSexticCrossedFourierBlock GoldbachSexticDyadicFourier
open OAI.ActualEisensteinCubic (O)
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.CanonicalRowCompletion (idealRowHom)
open OAI.CompletedGauss (primaryGenerator)
open OAI.DisjointSexticGauss (SixthPowerFree radicalNorm radicalExcess crossedPairRoot dualRadialArgument crossedDualBand)
open GoldbachSexticPhaseBins GoldbachSexticRectangularBand GoldbachSexticBandKernel
open GoldbachSexticRadicalReindex (handleCols restore handleRadical handleCols_spec)
open GoldbachSexticHandleRectangle (maskedCoeff paddedRadicalRatio mem_sharpProjection sum_handle_pairs_eq_rectangle
  sharpProjection quotientProjection)
open GoldbachSexticLatticeBands (dyadicRows rowNorm)
open UniqueFactorizationMonoid (moebius)

namespace GoldbachSexticRectangularFourier

theorem crossed_fourier_block_distinct_labels (W : 𝓢(ℝ, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∀ {ι κ₁ κ₂ α₁ ρ₁ σ₁ α₂ ρ₂ σ₂ : Type*}
        [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype α₁] [Fintype ρ₁] [Fintype σ₁]
        [Fintype α₂] [Fintype ρ₂] [Fintype σ₂],
      ∀ (s₁ : Side ι κ₁ α₁ ρ₁ σ₁) (s₂ : Side ι κ₂ α₂ ρ₂ σ₂)
        (b₁ : SideBounds s₁) (b₂ : SideBounds s₂) (a₁ : κ₁ → ℂ) (a₂ : κ₂ → ℂ)
        (w : ι → ℂ) (z : ι → ℝ) (W₀ mass : ℝ),
        0 ≤ W₀ → (∀ i, ‖w i‖ ≤ W₀) → (∀ i, 1 ≤ z i ∧ z i ≤ 2) →
        (∑ A, ‖a₁ A‖ ^ 2) ≤ mass → (∑ B, ‖a₂ B‖ ^ 2) ≤ mass →
        ‖∑ i, ∑ j, ∑ k, (w i * (s₁.entry a₁ i j * star (s₂.entry a₂ i k))) *
          paperRadialFourier W (R * (z i / (s₁.rowRatio i j * s₂.rowRatio i k)))‖ ≤
          (C / (1 + R) ^ N) * (W₀ * (Real.sqrt b₁.energyFactor * Real.sqrt b₂.energyFactor)) *
            mass := by
  obtain ⟨C, hC, h⟩ := crossed_fourier_block W N
  refine ⟨C, hC, ?_⟩
  intro R hR ι κ₁ κ₂ α₁ ρ₁ σ₁ α₂ ρ₂ σ₂ instι instκ₁ instκ₂ instα₁ instρ₁ instσ₁
    instα₂ instρ₂ instσ₂ s₁ s₂ b₁ b₂ a₁ a₂ w z W₀ mass hW₀ hw hz hmass₁ hmass₂
  have hm : 0 ≤ mass := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hmass₁
  have hx₁ (t : ℝ) :
      (∑ i, ‖∑ j, s₁.entry a₁ i j * logPhase t (-Real.log (s₁.rowRatio i j))‖ ^ 2) ≤
        b₁.energyFactor * mass :=
    (b₁.energy_with_phase a₁ (fun x => logPhase t (-Real.log x)) (fun x => logPhase_norm t _)).trans
      (mul_le_mul_of_nonneg_left hmass₁ b₁.energyFactor_nonneg)
  have hx₂ (t : ℝ) :
      (∑ i, ‖∑ j, s₂.entry a₂ i j * star (logPhase t (-Real.log (s₂.rowRatio i j)))‖ ^ 2) ≤
        b₂.energyFactor * mass :=
    (b₂.energy_with_phase a₂ (fun x => star (logPhase t (-Real.log x))) (fun x => by
      rw [norm_star, logPhase_norm])).trans
      (mul_le_mul_of_nonneg_left hmass₂ b₂.energyFactor_nonneg)
  have hblock := h R hR (s₁.entry a₁) (s₂.entry a₂) w s₁.rowRatio s₂.rowRatio z
    W₀ (b₁.energyFactor * mass) (b₂.energyFactor * mass) hW₀ hw
    (fun i j => b₁.ratio_range ((s₁.row i).1, j)) (fun i j => b₂.ratio_range ((s₂.row i).1, j)) hz
    hx₁ hx₂
  apply hblock.trans_eq
  rw [Real.sqrt_mul b₁.energyFactor_nonneg, Real.sqrt_mul b₂.energyFactor_nonneg]
  calc
    _ = (C / (1 + R) ^ N) * (W₀ * (Real.sqrt b₁.energyFactor * Real.sqrt b₂.energyFactor)) *
        (Real.sqrt mass * Real.sqrt mass) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hm]

noncomputable def maskedBandPoint (W : 𝓢(ℝ, ℂ)) (X : ℝ) (left right : Finset Id)
    (a : Id → ℂ) (r P Q U V : Id) (h : O) : ℂ :=
  if (P, r, U) ∈ handleCols left r then
    if (Q, r, V) ∈ handleCols right r then
      let A := restore (P, r, U)
      let B := restore (Q, r, V)
      (moebius r : ℂ) * ((a A * star (a B)) * ((X : ℂ) * crossedPairRoot A B /
        ((Real.sqrt (radicalNorm A) * Real.sqrt (radicalNorm B) : ℝ) : ℂ)) *
          (star (idealRowHom (primaryGenerator (radicalExcess B) * h) A.radical) *
            idealRowHom (primaryGenerator (radicalExcess A) * h) B.radical *
            star (idealRowHom h (radicalExcess A)) * idealRowHom h (radicalExcess B) *
            paperRadialFourier W (dualRadialArgument X A B h)))
    else 0
  else 0

theorem maskedBandPoint_eq_side_point (W : 𝓢(ℝ, ℂ)) (X : ℝ)
    {B₁ B₂ : ℝ} {left right common : Finset Id} {k l : BinKey} {j : ℕ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hleft : ∀ A ∈ left, Supported A) (hright : ∀ A ∈ right, Supported A)
    (hleftF : ∀ A ∈ left, SixthPowerFree A) (hrightF : ∀ A ∈ right, SixthPowerFree A)
    (hd₁ : ∀ A ∈ left, (Ideal.absNorm A : ℝ) ∈ Set.Icc B₁ (2 * B₁))
    (hd₂ : ∀ A ∈ right, (Ideal.absNorm A : ℝ) ∈ Set.Icc B₂ (2 * B₂))
    (a : Id → ℂ)
    (i : Outer (BinSharp B₁ left k common) (BinSharp B₂ right l common) common j)
    (u : BinQuotient B₁ left k common) (v : BinQuotient B₂ right l common) :
    let d₁ := Equiv.refl (Outer (BinSharp B₁ left k common) (BinSharp B₂ right l common) common j)
    let d₂ := swapOuter (BinSharp B₁ left k common) (BinSharp B₂ right l common) common j
    let s₁ := bandSide (B := B₁) (cols := left) (k := k) d₁ hB₂ hright hd₂ (gaussAmplitude false) true
    let s₂ := bandSide (B := B₂) (cols := right) (k := l) d₂ hB₁ hleft hd₁ (gaussAmplitude true) true
    let w := crossedWeight X k l i.2.2.1.val i.1.val i.2.1.val i.2.2.2.val
    let T := X * (2 : ℝ) ^ j / (radicalScale B₁ k * radicalScale B₂ l)
    let z := (rowNorm i.2.2.2.val : ℝ) / (2 : ℝ) ^ j
    maskedBandPoint W X (binCols B₁ left k) (binCols B₂ right l) a
        i.2.2.1.val i.1.val i.2.1.val u.val v.val i.2.2.2.val =
      (w * (s₁.entry (labelCoeff (binCols B₁ left k) common a) i u *
        star (s₂.entry (labelCoeff (binCols B₂ right l) common a) i v))) *
          paperRadialFourier W (T * (z / (s₁.rowRatio i u * s₂.rowRatio i v))) := by
  dsimp only
  rw [bandSide_entry_eq_masked _ _ _ _ hleft, bandSide_entry_eq_masked _ _ _ _ hright,
    bandSide_rowRatio_eq_padded, bandSide_rowRatio_eq_padded]
  simp only [rowGroup, groupSharp, groupCommon, rowOpposite, rowDual, Equiv.refl_apply, swapOuter,
    Equiv.coe_fn_mk, ite_true]
  let P : Id := i.1.val
  let Q : Id := i.2.1.val
  let r : Id := i.2.2.1.val
  let h : O := i.2.2.2.val
  let A := restore (P, r, u.val)
  let B := restore (Q, r, v.val)
  by_cases hp : (P, r, u.val) ∈ handleCols (binCols B₁ left k) r
  · by_cases hq : (Q, r, v.val) ∈ handleCols (binCols B₂ right l) r
    · have hsleft : ∀ A ∈ binCols B₁ left k, Supported A := fun I hI => hleft I (Finset.mem_filter.mp hI).1
      have hsright : ∀ A ∈ binCols B₂ right l, Supported A := fun I hI => hright I (Finset.mem_filter.mp hI).1
      obtain ⟨hA, _, hP, hAr⟩ := handleCols_spec hsleft hp
      obtain ⟨hB, _, hQ, hBr⟩ := handleCols_spec hsright hq
      have hAn : A.radical = r * u.val := hAr
      have hBn : B.radical = r * v.val := hBr
      have hAs : Supported A := hsleft A hA
      have hBs : Supported B := hsright B hB
      have hArg := normalized_argument_of_band h hAs hBs (by positivity : 0 < (2 : ℝ) ^ j)
        (radicalScale_pos hB₁ k) (radicalScale_pos hB₂ l) hAn hBn (X := X)
      have hp' : (i.1.val, i.2.2.1.val, u.val) ∈ handleCols (binCols B₁ left k) i.2.2.1.val := hp
      have hq' : (i.2.1.val, i.2.2.1.val, v.val) ∈ handleCols (binCols B₂ right l) i.2.2.1.val := hq
      simp only [maskedBandPoint, hp', hq', ite_true, maskedCoeff, paddedRadicalRatio, handleRadical]
      rw [← hArg]
      have hTerm := crossed_term_on_bin W X hAs hBs (hleftF A (Finset.mem_filter.mp hA).1)
        (hrightF B (Finset.mem_filter.mp hB).1) hA hB hAn hBn (a A) (a B) h
        (P := P) (Q := Q)
      change radicalExcess A = P at hP
      change radicalExcess B = Q at hQ
      rw [hP, hQ]
      have hAcast : (Ideal.absNorm (r * u.val) : ℝ) = radicalNorm A := by rw [radicalNorm, hAn]
      have hBcast : (Ideal.absNorm (r * v.val) : ℝ) = radicalNorm B := by rw [radicalNorm, hBn]
      rw [hAcast, hBcast, hTerm, crossedWeight]
      ring
    · simp [maskedBandPoint, maskedCoeff, hp, hq, P, Q, r]
  · simp [maskedBandPoint, maskedCoeff, hp, P, r]

theorem masked_rectangle_bound (W : 𝓢(ℝ, ℂ)) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 < D ∧
      ∀ {X B₁ B₂ G M₁ M₂ mass : ℝ} {left right common : Finset Id} {k l : BinKey} {j : ℕ},
      0 < X → 0 < B₁ → 0 < B₂ → 0 < G → 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ A ∈ left, Supported A) → (∀ A ∈ right, Supported A) → (∀ r ∈ common, Supported r) →
      (∀ A ∈ left, SixthPowerFree A) → (∀ A ∈ right, SixthPowerFree A) →
      (∀ A ∈ left, (Ideal.absNorm A : ℝ) ∈ Set.Icc B₁ (2 * B₁)) →
      (∀ A ∈ right, (Ideal.absNorm A : ℝ) ∈ Set.Icc B₂ (2 * B₂)) →
      (∀ r ∈ common, (Ideal.absNorm r : ℝ) ∈ Set.Icc G (2 * G)) →
      (∀ v : BinQuotient B₁ left k common → ℂ, (∑ z : ShiftedRows l j,
        ‖∑ q : BinQuotient B₁ left k common, idealRowHom z.val q.val * v q‖ ^ 2) ≤ M₁ * ∑ q, ‖v q‖ ^ 2) →
      (∀ v : BinQuotient B₂ right l common → ℂ, (∑ z : ShiftedRows k j,
        ‖∑ q : BinQuotient B₂ right l common, idealRowHom z.val q.val * v q‖ ^ 2) ≤ M₂ * ∑ q, ‖v q‖ ^ 2) →
      ∀ (a : Id → ℂ), (∑ A ∈ left, ‖a A‖ ^ 2) ≤ mass → (∑ A ∈ right, ‖a A‖ ^ 2) ≤ mass →
      let T := X * (2 : ℝ) ^ j / (radicalScale B₁ k * radicalScale B₂ l)
      let E₁ := (D * (4 * excessScale l * (2 : ℝ) ^ j) ^ ε) * M₁ * (2 * excessScale k / B₁) *
        (D * (8 * B₁) ^ ε)
      let E₂ := (D * (4 * excessScale k * (2 : ℝ) ^ j) ^ ε) * M₂ * (2 * excessScale l / B₂) *
        (D * (8 * B₂) ^ ε)
      ‖∑ i : Outer (BinSharp B₁ left k common) (BinSharp B₂ right l common) common j,
          ∑ u : BinQuotient B₁ left k common, ∑ v : BinQuotient B₂ right l common,
          maskedBandPoint W X (binCols B₁ left k) (binCols B₂ right l) a
            i.2.2.1.val i.1.val i.2.1.val u.val v.val i.2.2.2.val‖ ≤
        (C / (1 + T) ^ N) * (X * (Real.sqrt E₁ * Real.sqrt E₂)) * mass := by
  obtain ⟨C, hC, hFourier⟩ := crossed_fourier_block_distinct_labels W N
  obtain ⟨D, hD, hSide⟩ := bandSide_bounds ε hε
  refine ⟨C, D, hC, hD, ?_⟩
  intro X B₁ B₂ G M₁ M₂ mass left right common k l j hX hB₁ hB₂ hG hM₁ hM₂
    hs₁ hs₂ hsG hf₁ hf₂ hd₁ hd₂ hdG ho₁ ho₂ a hm₁ hm₂
  let P := BinSharp B₁ left k common
  let Q := BinSharp B₂ right l common
  let ι := Outer P Q common j
  let d₁ := Equiv.refl ι
  let d₂ := swapOuter P Q common j
  let g₁ := gaussAmplitude false
  let g₂ := gaussAmplitude true
  let L₁ := binCols B₁ left k
  let L₂ := binCols B₂ right l
  let a₁ := labelCoeff L₁ common a
  let a₂ := labelCoeff L₂ common a
  let s₁ := bandSide (B := B₁) (cols := left) (k := k) d₁ hB₂ hs₂ hd₂ g₁ true
  let s₂ := bandSide (B := B₂) (cols := right) (k := l) d₂ hB₁ hs₁ hd₁ g₂ true
  let T := X * (2 : ℝ) ^ j / (radicalScale B₁ k * radicalScale B₂ l)
  let w (i : ι) := crossedWeight X k l i.2.2.1.val i.1.val i.2.1.val i.2.2.2.val
  let z (i : ι) := (rowNorm i.2.2.2.val : ℝ) / (2 : ℝ) ^ j
  have hT : 0 < T := div_pos (mul_pos hX (by positivity))
    (mul_pos (radicalScale_pos hB₁ k) (radicalScale_pos hB₂ l))
  have hw (i : ι) : ‖w i‖ ≤ X := by
    obtain ⟨_, _, _, hp⟩ := mem_sharpProjection.mp i.1.property
    obtain ⟨_, _, _, hq⟩ := mem_sharpProjection.mp i.2.1.property
    have hLeft : ∀ A ∈ L₁, Supported A := fun A hA => hs₁ A (Finset.mem_filter.mp hA).1
    have hRight : ∀ A ∈ L₂, Supported A := fun A hA => hs₂ A (Finset.mem_filter.mp hA).1
    have hp' := (handleCols_spec hLeft hp).1
    have hq' := (handleCols_spec hRight hq).1
    exact crossedWeight_norm_le hX.le (hLeft _ hp') (hRight _ hq') hp' hq'
  have hz (i : ι) : 1 ≤ z i ∧ z i ≤ 2 := by
    have hK : 0 < (2 : ℝ) ^ j := by positivity
    have hi : (rowNorm i.2.2.2.val : ℝ) ∈ Set.Icc ((2 : ℝ) ^ j) (2 * (2 : ℝ) ^ j) :=
      dual_bin_window d₁ i
    exact ⟨(le_div_iff₀ hK).2 (by simpa only [one_mul] using hi.1), (div_le_iff₀ hK).2 hi.2⟩
  have ha₁ : (∑ A, ‖a₁ A‖ ^ 2) ≤ mass :=
    (labelCoeff_mass L₁ common a).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset ..) (fun _ _ _ => sq_nonneg _)).trans hm₁)
  have ha₂ : (∑ A, ‖a₂ A‖ ^ 2) ≤ mass :=
    (labelCoeff_mass L₂ common a).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset ..) (fun _ _ _ => sq_nonneg _)).trans hm₂)
  obtain ⟨b₁, he₁⟩ := hSide d₁ hB₁ hB₂ hG hM₁ hs₁ hs₂ hsG hd₁ hd₂ hdG g₁
    (norm_gaussAmplitude_le_one false) true ho₁
  obtain ⟨b₂, he₂⟩ := hSide d₂ hB₂ hB₁ hG hM₂ hs₂ hs₁ hsG hd₂ hd₁ hdG g₂
    (norm_gaussAmplitude_le_one true) true ho₂
  have hblock := hFourier T hT s₁ s₂ b₁ b₂ a₁ a₂ w z X mass hX.le hw hz ha₁ ha₂
  have heq : (∑ i : ι, ∑ u : BinQuotient B₁ left k common, ∑ v : BinQuotient B₂ right l common,
        maskedBandPoint W X L₁ L₂ a i.2.2.1.val i.1.val i.2.1.val u.val v.val i.2.2.2.val) =
      ∑ i : ι, ∑ u : BinQuotient B₁ left k common, ∑ v : BinQuotient B₂ right l common,
        (w i * (s₁.entry a₁ i u * star (s₂.entry a₂ i v))) *
          paperRadialFourier W (T * (z i / (s₁.rowRatio i u * s₂.rowRatio i v))) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    exact maskedBandPoint_eq_side_point W X hB₁ hB₂ hs₁ hs₂ hf₁ hf₂ hd₁ hd₂ a i u v
  rw [← heq, he₁, he₂] at hblock
  exact hblock

theorem actual_mobius_band_eq_rectangle (W : 𝓢(ℝ, ℂ)) (X : ℝ) (a : Id → ℂ)
    (B₁ B₂ : ℝ) (left right common : Finset Id) (k l : BinKey) (j : ℕ) :
    let L₁ := binCols B₁ left k
    let L₂ := binCols B₂ right l
    (∑ r ∈ common, (moebius r : ℂ) * ∑ u ∈ handleCols L₁ r, ∑ v ∈ handleCols L₂ r,
      (a (restore u) * star (a (restore v))) * bandKernel W X j (restore u) (restore v)) =
      ∑ i : Outer (BinSharp B₁ left k common) (BinSharp B₂ right l common) common j,
        ∑ u : BinQuotient B₁ left k common, ∑ v : BinQuotient B₂ right l common,
        maskedBandPoint W X L₁ L₂ a i.2.2.1.val i.1.val i.2.1.val u.val v.val i.2.2.2.val := by
  intro L₁ L₂
  let F (r : Id) (u v : GoldbachSexticRadicalReindex.RadicalHandle) : ℂ :=
    (moebius r : ℂ) * ((a (restore u) * star (a (restore v))) * bandKernel W X j (restore u) (restore v))
  have hPoint (r P Q U V : Id) :
      (if (P, r, U) ∈ handleCols L₁ r then
        if (Q, r, V) ∈ handleCols L₂ r then F r (P, r, U) (Q, r, V) else 0 else 0) =
        ∑ h ∈ dyadicRows j, maskedBandPoint W X L₁ L₂ a r P Q U V h := by
    by_cases hp : (P, r, U) ∈ handleCols L₁ r <;> by_cases hq : (Q, r, V) ∈ handleCols L₂ r <;>
      simp [maskedBandPoint, hp, hq, F, bandKernel, crossedDualBand, Finset.mul_sum, mul_assoc]
  simp only [Finset.mul_sum]
  rw [sum_handle_pairs_eq_rectangle L₁ L₂ common F]
  simp only [hPoint, Fintype.sum_prod_type, ← Finset.sum_coe_sort (sharpProjection L₁ common),
    ← Finset.sum_coe_sort (sharpProjection L₂ common), ← Finset.sum_coe_sort common,
    ← Finset.sum_coe_sort (quotientProjection L₁ common), ← Finset.sum_coe_sort (quotientProjection L₂ common),
    ← Finset.sum_coe_sort (dyadicRows j)]
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  intro Q _
  apply Finset.sum_congr rfl
  intro r _
  calc
    _ = ∑ U : quotientProjection L₁ common, ∑ h : dyadicRows j, ∑ V : quotientProjection L₂ common,
        maskedBandPoint W X L₁ L₂ a r.val P.val Q.val U.val V.val h.val :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

end GoldbachSexticRectangularFourier

#print axioms GoldbachSexticRectangularFourier.crossed_fourier_block_distinct_labels
#print axioms GoldbachSexticRectangularFourier.maskedBandPoint_eq_side_point
#print axioms GoldbachSexticRectangularFourier.masked_rectangle_bound
#print axioms GoldbachSexticRectangularFourier.actual_mobius_band_eq_rectangle
