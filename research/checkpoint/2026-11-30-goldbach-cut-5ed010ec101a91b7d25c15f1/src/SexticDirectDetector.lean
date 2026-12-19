import SexticFreeIteration
import OAI.NumberTheory.DirichletL.RowCompletion.CompletedEnergy

/-!
# The direct estimate for the outside detector

The finite outside column sum uses its original normalized Gauss coefficients.
Its column cap is set by the support of the radial window.
-/

namespace GoldbachSexticDirectDetector

open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve hiding O
open OAI.CanonicalRowCompletion
open OAI.CompletedGauss hiding O
open OAI.ConcretePrimeRowBridge (idealGenerator primePool idealSupport idealSupport_product_eq)
open OAI.SecondPassArithmetic (firstFrequencyDisk rowMajorant radialFromLog radialFromLog_support)
open GoldbachSexticBandOperatorCompletion
open GoldbachSexticFreeBootstrap (UniformTransposedCapacity)
open scoped BigOperators Classical ContDiff SchwartzMap

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

theorem norm_squarefreeGaussCoefficient_of_admissible {I : Id} (hI : Admissible I) :
    ‖squarefreeGaussCoefficient I‖ = 1 := by
  let F : Finset Id := {I}
  have hF : ∀ J ∈ F, Admissible J := by
    intro J hJ
    rwa [Finset.mem_singleton.mp hJ]
  have hIF : I ∈ F := by simp [F]
  let p := poolPrimary F
  let hp := poolPrimary_ne_zero F hF
  let : ∀ j : primePool F, (Ideal.span {p j}).IsMaximal :=
    fun j => by rw [show Ideal.span {p j} = j.val from poolPrimary_span F hF j]; infer_instance
  have hpr (j : primePool F) : lambda ^ 2 ∣ p j - 1 :=
    (primaryPrime_spec j.val (hp j)).2.2.2
  let T := idealSupport F I
  have hSpan : Ideal.span {∏ j ∈ T, p j} = I := by
    change Ideal.span {∏ j ∈ idealSupport F I, poolPrimary F j} = I
    rw [← primaryGenerator_eq_poolProduct F hF I hIF]
    exact (primaryGenerator_spec I (primaryGenerator_admissible I hI)).1
  rw [← hSpan, squarefreeGaussCoefficient_finset p hp (poolPrimary_coprime F hF)
    (poolPrimary_good F hF) hpr T]
  exact OAI.SecondPassArithmetic.columnCoefficient_norm_one p hp
    (poolPrimary_coprime F hF) (poolPrimary_good F hF) (poolPrimary_odd F hF) T

def outsideColumnCap (b X : ℝ) : ℝ := max 1 (b * X)

def outsideColumns (S : Finset Id) (D : ℕ) (b X : ℝ) : Finset Id :=
  (OAI.InitialMeanSquare.outsideSquarefreeIdeals S D).filter
    fun I => N[I] ≤ outsideColumnCap b X

def outsideCoefficient (S : Finset Id) (Ψ : O →* ℂ) (m f : O)
    (W : ℝ → ℂ) (X : ℝ) (I : Id) : ℂ :=
  columnWeight (rowTwist Ψ (m * excludedGenerator S) f 1) I * W (N[I] / X)

private theorem outsideColumn_admissible {S : Finset Id} {D : ℕ} {b X : ℝ}
    (hbad : fixedBadPrimes ⊆ S) {I : Id} (hI : I ∈ outsideColumns S D b X) :
    Admissible I :=
  OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mp hI).1

/-- The source is precisely the finite operator with the original Gauss coefficients. -/
theorem outsideCanonicalRow_eq_operator (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
    (hSp : ∀ P ∈ S, Prime P) (Ψ : O →* ℂ) (m f z : O) (W : ℝ → ℂ)
    (b X : ℝ) (hX : 0 < X) (hW : ∀ t, W t ≠ 0 → t ≤ b) (hD : b * X ≤ D) :
    outsideCanonicalRow S D hbad Ψ m f z W X =
      ∑ I ∈ outsideColumns S D b X, idealRowHom z I * outsideCoefficient S Ψ m f W X I := by
  rw [outsideCanonicalRow_eq_global S D hbad hSp Ψ m f z W b X hX hW hD,
    weighted_column_tsum_eq S D hSp Ψ (m * excludedGenerator S) f z
      (fun P hP => P.mul_mem_left m (excludedGenerator_mem S hP)) W b X hX hW hD,
    outsideColumns, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases hcap : N[I] ≤ outsideColumnCap b X
  · rw [ite_eq_left hcap]
    have hs := OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I hI
    have hg := (primaryGenerator_spec I (primaryGenerator_admissible I hs)).1
    unfold outsideCoefficient columnWeight
    rw [rowTwist_row_factor Ψ (m * excludedGenerator S) f z (primaryGenerator I), hg]
    ring
  · rw [ite_eq_right hcap]
    have hzero : W (N[I] / X) = 0 := by
      by_contra hn
      exact hcap (((div_le_iff₀ hX).mp (hW _ hn)).trans (le_max_right _ _))
    rw [hzero, mul_zero]

/-- The Gauss-normalized coefficient mass is linear in the actual support cap. -/
theorem outsideCoefficient_mass_le (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
    (Ψ : O →* ℂ) (hΨ : ∀ z, ‖Ψ z‖ ≤ 1) (m f : O) (W : ℝ → ℂ) (b X M : ℝ)
    (_hM : 0 ≤ M) (hWM : ∀ t, ‖W t‖ ≤ M) :
    (∑ I ∈ outsideColumns S D b X, ‖outsideCoefficient S Ψ m f W X I‖ ^ 2) ≤
      128 * outsideColumnCap b X * M ^ 2 := by
  let cols := outsideColumns S D b X
  have had (I : Id) (hI : I ∈ cols) : Admissible I := outsideColumn_admissible hbad hI
  have hN (I : Id) (hI : I ∈ cols) : N[I] ≤ outsideColumnCap b X := (Finset.mem_filter.mp hI).2
  have hcount := OAI.DescentFiberCost.finite_ideal_count_real cols (outsideColumnCap b X)
    (le_max_left _ _) (fun I hI => (had I hI).1) hN
  have hv (I : Id) (hi : I ∈ cols) : ‖outsideCoefficient S Ψ m f W X I‖ ≤ M := by
    unfold outsideCoefficient columnWeight
    rw [norm_mul, norm_mul, norm_squarefreeGaussCoefficient_of_admissible (had I hi), one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (rowTwist_norm Ψ hΨ _ _ _ _)).trans (hWM _)
  calc
    _ ≤ ∑ _I ∈ cols, M ^ 2 := by
      exact Finset.sum_le_sum (fun I hi => pow_le_pow_left₀ (norm_nonneg _) (hv I hi) 2)
    _ = (cols.card : ℝ) * M ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (sq_nonneg _)

/-- A uniform lattice bound on the exact argument-character matrix. -/
def HasDetectorLatticeBound (E : ℝ → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ K L : ℝ, 1 ≤ K → 1 ≤ L → ∀ cols : Finset Id,
    (∀ J ∈ cols, Supported J ∧ Squarefree J) →
    (∀ J ∈ cols, N[J] ≤ L) → ∀ a : Id → ℂ,
      (∑ z ∈ OAI.ConcretePrimeRowBridge.rowNormDisk ⌊K⌋₊,
        ‖∑ J ∈ cols, idealRowHom z J * a J‖ ^ 2) ≤
        C * E K L * ∑ J ∈ cols, ‖a J‖ ^ 2

/-- Apply a lattice bound to the actual detector on its nonzero frequency disk. -/
theorem outsideCanonicalRow_disk_energy_of_operator {E : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hE : ∀ K L : ℝ, 1 ≤ K → 1 ≤ L → 0 ≤ E K L)
    (hOp : HasDetectorLatticeBound E C) :
    ∀ (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S),
      (∀ P ∈ S, Prime P) → ∀ (Ψ : O →* ℂ), (∀ z, ‖Ψ z‖ ≤ 1) →
      ∀ (m f : O) (W : ℝ → ℂ) (b X K M : ℝ), 0 < X → 1 ≤ K → 0 ≤ M →
      (∀ t, W t ≠ 0 → t ≤ b) → b * X ≤ D → (∀ t, ‖W t‖ ≤ M) →
      (∑ z ∈ (firstFrequencyDisk K).erase 0, ‖outsideCanonicalRow S D hbad Ψ m f z W X‖ ^ 2) ≤
        (128 * C) * E K (outsideColumnCap b X) * (outsideColumnCap b X * M ^ 2) := by
  intro S D hbad hSp Ψ hΨ m f W b X K M hX hK hM hW hD hWM
  let cols := outsideColumns S D b X
  let L := outsideColumnCap b X
  have hL : 1 ≤ L := le_max_left _ _
  have hCols (I : Id) (hI : I ∈ cols) : Supported I ∧ Squarefree I := by
    have hI' := outsideColumn_admissible hbad hI
    exact ⟨⟨hI'.1, hI'.2.2⟩, hI'.2.1⟩
  have hNorm (I : Id) (hI : I ∈ cols) : N[I] ≤ L := (Finset.mem_filter.mp hI).2
  have h := hOp K L hK hL cols hCols hNorm
    (outsideCoefficient S Ψ m f W X)
  rw [← GoldbachSexticBadRowCompletion.unrestrictedDisk_eq_firstFrequencyDisk_erase K
    (zero_le_one.trans hK)]
  simp_rw [outsideCanonicalRow_eq_operator S D hbad hSp Ψ m f _ W b X hX hW hD]
  have hEnv : 0 ≤ E K L := hE K L hK hL
  calc
    _ ≤ C * E K L *
        ∑ I ∈ cols, ‖outsideCoefficient S Ψ m f W X I‖ ^ 2 := h
    _ ≤ C * E K L * (128 * L * M ^ 2) :=
      mul_le_mul_of_nonneg_left (outsideCoefficient_mass_le S D hbad Ψ hΨ m f W b X M hM hWM)
        (mul_nonneg hC hEnv)
    _ = _ := by change _ = (128 * C) * E K L * (L * M ^ 2); ring

/-- Direct estimate for the retained logarithmic source at its actual row and column scales. -/
theorem outsideLogEnergy_le_of_operator {E : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hE : ∀ K L : ℝ, 1 ≤ K → 1 ≤ L → 0 ≤ E K L)
    (hOp : HasDetectorLatticeBound E C) :
    ∀ (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S),
      (∀ P ∈ S, Prime P) → ∀ (Ψ : O →* ℂ), (∀ z, ‖Ψ z‖ ≤ 1) → ∀ (m : O)
      (labels : Finset Id) (V : ℝ → ℂ) (hVs : ContDiff ℝ ∞ V) (A : ℝ)
      (hV : ∀ t, V t ≠ 0 → |t| ≤ A) (X F K M : ℝ),
      0 < X → 1 ≤ F → 1 ≤ 2 * K → 0 ≤ M →
      Real.exp A * X ≤ D → (∀ I ∈ labels, I ≠ 0) → (∀ I ∈ labels, N[I] ≤ F) →
      (∀ t, ‖radialFromLog V hVs A hV t‖ ≤ M) →
      outsideLogEnergy S D hbad Ψ m labels V X K ≤
        (128 * (128 * C)) * SchwartzMap.seminorm ℝ 0 0 rowMajorant *
          F * E (2 * K) (outsideColumnCap (Real.exp A) X) *
          (outsideColumnCap (Real.exp A) X * M ^ 2) := by
  have hDisk := outsideCanonicalRow_disk_energy_of_operator hC hE hOp
  intro S D hbad hSp Ψ hΨ m labels V hVs A hV X F K M hX hF hK hM hD hNZ hNorm hWM
  let R := (firstFrequencyDisk (2 * K)).erase 0
  let W := radialFromLog V hVs A hV
  let L := outsideColumnCap (Real.exp A) X
  let Cw : ℝ := SchwartzMap.seminorm ℝ 0 0 rowMajorant
  let B := (128 * C) * E (2 * K) L * (L * M ^ 2)
  have hKpos : 0 < K := by linarith
  have hL : 1 ≤ L := le_max_left _ _
  have hCw : 0 ≤ Cw := apply_nonneg _ _
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (hE (2 * K) L hK hL))
    (mul_nonneg (zero_le_one.trans hL) (sq_nonneg _))
  have hcount := OAI.DescentFiberCost.finite_ideal_count_real labels F hF hNZ hNorm
  have hRow (I : Id) :
      (∑ z ∈ R, ‖outsideCanonicalRow S D hbad Ψ m (idealGenerator I) z W X‖ ^ 2) ≤ B :=
    hDisk S D hbad hSp Ψ hΨ m (idealGenerator I) W (Real.exp A) X (2 * K) M hX hK hM
      (fun t ht => (radialFromLog_support V hVs A hV t ht).2) hD hWM
  rw [outsideLogEnergy_eq_completed S D hbad Ψ m labels V hVs A hV X K hX,
    rowFamilyEnergy_eq_sum labels _ K hKpos]
  calc
    _ ≤ ∑ I ∈ labels, ∑ z ∈ R, Cw * ‖outsideCanonicalRow S D hbad Ψ m (idealGenerator I) z W X‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro I _
      apply Finset.sum_le_sum
      intro z _
      exact mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans
        (SchwartzMap.norm_le_seminorm ℝ rowMajorant _)) (sq_nonneg _)
    _ ≤ ∑ _I ∈ labels, Cw * B := by
      apply Finset.sum_le_sum
      intro I _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hRow I) hCw
    _ ≤ (128 * F) * (Cw * B) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (mul_nonneg hCw hB)
    _ = _ := by dsimp only [B, Cw, L]; ring

theorem detectorLatticeBound_of_uniform (hcapacity : UniformTransposedCapacity (7 / 6))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ HasDetectorLatticeBound (completedEnvelope (7 / 6) ε) C := by
  obtain ⟨T, hT, hcap⟩ := hcapacity ε hε
  obtain ⟨C, hC, hOp⟩ := unrestricted_energy_of_transposed (α := 7 / 6) le_rfl hε.le
  refine ⟨C * T, mul_pos hC hT, ?_⟩
  intro K L hK hL cols hCols hNorm a
  exact hOp T hT.le hcap cols hCols K L hK hL hNorm a

private theorem completedDetectorEnvelope_nonneg {ε K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    0 ≤ completedEnvelope (7 / 6) ε K L :=
  completedEnvelope_nonneg (zero_le_one.trans hK) (zero_le_one.trans hL)

theorem outsideCanonicalRow_disk_energy_of_uniform (hcapacity : UniformTransposedCapacity (7 / 6))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S),
      (∀ P ∈ S, Prime P) → ∀ (Ψ : O →* ℂ), (∀ z, ‖Ψ z‖ ≤ 1) →
      ∀ (m f : O) (W : ℝ → ℂ) (b X K M : ℝ), 0 < X → 1 ≤ K → 0 ≤ M →
      (∀ t, W t ≠ 0 → t ≤ b) → b * X ≤ D → (∀ t, ‖W t‖ ≤ M) →
      (∑ z ∈ (firstFrequencyDisk K).erase 0, ‖outsideCanonicalRow S D hbad Ψ m f z W X‖ ^ 2) ≤
        C * completedEnvelope (7 / 6) ε K (outsideColumnCap b X) * (outsideColumnCap b X * M ^ 2) := by
  obtain ⟨C, hC, hOp⟩ := detectorLatticeBound_of_uniform hcapacity ε hε
  exact ⟨128 * C, by positivity, outsideCanonicalRow_disk_energy_of_operator hC.le
    (fun _ _ => completedDetectorEnvelope_nonneg) hOp⟩

theorem outsideLogEnergy_le_of_uniform (hcapacity : UniformTransposedCapacity (7 / 6))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S),
      (∀ P ∈ S, Prime P) → ∀ (Ψ : O →* ℂ), (∀ z, ‖Ψ z‖ ≤ 1) → ∀ (m : O)
      (labels : Finset Id) (V : ℝ → ℂ) (hVs : ContDiff ℝ ∞ V) (A : ℝ)
      (hV : ∀ t, V t ≠ 0 → |t| ≤ A) (X F K M : ℝ),
      0 < X → 1 ≤ F → 1 ≤ 2 * K → 0 ≤ M →
      Real.exp A * X ≤ D → (∀ I ∈ labels, I ≠ 0) → (∀ I ∈ labels, N[I] ≤ F) →
      (∀ t, ‖radialFromLog V hVs A hV t‖ ≤ M) →
      outsideLogEnergy S D hbad Ψ m labels V X K ≤
        C * SchwartzMap.seminorm ℝ 0 0 rowMajorant *
          F * completedEnvelope (7 / 6) ε (2 * K) (outsideColumnCap (Real.exp A) X) *
          (outsideColumnCap (Real.exp A) X * M ^ 2) := by
  obtain ⟨C, hC, hOp⟩ := detectorLatticeBound_of_uniform hcapacity ε hε
  exact ⟨128 * (128 * C), by positivity, outsideLogEnergy_le_of_operator hC.le
    (fun _ _ => completedDetectorEnvelope_nonneg) hOp⟩

def directDetectorEnvelope (ε K L : ℝ) : ℝ :=
  (K * L) ^ ε * (K + K ^ (1 / 6 : ℝ) * L + K ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ))

theorem completedEnvelope_le_direct {ε K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hle : K ≤ L) :
    completedEnvelope (7 / 6) ε K L ≤ 2 * directDetectorEnvelope ε K L := by
  have hKp := zero_lt_one.trans_le hK
  have hpow : K ^ (7 / 6 : ℝ) ≤ K ^ (1 / 6 : ℝ) * L := by
    calc
      _ = K ^ (1 / 6 : ℝ) * K := by
        rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.rpow_add hKp, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  unfold completedEnvelope directDetectorEnvelope
  rw [mul_left_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hmix : 0 ≤ K ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) := by positivity
  linarith [show 0 ≤ K from zero_le_one.trans hK]

theorem forwardEnvelope_le_direct {ε K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hle : L ≤ K) :
    GoldbachSexticFreeBootstrap.forwardEnvelope (7 / 6) ε K L ≤ directDetectorEnvelope ε K L := by
  have hLp := zero_lt_one.trans_le hL
  have hpow : L ^ (7 / 6 : ℝ) ≤ K ^ (1 / 6 : ℝ) * L := by
    calc
      _ = L ^ (1 / 6 : ℝ) * L := by
        rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.rpow_add hLp, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hLp.le hle (by norm_num)) hLp.le
  unfold GoldbachSexticFreeBootstrap.forwardEnvelope directDetectorEnvelope
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (add_le_add le_rfl hpow) le_rfl


theorem directDetectorEnvelope_nonneg {ε K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) :
    0 ≤ directDetectorEnvelope ε K L := by unfold directDetectorEnvelope; positivity

theorem detectorLatticeBound_of_two {ε C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hOne : HasDetectorLatticeBound (completedEnvelope (7 / 6) ε) C₁)
    (hTwo : HasDetectorLatticeBound (GoldbachSexticFreeBootstrap.forwardEnvelope (7 / 6) ε) C₂) :
    ∃ C : ℝ, 0 < C ∧ HasDetectorLatticeBound (directDetectorEnvelope ε) C := by
  let C := max (2 * C₁) C₂
  have hC : 0 < C := hC₂.trans_le (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro K L hK hL cols hcols hnorm a
  have hMass : 0 ≤ (∑ J ∈ cols, ‖a J‖ ^ 2) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hE := directDetectorEnvelope_nonneg (ε := ε) (zero_le_one.trans hK) (zero_le_one.trans hL)
  rcases le_total K L with hKL | hLK
  · apply (hOne K L hK hL cols hcols hnorm a).trans
    refine mul_le_mul_of_nonneg_right ?_ hMass
    calc
      _ ≤ C₁ * (2 * directDetectorEnvelope ε K L) :=
        mul_le_mul_of_nonneg_left (completedEnvelope_le_direct hK hL hKL) hC₁.le
      _ = (2 * C₁) * directDetectorEnvelope ε K L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hE
  · apply (hTwo K L hK hL cols hcols hnorm a).trans
    refine mul_le_mul_of_nonneg_right ?_ hMass
    calc
      _ ≤ C₂ * directDetectorEnvelope ε K L :=
        mul_le_mul_of_nonneg_left (forwardEnvelope_le_direct hK hL hLK) hC₂.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE

end
end GoldbachSexticDirectDetector

#print axioms GoldbachSexticDirectDetector.outsideCoefficient_mass_le
#print axioms GoldbachSexticDirectDetector.outsideLogEnergy_le_of_uniform
#print axioms GoldbachSexticDirectDetector.detectorLatticeBound_of_two
#print axioms GoldbachSexticDirectDetector.outsideLogEnergy_le_of_operator
