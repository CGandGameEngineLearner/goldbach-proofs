import GbLongBoundHalfDisk
import GbActualSmallCommonFrequencyTail
import GbActualFinitePrefixIdentity

namespace GoldbachLongBoundFrequencyTail

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.ConcreteTraceCRT
open OAI.EisensteinSchwartzPoisson hiding O
open OAI.CanonicalQuadraticSieve (Supported Admissible fixedBadPrimes supported_mul_iff)
open OAI.ConcretePrimeRowBridge (rowNormDisk mem_rowNormDisk)
open OAI.IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open OAI.DisjointSexticGauss
open GoldbachSexticLatticeBands (rowNorm dyadicRows tsum_eq_tsum_dyadicRows)
open GoldbachSexticGcdEnergy GoldbachSexticDirectDetector GoldbachSexticDivisorAssembly
open GoldbachActualFarGramPoissonArithmetic GoldbachActualHalfDiskReceiver
open GoldbachActualFarGramShift GoldbachPoissonFrequencyTail
open GoldbachActualSmallCommonFrequencyTail GoldbachLongBoundWeightedReceiver
open GoldbachLongBoundHalfDisk GoldbachRelaxedPoissonScales
open GoldbachActualFinitePrefixIdentity (finitePrefixChunk)
open OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass
open OAI.CanonicalQuadraticSieve (idealRange)
open OAI.SecondPassArithmetic (normHeightTwist normHeightTwist_norm_le)
open OAI.ConcretePrimeRowBridge (idealGenerator)
open scoped BigOperators Classical SchwartzMap ContDiff

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => (Ideal.span ({z} : Set O))
local notation "n[" h "]" => N[J[h]]

def relaxedSmallCommonDualPrefix (Φ : 𝓢(ℝ, ℂ)) (Z k y : ℝ) (cols : Finset Id) (c : Id → ℂ) : ℂ :=
  ∑ G ∈ (gcdIndices cols).filter (fun G => N[G] < Z ^ (3 / 100 : ℝ)),
    ∑ p ∈ residualPairs cols G, (c (G * p.1) * star (c (G * p.2))) * dualPairPrefix Φ Z k y G p.1 p.2

def relaxedSmallCommonDualTail (Φ : 𝓢(ℝ, ℂ)) (Z k y : ℝ) (cols : Finset Id) (c : Id → ℂ) : ℂ :=
  ∑ G ∈ (gcdIndices cols).filter (fun G => N[G] < Z ^ (3 / 100 : ℝ)),
    ∑ p ∈ residualPairs cols G, (c (G * p.1) * star (c (G * p.2))) * dualPairTail Φ Z k y G p.1 p.2

set_option maxHeartbeats 1000000 in
theorem relaxed_small_common_prefix_eq_chunk_sum {q : ℕ} (Ψ : O →* ℂ) (m f : O)
    (W : ℝ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (b Z k y : ℝ) (cap : ℕ) :
    let S := reflectionExcludedPrimes q
    let X := Z ^ y
    let K := Z ^ k
    let cols := outsideColumns S cap b X
    let c := outsideCoefficient S Ψ m f W X
    (X : ℂ)⁻¹ * relaxedSmallCommonDualPrefix Φ Z k y cols c =
      ∑ G ∈ (gcdIndices cols).filter (fun G => N[G] < Z ^ (3 / 100 : ℝ)),
        ∑ E ∈ idealDivisors G, finitePrefixChunk (q := q) Ψ m f W Φ b X K cap G E
          (dualRowsBelow (factoredDualCap Z k y G E)) := by
  let S := reflectionExcludedPrimes q
  let X := Z ^ y
  let K := Z ^ k
  let cols := outsideColumns S cap b X
  let c := outsideCoefficient S Ψ m f W X
  let gs := (gcdIndices cols).filter (fun G => N[G] < Z ^ (3 / 100 : ℝ))
  let C (G : Id) (p : Id × Id) := c (G * p.1) * star (c (G * p.2))
  let B (G : Id) (p : Id × Id) (E : Id) :=
    cutPairWeight K E p.1 p.2 * ∑ h ∈ dualRowsBelow (factoredDualCap Z k y G E),
      actualDualTerm Φ (K / N[E]) p.1 p.2 h
  change (X : ℂ)⁻¹ * (∑ G ∈ gs, ∑ p ∈ residualPairs cols G,
    C G p * ∑ E ∈ idealDivisors G, B G p E) =
      ∑ G ∈ gs, ∑ E ∈ idealDivisors G, (X : ℂ)⁻¹ *
        (∑ p ∈ residualPairs cols G, C G p * B G p E)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro G _
  calc
    _ = (X : ℂ)⁻¹ * (∑ p ∈ residualPairs cols G, ∑ E ∈ idealDivisors G, C G p * B G p E) := by
      exact congrArg ((X : ℂ)⁻¹ * ·) (Finset.sum_congr rfl (fun p _ => Finset.mul_sum _ _ _))
    _ = (X : ℂ)⁻¹ * (∑ E ∈ idealDivisors G, ∑ p ∈ residualPairs cols G, C G p * B G p E) :=
      congrArg ((X : ℂ)⁻¹ * ·) Finset.sum_comm
    _ = _ := Finset.mul_sum _ _ _

private theorem norm_pos_of_ne_zero (I : Id) (hI : I ≠ 0) : 0 < N[I] := by
  exact_mod_cast Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

private theorem divisor_ne_zero {G E : Id} (hG : G ≠ 0) (hE : E ∈ idealDivisors G) :
    E ≠ 0 := ne_zero_of_dvd_ne_zero hG ((mem_idealDivisors hG).mp hE)

/-- Exact common-factor Gram, split into the finite prefix and the discarded
Schwartz tail at the same actual cutoff in every row-divisor fiber. -/
theorem relaxedSmallCommonDual_eq_prefix_add_tail (Φ : 𝓢(ℝ, ℂ)) (Z k y : ℝ) (hZ : 0 < Z)
    (cols : Finset Id) (c : Id → ℂ) (hcols : ∀ I ∈ cols, Supported I) :
    relaxedSmallCommonDual Φ Z (Z ^ k) cols c =
      relaxedSmallCommonDualPrefix Φ Z k y cols c + relaxedSmallCommonDualTail Φ Z k y cols c := by
  rw [relaxedSmallCommonDual, relaxedSmallCommonDualPrefix, relaxedSmallCommonDualTail, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro G hG
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hG0 := (gcdIndices_supported cols hcols G (Finset.mem_filter.mp hG).1).1
  obtain ⟨hA, hB, hne⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
  have hAs := ((supported_mul_iff _ _).mp (hcols _ ((mem_residualCols cols G p.1 hG0).mp hA))).2
  have hBs := ((supported_mul_iff _ _).mp (hcols _ ((mem_residualCols cols G p.2 hG0).mp hB))).2
  rw [dualPairKernel_eq_prefix_add_tail Φ Z k y hZ G p.1 p.2 hG0 hAs hBs hne, mul_add]

private theorem norm_at_least_one (I : Id) (hI : I ≠ 0) : 1 ≤ N[I] := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

private theorem divisor_norm_le {G E : Id} (hG : G ≠ 0) (hE : E ∈ idealDivisors G) :
    N[E] ≤ N[G] := by
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h => hG (Ideal.absNorm_eq_zero_iff.mp h)))
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp ((mem_idealDivisors hG).mp hE)))

set_option maxHeartbeats 1000000 in
private theorem norm_actualDual_tail_le (Φ : 𝓢(ℝ, ℂ)) (C : ℝ)
    (hTail : ∀ Z L H : ℝ, 1 ≤ Z → Z ^ (-3 : ℝ) ≤ L →
      Z ^ (1 / 1000 : ℝ) ≤ L * H →
      (∑' h : {h : O // H ≤ ‖eisEmbedding h‖ ^ 2},
        ‖paperRadialFourier Φ (L * ‖eisEmbedding h.val‖ ^ 2)‖) ≤ C * Z ^ (-10 : ℝ))
    (Z R H : ℝ) (hZ : 1 ≤ Z) (hR : 0 < R) (A B : Id)
    (hA : Supported A) (hB : Supported B) (hAs : Squarefree A) (hBs : Squarefree B)
    (hL : Z ^ (-3 : ℝ) ≤ R / (N[A] * N[B]))
    (hGap : Z ^ (1 / 1000 : ℝ) ≤ R / (N[A] * N[B]) * H) :
    ‖∑' h : {h : O // H ≤ n[h]}, actualDualTerm Φ R A B h.val‖ ≤ C * Z ^ (-10 : ℝ) := by
  let L := R / (N[A] * N[B])
  let f : O → ℂ := actualDualTerm Φ R A B
  let g (h : O) := ‖paperRadialFourier Φ (L * n[h])‖
  have hLp : 0 < L := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hZ) _).trans_le hL
  have hG : Summable g := by
    simpa only [g, eisEmbedding_norm_sq_eq_absNorm_span] using
      paperRadialFourier_lattice_summable_norm Φ L hLp
  have hF : Summable (fun h => ‖f h‖) := actual_dual_term_summable_norm Φ R hR A B hA hB
  have hDom (h : O) : ‖f h‖ ≤ g h := by
    have hGeo := (squarefree_dual_geometry A B hA hB hAs hBs R h).2.2.1
    rw [show f h = actualDualTerm Φ R A B h from rfl, actualDualTerm, hGeo, norm_mul, norm_mul, norm_star]
    rw [show R * n[h] / (N[A] * N[B]) = L * n[h] by unfold L; ring]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact mul_le_one₀ (idealRowHom_norm _ _) (norm_nonneg _) (idealRowHom_norm _ _)
  let I := {h : O // H ≤ n[h]}
  let U := {h : O // H ≤ ‖eisEmbedding h‖ ^ 2}
  have hFs : Summable (fun h : I => ‖f h.val‖) := hF.subtype (fun h : O => H ≤ n[h])
  have hGs : Summable (fun h : I => g h.val) := hG.subtype (fun h : O => H ≤ n[h])
  let toU (h : I) : U := ⟨h.val, by simpa only [eisEmbedding_norm_sq_eq_absNorm_span] using h.property⟩
  let toI (h : U) : I := ⟨h.val, by simpa only [eisEmbedding_norm_sq_eq_absNorm_span] using h.property⟩
  let e : I ≃ U := ⟨toU, toI, fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
  let F (h : U) := ‖paperRadialFourier Φ (L * ‖eisEmbedding h.val‖ ^ 2)‖
  change ‖∑' h : I, f h.val‖ ≤ _
  calc
    _ ≤ ∑' h : I, ‖f h.val‖ := norm_tsum_le_tsum_norm hFs
    _ ≤ ∑' h : I, g h.val := hFs.tsum_le_tsum (fun h : I => hDom h.val) hGs
    _ = ∑' h : I, F (e h) := by
      apply tsum_congr
      intro h
      dsimp only [F, e, g, toU, Equiv.coe_fn_mk]
      rw [eisEmbedding_norm_sq_eq_absNorm_span]
    _ = ∑' h : U, F h := e.tsum_eq F
    _ ≤ _ := hTail Z L H hZ hL hGap

private theorem norm_dualPairTail_le (Φ : 𝓢(ℝ, ℂ)) (C : ℝ) (hC : 0 ≤ C)
    (hTail : ∀ Z L H : ℝ, 1 ≤ Z → Z ^ (-3 : ℝ) ≤ L →
      Z ^ (1 / 1000 : ℝ) ≤ L * H →
      (∑' h : {h : O // H ≤ ‖eisEmbedding h‖ ^ 2},
        ‖paperRadialFourier Φ (L * ‖eisEmbedding h.val‖ ^ 2)‖) ≤ C * Z ^ (-10 : ℝ))
    (Z k y w : ℝ) (hZ : 1 < Z) (hk : 3 / 100 ≤ k) (hk1 : k ≤ 1)
    (hy : y ≤ 1) (hw : w ≤ 1 / 100000)
    (G A B : Id) (hG : G ≠ 0) (hGsmall : N[G] < Z ^ (3 / 100 : ℝ))
    (hA : Supported A) (hB : Supported B) (hAs : Squarefree A) (hBs : Squarefree B)
    (hA' : N[A] ≤ Z ^ (y - Real.logb Z N[G] + w))
    (hB' : N[B] ≤ Z ^ (y - Real.logb Z N[G] + w)) :
    ‖dualPairTail Φ Z k y G A B‖ ≤ ((idealDivisors G).card : ℝ) * C * Z ^ (-9 : ℝ) := by
  let g := Real.logb Z N[G]
  have hz := zero_lt_one.trans hZ
  have hGp := norm_pos_of_ne_zero G hG
  have hg_nonneg : 0 ≤ g := Real.logb_nonneg hZ (norm_at_least_one G hG)
  have hgk : g ≤ k := by
    have hg := Real.logb_le_logb_of_le hZ hGp hGsmall.le
    rw [Real.logb_rpow hz (ne_of_gt hZ)] at hg
    exact hg.trans hk
  unfold dualPairTail
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ E ∈ idealDivisors G, C * Z ^ (-9 : ℝ) := by
      apply Finset.sum_le_sum
      intro E hE
      let e := Real.logb Z N[E]
      let R := Z ^ k / N[E]
      let H := factoredDualCap Z k y G E
      have hE0 := divisor_ne_zero hG hE
      have hEp := norm_pos_of_ne_zero E hE0
      have he : e ≤ g := Real.logb_le_logb_of_le hZ hEp (divisor_norm_le hG hE)
      have hNE : N[E] ≤ Z ^ e := (Real.rpow_logb hz (ne_of_gt hZ) hEp).symm.le
      have hR : 0 < R := div_pos (by positivity) hEp
      have hT := factored_argument_threshold hZ.le (he.trans hgk) (by linarith only [hy, hg_nonneg])
        hw hEp hNE (norm_pos_of_ne_zero A hA.1) hA' (norm_pos_of_ne_zero B hB.1) hB'
      have hLocal := norm_actualDual_tail_le Φ C hTail Z R H hZ.le hR A B hA hB hAs hBs hT.1 hT.2
      rw [norm_mul]
      calc
        _ ≤ Z * (C * Z ^ (-10 : ℝ)) := mul_le_mul (norm_cutPairWeight_le Z k hZ.le hk1 E A B
          hE0 hA hB hAs hBs) hLocal (norm_nonneg _) hz.le
        _ = C * Z ^ (-9 : ℝ) := by
          rw [show Z * (C * Z ^ (-10 : ℝ)) = C * (Z ^ (1 : ℝ) * Z ^ (-10 : ℝ)) by
            rw [Real.rpow_one]; ring, ← Real.rpow_add hz]
          norm_num
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

set_option maxHeartbeats 1500000 in
/-- Beyond the finite cap, the actual small-common-factor contribution
is negligible after division by its original column scale. -/
theorem normalized_relaxed_small_common_tail (Φ : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
      (Ψ : O →* ℂ), (∀ z, ‖Ψ z‖ ≤ 1) → ∀ (m f : O) (W : ℝ → ℂ) (b M Z k y w : ℝ),
      1 < Z → 3 / 100 ≤ k → k ≤ 1 → y ≤ 1 → w ≤ 1 / 100000 →
      1 ≤ b * Z ^ y → b ≤ Z ^ w → 0 ≤ M → (∀ t, ‖W t‖ ≤ M) →
      let X := Z ^ y
      let cols := outsideColumns S D b X
      let coef := outsideCoefficient S Ψ m f W X
      ‖relaxedSmallCommonDualTail Φ Z k y cols coef‖ / X ≤ C * b * M ^ 2 * Z ^ (-5 : ℝ) := by
  obtain ⟨C,hC,hT⟩ := lattice_tail_beyond_cap Φ 16000 (a := 1 / 1000)
  have hT' : ∀ Z L H : ℝ, 1 ≤ Z → Z ^ (-3 : ℝ) ≤ L →
      Z ^ (1 / 1000 : ℝ) ≤ L * H →
      (∑' h : {h : O // H ≤ ‖eisEmbedding h‖ ^ 2},
        ‖paperRadialFourier Φ (L * ‖eisEmbedding h.val‖ ^ 2)‖) ≤ C * Z ^ (-10 : ℝ) := by
    have hExp : (6 - (1 / 1000 : ℝ) * ((16000 : ℕ) : ℝ)) = (-10 : ℝ) := by norm_num
    simpa only [hExp] using hT
  refine ⟨128 ^ (4 : ℕ) * C, by positivity, ?_⟩
  intro S D hbad Ψ hΨ m f W b M Z k y w hZ hk hk1 hy hw hBX hbW hM hWM
  let X := Z ^ y
  let cols := outsideColumns S D b X
  let coef := outsideCoefficient S Ψ m f W X
  let GS := (gcdIndices cols).filter (fun G => N[G] < Z ^ (3 / 100 : ℝ))
  let E := (128 * Z) * C * Z ^ (-9 : ℝ)
  let F := (128 * (b * X)) ^ 2 * M ^ 2 * E
  have hz := zero_lt_one.trans hZ
  have hX : 0 < X := Real.rpow_pos_of_pos hz _
  have hBX' : 1 ≤ b * X := hBX
  have hb : 0 < b := pos_of_mul_pos_left (zero_lt_one.trans_le hBX) hX.le
  have hAd (I : Id) (hI : I ∈ cols) : Admissible I :=
    OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mp hI).1
  have hcols (I : Id) (hI : I ∈ cols) : Supported I := ⟨(hAd I hI).1,(hAd I hI).2.2⟩
  have hCoef (I : Id) (hI : I ∈ cols) : ‖coef I‖ ≤ M := by
    simp only [coef, outsideCoefficient, OAI.CompletedGauss.columnWeight, norm_mul,
      norm_squarefreeGaussCoefficient_of_admissible (hAd I hI), one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (rowTwist_norm Ψ hΨ _ _ _ _)).trans (hWM _)
  have hCap (I : Id) (hI : I ∈ cols) : N[I] ≤ b * X := by
    simpa only [outsideColumnCap, max_eq_right hBX'] using (Finset.mem_filter.mp hI).2
  have hGS (G : Id) (hG : G ∈ GS) : Supported G :=
    gcdIndices_supported cols hcols G (Finset.mem_filter.mp hG).1
  have hNG (G : Id) (hG : G ∈ GS) : N[G] ≤ Z :=
    (Finset.mem_filter.mp hG).2.le.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hZ.le (by norm_num : (3 / 100 : ℝ) ≤ 1))
  have hCountG := OAI.DescentFiberCost.finite_ideal_count_real GS Z hZ.le
    (fun G hG => (hGS G hG).1) hNG
  have hCountE (G : Id) (hG : G ∈ GS) : ((idealDivisors G).card : ℝ) ≤ 128 * Z :=
    OAI.DescentFiberCost.finite_ideal_count_real _ Z hZ.le
      (fun J hJ => divisor_ne_zero (hGS G hG).1 hJ)
      (fun J hJ => (divisor_norm_le (hGS G hG).1 hJ).trans (hNG G hG))
  have hResAd (G : Id) (hG : G ∈ GS) (A : Id) (hA : A ∈ residualCols cols G) :
      Supported A ∧ Squarefree A := by
    have h := hAd (G*A) ((mem_residualCols cols G A (hGS G hG).1).mp hA)
    exact ⟨((supported_mul_iff G A).mp ⟨h.1,h.2.2⟩).2,h.2.1.of_mul_right⟩
  have hRes (G : Id) (hG : G ∈ GS) (A : Id) (hA : A ∈ residualCols cols G) :
      N[A] ≤ b * X / N[G] :=
    residualCols_norm_le cols (b*X) G A (hGS G hG).1 hA hCap
  have hCountP (G : Id) (hG : G ∈ GS) : ((residualPairs cols G).card : ℝ) ≤ (128 * (b * X)) ^ 2 := by
    let T := residualCols cols G
    have hSub : residualPairs cols G ⊆ T ×ˢ T := fun p hp => by
      obtain ⟨hA,hB,_⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_product.mpr ⟨hA,hB⟩
    have hCount := OAI.DescentFiberCost.finite_ideal_count_real T (b*X) hBX
      (fun A hA => (hResAd G hG A hA).1.1)
      (fun A hA => (hRes G hG A hA).trans (div_le_self (zero_le_one.trans hBX)
        (norm_at_least_one G (hGS G hG).1)))
    calc
      _ ≤ (((T ×ˢ T).card : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hSub)
      _ = (T.card : ℝ) ^ 2 := by rw [Finset.card_product, Nat.cast_mul, pow_two]
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hCount _
  have hEach (G : Id) (hG : G ∈ GS) (p : Id × Id) (hp : p ∈ residualPairs cols G) :
      ‖(coef (G * p.1) * star (coef (G * p.2))) * dualPairTail Φ Z k y G p.1 p.2‖ ≤ M ^ 2 * E := by
    obtain ⟨hA,hB,_⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
    have hG0 := (hGS G hG).1
    have hgp := norm_pos_of_ne_zero G hG0
    have hYscale : b * X / N[G] ≤ Z ^ (y - Real.logb Z N[G] + w) := by
      calc
        _ ≤ Z ^ w * X / N[G] := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbW hX.le) hgp.le
        _ = Z ^ w * X / Z ^ Real.logb Z N[G] := by rw [Real.rpow_logb hz (ne_of_gt hZ) hgp]
        _ = _ := by
          dsimp only [X]
          rw [← Real.rpow_add hz, ← Real.rpow_sub hz]
          congr 1
          ring
    have hA' := hResAd G hG p.1 hA
    have hB' := hResAd G hG p.2 hB
    have hK := norm_dualPairTail_le Φ C hC.le hT' Z k y w hZ hk hk1 hy hw G p.1 p.2 hG0
      (Finset.mem_filter.mp hG).2 hA'.1 hB'.1 hA'.2 hB'.2
      ((hRes G hG p.1 hA).trans hYscale) ((hRes G hG p.2 hB).trans hYscale)
    have hTailE : ‖dualPairTail Φ Z k y G p.1 p.2‖ ≤ E :=
      hK.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCountE G hG) hC.le) (by positivity))
    rw [norm_mul, norm_mul, norm_star, pow_two]
    exact mul_le_mul (mul_le_mul
      (hCoef _ ((mem_residualCols cols G p.1 hG0).mp hA))
      (hCoef _ ((mem_residualCols cols G p.2 hG0).mp hB)) (norm_nonneg _) hM)
      hTailE (norm_nonneg _) (by positivity)
  have hSumG (G : Id) (hG : G ∈ GS) :
      ‖∑ p ∈ residualPairs cols G, (coef (G * p.1) * star (coef (G * p.2))) *
        dualPairTail Φ Z k y G p.1 p.2‖ ≤ F := by
    calc
      _ ≤ ∑ _p ∈ residualPairs cols G, M ^ 2 * E :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (hEach G hG))
      _ = ((residualPairs cols G).card : ℝ) * (M ^ 2 * E) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hCountP G hG) (by unfold E; positivity)).trans_eq (by unfold F; ring)
  have hAll : ‖relaxedSmallCommonDualTail Φ Z k y cols coef‖ ≤ (128 * Z) * F := by
    unfold relaxedSmallCommonDualTail
    calc
      _ ≤ ∑ _G ∈ GS, F := (norm_sum_le _ _).trans (Finset.sum_le_sum hSumG)
      _ = (GS.card : ℝ) * F := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCountG (by unfold F E; positivity)
  have hBcap : b * X ≤ Z ^ (2 : ℝ) := by
    calc
      _ ≤ Z ^ w * X := mul_le_mul_of_nonneg_right hbW hX.le
      _ = Z ^ (w+y) := (Real.rpow_add hz _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith only [hw,hy])
  change ‖relaxedSmallCommonDualTail Φ Z k y cols coef‖ / X ≤ _
  apply (div_le_div_of_nonneg_right hAll hX.le).trans
  calc
    _ = (128 ^ (4 : ℕ) * C) * b * M ^ 2 * ((b*X) * Z ^ (-7 : ℝ)) := by
      have hPower : Z * Z * Z ^ (-9 : ℝ) = Z ^ (-7 : ℝ) := by
        rw [show Z * Z * Z ^ (-9 : ℝ) = Z ^ (1 : ℝ) * Z ^ (1 : ℝ) * Z ^ (-9 : ℝ) by
          simp only [Real.rpow_one], ← Real.rpow_add hz, ← Real.rpow_add hz]
        norm_num
      unfold F E
      rw [← hPower]
      field_simp [hX.ne']
    _ ≤ (128 ^ (4 : ℕ) * C) * b * M ^ 2 * (Z ^ (2 : ℝ) * Z ^ (-7 : ℝ)) := by gcongr
    _ = _ := by rw [← Real.rpow_add hz]; norm_num

noncomputable def HasRelaxedSmallCommonPrefixBudget (Φ : 𝓢(ℝ, ℂ)) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (a b : ℝ) : Prop :=
  ∃ degree : ℕ, ∀ W : ℝ → ℂ, Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
    ∀ M Dm : ℝ, 0 ≤ M → (∀ s, ‖W s‖ ≤ M) → 0 < Dm → ∃ C : ℝ, 0 < C ∧
      ∀ (D : ℕ) (θ Z k y r ν w : ℝ), 1 < Z →
        0 ≤ k → 0 ≤ r → 0 ≤ ν → 0 ≤ w → w ≤ 1 / 100000 →
        k + 2 * r ≤ 991 / 1000 → y + ν + r ≤ 1 →
        b = Z ^ w → b * Z ^ y ≤ D → requires_poisson k y r →
        ∀ (Ψ : O →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
        ∀ m : O, m ≠ 0 → N[Ideal.span {m}] ≤ Dm * Z ^ r →
        ∀ f : idealRange (Z ^ ν),
          let S := reflectionExcludedPrimes q
          let X := Z ^ y
          let coef := outsideCoefficient S (normHeightTwist Ψ θ) m (idealGenerator f.val) W X
          ‖relaxedSmallCommonDualPrefix Φ Z k y (outsideColumns S D b X) coef‖ / X ≤
            C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 3 / 20)

/-- A bound for the exact finite prefix controls the full small-common
    contribution by rapid Fourier decay. -/
theorem relaxed_small_common_dual_of_prefix {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℝ)
    (hb : 1 ≤ b) (Φ : 𝓢(ℝ, ℂ)) (hPrefix : HasRelaxedSmallCommonPrefixBudget Φ χ a b) :
    HasRelaxedSmallCommonDualBudget Φ χ a b := by
  obtain ⟨degree, hpref⟩ := hPrefix
  obtain ⟨Ctail, hCtail, htail⟩ := normalized_relaxed_small_common_tail Φ
  refine ⟨degree, ?_⟩
  intro W hsW hW M Dm hM hWM hDm
  obtain ⟨C, hC, hp⟩ := hpref W hsW hW M Dm hM hWM hDm
  let Ct := Ctail * b * M ^ 2
  have hCt : 0 ≤ Ct := by unfold Ct; positivity
  refine ⟨C + Ct, by linarith only [hC, hCt], ?_⟩
  intro D θ Z k y r ν w hZ hk hr hν hw0 hw hrow hcol hbZ hD hReq Ψ hΨ m hm hmcap f
  let S := reflectionExcludedPrimes q
  let P := normHeightTwist Ψ θ
  let X := Z ^ y
  let cols := outsideColumns S D b X
  let l := idealGenerator f.val
  let coef := outsideCoefficient S P m l W X
  let E := Z ^ (1 - r + 3 / 20)
  let T := (1 + ‖θ‖) ^ degree
  have hz := zero_lt_one.trans hZ
  have hX : 0 < X := Real.rpow_pos_of_pos hz _
  have hE : 0 ≤ E := by unfold E; positivity
  have hT : 1 ≤ T := one_le_pow₀ (by linarith only [norm_nonneg θ])
  have ⟨hk', hy', _⟩ := row_range_of_requires_poisson hr hν hrow hcol hReq
  have hy : 0 ≤ y := by linarith only [hrow, hk, hy']
  have hBX : 1 ≤ b * X := one_le_mul_of_one_le_of_one_le hb (Real.one_le_rpow hZ.le hy)
  have hP (z : O) : ‖P z‖ ≤ 1 :=
    (normHeightTwist_norm_le Ψ θ z).trans (hΨ.norm_le (initialBase_norm χ) z)
  have hcols (I : Id) (hI : I ∈ cols) : Supported I := by
    have h := InitialMeanSquare.outsideSquarefree_admissible S D (reflectionExcludedPrimes_bad q)
      I (Finset.mem_filter.mp hI).1
    exact ⟨h.1, h.2.2⟩
  have hpr : ‖relaxedSmallCommonDualPrefix Φ Z k y cols coef‖ / X ≤ C * T * E :=
    hp D θ Z k y r ν w hZ hk hr hν hw0 hw hrow hcol hbZ hD hReq Ψ hΨ m hm hmcap f
  have htr : ‖relaxedSmallCommonDualTail Φ Z k y cols coef‖ / X ≤ Ct * T * E := by
    have h := htail S D (reflectionExcludedPrimes_bad q) P hP m l W b M Z k y w hZ
      (by linarith only [hk']) (by linarith only [hrow, hr]) (by linarith only [hcol, hr, hν])
      hw hBX hbZ.le hM hWM
    have hPow : Z ^ (-5 : ℝ) ≤ E :=
      Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith only [hk, hrow])
    exact h.trans ((mul_le_mul_of_nonneg_left hPow hCt).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCt hT) hE))
  change ‖relaxedSmallCommonDual Φ Z (Z ^ k) cols coef‖ / X ≤ (C + Ct) * T * E
  rw [relaxedSmallCommonDual_eq_prefix_add_tail Φ Z k y hz cols coef hcols]
  calc
    _ ≤ (‖relaxedSmallCommonDualPrefix Φ Z k y cols coef‖ +
        ‖relaxedSmallCommonDualTail Φ Z k y cols coef‖) / X :=
      div_le_div_of_nonneg_right (norm_add_le _ _) hX.le
    _ ≤ C * T * E + Ct * T * E := by rw [add_div]; exact add_le_add hpr htr
    _ = _ := by ring

#print axioms normalized_relaxed_small_common_tail
#print axioms relaxed_small_common_dual_of_prefix
#print axioms relaxed_small_common_prefix_eq_chunk_sum

end

end GoldbachLongBoundFrequencyTail
