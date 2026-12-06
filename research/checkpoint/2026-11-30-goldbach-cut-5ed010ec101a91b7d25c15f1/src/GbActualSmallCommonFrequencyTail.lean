import GbActualHalfDiskReceiver
import GbActualFarGramShift
import GbPoissonFrequencyTail

namespace GoldbachActualSmallCommonFrequencyTail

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
open UniqueFactorizationMonoid (moebius)
open scoped BigOperators Classical SchwartzMap

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => (Ideal.span ({z} : Set O))
local notation "n[" h "]" => N[J[h]]

def actualDualTerm (Φ : 𝓢(ℝ, ℂ)) (R : ℝ) (A B : Id) (h : O) : ℂ :=
  star (idealRowHom h A) * idealRowHom h B * paperRadialFourier Φ (dualRadialArgument R A B h)

theorem actual_dual_term_summable_norm (Φ : 𝓢(ℝ, ℂ)) (R : ℝ) (hR : 0 < R)
    (A B : Id) (hA : Supported A) (hB : Supported B) :
    Summable (fun h => ‖actualDualTerm Φ R A B h‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (summable_dualRadialFourier_norm A B hA hB Φ R hR)
  intro h
  rw [actualDualTerm, norm_mul, norm_mul, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (mul_le_one₀ (idealRowHom_norm _ _) (norm_nonneg _) (idealRowHom_norm _ _))

theorem actual_dual_term_zero (Φ : 𝓢(ℝ, ℂ)) (R : ℝ) (A B : Id)
    (hA : Supported A) (hB : Supported B) (hne : A ≠ B) :
    actualDualTerm Φ R A B 0 = 0 := by
  have h0 := congrArg star (opposite_row_zero A B hA hB hne)
  simp only [star_mul, star_star, star_zero] at h0
  rw [actualDualTerm, mul_comm (star (idealRowHom 0 A)), h0, zero_mul]

/-- Undo the dyadic arrangement of the actual pair's dual lattice. -/
theorem dyadic_dual_tsum_eq_lattice (Φ : 𝓢(ℝ, ℂ)) (R : ℝ) (hR : 0 < R)
    (A B : Id) (hA : Supported A) (hB : Supported B) (hne : A ≠ B) :
    (∑' j, dualBand Φ R A B j) = ∑' h : O, actualDualTerm Φ R A B h :=
  (tsum_eq_tsum_dyadicRows (actualDualTerm Φ R A B)
    (actual_dual_term_zero Φ R A B hA hB hne)
    (actual_dual_term_summable_norm Φ R hR A B hA hB).of_norm).symm

def dualRowsBelow (H : ℝ) : Finset O := (rowNormDisk ⌊H⌋₊).filter (fun h => n[h] < H)

theorem mem_dualRowsBelow {H : ℝ} (hH : 0 ≤ H) (h : O) :
    h ∈ dualRowsBelow H ↔ h ≠ 0 ∧ n[h] < H := by
  have hPos : 0 < (Ideal.span {h} : Id).absNorm ↔ h ≠ 0 := by
    rw [Nat.pos_iff_ne_zero]
    exact not_congr (Ideal.absNorm_eq_zero_iff.trans Ideal.span_singleton_eq_bot)
  simp only [dualRowsBelow, Finset.mem_filter, mem_rowNormDisk, Nat.le_floor_iff hH]
  change ((0 < (Ideal.span {h} : Id).absNorm ∧ n[h] ≤ H) ∧ n[h] < H) ↔ _
  rw [hPos]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩

theorem dyadic_dual_tsum_eq_below_add_tail (Φ : 𝓢(ℝ, ℂ)) (R : ℝ) (hR : 0 < R)
    (A B : Id) (hA : Supported A) (hB : Supported B) (hne : A ≠ B)
    (H : ℝ) (hH : 0 < H) :
    (∑' j, dualBand Φ R A B j) =
      (∑ h ∈ dualRowsBelow H, actualDualTerm Φ R A B h) +
      ∑' h : {h : O // H ≤ n[h]}, actualDualTerm Φ R A B h.val := by
  let f := actualDualTerm Φ R A B
  let s := insert (0 : O) (dualRowsBelow H)
  have hf := (actual_dual_term_summable_norm Φ R hR A B hA hB).of_norm
  have h0 := actual_dual_term_zero Φ R A B hA hB hne
  have hn (h : O) : h ∈ s ↔ n[h] < H := by
    rw [Finset.mem_insert, mem_dualRowsBelow hH.le]
    by_cases hz : h = 0
    · subst h
      simp [hH]
    · simp [hz]
  have he : {h : O | h ∉ s} = {h : O | H ≤ n[h]} := by
    ext h
    simp only [Set.mem_ofPred_eq, hn, not_lt]
  have hs := (hf.sum_add_tsum_subtype_compl s).symm
  change (∑' h, f h) = (∑ h ∈ s, f h) + ∑' h : ↑{h : O | h ∉ s}, f h.val at hs
  rw [he] at hs
  have hsum : (∑ h ∈ s, f h) = ∑ h ∈ dualRowsBelow H, f h := by
    unfold s
    rw [Finset.sum_insert (by simp [mem_dualRowsBelow hH.le]), show f 0 = 0 from h0, zero_add]
  rw [hsum] at hs
  exact (dyadic_dual_tsum_eq_lattice Φ R hR A B hA hB hne).trans hs

def factoredDualCap (Z k y : ℝ) (G E : Id) : ℝ :=
  Z ^ (2 * (y - Real.logb Z N[G]) - (k - Real.logb Z N[E]) + 1 / 500)

def cutPairWeight (K : ℝ) (E A B : Id) : ℂ :=
  let R := K / N[E]
  let e := ConcretePrimeRowBridge.idealGenerator E
  (moebius E : ℂ) * (idealRowHom e A * star (idealRowHom e B)) *
    ((R : ℂ) * fixedPairRoot A B * oppositeExcessPhase A B /
      ((Real.sqrt (radicalNorm A) * Real.sqrt (radicalNorm B) : ℝ) : ℂ))

def dualPairPrefix (Φ : 𝓢(ℝ, ℂ)) (Z k y : ℝ) (G A B : Id) : ℂ :=
  ∑ E ∈ idealDivisors G, cutPairWeight (Z ^ k) E A B *
    ∑ h ∈ dualRowsBelow (factoredDualCap Z k y G E),
      actualDualTerm Φ (Z ^ k / N[E]) A B h

def dualPairTail (Φ : 𝓢(ℝ, ℂ)) (Z k y : ℝ) (G A B : Id) : ℂ :=
  ∑ E ∈ idealDivisors G, cutPairWeight (Z ^ k) E A B *
    ∑' h : {h : O // factoredDualCap Z k y G E ≤ n[h]},
      actualDualTerm Φ (Z ^ k / N[E]) A B h.val

def smallCommonDualPrefix (Φ : 𝓢(ℝ, ℂ)) (Z k y : ℝ) (cols : Finset Id) (c : Id → ℂ) : ℂ :=
  ∑ G ∈ (gcdIndices cols).filter (fun G => N[G] < Z ^ (17 / 20000 : ℝ)),
    ∑ p ∈ residualPairs cols G, (c (G * p.1) * star (c (G * p.2))) * dualPairPrefix Φ Z k y G p.1 p.2

def smallCommonDualTail (Φ : 𝓢(ℝ, ℂ)) (Z k y : ℝ) (cols : Finset Id) (c : Id → ℂ) : ℂ :=
  ∑ G ∈ (gcdIndices cols).filter (fun G => N[G] < Z ^ (17 / 20000 : ℝ)),
    ∑ p ∈ residualPairs cols G, (c (G * p.1) * star (c (G * p.2))) * dualPairTail Φ Z k y G p.1 p.2

private theorem norm_pos_of_ne_zero (I : Id) (hI : I ≠ 0) : 0 < N[I] := by
  exact_mod_cast Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

private theorem divisor_ne_zero {G E : Id} (hG : G ≠ 0) (hE : E ∈ idealDivisors G) :
    E ≠ 0 := ne_zero_of_dvd_ne_zero hG ((mem_idealDivisors hG).mp hE)

theorem dualPairKernel_eq_prefix_add_tail (Φ : 𝓢(ℝ, ℂ)) (Z k y : ℝ) (hZ : 0 < Z)
    (G A B : Id) (hG : G ≠ 0) (hA : Supported A) (hB : Supported B) (hne : A ≠ B) :
    dualPairKernel Φ (Z ^ k) G A B = dualPairPrefix Φ Z k y G A B + dualPairTail Φ Z k y G A B := by
  rw [dualPairKernel, dualPairPrefix, dualPairTail, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro E hE
  let R := Z ^ k / N[E]
  let H := factoredDualCap Z k y G E
  have hR : 0 < R := div_pos (Real.rpow_pos_of_pos hZ _) (norm_pos_of_ne_zero E (divisor_ne_zero hG hE))
  have hH : 0 < H := Real.rpow_pos_of_pos hZ _
  dsimp only
  rw [dyadic_dual_tsum_eq_below_add_tail Φ R hR A B hA hB hne H hH, ← mul_add]
  simp only [cutPairWeight, R, H, mul_assoc]

/-- Exact common-factor Gram, split into the finite prefix and the discarded
Schwartz tail at the same actual cutoff in every row-divisor fiber. -/
theorem smallCommonDual_eq_prefix_add_tail (Φ : 𝓢(ℝ, ℂ)) (Z k y : ℝ) (hZ : 0 < Z)
    (cols : Finset Id) (c : Id → ℂ) (hcols : ∀ I ∈ cols, Supported I) :
    smallCommonDual Φ Z (Z ^ k) cols c =
      smallCommonDualPrefix Φ Z k y cols c + smallCommonDualTail Φ Z k y cols c := by
  rw [smallCommonDual, smallCommonDualPrefix, smallCommonDualTail, ← Finset.sum_add_distrib]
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

private theorem squarefree_sixthPowerFree {A : Id} (hAs : Squarefree A) : SixthPowerFree A := by
  intro D hD
  exact hAs D (by simpa only [pow_two] using (pow_dvd_pow D (by decide : (2 : ℕ) ≤ 6)).trans hD)

theorem norm_cutPairWeight_le (Z k : ℝ) (hZ : 1 ≤ Z) (hk : k ≤ 1)
    (E A B : Id) (hE : E ≠ 0) (hA : Supported A) (hB : Supported B)
    (hAs : Squarefree A) (hBs : Squarefree B) :
    ‖cutPairWeight (Z ^ k) E A B‖ ≤ Z := by
  let R := Z ^ k / N[E]
  let d := Real.sqrt (radicalNorm A) * Real.sqrt (radicalNorm B)
  let e := ConcretePrimeRowBridge.idealGenerator E
  have hNA : radicalNorm A = N[A] := by rw [radicalNorm, ideal_radical_eq_of_squarefree A hA hAs]
  have hNB : radicalNorm B = N[B] := by rw [radicalNorm, ideal_radical_eq_of_squarefree B hB hBs]
  have hA1 : 1 ≤ Real.sqrt (radicalNorm A) := by
    rw [hNA, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (norm_at_least_one _ hA.1)
  have hB1 : 1 ≤ Real.sqrt (radicalNorm B) := by
    rw [hNB, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (norm_at_least_one _ hB.1)
  have hd : 1 ≤ d := one_le_mul_of_one_le_of_one_le hA1 hB1
  have hR : 0 ≤ R := by unfold R; positivity
  have hRoot := fixedPairRoot_norm_le_one A B hA hB (squarefree_sixthPowerFree hAs) (squarefree_sixthPowerFree hBs)
  have hOpp := (squarefree_dual_geometry A B hA hB hAs hBs R 0).2.2.2.1
  have hFirst : ‖(moebius E : ℂ) * (idealRowHom e A * star (idealRowHom e B))‖ ≤ 1 := by
    simp only [norm_mul, norm_star]
    exact mul_le_one₀ (QuadraticInitialBound.norm_ideal_moebius_le_one E) (by positivity)
      (mul_le_one₀ (idealRowHom_norm _ _) (norm_nonneg _) (idealRowHom_norm _ _))
  have hCore : ‖((R : ℂ) * fixedPairRoot A B * oppositeExcessPhase A B) / (d : ℂ)‖ ≤ R := by
    rw [hOpp, mul_one, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hR, Real.norm_of_nonneg (zero_le_one.trans hd)]
    exact (div_le_self (by positivity) hd).trans (mul_le_of_le_one_right hR hRoot)
  change ‖((moebius E : ℂ) * (idealRowHom e A * star (idealRowHom e B))) *
    (((R : ℂ) * fixedPairRoot A B * oppositeExcessPhase A B) / (d : ℂ))‖ ≤ Z
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hFirst).trans
  apply hCore.trans
  calc
    _ ≤ Z ^ k := div_le_self (by positivity) (norm_at_least_one _ hE)
    _ ≤ Z := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hZ hk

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
    (Z k y w : ℝ) (hZ : 1 < Z) (hk : 17 / 20000 ≤ k) (hk1 : k ≤ 1)
    (hy : y ≤ 1) (hw : w ≤ 1 / 100000)
    (G A B : Id) (hG : G ≠ 0) (hGsmall : N[G] < Z ^ (17 / 20000 : ℝ))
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
theorem normalized_actual_smallCommon_tail (Φ : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
      (Ψ : O →* ℂ), (∀ z, ‖Ψ z‖ ≤ 1) → ∀ (m f : O) (W : ℝ → ℂ) (b M Z k y w : ℝ),
      1 < Z → 17 / 20000 ≤ k → k ≤ 1 → y ≤ 1 → w ≤ 1 / 100000 →
      1 ≤ b * Z ^ y → b ≤ Z ^ w → 0 ≤ M → (∀ t, ‖W t‖ ≤ M) →
      let X := Z ^ y
      let cols := outsideColumns S D b X
      let coef := outsideCoefficient S Ψ m f W X
      ‖smallCommonDualTail Φ Z k y cols coef‖ / X ≤ C * b * M ^ 2 * Z ^ (-5 : ℝ) := by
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
  let GS := (gcdIndices cols).filter (fun G => N[G] < Z ^ (17 / 20000 : ℝ))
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
        Real.rpow_le_rpow_of_exponent_le hZ.le (by norm_num : (17 / 20000 : ℝ) ≤ 1))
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
  have hAll : ‖smallCommonDualTail Φ Z k y cols coef‖ ≤ (128 * Z) * F := by
    unfold smallCommonDualTail
    calc
      _ ≤ ∑ _G ∈ GS, F := (norm_sum_le _ _).trans (Finset.sum_le_sum hSumG)
      _ = (GS.card : ℝ) * F := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCountG (by unfold F E; positivity)
  have hBcap : b * X ≤ Z ^ (2 : ℝ) := by
    calc
      _ ≤ Z ^ w * X := mul_le_mul_of_nonneg_right hbW hX.le
      _ = Z ^ (w+y) := (Real.rpow_add hz _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith only [hw,hy])
  change ‖smallCommonDualTail Φ Z k y cols coef‖ / X ≤ _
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

end

end GoldbachActualSmallCommonFrequencyTail

#print axioms GoldbachActualSmallCommonFrequencyTail.smallCommonDual_eq_prefix_add_tail
#print axioms GoldbachActualSmallCommonFrequencyTail.normalized_actual_smallCommon_tail
