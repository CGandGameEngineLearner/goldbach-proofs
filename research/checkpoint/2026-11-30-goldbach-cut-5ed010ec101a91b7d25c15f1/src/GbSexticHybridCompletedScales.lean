import GbSexticCompletedDirect
import GbSexticLongReflectionActual
import GbSexticFullCubeInverse
import GbSexticFixedLabelWidth

namespace GoldbachSexticHybridCompletedScales

open OAI OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass OAI.CubicEisenstein
open OAI.SecondPassArithmetic (firstFrequencyDisk mem_firstFrequencyDisk normHeightTwist normHeightTwist_norm_le
  rowMajorant radialFromLog radialFromLog_support)
open OAI.CanonicalQuadraticSieve (columnDyadicLength idealRange mem_idealRange Admissible fixedBadPrimes)
open OAI.CompletedGauss (completedT shortCubeRange mem_shortCubeRange norm_at_least_one)
open GoldbachSexticFixedLabelWidth GoldbachSexticCompletedDirect GoldbachSexticDirectDetector
open GoldbachSexticLongReflectionActual GoldbachSexticFullCubeInverse
open scoped Classical BigOperators ContDiff SchwartzMap

local notation "Eis" => OAI.ActualEisensteinCubic.O
local notation "N[" I "]" => (Ideal.absNorm (I : Ideal Eis) : ℝ)

noncomputable def cubeLogFactor (x : ℝ) : ℝ :=
  256 * (columnDyadicLength (x + 1) + 1 : ℝ)

theorem one_le_cubeLogFactor (x : ℝ) : 1 ≤ cubeLogFactor x := by
  unfold cubeLogFactor
  have hn : (0 : ℝ) ≤ columnDyadicLength (x + 1) := Nat.cast_nonneg _
  linarith

theorem cubeLogFactor_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cubeLogFactor x ≤ cubeLogFactor y := by
  have hlog := Real.log_le_log (show 0 < x + 1 by linarith) (show x + 1 ≤ y + 1 by linarith)
  have hlen : columnDyadicLength (x + 1) ≤ columnDyadicLength (y + 1) := by
    unfold columnDyadicLength
    exact Nat.ceil_mono (div_le_div_of_nonneg_right hlog (Real.log_nonneg (by norm_num)))
  unfold cubeLogFactor
  gcongr

theorem short_direct_envelope_power {Z k ell r : ℝ} (hZ : 1 ≤ Z) (hr : 0 ≤ r)
    (hK : k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000) (hshort : ell + r ≤ 943 / 1000) :
    directDetectorEnvelope (1 / 5000) (Z ^ k) (Z ^ ell) ≤ 3 * Z ^ (1 - r + 1 / 10) := by
  have hz := zero_lt_one.trans_le hZ
  have hη : (k + ell) * (1 / 5000) ≤ 1 / 1000 := by linarith only [hr, hK, hshort]
  obtain ⟨h1, h2, h3⟩ := short_column_direct_budget hr hK hshort hη
  unfold directDetectorEnvelope
  simp only [← Real.rpow_add hz, ← Real.rpow_mul hz.le, mul_add]
  have p1 := Real.rpow_le_rpow_of_exponent_le hZ h1
  have p2 := Real.rpow_le_rpow_of_exponent_le hZ h2
  have p3 := Real.rpow_le_rpow_of_exponent_le hZ h3
  rw [show (k + ell) * (1 / 5000) + k = k + (k + ell) * (1 / 5000) by ring,
    show (k + ell) * (1 / 5000) + (k * (1 / 6) + ell) = k / 6 + ell + (k + ell) * (1 / 5000) by ring,
    show (k + ell) * (1 / 5000) + (k * (5 / 6) + ell * (1 / 3)) =
      5 * k / 6 + ell / 3 + (k + ell) * (1 / 5000) by ring]
  linarith only [p1, p2, p3]

theorem completedT_all_actual_scales (q : ℕ) (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) :
    ∃ degree : ℕ, ∀ W : ℝ → ℂ,
      Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
      ∀ M Dm : ℝ, 0 ≤ M → (∀ t, ‖W t‖ ≤ M) → 0 < Dm → ∃ C : ℝ, 0 < C ∧
        ∀ (D : ℕ) (θ Z k X Y r ν : ℝ), 1 < Z → 0 ≤ k → 0 ≤ r →
          0 < Y → Y ≤ X → 0 < X →
          b ≤ Z ^ (3 / 1000 : ℝ) → b * X ≤ D →
          k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000 → X ≤ Z ^ (1 - ν - r) →
          ∀ (Ψ : Eis →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
          ∀ (m : Eis), m ≠ 0 → N[Ideal.span {m}] ≤ Dm * Z ^ r →
          ∀ f : idealRange (Z ^ ν),
            (∑ z ∈ (firstFrequencyDisk (Z ^ k)).erase 0, ‖completedT
              (rowTwist (normHeightTwist Ψ θ) (m * excludedGenerator (reflectionExcludedPrimes q))
                (OAI.ConcretePrimeRowBridge.idealGenerator f.val) z) W Y‖ ^ 2) ≤
            C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 1 / 10) * (cubeLogFactor (b * X)) ^ 2 := by
  let S := reflectionExcludedPrimes q
  let hbS := reflectionExcludedPrimes_bad q
  obtain ⟨Cl, hCl, hdirect⟩ := completedT_disk_energy_of_actual_detector (1 / 5000) (by norm_num)
  obtain ⟨degree, hreflection⟩ := completedT_long_column_reflection_energy q hq χ a b ha
  refine ⟨degree, ?_⟩
  intro W hsW hW M Dm hM hWM hDm
  obtain ⟨Cr, hCr, hreflect⟩ := hreflection W hsW hW Dm hDm
  let C := 3 * Cl * b * M ^ 2 + Cr
  have hb0 := zero_le_one.trans hb
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro D θ Z k X Y r ν hZ hk hr hY hYX hX hbZ hD hK hcol Ψ hΨ m hm hmcap f
  let y := Real.logb Z Y
  let ell := Real.logb Z (outsideColumnCap b Y)
  have hz := zero_lt_one.trans hZ
  have hyScale : Z ^ y = Y := Real.rpow_logb hz (ne_of_gt hZ) hY
  have hYexp : y ≤ 1 - ν - r := by
    have h := Real.logb_le_logb_of_le hZ hY (hYX.trans hcol)
    rwa [Real.logb_rpow hz (ne_of_gt hZ)] at h
  have hL : 1 ≤ outsideColumnCap b Y := le_max_left _ _
  have hLpos := zero_lt_one.trans_le hL
  have hLpow : Z ^ ell = outsideColumnCap b Y := Real.rpow_logb hz (ne_of_gt hZ) hLpos
  have hlogb : Real.logb Z b ≤ 3 / 1000 := by
    have hh := Real.logb_le_logb_of_le hZ (zero_lt_one.trans_le hb) hbZ
    rwa [Real.logb_rpow hz (ne_of_gt hZ)] at hh
  have hnorm Ψ' (hΨ' : ∀ t, ‖Ψ' t‖ ≤ 1) (t : Eis) :
      ‖normHeightTwist Ψ' θ t‖ ≤ 1 := (normHeightTwist_norm_le Ψ' θ t).trans (hΨ' t)
  have hΨ₀ := (initialOrbit_reflection_inputs χ Ψ hΨ).2
  have hWc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsW
  have hrow (z : Eis) (hzT : z ∈ (firstFrequencyDisk (Z ^ k)).erase 0) :
      z ≠ 0 ∧ N[Ideal.span {z}] ≤ Z ^ k := by
    refine ⟨(Finset.mem_erase.mp hzT).1, ?_⟩
    rw [← OAI.ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
    exact (mem_firstFrequencyDisk _ _).mp (Finset.mem_erase.mp hzT).2
  have hlog := cubeLogFactor_mono (mul_nonneg hb0 hY.le) (mul_le_mul_of_nonneg_left hYX hb0)
  have hlog1 := one_le_cubeLogFactor (b * X)
  have hheight : 1 ≤ (1 + ‖θ‖) ^ degree := one_le_pow₀ (by linarith [norm_nonneg θ])
  by_cases hshort : y + r ≤ 47 / 50
  · have hell : ell + r ≤ 943 / 1000 := by
      by_cases hbY : 1 ≤ b * Y
      · change Real.logb Z (max 1 (b * Y)) + r ≤ 943 / 1000
        rw [max_eq_right hbY, Real.logb_mul (zero_lt_one.trans_le hb).ne' hY.ne']
        linarith only [hshort, hlogb]
      · change Real.logb Z (max 1 (b * Y)) + r ≤ 943 / 1000
        rw [max_eq_left (le_of_not_ge hbY), Real.logb_one, zero_add]
        linarith only [hk, hK]
    have hen := short_direct_envelope_power hZ.le hr hK hell
    rw [hLpow] at hen
    have hd := hdirect S D hbS (reflectionExcludedPrimes_prime q) (normHeightTwist Ψ θ)
      (hnorm Ψ hΨ₀) m (OAI.ConcretePrimeRowBridge.idealGenerator f.val) W hWc b Y (Z ^ k) M
      hb0 hY (Real.one_le_rpow hZ.le hk) hM (fun s hs => (hsW hs).2)
      ((mul_le_mul_of_nonneg_left hYX hb0).trans hD) hWM
    apply hd.trans
    change Cl * b * M ^ 2 * directDetectorEnvelope _ _ _ * (cubeLogFactor (b * Y)) ^ 2 ≤ _
    have hcc : 3 * Cl * b * M ^ 2 ≤ C := by dsimp only [C]; linarith only [hCr]
    calc
      _ ≤ (3 * Cl * b * M ^ 2) * Z ^ (1 - r + 1 / 10) * (cubeLogFactor (b * Y)) ^ 2 := by
        calc
          _ ≤ Cl * b * M ^ 2 * (3 * Z ^ (1 - r + 1 / 10)) * (cubeLogFactor (b * Y)) ^ 2 := by
            gcongr
          _ = _ := by ring
      _ ≤ C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 1 / 10) * (cubeLogFactor (b * X)) ^ 2 := by
        have hc' := hcc.trans (le_mul_of_one_le_right hC.le hheight)
        gcongr
        exact zero_le_one.trans (one_le_cubeLogFactor (b * Y))
  · have hlong := le_of_lt (lt_of_not_ge hshort)
    have hy : 0 ≤ y := by linarith only [hlong, hk, hK]
    have he := hreflect θ Z k y r ν hZ.le hk hy hr hK (by linarith only [hYexp]) hlong
      ((firstFrequencyDisk (Z ^ k)).erase 0) hrow Ψ hΨ m hm hmcap f
    rw [hyScale] at he
    have hcc : Cr ≤ C := by dsimp only [C]; exact le_add_of_nonneg_left (by positivity)
    refine he.trans ?_
    have hp : Z ^ (1 - r - 1 / 200) ≤ Z ^ (1 - r + 1 / 10) :=
      Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith)
    have hm' : Cr * (1 + ‖θ‖) ^ degree * Z ^ (1 - r - 1 / 200) ≤
        C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 1 / 10) := by gcongr
    exact hm'.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog1))

theorem outsideLogEnergy_of_hybrid_completed_scales (q : ℕ) (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ degree : ℕ, ∀ (V : ℝ → ℂ) (hVs : ContDiff ℝ ∞ V)
      (hV : ∀ t, V t ≠ 0 → |t| ≤ A) (M Dm : ℝ),
      0 ≤ M → (∀ t, ‖radialFromLog V hVs A hV t‖ ≤ M) → 0 < Dm →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (θ Z k X r ν : ℝ), 1 < Z → 0 ≤ k → 0 ≤ r → 0 ≤ ν →
        0 < X → Real.exp A ≤ Z ^ (3 / 1000 : ℝ) → Real.exp A * X ≤ D →
        k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000 → X ≤ Z ^ (1 - ν - r) →
        ∀ (Ψ : Eis →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
        ∀ (m : Eis), m ≠ 0 → N[Ideal.span {m}] ≤ Dm * Z ^ r →
        ∀ (labels : Finset (Ideal Eis)), (∀ I ∈ labels, Admissible I ∧ N[I] ≤ Z ^ ν) →
          let S := reflectionExcludedPrimes q
          outsideLogEnergy S D (reflectionExcludedPrimes_bad q) (normHeightTwist Ψ θ) m labels V X (Z ^ k / 2) ≤
            C * (1 + ‖θ‖) ^ degree * (X * Z ^ ν) * Z ^ (1 - r + 1 / 10) *
              (cubeLogFactor (Real.exp A * X)) ^ 4 := by
  let S := reflectionExcludedPrimes q
  let hbad := reflectionExcludedPrimes_bad q
  let b := Real.exp A
  have hb : 1 ≤ b := Real.one_le_exp hA
  obtain ⟨degree, hcompleted⟩ := completedT_all_actual_scales q hq χ (Real.exp (-A)) b (Real.exp_pos _) hb
  refine ⟨degree, ?_⟩
  intro V hVs hV M Dm hM hWM hDm
  let W := radialFromLog V hVs A hV
  have hW : ContDiff ℝ ∞ W := (radialFromLog V hVs A hV).smooth ⊤
  have hWs : Function.support W ⊆ Set.Icc (Real.exp (-A)) b := fun _ ht => radialFromLog_support V hVs A hV _ ht
  have hWc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hWs
  obtain ⟨C, hC, hscale⟩ := hcompleted W hWs hW M Dm hM hWM hDm
  let Cw : ℝ := SchwartzMap.seminorm ℝ 0 0 rowMajorant
  refine ⟨128 * (Cw + 1) * C, by positivity, ?_⟩
  intro D θ Z k X r ν hZ hk hr hν hX hbZ hD hK hcol Ψ hΨ m hm hmcap labels hlabels
  dsimp only
  let R := (firstFrequencyDisk (Z ^ k)).erase 0
  let K := Z ^ k / 2
  let E := C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 1 / 10) * (cubeLogFactor (b * X)) ^ 2
  have hz := zero_lt_one.trans hZ
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hK2 : 2 * K = Z ^ k := by dsimp only [K]; ring
  have hψ₀ := (initialOrbit_reflection_inputs χ Ψ hΨ).2
  have hψ (t : Eis) : ‖normHeightTwist Ψ θ t‖ ≤ 1 := (normHeightTwist_norm_le Ψ θ t).trans (hψ₀ t)
  have hcount := OAI.DescentFiberCost.finite_ideal_count_real labels (Z ^ ν)
    (Real.one_le_rpow hZ.le hν) (fun I hI => (hlabels I hI).1.1) (fun I hI => (hlabels I hI).2)
  have hrow (I : Ideal Eis) (hI : I ∈ labels) :
      (∑ z ∈ R, ‖outsideCanonicalRow S D hbad (normHeightTwist Ψ θ)
        m (OAI.ConcretePrimeRowBridge.idealGenerator I) z W X‖ ^ 2) ≤ X * E * (cubeLogFactor (b * X)) ^ 2 := by
    let f : idealRange (Z ^ ν) := ⟨I, mem_idealRange.mpr (hlabels I hI)⟩
    apply outsideCanonicalRow_energy_of_full_cube_inverse R S D hbad (reflectionExcludedPrimes_prime q)
      (normHeightTwist Ψ θ) hψ m (OAI.ConcretePrimeRowBridge.idealGenerator I) W hWc b X E hX hE
      (fun t ht => (hWs ht).2) hD
    intro H hH
    have hH1 := norm_at_least_one H ((mem_shortCubeRange _ _).mp hH).1
    let Y := X / (Ideal.absNorm H : ℝ) ^ 3
    have hY : 0 < Y := div_pos hX (pow_pos (zero_lt_one.trans_le hH1) _)
    have hYX : Y ≤ X := div_le_self hX.le (one_le_pow₀ hH1)
    exact hscale D θ Z k X Y r ν hZ hk hr hY hYX hX hbZ hD hK hcol Ψ hΨ m hm hmcap f
  have hCw : 0 ≤ Cw := apply_nonneg _ _
  rw [outsideLogEnergy_eq_completed S D hbad _ m labels V hVs A hV X K hX,
    rowFamilyEnergy_eq_sum labels _ K hKpos, hK2]
  calc
    _ ≤ ∑ I ∈ labels, ∑ z ∈ R, Cw * ‖outsideCanonicalRow S D hbad (normHeightTwist Ψ θ)
        m (OAI.ConcretePrimeRowBridge.idealGenerator I) z W X‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro I _
      apply Finset.sum_le_sum
      intro z _
      exact mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans
        (SchwartzMap.norm_le_seminorm ℝ rowMajorant _)) (sq_nonneg _)
    _ ≤ ∑ _I ∈ labels, Cw * (X * E * (cubeLogFactor (b * X)) ^ 2) := by
      apply Finset.sum_le_sum
      intro I hI
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow I hI) hCw
    _ ≤ (128 * Z ^ ν) * ((Cw + 1) * (X * E * (cubeLogFactor (b * X)) ^ 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      linarith
    _ = _ := by dsimp only [E,b]; ring

#print axioms completedT_all_actual_scales
#print axioms outsideLogEnergy_of_hybrid_completed_scales

end GoldbachSexticHybridCompletedScales
