import GbSmallSigmaDiskInterface
import GbSexticHybridDensityTail
import GbSmallSigmaSplitMeanSquare

namespace GoldbachSmallSigmaLogEnergy

open OAI OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass OAI.CubicEisenstein
open OAI.SecondPassArithmetic (firstFrequencyDisk mem_firstFrequencyDisk normHeightTwist normHeightTwist_norm_le
  rowMajorant radialFromLog radialFromLog_support)
open OAI.CanonicalQuadraticSieve (columnDyadicLength idealRange mem_idealRange Admissible fixedBadPrimes)
open OAI.CompletedGauss (completedT shortCubeRange mem_shortCubeRange norm_at_least_one)
open GoldbachSexticFixedLabelWidth GoldbachSexticCompletedDirect GoldbachSexticDirectDetector
open GoldbachSexticFullCubeInverse GoldbachSmallSigmaDiskInterface
open GoldbachLongDiskInterface (cubeLogFactor)
open scoped Classical BigOperators ContDiff SchwartzMap

local notation "Eis" => OAI.ActualEisensteinCubic.O
local notation "N[" I "]" => (Ideal.absNorm (I : Ideal Eis) : ℝ)

theorem outsideLogEnergy_of_residual_disk (q : ℕ) (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    (A : ℝ) (hA : 0 ≤ A)
    (hRes : HasResidualDiskBudget q χ (Real.exp (-A)) (Real.exp A)) :
    ∃ degree : ℕ, ∀ (V : ℝ → ℂ) (hVs : ContDiff ℝ ∞ V)
      (hV : ∀ t, V t ≠ 0 → |t| ≤ A) (M Dm : ℝ),
      0 ≤ M → (∀ t, ‖radialFromLog V hVs A hV t‖ ≤ M) → 0 < Dm →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (θ Z k X r ν : ℝ), 1 < Z → 0 ≤ k → 0 ≤ r → 0 ≤ ν →
        0 < X → Real.exp A ≤ Z ^ (1 / 100000 : ℝ) → Real.exp A * X ≤ D →
        k + 2 * r ≤ 99901 / 100000 → X ≤ Z ^ (1 - ν - r) →
        ∀ (Ψ : Eis →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
        ∀ (m : Eis), m ≠ 0 → N[Ideal.span {m}] ≤ Dm * Z ^ r →
        ∀ (labels : Finset (Ideal Eis)), (∀ I ∈ labels, Admissible I ∧ N[I] ≤ Z ^ ν) →
          let S := reflectionExcludedPrimes q
          outsideLogEnergy S D (reflectionExcludedPrimes_bad q) (normHeightTwist Ψ θ) m labels V X (Z ^ k / 2) ≤
            C * (1 + ‖θ‖) ^ degree * (X * Z ^ ν) * Z ^ (1 - r + 663 / 4000) *
              (cubeLogFactor (Real.exp A * X)) ^ 4 := by
  let S := reflectionExcludedPrimes q
  let hbad := reflectionExcludedPrimes_bad q
  let b := Real.exp A
  have hb : 1 ≤ b := Real.one_le_exp hA
  obtain ⟨degree, hcompleted⟩ := completedT_retained_scales_of_residualDiskBudget q hq χ (Real.exp (-A)) b (Real.exp_pos _) hb hRes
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
  let E := C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 663 / 4000) * (cubeLogFactor (b * X)) ^ 2
  have hz := zero_lt_one.trans hZ
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hK2 : 2 * K = Z ^ k := by dsimp only [K]; ring
  have hψ₀ := hΨ.norm_le (initialBase_norm χ)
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
    exact hscale D θ Z k X Y r ν hZ hk hr hν hY hYX hX hbZ hD hK hcol Ψ hΨ m hm hmcap f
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

end GoldbachSmallSigmaLogEnergy


namespace GoldbachSmallSigmaRetainedInput

open OAI OAI.InitialMeanSquare OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass
open OAI.ActualEisensteinCubic OAI.ConcretePrimeRowBridge OAI.CanonicalQuadraticSieve
open OAI.SecondPassArithmetic OAI.SecondPassIntegration OAI.JointLogSeparation
open OAI.CubicEisenstein
open OAI.ConcreteTraceCRT (eisEmbedding)
open OAI.FirstPassCubeLabels (primeProductNorm firstLogDensity normalizedColumn columnLog)
open GoldbachSexticHybridDensityTail GoldbachSmallSigmaLogEnergy GoldbachSmallSigmaDiskInterface
open GoldbachLongDiskInterface (cubeLogFactor one_le_cubeLogFactor)
open MeasureTheory Filter
open scoped BigOperators Classical SchwartzMap ContDiff

local notation "Eis" => OAI.ActualEisensteinCubic.O

private theorem retained_log_scales {Z B K X F : ℝ} (hZ : 1 < Z) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hF : 1 ≤ F) (_hX : 0 < X) (hmass : X * F = Z / B)
    (hKB : 2 * K * B ^ 2 ≤ Z ^ (99901 / 100000 : ℝ)) :
    let k := Real.logb Z (2 * K)
    let r := Real.logb Z B
    let ν := Real.logb Z F
    0 ≤ k ∧ 0 ≤ r ∧ 0 ≤ ν ∧
      Z ^ k / 2 = K ∧ Z ^ r = B ∧ Z ^ ν = F ∧
      k + 2 * r ≤ 99901 / 100000 ∧ X = Z ^ (1 - ν - r) := by
  dsimp only
  have hz := zero_lt_one.trans hZ
  have hb := zero_lt_one.trans_le hB
  have hf := zero_lt_one.trans_le hF
  have hk : 1 ≤ 2 * K := by linarith
  have hkp := zero_lt_one.trans_le hk
  have hr := Real.logb_nonneg hZ hB
  have hk' := Real.rpow_logb hz (ne_of_gt hZ) hkp
  have hb' := Real.rpow_logb hz (ne_of_gt hZ) hb
  have hf' := Real.rpow_logb hz (ne_of_gt hZ) hf
  have hlim := Real.logb_le_logb_of_le hZ (by positivity : 0 < 2 * K * B^2) hKB
  rw [Real.logb_mul hkp.ne' (pow_ne_zero _ hb.ne'), Real.logb_pow,
    Real.logb_rpow hz (ne_of_gt hZ)] at hlim
  refine ⟨Real.logb_nonneg hZ hk, hr, Real.logb_nonneg hZ hF, by linarith,
    hb', hf', by linarith, ?_⟩
  rw [Real.rpow_sub hz, Real.rpow_sub hz, Real.rpow_one, hb', hf']
  apply (eq_div_iff hb.ne').mpr
  apply (eq_div_iff hf.ne').mpr
  have hmass' := (eq_div_iff hb.ne').mp hmass
  nlinarith only [hmass', show X * B * F = X * F * B by ring]

private theorem cubeLogFactor_fourth_budget (b : ℝ) (hb : 0 ≤ b) :
    ∃ L : ℝ, 0 < L ∧ ∀ Z X : ℝ, 1 ≤ Z → 0 ≤ X → X ≤ Z →
      (cubeLogFactor (b * X)) ^ 4 ≤ L * Z ^ (1 / 100000 : ℝ) := by
  let δ : ℝ := 1 / 400000
  let C := 256 * (2 + 1 / (δ * Real.log 2)) * (b + 1) ^ δ
  have hδ : 0 < δ := by norm_num [δ]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C ^ 4, by positivity, ?_⟩
  intro Z X hZ hX hXZ
  have hN : 1 ≤ b * X + 1 := by nlinarith only [mul_nonneg hb hX]
  have hN' : b * X + 1 ≤ (b + 1) * Z := by
    nlinarith only [hZ, mul_le_mul_of_nonneg_left hXZ hb]
  have hpow := Real.rpow_le_rpow (by linarith : 0 ≤ b * X + 1) hN' hδ.le
  have hh := columnDyadicLength_small_power δ hδ (b * X + 1) hN
  have hq : cubeLogFactor (b * X) ≤ C * Z ^ δ := by
    unfold cubeLogFactor
    refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 256)).trans ?_
    rw [Real.mul_rpow (by linarith : 0 ≤ b + 1) (zero_le_one.trans hZ)] at hpow
    dsimp only [C]
    have hm := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 256 * (2 + 1 / (δ * Real.log 2)) by positivity)
    nlinarith only [hm]
  calc
    _ ≤ (C * Z ^ δ) ^ 4 := pow_le_pow_left₀ (zero_le_one.trans (one_le_cubeLogFactor _)) hq 4
    _ = C ^ 4 * (Z ^ δ) ^ (4 : ℝ) := by
      rw [mul_pow, show (Z ^ δ) ^ (4 : ℝ) = (Z ^ δ) ^ (4 : ℕ) from Real.rpow_natCast _ 4]
    _ = _ := by
      rw [← Real.rpow_mul (zero_le_one.trans hZ)]
      norm_num [δ]

#print axioms retained_log_scales
#print axioms cubeLogFactor_fourth_budget

theorem retained_density_of_residual_disk (q : ℕ) (hq : q ≠ 0) (χ : DirichletCharacter ℂ q) (a b : ℝ)
    (hRes : ∀ A : ℝ, 0 ≤ A → HasResidualDiskBudget q χ (Real.exp (-A)) (Real.exp A)) :
    HasRetainedBound χ (reflectionExcludedPrimes q) (reflectionExcludedPrimes_bad q) a b
      (1 / 1000) (1 / 400000) (8288 / 50000) := by
  let S := reflectionExcludedPrimes q
  let hbad := reflectionExcludedPrimes_bad q
  let σ : ℝ := 1 / 1000
  intro A hA
  obtain ⟨d, henergy⟩ := outsideLogEnergy_of_residual_disk q hq χ A hA (hRes A hA)
  refine ⟨d, ?_⟩
  intro V₁ V₂ hVc₁ hVc₂ hVs₁ hVs₂ hV₁ hV₂
  let U₁ := orientedLogProfile true V₁
  let U₂ := orientedLogProfile false V₂
  have hUs₁ : ContDiff ℝ ∞ U₁ := Complex.conjCLE.contDiff.comp hVs₁
  have hUs₂ : ContDiff ℝ ∞ U₂ := hVs₂
  have hU₁ : ∀ s, U₁ s ≠ 0 → |s| ≤ A := by
    intro s hs
    apply hV₁ s
    intro hzero
    exact hs (by simp [U₁, orientedLogProfile, hzero])
  have hU₂ : ∀ s, U₂ s ≠ 0 → |s| ≤ A := hV₂
  let W₁ := radialFromLog U₁ hUs₁ A hU₁
  let W₂ := radialFromLog U₂ hUs₂ A hU₂
  let M₁ := SchwartzMap.seminorm ℝ 0 0 W₁
  let M₂ := SchwartzMap.seminorm ℝ 0 0 W₂
  obtain ⟨C₁, hC₁, he₁⟩ := henergy U₁ hUs₁ hU₁ M₁ 1
    (apply_nonneg _ _) (SchwartzMap.norm_le_seminorm ℝ W₁) zero_lt_one
  obtain ⟨C₂, hC₂, hplusEnergy⟩ := henergy U₂ hUs₂ hU₂ M₂ 1
    (apply_nonneg _ _) (SchwartzMap.norm_le_seminorm ℝ W₂) zero_lt_one
  let bA := Real.exp A
  let e₂ := Real.exp 2
  have hbA : 1 ≤ bA := Real.one_le_exp hA
  have he₂ : 1 ≤ e₂ := Real.one_le_exp (by norm_num)
  have hbAp := zero_lt_one.trans_le hbA
  have he₂p := zero_lt_one.trans_le he₂
  obtain ⟨L, hL, hlog⟩ := cubeLogFactor_fourth_budget bA hbAp.le
  obtain ⟨At, Vmax, hAt, hVmax, hVb₁, hVb₂, hVr₁, hVr₂⟩ :=
    initial_two_windows_bounded V₁ V₂ hVc₁ hVc₂ hVs₁.continuous hVs₂.continuous
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 400000)).eventually_ge_atTop (max bA (2 * e₂)))
  let Z₀ := max 2 Y₀
  have hZ₀ : 1 ≤ Z₀ := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  let I₀ := ∫ t : ℝ, firstLogDensity 0 t
  have hI₀ : 0 ≤ I₀ := integral_nonneg (fun t => FirstPassCubeLabels.firstLogDensity_nonneg 0 t)
  let Cs := initialElementaryConstant At Vmax * I₀^3
  have hCs : 0 ≤ Cs := mul_nonneg (initialElementaryConstant_nonneg At Vmax) (pow_nonneg hI₀ _)
  let K₀ := initialPolynomialCap a b * Z₀^17 * e₂
  have hK₀ : 0 ≤ K₀ := by
    have hP := initialPolynomialCap_ge_one a b
    dsimp only [K₀]
    positivity
  let Cp := (C₁ + C₂) * e₂ ^ (663 / 4000 : ℝ) * L
  have hCp : 0 ≤ Cp := by dsimp only [Cp]; positivity
  let C := 6 * Cp * I₀^3 + Cs * K₀ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, bA, 20, hC, hbA, le_rfl, ?_⟩
  intro D Z R ray j T hZ hpool hR hj hrad hT hTc
  let p := outsidePrime S D
  let hp := outsidePrime_ne_zero S hbad D
  let hcop := outsidePrime_coprime S hbad D
  let hg := outsidePrime_good S hbad D
  let := outsidePrime_maximal S hbad D
  let Ψ := initialBase χ
  let Ψ₁ := secondRayMinus Ψ ray
  let Ψ₂ := secondRayPlus Ψ ray
  let m := primeSubsetGenerator (fun i => Ideal.span {p i}) R
  let labels := T.image Prod.fst
  let B := primeProductNorm p R
  let X := initialLogColumn Z B j
  let F := initialLogLabel j
  let K := secondLogK j * e₂
  have hZp := zero_lt_one.trans_le hZ
  have hB := primeProductNorm_ge_one p hp R
  have hBp := zero_lt_one.trans_le hB
  have hX := initialLogColumn_pos Z B j hZp hBp
  have hXZ := initialLogColumn_le Z B j hZp.le hB
  have hF := initialLogLabel_ge_one j
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (normLogScale_ge_one _) he₂
  have hKp := zero_lt_one.trans_le hK
  have hTb : ∀ z ∈ T, z.1 ≠ ⊥ ∧ (Ideal.absNorm z.1 : ℝ) ≤ F ∧ ‖eisEmbedding z.2‖^2 ≤ K :=
    fun z hz => ⟨(hT z hz).1.1, (hT z hz).2.1, (hT z hz).2.2.2⟩
  have hmembers : IsBaseRayTwist Ψ Ψ := Or.inl rfl
  by_cases hlarge : Z₀ ≤ Z
  · have hz2 : (2 : ℝ) ≤ Z := (le_max_left _ _).trans hlarge
    have hZgt : 1 < Z := lt_of_lt_of_le (by norm_num) hz2
    let Z' := e₂ * Z
    have hZle : Z ≤ Z' := le_mul_of_one_le_left hZp.le he₂
    have hZ' : 1 < Z' := hZgt.trans_le hZle
    have hz' := zero_lt_one.trans hZ'
    have hconstants : max bA (2 * e₂) ≤ Z ^ (1 / 400000 : ℝ) := hY₀ Z ((le_max_right _ _).trans hlarge)
    have hrow : 2 * K * B^2 ≤ Z' ^ (99901 / 100000 : ℝ) := by
      have hrad' : Z ^ (1 + 1 / 1000 : ℝ) * secondLogK j * B^2 ≤ Z ^ (1 / 400000 : ℝ) * Z ^ 2 :=
        (div_le_iff₀ (by positivity : 0 < Z^2)).mp hrad
      have hk' : secondLogK j * B^2 ≤ Z ^ (999 / 1000 + 1 / 400000 : ℝ) := by
        apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hZp (1 + 1 / 1000 : ℝ))
        have hscale : Z ^ (999 / 1000 + 1 / 400000 : ℝ) * Z ^ (1 + 1 / 1000 : ℝ) =
            Z ^ (1 / 400000 : ℝ) * Z ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hZp, ← Real.rpow_add hZp]
          norm_num
        rw [hscale]
        nlinarith only [hrad']
      calc
        _ = (2 * e₂) * (secondLogK j * B^2) := by dsimp only [K]; ring
        _ ≤ Z ^ (1 / 400000 : ℝ) * Z ^ (999 / 1000 + 1 / 400000 : ℝ) :=
          mul_le_mul ((le_max_right _ _).trans hconstants) hk'
            (mul_nonneg (show 0 ≤ secondLogK j from (normLogScale_pos _).le) (sq_nonneg B))
            (Real.rpow_nonneg hZp.le _)
        _ ≤ _ := by
          rw [← Real.rpow_add hZp]
          have he : (1 / 400000 : ℝ) + (999 / 1000 + 1 / 400000) ≤ 99901 / 100000 := by norm_num
          apply (Real.rpow_le_rpow_of_exponent_le hZ he).trans
          exact Real.rpow_le_rpow hZp.le hZle (by norm_num)
    have hmass : X * F = Z' / B := by
      rw [initial_log_mass Z B hBp.ne' j]
      dsimp only [Z']; ring
    obtain ⟨hk, hr, hν, hKexp, hBexp, hFexp, hKE, hXE⟩ := retained_log_scales hZ' hB hK hF hX hmass hrow
    let k := Real.logb Z' (2 * K)
    let r := Real.logb Z' B
    let ν := Real.logb Z' F
    have hbZ : bA ≤ Z' ^ (1 / 100000 : ℝ) :=
      ((le_max_left _ _).trans hconstants).trans ((Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)).trans
        (Real.rpow_le_rpow hZp.le hZle (by norm_num)))
    have hD : bA * X ≤ D := (mul_le_mul_of_nonneg_left hXZ hbAp.le).trans
      ((mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hZ (show (1 : ℕ) ≤ 20 by decide)) hbAp.le).trans hpool)
    have hm : m ≠ 0 := primeSubsetGenerator_ne_zero _ _
    have hnm : (Ideal.absNorm (Ideal.span {m}) : ℝ) ≤ 1 * Z'^r := by
      rw [one_mul, hBexp, ← eisEmbedding_norm_sq_eq_absNorm_span]
      exact (primeSubsetGenerator_norm_eq_productNorm p R).le
    have hlabels : ∀ I ∈ labels, Admissible I ∧ (Ideal.absNorm I : ℝ) ≤ Z'^ν := by
      intro I hI
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hI
      rw [hFexp]
      exact ⟨(hT z hz).1, (hT z hz).2.1⟩
    have hRpow : Z' ^ (1 - r + 663 / 4000) =
        (X * F) * (e₂ ^ (663 / 4000 : ℝ) * Z ^ (663 / 4000 : ℝ)) := by
      rw [Real.rpow_add hz', Real.rpow_sub hz', Real.rpow_one, hBexp, ← hmass]
      rw [show Z' ^ (663 / 4000 : ℝ) = e₂ ^ (663 / 4000 : ℝ) * Z ^ (663 / 4000 : ℝ) from
        Real.mul_rpow he₂p.le hZp.le]
    have hcb (Cj : ℝ) (hCj : 0 ≤ Cj) (hCs : Cj ≤ C₁ + C₂) (t : ℝ) :
        Cj * (1 + ‖t‖)^d * (X * Z'^ν) * Z'^(1-r+663 / 4000) * (cubeLogFactor (bA*X))^4 ≤
          (Cp * Z^(8288 / 50000 : ℝ)) * (X*F)^2 * (1 + ‖t‖)^(2*d) := by
      rw [hFexp, hRpow]
      calc
        _ ≤ Cj * (1 + ‖t‖)^d * (X * F) * ((X * F) * (e₂ ^ (663 / 4000 : ℝ) * Z ^ (663 / 4000 : ℝ))) *
            (L * Z ^ (1 / 100000 : ℝ)) := by gcongr; exact hlog Z X hZ hX.le hXZ
        _ = Cj * e₂^(663 / 4000 : ℝ) * L * Z^(8288 / 50000 : ℝ) * (X*F)^2 * (1 + ‖t‖)^d := by
          rw [show (8288 / 50000 : ℝ) = 663 / 4000 + 1 / 100000 by norm_num, Real.rpow_add hZp]
          ring
        _ ≤ _ := by
          dsimp only [Cp]
          gcongr <;> first | positivity | linarith [norm_nonneg t]
    have hfirst (t : ℝ) : canonicalLogEnergy p hp hcop hg Finset.univ
        (normHeightTwist Ψ₁ t) m labels U₁ X K ≤
        (Cp * Z^(8288 / 50000 : ℝ)) * (X*F)^2 * (1+‖t‖)^(2*d) := by
      have he := he₁ D t Z' k X r ν hZ' hk hr hν hX hbZ hD hKE hXE.le Ψ₁
        (hmembers.secondMinus ray) m hm hnm labels hlabels
      dsimp only at he
      rw [hKexp] at he
      exact he.trans (hcb C₁ hC₁.le (by linarith) t)
    have hsecond (t : ℝ) : canonicalLogEnergy p hp hcop hg Finset.univ
        (normHeightTwist Ψ₂ t) m labels U₂ X K ≤
        (Cp * Z^(8288 / 50000 : ℝ)) * (X*F)^2 * (1+‖t‖)^(2*d) := by
      have he := hplusEnergy D t Z' k X r ν hZ' hk hr hν hX hbZ hD hKE hXE.le Ψ₂
        (hmembers.secondPlus ray) m hm hnm labels hlabels
      dsimp only at he
      rw [hKexp] at he
      exact he.trans (hcb C₂ hC₂.le (by linarith) t)
    have hd := densityChildEnergy_from_canonical_heights p hp hcop hg Finset.univ Ψ₁ Ψ₂ m T labels
      V₁ V₂ X F K (Cp * Z^(8288 / 50000 : ℝ)) d hX hKp (by positivity)
      (fun z hz => Finset.mem_image.mpr ⟨z, hz, rfl⟩) (fun z hz => (hT z hz).2.2.2)
      (fun z hz => (hT z hz).2.2.1) hfirst hsecond
    change outsideCanonicalDensity χ S hbad D ray R T V₁ V₂ X d ≤ _ at hd
    have hCC : 6 * Cp * I₀^3 ≤ C := by dsimp only [C]; linarith only [mul_nonneg hCs hK₀]
    calc
      _ ≤ 6 * (Cp * Z ^ (8288 / 50000 : ℝ)) * (X * F)^2 * I₀^3 := hd
      _ = (6 * Cp * I₀^3) * Z ^ (8288 / 50000 : ℝ) * (X * F)^2 := by ring
      _ ≤ _ := by gcongr
  · have hH : 1 ≤ Z ^ (1 + σ) := Real.one_le_rpow hZ (by norm_num [σ])
    have hKmax := initialErrorRowBound_ge_one a b Z (Z^(1+σ)) hZ hH
    have hkr : K ≤ K₀ := by
      have hbin := initial_bin_row_scale_le (Z*Real.exp (initialErrorWindow a b))
        (initialErrorRowBound a b Z (Z^(1+σ))) hKmax j hj
      have hcapZ := (initial_actual_bin_polynomial_caps a b Z (Z^(1+σ)) hZ hH).2
      have hpow : Z^17 ≤ Z₀^17 := pow_le_pow_left₀ hZp.le (le_of_not_ge hlarge) 17
      have hP := initialPolynomialCap_ge_one a b
      calc
        _ ≤ (initialPolynomialCap a b*Z^17)*e₂ :=
          mul_le_mul_of_nonneg_right (hbin.trans hcapZ) he₂p.le
        _ ≤ K₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hP)) he₂p.le
    have hΨ : ∀ u, ‖Ψ u‖ ≤ 1 := initialBase_norm χ
    have hΨ₁ (u : Eis) : ‖Ψ₁ u‖ ≤ 1 := (secondRayMinus_norm_le Ψ ray u).trans (hΨ u)
    have hΨ₂ (u : Eis) : ‖Ψ₂ u‖ ≤ 1 := (secondRayPlus_norm_le Ψ ray u).trans (hΨ u)
    have he := initial_density_elementary_squared_mass p hp hcop hg (outsidePrime_odd S hbad D)
      (outsidePrime_injective S hbad D) Finset.univ Ψ₁ Ψ₂ hΨ₁ hΨ₂ m T V₁ V₂
      X F K At Vmax d hX hF hK hAt hVmax hVb₁ hVb₂ hVr₁ hVr₂ hTb
    change outsideCanonicalDensity χ S hbad D ray R T V₁ V₂ X d ≤ Cs * K * (X*F)^2 at he
    have hCC : Cs * K₀ ≤ C := by dsimp only [C]; nlinarith only [hCp, pow_nonneg hI₀ 3, mul_nonneg hCp (pow_nonneg hI₀ 3)]
    refine he.trans ?_
    have hx : Cs * K ≤ C * Z^(8288 / 50000 : ℝ) :=
      (mul_le_mul_of_nonneg_left hkr hCs).trans (hCC.trans
        (le_mul_of_one_le_right hC.le (Real.one_le_rpow hZ (by norm_num))))
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

#print axioms retained_density_of_residual_disk

theorem split_outside_mean_square_of_residual_disk
    (q : ℕ) (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a : ℝ) (ha : 0 < a) (hWs : Function.support W ⊆ Set.Icc a 2)
    (hW : ContDiff ℝ ∞ W)
    (hRes : ∀ A : ℝ, 0 ≤ A → HasResidualDiskBudget q χ (Real.exp (-A)) (Real.exp A)) :
    let S := reflectionExcludedPrimes q
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (Z : ℝ), 1 ≤ Z → 2 * Z ≤ (D : ℝ) →
      ∀ T : Finset Eis,
      (∀ z ∈ T, (Ideal.absNorm (Ideal.span {z}) : ℝ) ≤ Z ^ (1 + 1 / 1000 : ℝ)) →
      (∀ z ∈ T, z ≠ 0) →
      (∑ z ∈ T, ‖idealRowSum (outsideIdealsUpTo S D) (outsideIdealsUpTo_ne_bot S D)
        (outside_good S D (reflectionExcludedPrimes_bad q)) χ (fun n => W ((n : ℝ) / Z)) z‖ ^ 2) ≤
        C * Z * Z ^ (1 + 1 / 1000 : ℝ) * Z ^ (8289 / 50000 : ℝ) :=
  outside_mean_square_of_retained_bound χ (reflectionExcludedPrimes q)
    (reflectionExcludedPrimes_bad q) (reflectionExcludedPrimes_prime q)
    W a 2 ha hWs hW (1 / 1000) (1 / 400000) (8288 / 50000) (8289 / 50000)
    (retained_density_of_residual_disk q hq χ a 2 hRes)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms split_outside_mean_square_of_residual_disk

theorem split_outside_actual_input_of_residual_disk
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (hWs : Function.support W ⊆ Set.Icc 1 2)
    (hW : ContDiff ℝ ∞ W)
    (hRes : ∀ A : ℝ, 0 ≤ A → HasResidualDiskBudget q χ (Real.exp (-A)) (Real.exp A)) :
    ∃ S : Finset (Ideal Eis), (∀ P ∈ S, Prime P) ∧
      ∃ hLambda : (Ideal.span {goodLambda} : Ideal Eis) ∈ S,
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℕ) (Z : ℝ), 1 ≤ Z → 2 * Z ≤ (D : ℝ) →
          ∀ T : Finset Eis,
            (∀ z ∈ T, (Ideal.absNorm (Ideal.span {z}) : ℝ) ≤ Z ^ (1 + 1 / 1000 : ℝ)) →
            (∀ z ∈ T, z ≠ 0) →
            (∑ z ∈ T, ‖idealRowSum (outsideIdealsUpTo S D) (outsideIdealsUpTo_ne_bot S D)
              (outsideIdealsUpTo_good S D (badPrime_cover_of_lambdaIdeal_mem S hLambda))
              χ (fun n => W ((n : ℝ) / Z)) z‖ ^ 2) ≤
              C * Z * Z ^ (1 + 1 / 1000 : ℝ) * Z ^ (8289 / 50000 : ℝ) := by
  have hLambda : (Ideal.span {goodLambda} : Ideal Eis) ∈ reflectionExcludedPrimes q :=
    reflectionExcludedPrimes_bad q (Finset.mem_insert_self _ _)
  refine ⟨reflectionExcludedPrimes q, reflectionExcludedPrimes_prime q, hLambda, ?_⟩
  obtain ⟨C, hC, hBound⟩ := split_outside_mean_square_of_residual_disk q (NeZero.ne q) χ W 1 zero_lt_one hWs hW hRes
  exact ⟨C, hC.le, hBound⟩

#print axioms split_outside_actual_input_of_residual_disk

end GoldbachSmallSigmaRetainedInput

namespace GoldbachFrozenSmallSigmaDiskGoal

open GoldbachSmallSigmaDiskInterface

theorem frozenGoal_of_residual_disk
    (hRes : ∀ (q : ℕ), q ≠ 0 → ∀ (χ : DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 ≤ A → HasResidualDiskBudget q χ (Real.exp (-A)) (Real.exp A)) :
    GoldbachFrozenAssembly.frozenGoal := by
  apply GoldbachFrozenAssembly.frozenGoal_of_uniform_primitive_nonprincipal_gap
  refine ⟨3 / 200000, by norm_num, ?_⟩
  intro q _ χ _ hχ z hz _
  let W := GoldbachCompactMellin.weight z
  have hWs : Function.support W ⊆ Set.Icc 1 2 := by
    intro t ht
    exact ⟨le_of_not_gt (fun h => ht (GoldbachCompactMellin.weight_support z t (Or.inl h.le))),
      le_of_not_gt (fun h => ht (GoldbachCompactMellin.weight_support z t (Or.inr h.le)))⟩
  obtain ⟨S, hS, hLambda, C, hC, hBound⟩ :=
    GoldbachSmallSigmaRetainedInput.split_outside_actual_input_of_residual_disk q χ W hWs
      (GoldbachCompactMellin.weight_smooth z) (hRes q (NeZero.ne q) χ)
  exact GoldbachSmallSigmaSplitSample.nonvanishing_of_split_mean_square χ hχ S hS hLambda z
    (by linarith only [hz]) ⟨C, hC, hBound⟩

#print axioms frozenGoal_of_residual_disk

end GoldbachFrozenSmallSigmaDiskGoal
