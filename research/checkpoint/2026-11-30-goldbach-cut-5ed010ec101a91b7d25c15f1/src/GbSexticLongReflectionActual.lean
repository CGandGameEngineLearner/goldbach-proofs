import OAI.NumberTheory.DirichletL.RowCompletion.ZeroFreeRegion

namespace GoldbachSexticLongReflectionActual

open OAI OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass
open OAI.CubicEisenstein OAI.CompletedHeight OAI.CompletedUnitRows
open scoped Classical BigOperators ContDiff

local notation "Eis" => OAI.ActualEisensteinCubic.O
local notation "Id" => Ideal Eis
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

theorem completedT_fixed_label_reflection_energy
    (q : ℕ) (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ degree : ℕ, ∀ W : ℝ → ℂ,
      Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
      ∃ C : ℝ, 0 < C ∧ ∀ (θ K Y : ℝ), 1 ≤ K → 1 ≤ Y →
        ∀ (T : Finset Eis), (∀ z ∈ T, z ≠ 0 ∧ N[Ideal.span {z}] ≤ K) →
        ∀ (Ψ : Eis →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
        ∀ (m : Eis), m ≠ 0 → ∀ (F : ℝ) (f : OAI.CanonicalQuadraticSieve.idealRange F),
          let mask := m * excludedGenerator (reflectionExcludedPrimes q)
          let Q := Ideal.span ({mask} : Set Eis) * f.val
          (∑ z ∈ T, ‖OAI.CompletedGauss.completedT
            (rowTwist (OAI.SecondPassArithmetic.normHeightTwist Ψ θ) mask
              (OAI.ConcretePrimeRowBridge.idealGenerator f.val) z) W Y‖ ^ 2) ≤
            C * (1 + ‖θ‖) ^ degree * (K * N[Q]) ^ ε * (K + K ^ 2 * N[Q] / Y) := by
  let c := reflectionConductor q
  let hc : c ≠ 0 := reflectionConductor_ne_zero q hq
  let level := fixedCuspLevelBound c
  let rays := fixedReflectionRayCount c hc
  let A : ℝ := (rays : ℝ) ^ 2 * ‖actualReflectionScale‖ ^ 2
  obtain ⟨degree, hheight⟩ := completed_mean_square_uniform_twist a b ha ε 1
    OAI.CompletedGauss.completedRamifiedStep level hε zero_lt_one
    OAI.CompletedGauss.completedRamifiedStep_gt_one (fixedCuspLevelBound_ge_one c hc)
  refine ⟨degree, ?_⟩
  intro W hsW hW
  obtain ⟨C, hC, henergy⟩ := hheight W hsW hW
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨6 * C * (A + 1), by positivity, ?_⟩
  intro θ K Y hK hY T hT Ψ hΨ m hm F f
  dsimp only
  let mask := m * excludedGenerator (reflectionExcludedPrimes q)
  let Q := Ideal.span ({mask} : Set Eis) * f.val
  let rows := T.image (fun z : Eis => Ideal.span ({z} : Set Eis))
  let fgen := OAI.ConcretePrimeRowBridge.idealGenerator f.val
  let φ := fun z : Eis => ‖OAI.CompletedGauss.completedT
    (rowTwist (OAI.SecondPassArithmetic.normHeightTwist Ψ θ) mask fgen z) W Y‖ ^ 2
  let E := C * (1 + ‖θ‖) ^ degree * A * (K * N[Q]) ^ ε * (K + K ^ 2 * N[Q] / Y)
  let : Finite Eisˣ := OAI.PrimaryIdealUnitReindex.finite_units
  let : Fintype Eisˣ := Fintype.ofFinite _
  have hrows : ∀ I ∈ rows, I ≠ 0 ∧ N[I] ≤ K := image_span_nonzero_norm T K hT
  have hf : f.val ≠ 0 := (OAI.CanonicalQuadraticSieve.mem_idealRange.mp f.property).1.1
  have hQ : Q ≠ 0 := mul_ne_zero
    (Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero hm (reflectionExcludedGenerator_ne_zero q))) hf
  have hbad : ∀ P ∈ OAI.CanonicalQuadraticSieve.fixedBadPrimes, P ∣ Q :=
    reflection_row_mask_bad q m f.val
  have htw : ContDiff ℝ ∞ (normTwistedSource W θ) := normTwistedSource_contDiff W a b ha hsW hW θ
  have hst : Function.support (normTwistedSource W θ) ⊆ Set.Icc a b :=
    (normTwistedSource_support W θ).trans hsW
  have hunit (u : Eisˣ) :
      (∑ I ∈ rows, φ (u.val * OAI.ConcretePrimeRowBridge.idealGenerator I)) ≤ E := by
    have hmodels : OAI.CompletedGauss.HasExactCompletedDyadicModels rays rows K Y 1
        OAI.CompletedGauss.completedRamifiedStep level f.val Q (normTwistedSource W θ)
        (unitRowFamily Ψ mask u f) actualReflectionScale := by
      intro j _
      exact actual_fixedShellModels q hq χ Ψ hΨ m hm F f u (normTwistedSource W θ)
        a b ha hst htw ((2 : ℝ) ^ j) Y (by positivity) (zero_lt_one.trans_le hY)
        (OAI.CompletedGauss.completedRowDyad rows j)
        (OAI.CompletedGauss.completedRowDyad_bounds rows j (fun I hI => (hrows I hI).1))
    have h := henergy θ rays K Y hK hY rows f.val Q hQ hbad hrows
      (unitRowFamily Ψ mask u f) actualReflectionScale hmodels
    simpa only [φ, E, A, fgen, unitRowFamily, rowTwist_normHeight, mul_assoc] using h
  change (∑ z ∈ T, φ z) ≤
    (6 * C * (A + 1)) * (1 + ‖θ‖) ^ degree * (K * N[Q]) ^ ε * (K + K ^ 2 * N[Q] / Y)
  calc
    _ ≤ ∑ u : Eisˣ, ∑ I ∈ rows, φ (u.val * OAI.ConcretePrimeRowBridge.idealGenerator I) :=
      sum_nonzero_element_le_units T (fun z hz => (hT z hz).1) φ (fun _ => sq_nonneg _)
    _ ≤ ∑ _u : Eisˣ, E := Finset.sum_le_sum (fun u _ => hunit u)
    _ = 6 * E := by rw [Finset.sum_const, Finset.card_univ, unit_card]; simp
    _ = (6 * C * A) * (1 + ‖θ‖) ^ degree * (K * N[Q]) ^ ε * (K + K ^ 2 * N[Q] / Y) := by
      dsimp only [E]
      ring
    _ ≤ _ := by gcongr; linarith

private theorem reflected_power_bound
    {Z k y r ν B Q : ℝ} (hZ : 1 ≤ Z) (hr : 0 ≤ r) (hy : 0 ≤ y)
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hQcap : Q ≤ B * Z ^ (r + ν))
    (hrow : k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000) (hcol : y + ν + r ≤ 1)
    (hlong : 47 / 50 ≤ y + r) :
    (Z ^ k * Q) ^ (1 / 1000 : ℝ) * (Z ^ k + (Z ^ k) ^ 2 * Q / Z ^ y) ≤
      B ^ (1 / 1000 : ℝ) * (1 + B) * Z ^ (1 - r - 1 / 200) := by
  have hz := zero_lt_one.trans_le hZ
  have hprod : Z ^ k * Q ≤ B * Z ^ (k + r + ν) := by
    calc
      _ ≤ Z ^ k * (B * Z ^ (r + ν)) :=
        mul_le_mul_of_nonneg_left hQcap (Real.rpow_nonneg hz.le _)
      _ = _ := by rw [← mul_assoc, mul_comm (Z ^ k) B, mul_assoc, ← Real.rpow_add hz]; ring_nf
  have hp : (Z ^ k * Q) ^ (1 / 1000 : ℝ) ≤ B ^ (1 / 1000 : ℝ) * Z ^ (1 / 500 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) hprod (by norm_num)).trans ?_
    rw [Real.mul_rpow hB (Real.rpow_nonneg hz.le _), ← Real.rpow_mul hz.le]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hB _)
    apply Real.rpow_le_rpow_of_exponent_le hZ
    linarith only [hrow, hcol, hr, hy]
  have hfirst : Z ^ k ≤ Z ^ (1 - r - 17 / 1500) :=
    Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [hrow, hr])
  have hsecond : (Z ^ k) ^ 2 * Q / Z ^ y ≤ B * Z ^ (1 - r - 17 / 1500) := by
    calc
      _ ≤ (Z ^ k) ^ 2 * (B * Z ^ (r + ν)) / Z ^ y :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQcap (by positivity)) (Real.rpow_nonneg hz.le _)
      _ = B * Z ^ (2 * k + r + ν - y) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
        push_cast
        rw [show Z ^ (k * 2) * (B * Z ^ (r + ν)) = B * (Z ^ (k * 2) * Z ^ (r + ν)) by ring,
          ← Real.rpow_add hz, mul_div_assoc, ← Real.rpow_sub hz]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [hrow, hcol, hlong])) hB
  have hs : Z ^ k + (Z ^ k) ^ 2 * Q / Z ^ y ≤ (1 + B) * Z ^ (1 - r - 17 / 1500) := by
    rw [add_mul, one_mul]
    exact add_le_add hfirst hsecond
  calc
    _ ≤ (B ^ (1 / 1000 : ℝ) * Z ^ (1 / 500 : ℝ)) * ((1 + B) * Z ^ (1 - r - 17 / 1500)) :=
      mul_le_mul hp hs (by positivity) (by positivity)
    _ = B ^ (1 / 1000 : ℝ) * (1 + B) * Z ^ (1 - r - 7 / 750) := by
      rw [show 1 - r - 7 / 750 = 1 / 500 + (1 - r - 17 / 1500) by ring, Real.rpow_add hz]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)) (by positivity)

theorem completedT_long_column_reflection_energy
    (q : ℕ) (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) :
    ∃ degree : ℕ, ∀ W : ℝ → ℂ,
      Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
      ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧
        ∀ (θ Z k y r ν : ℝ), 1 ≤ Z → 0 ≤ k → 0 ≤ y → 0 ≤ r →
        k + 3 * r / 2 ≤ 14 / 15 + 1 / 1000 → y + ν + r ≤ 1 →
        47 / 50 ≤ y + r →
        ∀ (T : Finset Eis), (∀ z ∈ T, z ≠ 0 ∧ N[Ideal.span {z}] ≤ Z ^ k) →
        ∀ (Ψ : Eis →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
        ∀ (m : Eis), m ≠ 0 → N[Ideal.span {m}] ≤ D * Z ^ r →
        ∀ f : OAI.CanonicalQuadraticSieve.idealRange (Z ^ ν),
          (∑ z ∈ T, ‖OAI.CompletedGauss.completedT
            (rowTwist (OAI.SecondPassArithmetic.normHeightTwist Ψ θ)
              (m * excludedGenerator (reflectionExcludedPrimes q))
              (OAI.ConcretePrimeRowBridge.idealGenerator f.val) z) W (Z ^ y)‖ ^ 2) ≤
            C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r - 1 / 200) := by
  obtain ⟨degree, hdegree⟩ := completedT_fixed_label_reflection_energy q hq χ a b ha (1 / 1000) (by norm_num)
  refine ⟨degree, ?_⟩
  intro W hsW hW D hD
  obtain ⟨C, hC, hbound⟩ := hdegree W hsW hW
  let B := D * (1 + N[Ideal.span {excludedGenerator (reflectionExcludedPrimes q)}])
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨C * (B ^ (1 / 1000 : ℝ) * (1 + B)), by positivity, ?_⟩
  intro θ Z k y r ν hZ hk hy hr hrow hcol hlong T hT Ψ hΨ m hm hmcap f
  let G := Ideal.span ({m * excludedGenerator (reflectionExcludedPrimes q)} : Set Eis)
  let Q := G * f.val
  have hQ : N[Q] ≤ B * Z ^ (r + ν) := by
    simp only [Q, G, ← Ideal.span_singleton_mul_span_singleton, map_mul, Nat.cast_mul]
    have hf := (OAI.CanonicalQuadraticSieve.mem_idealRange.mp f.property).2
    have h1 : N[Ideal.span {excludedGenerator (reflectionExcludedPrimes q)}] ≤
        1 + N[Ideal.span {excludedGenerator (reflectionExcludedPrimes q)}] := by linarith
    calc
      _ ≤ D * Z ^ r * (1 + N[Ideal.span {excludedGenerator (reflectionExcludedPrimes q)}]) * Z ^ ν := by
        gcongr
      _ = B * Z ^ (r + ν) := by rw [Real.rpow_add (zero_lt_one.trans_le hZ)]; dsimp only [B]; ring
  have he := reflected_power_bound hZ hr hy hB.le (Nat.cast_nonneg _) hQ hrow hcol hlong
  specialize hbound θ (Z ^ k) (Z ^ y) (Real.one_le_rpow hZ hk) (Real.one_le_rpow hZ hy)
    T hT Ψ hΨ m hm (Z ^ ν) f
  dsimp only at hbound
  exact hbound.trans (by
    rw [mul_assoc (C * (1 + ‖θ‖) ^ degree), mul_right_comm C]
    convert mul_le_mul_of_nonneg_left he (show 0 ≤ C * (1 + ‖θ‖) ^ degree by positivity) using 1 <;> ring)

#print axioms completedT_fixed_label_reflection_energy
#print axioms completedT_long_column_reflection_energy

end GoldbachSexticLongReflectionActual
