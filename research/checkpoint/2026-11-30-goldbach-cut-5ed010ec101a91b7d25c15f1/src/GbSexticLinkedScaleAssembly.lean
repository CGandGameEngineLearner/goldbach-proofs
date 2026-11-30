import GbSexticAnalyticArithmetic

namespace GoldbachSexticLinkedScaleAssembly

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CanonicalQuadraticSieve hiding O
open OAI.IdealMobiusDivisorSum hiding O
open OAI.ConcreteTraceCRT (eisEmbedding)
open GoldbachSexticGcdEnergy GoldbachSexticDivisorAssembly UniqueFactorizationMonoid
open scoped BigOperators Classical

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

def poissonEnvelope (α δ A B : ℝ) : ℝ :=
  (A * B) ^ δ * (A + A ^ (1 - α) * B ^ (2 * α - 1) + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ))

def SameDyadCoprimePoissonBound (W : ℝ → ℝ) (α δ K : ℝ) : Prop :=
  ∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ (cols : Finset Id),
    (∀ I ∈ cols, Supported I) →
    (∀ I ∈ cols, ∀ P : Id, (normalizedFactors I).count P < 6) →
    (∀ I ∈ cols, Y ≤ N[I] ∧ N[I] ≤ 2 * Y) → ∀ coeff : Id → ℂ,
      ‖coprimeOffDiagonal W X cols coeff‖ ≤ K * poissonEnvelope α δ X Y * coeffMass cols coeff

theorem poissonEnvelope_linked_le {α δ A B e d : ℝ}
    (hα : 1 ≤ α) (hδ : 0 ≤ δ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (he : 1 ≤ e) (hed : e ≤ d) :
    poissonEnvelope α δ (A / e) (B / d) ≤ poissonEnvelope α δ A B := by
  have hd : 1 ≤ d := he.trans hed
  have he0 := zero_lt_one.trans_le he
  have hd0 := zero_lt_one.trans_le hd
  have hA0 := zero_lt_one.trans_le hA
  have hB0 := zero_lt_one.trans_le hB
  have hX := div_pos hA0 he0
  have hY := div_pos hB0 hd0
  have hXA := div_le_self hA0.le he
  have hYB := div_le_self hB0.le hd
  have hFirst : (A / e) ^ (1 - α) * (B / d) ^ (2 * α - 1) ≤
      A ^ (1 - α) * B ^ (2 * α - 1) := by
    calc
      _ ≤ (A / d) ^ (1 - α) * (B / d) ^ (2 * α - 1) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (div_pos hA0 hd0) (div_le_div_of_nonneg_left hA0.le he0 hed)
            (by linarith only [hα])) (Real.rpow_nonneg hY.le _)
      _ = (A ^ (1 - α) * B ^ (2 * α - 1)) / d ^ α := by
        rw [Real.div_rpow hA0.le hd0.le, Real.div_rpow hB0.le hd0.le, div_mul_div_comm,
          ← Real.rpow_add hd0]
        congr 2
        ring
      _ ≤ _ := div_le_self (by positivity) (Real.one_le_rpow hd (zero_le_one.trans hα))
  have hSecond : (A / e) ^ (5 / 6 : ℝ) * (B / d) ^ (1 / 3 : ℝ) ≤
      A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) :=
    mul_le_mul (Real.rpow_le_rpow hX.le hXA (by norm_num)) (Real.rpow_le_rpow hY.le hYB (by norm_num))
      (Real.rpow_nonneg hY.le _) (Real.rpow_nonneg hA0.le _)
  have hFactor : (A / e * (B / d)) ^ δ ≤ (A * B) ^ δ :=
    Real.rpow_le_rpow (mul_nonneg hX.le hY.le) (mul_le_mul hXA hYB hY.le hA0.le) hδ
  unfold poissonEnvelope
  exact mul_le_mul hFactor (add_le_add (add_le_add hXA hFirst) hSecond) (by positivity) (by positivity)

private theorem norm_pos {I : Id} (hI : I ≠ 0) : 0 < N[I] := by
  exact_mod_cast Nat.pos_iff_ne_zero.mpr (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

private theorem norm_one_le {I : Id} (hI : I ≠ 0) : 1 ≤ N[I] := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

theorem coprimeOffDiagonal_eq_zero_of_row_cap_lt_one (W : ℝ → ℝ) (X : ℝ) (hX : X < 1)
    (cols : Finset Id) (coeff : Id → ℂ) : coprimeOffDiagonal W X cols coeff = 0 := by
  have hfloor : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr hX
  have hempty : disk X = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    rw [disk, hfloor, OAI.ConcretePrimeRowBridge.mem_rowNormDisk] at hz
    exact (not_lt_of_ge hz.2) hz.1
  simp [coprimeOffDiagonal, pairContribution, kernel, hempty]

theorem coprimeOffDiagonal_eq_zero_of_col_dyad_lt_one (W : ℝ → ℝ) (X Y : ℝ) (hY : Y < 1)
    (cols : Finset Id) (coeff : Id → ℂ)
    (hcols : ∀ I ∈ cols, Supported I) (hcap : ∀ I ∈ cols, N[I] ≤ 2 * Y) :
    coprimeOffDiagonal W X cols coeff = 0 := by
  have htop (I : Id) (hi : I ∈ cols) : I = ⊤ := by
    apply Ideal.absNorm_eq_one_iff.mp
    have h1 : 1 ≤ Ideal.absNorm I := by exact_mod_cast norm_one_le (hcols I hi).1
    have h2 : Ideal.absNorm I < 2 := by
      exact_mod_cast (show N[I] < 2 from (hcap I hi).trans_lt (by linarith only [hY]))
    omega
  have hempty : cols.offDiag = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨h₁, h₂, hne⟩ := Finset.mem_offDiag.mp hp
    exact hne ((htop _ h₁).trans (htop _ h₂).symm)
  simp [coprimeOffDiagonal, hempty]

private theorem residual_dyad (cols : Finset Id) (B : ℝ) (D U : Id) (hD : D ≠ 0)
    (hU : U ∈ residualCols cols D) (hcap : ∀ I ∈ cols, B ≤ N[I] ∧ N[I] ≤ 2 * B) :
    B / N[D] ≤ N[U] ∧ N[U] ≤ 2 * (B / N[D]) := by
  have hd := norm_pos hD
  have h := hcap (D * U) ((mem_residualCols cols D U hD).mp hU)
  rw [map_mul, Nat.cast_mul] at h
  constructor
  · apply (div_le_iff₀ hd).2
    simpa only [mul_comm (N[U]) (N[D])] using h.1
  · have hu := (le_div_iff₀ hd).2
      (show N[U] * N[D] ≤ 2 * B by simpa only [mul_comm (N[U]) (N[D])] using h.2)
    simpa only [mul_div_assoc] using hu

theorem energy_le_with_linked_residue_mass (W : ℝ → ℝ) (A B K Cw α δ : ℝ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hK : 0 ≤ K) (hα : 1 ≤ α) (hδ : 0 ≤ δ)
    (hW : ∀ t : ℝ, 0 ≤ W t ∧ W t ≤ Cw) (cols : Finset Id) (coeff : Id → ℂ)
    (hcols : ∀ I ∈ cols, Supported I)
    (hfree : ∀ I ∈ cols, ∀ P : Id, (normalizedFactors I).count P < 6)
    (hcap : ∀ I ∈ cols, B ≤ N[I] ∧ N[I] ≤ 2 * B)
    (hPoisson : SameDyadCoprimePoissonBound W α δ K) :
    energy (disk A) cols (radialWeight W A) coeff ≤
      (128 * A * Cw) * coeffMass cols coeff +
        (K * poissonEnvelope α δ A B) *
          ∑ D ∈ gcdIndices cols, ∑ _E ∈ idealDivisors D, residueMass cols coeff D := by
  have hA0 := zero_le_one.trans hA
  have hCw := (hW 0).1.trans (hW 0).2
  have hcard : ((disk A).card : ℝ) ≤ 128 * A := SixthPowerAverage.averagingRows_card A hA
  have hmass : (∑ z ∈ disk A, radialWeight W A z) ≤ 128 * A * Cw := by
    calc
      _ ≤ ∑ _z ∈ disk A, Cw := Finset.sum_le_sum (fun z _ => (hW _).2)
      _ = ((disk A).card : ℝ) * Cw := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hCw
  let Kglobal := K * poissonEnvelope α δ A B
  have hG : 0 ≤ Kglobal := by unfold Kglobal poissonEnvelope; positivity
  rw [energy_eq_diagonal_add_shifted W A hA0 cols coeff hcols]
  apply add_le_add (diagonal_le _ _ _ _ (fun z _ => (hW _).1) _ hmass)
  calc
    _ ≤ ∑ D ∈ gcdIndices cols,
        ‖∑ E ∈ idealDivisors D, (moebius E : ℂ) *
          coprimeOffDiagonal W (A / N[E]) (residualCols cols D) (dilatedCoeff coeff D E)‖ :=
      (Complex.re_le_norm _).trans (norm_sum_le _ _)
    _ ≤ ∑ D ∈ gcdIndices cols, ∑ E ∈ idealDivisors D, Kglobal * residueMass cols coeff D := by
      apply Finset.sum_le_sum
      intro D hD
      have hD0 := (gcdIndices_supported cols hcols D hD).1
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro E hE
      have hdiv := (mem_idealDivisors hD0).mp hE
      have hE0 : E ≠ 0 := by
        obtain ⟨J, hJ⟩ := hdiv
        intro hE0
        exact hD0 (by rw [hJ, hE0, zero_mul])
      have hND : N[E] ≤ N[D] := by
        exact_mod_cast Nat.le_of_dvd (by exact_mod_cast norm_pos hD0)
          (Ideal.absNorm_dvd_absNorm_of_le ((Ideal.dvd_iff_le).mp hdiv))
      let X := A / N[E]
      let Y := B / N[D]
      let F := residualCols cols D
      let c := dilatedCoeff coeff D E
      have hloc (U : Id) (hU : U ∈ F) : D * U ∈ cols :=
        (mem_residualCols cols D U hD0).mp hU
      have hs (U : Id) (hU : U ∈ F) : Supported U :=
        ((supported_mul_iff D U).mp (hcols _ (hloc U hU))).2
      have hf (U : Id) (hU : U ∈ F) (P : Id) : (normalizedFactors U).count P < 6 := by
        have hd : U ∣ D * U := ⟨D, mul_comm D U⟩
        have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (hs U hU).1
          (hcols _ (hloc U hU)).1).mp hd
        exact (Multiset.le_iff_count.mp hle P).trans_lt (hfree _ (hloc U hU) P)
      have hh (U : Id) (hU : U ∈ F) : Y ≤ N[U] ∧ N[U] ≤ 2 * Y :=
        residual_dyad cols B D U hD0 hU hcap
      have hLocal : ‖coprimeOffDiagonal W X F c‖ ≤ Kglobal * residueMass cols coeff D := by
        have hR : 0 ≤ residueMass cols coeff D := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rcases lt_or_ge X 1 with hX | hX
        · rw [coprimeOffDiagonal_eq_zero_of_row_cap_lt_one W X hX, norm_zero]
          exact mul_nonneg hG hR
        rcases lt_or_ge Y 1 with hY | hY
        · rw [coprimeOffDiagonal_eq_zero_of_col_dyad_lt_one W X Y hY _ _ hs (fun U hU => (hh U hU).2), norm_zero]
          exact mul_nonneg hG hR
        have hKcap : K * poissonEnvelope α δ X Y ≤ Kglobal :=
          mul_le_mul_of_nonneg_left (poissonEnvelope_linked_le hα hδ hA hB (norm_one_le hE0) hND) hK
        exact (hPoisson X Y hX hY F hs hf hh c).trans <| mul_le_mul hKcap
          (dilatedCoeff_mass_le cols coeff D E) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hG
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (QuadraticInitialBound.norm_ideal_moebius_le_one E)).trans hLocal
    _ = _ := by simp only [Kglobal, Finset.mul_sum]

/-- Same-dyad Poisson transfer with linked row and column scales and divisor multiplicity loss. -/
theorem energy_le_of_sameDyadCoprimePoissonBound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ → ℝ) (A B K Cw α δ : ℝ),
      1 ≤ A → 1 ≤ B → 0 ≤ K → 1 ≤ α → 0 ≤ δ → (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ Cw) →
      ∀ (cols : Finset Id) (coeff : Id → ℂ), (∀ I ∈ cols, Supported I) →
      (∀ I ∈ cols, ∀ P : Id, (normalizedFactors I).count P < 6) →
      (∀ I ∈ cols, B ≤ N[I] ∧ N[I] ≤ 2 * B) → SameDyadCoprimePoissonBound W α δ K →
      energy (disk A) cols (radialWeight W A) coeff ≤
        (128 * A * Cw + K * C * B ^ ε * poissonEnvelope α δ A B) * coeffMass cols coeff := by
  obtain ⟨C, hC, hc⟩ := residueMass_divisors_small_power ε hε
  refine ⟨C * (2 : ℝ) ^ ε, by positivity, ?_⟩
  intro W A B K Cw α δ hA hB hK hα hδ hW cols coeff hcols hfree hcap hPoisson
  have hG : 0 ≤ K * poissonEnvelope α δ A B := by unfold poissonEnvelope; positivity
  apply (energy_le_with_linked_residue_mass W A B K Cw α δ hA hB hK hα hδ hW
    cols coeff hcols hfree hcap hPoisson).trans
  have hmass := hc cols coeff (2 * B) hcols (fun I hi => (hcap I hi).2)
  calc
    _ ≤ (128 * A * Cw) * coeffMass cols coeff +
        K * poissonEnvelope α δ A B * (C * (2 * B) ^ ε * coeffMass cols coeff) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hmass hG) _
    _ = _ := by rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (zero_le_one.trans hB)]; ring

theorem poissonEnvelope_mono_column {α δ A Y B : ℝ} (hα : 1 ≤ α) (hδ : 0 ≤ δ)
    (hA : 1 ≤ A) (hY : 1 ≤ Y) (hYB : Y ≤ B) :
    poissonEnvelope α δ A Y ≤ poissonEnvelope α δ A B := by
  have hA0 := zero_le_one.trans hA
  have hY0 := zero_le_one.trans hY
  have hB0 := hY0.trans hYB
  unfold poissonEnvelope
  have hFirst := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hY0 hYB (show 0 ≤ 2 * α - 1 from by linarith only [hα]))
    (Real.rpow_nonneg hA0 (1 - α))
  have hSecond := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hY0 hYB (by norm_num : 0 ≤ (1 / 3 : ℝ)))
    (Real.rpow_nonneg hA0 (5 / 6 : ℝ))
  exact mul_le_mul (Real.rpow_le_rpow (mul_nonneg hA0 hY0)
    (mul_le_mul_of_nonneg_left hYB hA0) hδ)
    (add_le_add (add_le_add (le_refl A) hFirst) hSecond) (by positivity) (by positivity)

theorem row_energy_le_dyadic_sum (rows : Finset O) (cols : Finset Id) (w : O → ℝ)
    (hw : ∀ z ∈ rows, 0 ≤ w z) (coeff : Id → ℂ) (bins : Finset ℕ) (tag : Id → ℕ)
    (hmap : Set.MapsTo tag ↑cols ↑bins) :
    energy rows cols w coeff ≤ (bins.card : ℝ) *
      ∑ j ∈ bins, energy rows (cols.filter (fun I => tag I = j)) w coeff := by
  let v (z : O) (j : ℕ) := ∑ I ∈ cols.filter (fun I => tag I = j), coeff I * idealRowHom z I
  have hpoint (z : O) : ‖∑ I ∈ cols, coeff I * idealRowHom z I‖ ^ 2 ≤
      (bins.card : ℝ) * ∑ j ∈ bins, ‖v z j‖ ^ 2 := by
    have he : (∑ I ∈ cols, coeff I * idealRowHom z I) = ∑ j ∈ bins, v z j :=
      (Finset.sum_fiberwise_of_maps_to hmap (fun I => coeff I * idealRowHom z I)).symm
    rw [he]
    have hnorm := norm_sum_le bins (v z)
    apply (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq bins (fun _ : ℕ => (1 : ℝ)) (fun j => ‖v z j‖)
  unfold energy
  calc
    _ ≤ ∑ z ∈ rows, w z * ((bins.card : ℝ) * ∑ j ∈ bins, ‖v z j‖ ^ 2) := by
      exact Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (hpoint z) (hw z hz))
    _ = (bins.card : ℝ) * ∑ z ∈ rows, ∑ j ∈ bins, w z * ‖v z j‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      rw [← Finset.mul_sum]
      ring
    _ = _ := by rw [Finset.sum_comm]

/-- The same-dyad bound also controls every finite set of columns with norm at most `B`. -/
theorem energy_le_cumulative_with_dyadic_count (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ → ℝ) (A B K Cw α δ : ℝ),
      1 ≤ A → 1 ≤ B → 0 ≤ K → 1 ≤ α → 0 ≤ δ → (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ Cw) →
      ∀ (cols : Finset Id) (coeff : Id → ℂ), (∀ I ∈ cols, Supported I) →
      (∀ I ∈ cols, ∀ P : Id, (normalizedFactors I).count P < 6) →
      (∀ I ∈ cols, N[I] ≤ B) → SameDyadCoprimePoissonBound W α δ K →
      energy (disk A) cols (radialWeight W A) coeff ≤
        ((columnDyadicLength B + 1 : ℕ) : ℝ) *
          ((128 * A * Cw + K * C * B ^ ε * poissonEnvelope α δ A B) * coeffMass cols coeff) := by
  obtain ⟨C, hC, hDyad⟩ := energy_le_of_sameDyadCoprimePoissonBound ε hε
  refine ⟨C, hC, ?_⟩
  intro W A B K Cw α δ hA hB hK hα hδ hW cols coeff hcols hfree hcap hPoisson
  let bins := Finset.range (columnDyadicLength B + 1)
  let tag (I : Id) := Nat.log 2 (Ideal.absNorm I)
  let sector (j : ℕ) := cols.filter fun I => tag I = j
  have hlower (I : Id) (hI : I ∈ cols) : (2 : ℝ) ^ tag I ≤ N[I] := by
    have hInorm : Ideal.absNorm I ≠ 0 := fun h => (hcols I hI).1 (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.pow_log_le_self 2 hInorm
  have hupper (I : Id) : N[I] ≤ 2 * (2 : ℝ) ^ tag I := by
    have hcast : N[I] < (2 : ℝ) ^ (tag I + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (Ideal.absNorm I)
    simpa only [pow_succ, mul_comm _ (2 : ℝ)] using hcast.le
  have hmap : Set.MapsTo tag ↑cols ↑bins := by
    intro I hI
    have hpow : (2 : ℝ) ^ tag I ≤ (2 : ℝ) ^ columnDyadicLength B :=
      ((hlower I hI).trans (hcap I hI)).trans (columnDyadicLength_cover B)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow))
  have hcoeff : (∑ j ∈ bins, coeffMass (sector j) coeff) = coeffMass cols coeff :=
    Finset.sum_fiberwise_of_maps_to hmap (fun I => ‖coeff I‖ ^ 2)
  let T := 128 * A * Cw + K * C * B ^ ε * poissonEnvelope α δ A B
  have hsector (j : ℕ) : energy (disk A) (sector j) (radialWeight W A) coeff ≤
      T * coeffMass (sector j) coeff := by
    by_cases hne : (sector j).Nonempty
    · let Y : ℝ := (2 : ℝ) ^ j
      have hY : 1 ≤ Y := one_le_pow₀ (by norm_num)
      have hrow (I : Id) (hI : I ∈ sector j) : Y ≤ N[I] ∧ N[I] ≤ 2 * Y := by
        have hh := Finset.mem_filter.mp hI
        exact ⟨by simpa only [Y, hh.2] using hlower I hh.1, by simpa only [Y, hh.2] using hupper I⟩
      have hYB : Y ≤ B := by
        obtain ⟨I, hI⟩ := hne
        exact (hrow I hI).1.trans (hcap I (Finset.mem_filter.mp hI).1)
      have hLocal := hDyad W A Y K Cw α δ hA hY hK hα hδ hW (sector j) coeff
        (fun I hI => hcols I (Finset.mem_filter.mp hI).1)
        (fun I hI => hfree I (Finset.mem_filter.mp hI).1) hrow hPoisson
      apply hLocal.trans
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      dsimp only [T]
      apply add_le_add (le_refl _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hY) hYB hε.le)
        (mul_nonneg hK hC.le)) (poissonEnvelope_mono_column hα hδ hA hY hYB) (by
          unfold poissonEnvelope; positivity) (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [energy, coeffMass]
  apply (row_energy_le_dyadic_sum (disk A) cols (radialWeight W A) (fun _ _ => (hW _).1)
    coeff bins tag hmap).trans
  have hs : (∑ j ∈ bins, energy (disk A) (sector j) (radialWeight W A) coeff) ≤
      T * coeffMass cols coeff := by
    calc
      _ ≤ ∑ j ∈ bins, T * coeffMass (sector j) coeff := Finset.sum_le_sum (fun j _ => hsector j)
      _ = _ := by rw [← Finset.mul_sum, hcoeff]
  simpa only [bins, Finset.card_range, T] using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg bins.card)

/-- Absorb divisor multiplicity and the dyadic partition into an arbitrarily small power. -/
theorem energy_le_cumulative_of_sameDyadCoprimePoissonBound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ → ℝ) (A B K Cw α δ : ℝ),
      1 ≤ A → 1 ≤ B → 0 ≤ K → 1 ≤ α → 0 ≤ δ → (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ Cw) →
      ∀ (cols : Finset Id) (coeff : Id → ℂ), (∀ I ∈ cols, Supported I) →
      (∀ I ∈ cols, ∀ P : Id, (normalizedFactors I).count P < 6) →
      (∀ I ∈ cols, N[I] ≤ B) → SameDyadCoprimePoissonBound W α δ K →
      energy (disk A) cols (radialWeight W A) coeff ≤
        C * (Cw + K) * B ^ ε * poissonEnvelope α δ A B * coeffMass cols coeff := by
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨C, hC, hCum⟩ := energy_le_cumulative_with_dyadic_count (ε / 2) hε2
  let D := 2 + 1 / ((ε / 2) * Real.log 2)
  have hD : 0 < D := add_pos_of_pos_of_nonneg (by norm_num)
    (div_nonneg (by norm_num) (mul_nonneg hε2.le (Real.log_nonneg (by norm_num))))
  refine ⟨D * (128 + C), by positivity, ?_⟩
  intro W A B K Cw α δ hA hB hK hα hδ hW cols coeff hcols hfree hcap hPoisson
  let F := poissonEnvelope α δ A B
  let M := coeffMass cols coeff
  let b := B ^ (ε / 2)
  have hCw := (hW 0).1.trans (hW 0).2
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA0 := zero_le_one.trans hA
  have hB0 := zero_le_one.trans hB
  have hb : 1 ≤ b := Real.one_le_rpow hB hε2.le
  have hF : A ≤ F := by
    unfold F poissonEnvelope
    calc
      A ≤ A + A ^ (1 - α) * B ^ (2 * α - 1) + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) := by
        exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
      _ ≤ _ := le_mul_of_one_le_left (by positivity)
        (Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hA hB) hδ)
  have hF0 := hA0.trans hF
  have hdiag : 128 * A * Cw ≤ 128 * Cw * b * F := by
    calc
      _ ≤ 128 * Cw * F := by nlinarith only [mul_le_mul_of_nonneg_right hF hCw]
      _ ≤ _ := by
        have hp := le_mul_of_one_le_left (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 128) hCw) hF0) hb
        linarith only [hp]
  have hnorm : 128 * A * Cw + K * C * b * F ≤ (128 + C) * (Cw + K) * b * F := by
    calc
      _ ≤ 128 * Cw * b * F + K * C * b * F := add_le_add hdiag (le_refl _)
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hK (by norm_num : (0 : ℝ) ≤ 128))
          (zero_le_one.trans hb)) hF0,
          mul_nonneg (mul_nonneg (mul_nonneg hCw hC.le) (zero_le_one.trans hb)) hF0]
  have hd : ((columnDyadicLength B + 1 : ℕ) : ℝ) ≤ D * b := by
    simpa only [Nat.cast_add, Nat.cast_one] using columnDyadicLength_small_power (ε / 2) hε2 B hB
  have hcur := hCum W A B K Cw α δ hA hB hK hα hδ hW cols coeff hcols hfree hcap hPoisson
  calc
    _ ≤ ((columnDyadicLength B + 1 : ℕ) : ℝ) * ((128 * A * Cw + K * C * b * F) * M) := hcur
    _ ≤ (D * b) * (((128 + C) * (Cw + K) * b * F) * M) :=
      mul_le_mul hd (mul_le_mul_of_nonneg_right hnorm hM) (by positivity) (by positivity)
    _ = _ := by
      have hb2 : b * b = B ^ ε := by
        dsimp only [b]
        rw [← Real.rpow_add (zero_lt_one.trans_le hB), add_halves]
      calc
        _ = D * (128 + C) * (Cw + K) * (b * b) * F * M := by ring
        _ = _ := by rw [hb2]

theorem disk_energy_le_weighted_double (A : ℝ) (hA : 1 ≤ A) (W : ℝ → ℝ)
    (hW : ∀ t, 0 ≤ W t) (hmajor : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 1 ≤ W t)
    (cols : Finset Id) (coeff : Id → ℂ) :
    energy (disk A) cols (fun _ => 1) coeff ≤
      energy (disk (2 * A)) cols (radialWeight W (2 * A)) coeff := by
  unfold energy
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hApos : 0 < 2 * A := by positivity
  have hdisk : disk A ⊆ disk (2 * A) := by
    intro z hz
    rw [disk, OAI.ConcretePrimeRowBridge.mem_rowNormDisk] at hz ⊢
    exact ⟨hz.1, hz.2.trans (Nat.floor_mono (by linarith only [hA0]))⟩
  calc
    _ ≤ ∑ z ∈ disk A, radialWeight W (2 * A) z * ‖∑ I ∈ cols, coeff I * idealRowHom z I‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro z hz
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      unfold radialWeight
      apply hmajor
      refine ⟨by positivity, (div_le_iff₀ hApos).2 ?_⟩
      rw [disk, OAI.ConcretePrimeRowBridge.mem_rowNormDisk] at hz
      have hnorm : ‖eisEmbedding z‖ ^ 2 ≤ A := by
        rw [eisEmbedding_norm_sq_eq_absNorm_span]
        exact (Nat.cast_le.mpr hz.2).trans (Nat.floor_le hA0)
      linarith only [hnorm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hdisk (fun z _ _ => mul_nonneg (hW _) (sq_nonneg _))

theorem poissonEnvelope_double_row_le {α δ A B : ℝ} (hα : 1 ≤ α)
    (hA : 1 ≤ A) (hB : 1 ≤ B) :
    poissonEnvelope α δ (2 * A) B ≤ (2 : ℝ) ^ (1 + δ) * poissonEnvelope α δ A B := by
  have hApos := zero_lt_one.trans_le hA
  have hBpos := zero_lt_one.trans_le hB
  have hA0 := hApos.le
  have hB0 := hBpos.le
  have hFirst : (2 * A) ^ (1 - α) ≤ A ^ (1 - α) :=
    Real.rpow_le_rpow_of_nonpos hApos (by linarith only [hA0]) (by linarith only [hα])
  have hSecond : (2 * A) ^ (5 / 6 : ℝ) ≤ 2 * A ^ (5 / 6 : ℝ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hA0]
    have htwo : (2 : ℝ) ^ (5 / 6 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (5 / 6 : ℝ) ≤ 1)
    exact mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hA0 _)
  have hSum : 2 * A + (2 * A) ^ (1 - α) * B ^ (2 * α - 1) +
      (2 * A) ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) ≤
      2 * (A + A ^ (1 - α) * B ^ (2 * α - 1) + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ)) := by
    have h₁ := mul_le_mul_of_nonneg_right hFirst (Real.rpow_nonneg hB0 (2 * α - 1))
    have h₂ := mul_le_mul_of_nonneg_right hSecond (Real.rpow_nonneg hB0 (1 / 3 : ℝ))
    nlinarith only [h₁, h₂, mul_nonneg (Real.rpow_nonneg hA0 (1 - α)) (Real.rpow_nonneg hB0 (2 * α - 1))]
  unfold poissonEnvelope
  rw [mul_assoc (2 : ℝ) A B, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hA0 hB0)]
  refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq ?_
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  ring

end

end GoldbachSexticLinkedScaleAssembly
