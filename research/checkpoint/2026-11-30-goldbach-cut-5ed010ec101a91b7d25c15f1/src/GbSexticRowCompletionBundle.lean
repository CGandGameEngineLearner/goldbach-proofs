import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import OAI.NumberTheory.DirichletL.QuadraticSieve.DivisorBlocks
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.MeanInequalities
import OAI.NumberTheory.DirichletL.Mellin.InverseContour
import OAI.NumberTheory.DirichletL.QuadraticSieve.DyadicColumns
import OAI.NumberTheory.DirichletL.Reciprocity.RamifiedSymbol
import OAI.NumberTheory.DirichletL.RowCompletion.SupportBounds
import OAI.NumberTheory.DirichletL.QuadraticSieve.UnrestrictedCharacters

namespace GoldbachSexticIdealPowerParts

open UniqueFactorizationMonoid
open scoped Classical

noncomputable section

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- An ideal is sixth-power-free when no normalized factor occurs six times. -/
def IsSixthPowerFree (I : Ideal R) : Prop :=
  I ≠ 0 ∧ ∀ P : Ideal R, (normalizedFactors I).count P < 6

private def partFactors (I : Ideal R) (f : ℕ → ℕ) (hf : f 0 = 0) : Multiset (Ideal R) :=
  ((factorization I).mapRange f hf).toMultiset

private theorem count_partFactors (I P : Ideal R) (f : ℕ → ℕ) (hf : f 0 = 0) :
    (partFactors I f hf).count P = f ((normalizedFactors I).count P) := by
  simp only [partFactors, Finsupp.count_toMultiset, Finsupp.mapRange_apply, factorization_eq_count]

private theorem partFactors_le (I : Ideal R) (f : ℕ → ℕ) (hf : f 0 = 0)
    (h : ∀ n, f n ≤ n) : partFactors I f hf ≤ normalizedFactors I :=
  Multiset.le_iff_count.mpr fun P => (count_partFactors I P f hf).le.trans (h _)

private theorem factors_prod_part (I : Ideal R) (f : ℕ → ℕ) (hf : f 0 = 0)
    (h : ∀ n, f n ≤ n) : normalizedFactors (partFactors I f hf).prod = partFactors I f hf :=
  normalizedFactors_prod_eq_self_of_subset (Multiset.subset_of_le (partFactors_le I f hf h))

private theorem prod_part_ne_zero (I : Ideal R) (f : ℕ → ℕ) (hf : f 0 = 0)
    (h : ∀ n, f n ≤ n) : (partFactors I f hf).prod ≠ 0 :=
  prod_ne_zero_of_subset_normalizedFactors (Multiset.subset_of_le (partFactors_le I f hf h))

def powerPart (I : Ideal R) : Ideal R :=
  (partFactors I (fun n => n / 6) (by decide)).prod

def freePart (I : Ideal R) : Ideal R :=
  (partFactors I (fun n => n % 6) (by decide)).prod

theorem powerPart_ne_zero (I : Ideal R) : powerPart I ≠ 0 :=
  prod_part_ne_zero I _ _ (fun _ => Nat.div_le_self _ _)

theorem freePart_ne_zero (I : Ideal R) : freePart I ≠ 0 :=
  prod_part_ne_zero I _ _ (fun _ => Nat.mod_le _ _)

theorem count_powerPart (I P : Ideal R) :
    (normalizedFactors (powerPart I)).count P = (normalizedFactors I).count P / 6 := by
  unfold powerPart
  rw [factors_prod_part _ _ _ (fun _ => Nat.div_le_self _ _), count_partFactors]

theorem count_freePart (I P : Ideal R) :
    (normalizedFactors (freePart I)).count P = (normalizedFactors I).count P % 6 := by
  unfold freePart
  rw [factors_prod_part _ _ _ (fun _ => Nat.mod_le _ _), count_partFactors]

theorem freePart_isSixthPowerFree (I : Ideal R) : IsSixthPowerFree (freePart I) := by
  refine ⟨freePart_ne_zero I, fun P => ?_⟩
  rw [count_freePart]
  exact Nat.mod_lt _ (by decide)

private theorem count_pow_mul {D F : Ideal R} (hD : D ≠ 0) (hF : F ≠ 0) (P : Ideal R) :
    (normalizedFactors (D ^ 6 * F)).count P =
      6 * (normalizedFactors D).count P + (normalizedFactors F).count P := by
  rw [normalizedFactors_mul (pow_ne_zero _ hD) hF, normalizedFactors_pow, Multiset.count_add]
  simp

private theorem ideal_eq_of_count {I J : Ideal R} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ P : Ideal R, (normalizedFactors I).count P = (normalizedFactors J).count P) : I = J := by
  rw [← Ideal.prod_normalizedFactors_eq_self hI, ← Ideal.prod_normalizedFactors_eq_self hJ,
    Multiset.ext' h]

theorem powerPart_pow_mul_freePart {I : Ideal R} (hI : I ≠ 0) : powerPart I ^ 6 * freePart I = I := by
  refine ideal_eq_of_count (mul_ne_zero (pow_ne_zero _ (powerPart_ne_zero I)) (freePart_ne_zero I))
    hI (fun P => ?_)
  rw [count_pow_mul (powerPart_ne_zero I) (freePart_ne_zero I), count_powerPart, count_freePart, add_comm]
  exact Nat.mod_add_div _ 6

theorem parts_eq_of_decomposition {I D F : Ideal R} (hI : I ≠ 0)
    (heq : D ^ 6 * F = I) (hF : IsSixthPowerFree F) :
    D = powerPart I ∧ F = freePart I := by
  have hD : D ≠ 0 := by
    intro hz
    apply hI
    simpa [hz] using heq.symm
  have hcount (P : Ideal R) : (normalizedFactors I).count P =
      6 * (normalizedFactors D).count P + (normalizedFactors F).count P := by
    rw [← heq, count_pow_mul hD hF.1]
  constructor
  · refine ideal_eq_of_count hD (powerPart_ne_zero I) (fun P => ?_)
    rw [count_powerPart, hcount P]
    have hP := hF.2 P
    omega
  · refine ideal_eq_of_count hF.1 (freePart_ne_zero I) (fun P => ?_)
    rw [count_freePart, hcount P]
    have hP := hF.2 P
    omega

theorem existsUnique_decomposition {I : Ideal R} (hI : I ≠ 0) :
    ∃! p : Ideal R × Ideal R, p.1 ^ 6 * p.2 = I ∧ IsSixthPowerFree p.2 := by
  refine ⟨(powerPart I, freePart I), ⟨powerPart_pow_mul_freePart hI, freePart_isSixthPowerFree I⟩, ?_⟩
  intro p hp
  exact Prod.ext (parts_eq_of_decomposition hI hp.1 hp.2).1
    (parts_eq_of_decomposition hI hp.1 hp.2).2

end Dedekind

open OAI.CanonicalQuadraticSieve

local notation "Eis" => OAI.ActualEisensteinCubic.O

theorem powerPart_supported {I : Ideal Eis} (hI : Supported I) : Supported (powerPart I) := by
  refine ⟨powerPart_ne_zero I, fun P hP => hI.2 P ?_⟩
  unfold powerPart at hP
  rw [factors_prod_part _ _ _ (fun _ => Nat.div_le_self _ _)] at hP
  exact Multiset.mem_of_le (partFactors_le I _ _ (fun _ => Nat.div_le_self _ _)) hP

theorem freePart_supported {I : Ideal Eis} (hI : Supported I) : Supported (freePart I) := by
  refine ⟨freePart_ne_zero I, fun P hP => hI.2 P ?_⟩
  unfold freePart at hP
  rw [factors_prod_part _ _ _ (fun _ => Nat.mod_le _ _)] at hP
  exact Multiset.mem_of_le (partFactors_le I _ _ (fun _ => Nat.mod_le _ _)) hP

theorem absNorm_powerPart_pow_mul_freePart {I : Ideal Eis} (hI : I ≠ 0) :
    Ideal.absNorm (powerPart I) ^ 6 * Ideal.absNorm (freePart I) = Ideal.absNorm I := by
  simpa only [map_mul, map_pow] using congrArg Ideal.absNorm (powerPart_pow_mul_freePart hI)

theorem absNorm_powerPart_pow_le {I : Ideal Eis} (hI : I ≠ 0) :
    Ideal.absNorm (powerPart I) ^ 6 ≤ Ideal.absNorm I := by
  have hF : 1 ≤ Ideal.absNorm (freePart I) := Nat.one_le_iff_ne_zero.mpr fun h =>
    freePart_ne_zero I (Ideal.absNorm_eq_zero_iff.mp h)
  calc
    _ = Ideal.absNorm (powerPart I) ^ 6 * 1 := by rw [mul_one]
    _ ≤ Ideal.absNorm (powerPart I) ^ 6 * Ideal.absNorm (freePart I) := Nat.mul_le_mul_left _ hF
    _ = _ := absNorm_powerPart_pow_mul_freePart hI

open OAI.CompletedGauss in
theorem exists_unit_mul_powerPart_freePart (z : Eis) (hz : Supported (Ideal.span {z})) :
    ∃ u : Eisˣ, z = u.val * primaryGenerator (powerPart (Ideal.span {z})) ^ 6 *
      primaryGenerator (freePart (Ideal.span {z})) := by
  let I : Ideal Eis := Ideal.span {z}
  let D := powerPart I
  let F := freePart I
  have hD := powerPart_supported hz
  have hF := freePart_supported hz
  have hGenD : primaryGenerator D ≠ 0 :=
    OAI.PrimaryIdealUnitReindex.primaryGenerator_ne_zero_of_good_factors _ hD.1
      (fun P hP => (hD.2 P hP).1)
  have hGenF : primaryGenerator F ≠ 0 :=
    OAI.PrimaryIdealUnitReindex.primaryGenerator_ne_zero_of_good_factors _ hF.1
      (fun P hP => (hF.2 P hP).1)
  have hspan : Ideal.span {primaryGenerator D ^ 6 * primaryGenerator F} = Ideal.span {z} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
      (primaryGenerator_spec D hGenD).1, (primaryGenerator_spec F hGenF).1]
    exact powerPart_pow_mul_freePart hz.1
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  exact ⟨u, hu.symm.trans (by ac_rfl)⟩

end

end GoldbachSexticIdealPowerParts


namespace GoldbachSexticSixthPowerCompletion

open scoped BigOperators

/-- Place the actual rows in their unit, power part, and free part fibres. -/
theorem energy_le_sum_fibres {R U D F J : Type*}
    (rows : Finset R) (units : Finset U) (powers : Finset D) (freeRows : D → Finset F)
    (cols : Finset J) (decompose : R → U × (Σ _ : D, F))
    (hinj : Set.InjOn decompose ↑rows)
    (hmem : ∀ z ∈ rows, (decompose z).1 ∈ units ∧
      (decompose z).2.1 ∈ powers ∧ (decompose z).2.2 ∈ freeRows (decompose z).2.1)
    (entry : R → J → ℂ) (freeEntry : F → J → ℂ) (phase : U → D → J → ℂ)
    (hentry : ∀ z ∈ rows, ∀ j ∈ cols,
      entry z j = freeEntry (decompose z).2.2 j * phase (decompose z).1 (decompose z).2.1 j)
    (coeff : J → ℂ) :
    (∑ z ∈ rows, ‖∑ j ∈ cols, entry z j * coeff j‖ ^ 2) ≤
      ∑ u ∈ units, ∑ d ∈ powers, ∑ a ∈ freeRows d,
        ‖∑ j ∈ cols, freeEntry a j * (phase u d j * coeff j)‖ ^ 2 := by
  classical
  let energy : U × (Σ _ : D, F) → ℝ := fun p =>
    ‖∑ j ∈ cols, freeEntry p.2.2 j * (phase p.1 p.2.1 j * coeff j)‖ ^ 2
  have himage : rows.image decompose ⊆ units ×ˢ powers.sigma freeRows := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hu, hd, ha⟩ := hmem z hz
    exact Finset.mem_product.mpr ⟨hu, Finset.mem_sigma.mpr ⟨hd, ha⟩⟩
  calc
    _ = ∑ z ∈ rows, energy (decompose z) := by
      apply Finset.sum_congr rfl
      intro z hz
      dsimp only [energy]
      rw [show (∑ j ∈ cols, entry z j * coeff j) =
          ∑ j ∈ cols, freeEntry (decompose z).2.2 j *
            (phase (decompose z).1 (decompose z).2.1 j * coeff j) by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hentry z hz j hj, mul_assoc]]
    _ = ∑ p ∈ rows.image decompose, energy p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ units ×ˢ powers.sigma freeRows, energy p :=
      Finset.sum_le_sum_of_subset_of_nonneg himage fun p _ _ => sq_nonneg _
    _ = _ := by rw [Finset.sum_product]; simp only [Finset.sum_sigma, energy]

/-- Contract the coefficients in each fibre and add the row operator bounds. -/
theorem energy_le_card_mul_sum {R U D F J : Type*}
    (rows : Finset R) (units : Finset U) (powers : Finset D) (freeRows : D → Finset F)
    (cols : Finset J) (decompose : R → U × (Σ _ : D, F))
    (hinj : Set.InjOn decompose ↑rows)
    (hmem : ∀ z ∈ rows, (decompose z).1 ∈ units ∧
      (decompose z).2.1 ∈ powers ∧ (decompose z).2.2 ∈ freeRows (decompose z).2.1)
    (entry : R → J → ℂ) (freeEntry : F → J → ℂ) (phase : U → D → J → ℂ)
    (hentry : ∀ z ∈ rows, ∀ j ∈ cols,
      entry z j = freeEntry (decompose z).2.2 j * phase (decompose z).1 (decompose z).2.1 j)
    (hphase : ∀ u ∈ units, ∀ d ∈ powers, ∀ j ∈ cols, ‖phase u d j‖ ≤ 1)
    (bound : D → ℝ) (hbound : ∀ d ∈ powers, 0 ≤ bound d)
    (hoperator : ∀ d ∈ powers, ∀ c : J → ℂ,
      (∑ a ∈ freeRows d, ‖∑ j ∈ cols, freeEntry a j * c j‖ ^ 2) ≤
        bound d * ∑ j ∈ cols, ‖c j‖ ^ 2)
    (coeff : J → ℂ) :
    (∑ z ∈ rows, ‖∑ j ∈ cols, entry z j * coeff j‖ ^ 2) ≤
      (units.card : ℝ) * (∑ d ∈ powers, bound d) * ∑ j ∈ cols, ‖coeff j‖ ^ 2 := by
  apply (energy_le_sum_fibres rows units powers freeRows cols decompose hinj hmem
    entry freeEntry phase hentry coeff).trans
  calc
    _ ≤ ∑ u ∈ units, ∑ d ∈ powers, bound d * ∑ j ∈ cols, ‖coeff j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro d hd
      refine (hoperator d hd (fun j => phase u d j * coeff j)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (hbound d hd)
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (hphase u hu d hd j hj)) _
    _ = _ := by simp [Finset.sum_mul, mul_assoc]

/-- For a multiplicative row decomposition, the free part has cap `K / N(d)^6`. -/
theorem monoid_energy_le_card_mul_sum {R U D F J : Type*} [Monoid R]
    (rows : Finset R) (units : Finset U) (powers : Finset D) (freeRows : Finset F)
    (cols : Finset J) (decompose : R → U × (Σ _ : D, F))
    (unitGen : U → R) (powerGen : D → R) (freeGen : F → R)
    (hdecomp : ∀ z ∈ rows,
      z = unitGen (decompose z).1 * (powerGen (decompose z).2.1) ^ 6 * freeGen (decompose z).2.2)
    (hmem : ∀ z ∈ rows, (decompose z).1 ∈ units ∧
      (decompose z).2.1 ∈ powers ∧ (decompose z).2.2 ∈ freeRows)
    (size : R →* ℝ) (K : ℝ) (hcap : ∀ z ∈ rows, size z ≤ K)
    (hunitSize : ∀ u ∈ units, size (unitGen u) = 1)
    (hpowerSize : ∀ d ∈ powers, 0 < size (powerGen d))
    (χ : J → R →* ℂ)
    (hunit : ∀ u ∈ units, ∀ j ∈ cols, ‖χ j (unitGen u)‖ ≤ 1)
    (hpower : ∀ d ∈ powers, ∀ j ∈ cols, ‖χ j (powerGen d)‖ ≤ 1)
    (bound : ℝ → ℝ) (hbound : ∀ d ∈ powers, 0 ≤ bound (K / size (powerGen d) ^ 6))
    (hoperator : ∀ d ∈ powers, ∀ c : J → ℂ,
      (∑ a ∈ freeRows.filter (fun a => size (freeGen a) ≤ K / size (powerGen d) ^ 6),
        ‖∑ j ∈ cols, χ j (freeGen a) * c j‖ ^ 2) ≤
        bound (K / size (powerGen d) ^ 6) * ∑ j ∈ cols, ‖c j‖ ^ 2)
    (coeff : J → ℂ) :
    (∑ z ∈ rows, ‖∑ j ∈ cols, χ j z * coeff j‖ ^ 2) ≤
      (units.card : ℝ) * (∑ d ∈ powers, bound (K / size (powerGen d) ^ 6)) *
        ∑ j ∈ cols, ‖coeff j‖ ^ 2 := by
  classical
  refine energy_le_card_mul_sum rows units powers
    (fun d => freeRows.filter (fun a => size (freeGen a) ≤ K / size (powerGen d) ^ 6))
    cols decompose ?_ ?_ (fun z j => χ j z) (fun a j => χ j (freeGen a))
    (fun u d j => χ j (unitGen u) * (χ j (powerGen d)) ^ 6) ?_ ?_
    (fun d => bound (K / size (powerGen d) ^ 6)) hbound hoperator coeff
  · intro z hz w hw heq
    rw [hdecomp z hz, hdecomp w hw, heq]
  · intro z hz
    obtain ⟨hu, hd, ha⟩ := hmem z hz
    refine ⟨hu, hd, Finset.mem_filter.mpr ⟨ha, ?_⟩⟩
    apply (le_div_iff₀ (pow_pos (hpowerSize _ hd) 6)).mpr
    have h := hcap z hz
    rw [hdecomp z hz, map_mul, map_mul, map_pow, hunitSize _ hu, one_mul] at h
    exact (mul_comm _ _).le.trans h
  · intro z hz j _
    calc
      χ j z = χ j (unitGen (decompose z).1) * (χ j (powerGen (decompose z).2.1)) ^ 6 *
          χ j (freeGen (decompose z).2.2) := by
        simpa only [map_mul, map_pow] using congrArg (χ j) (hdecomp z hz)
      _ = _ := mul_comm _ _
  · intro u hu d hd j hj
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hunit u hu j hj)).trans
      (pow_le_one₀ (norm_nonneg _) (hpower d hd j hj))

end GoldbachSexticSixthPowerCompletion


namespace GoldbachSexticEisensteinCompletion

open GoldbachSexticIdealPowerParts
open OAI.CanonicalQuadraticSieve (Supported fullRange mem_fullRange)
open OAI.CompletedGauss (primaryGenerator primaryGenerator_spec)
open OAI.ConcretePrimeRowBridge (rowNormDisk mem_rowNormDisk)
open scoped BigOperators Classical

noncomputable section

local notation "Eis" => OAI.ActualEisensteinCubic.O
local notation "Id" => Ideal Eis

def supportedDisk (K : ℝ) : Finset Eis :=
  (rowNormDisk ⌊K⌋₊).filter fun z => Supported (Ideal.span {z} : Id)

def freeRange (K : ℝ) : Finset Id := (fullRange K).filter IsSixthPowerFree

def powerRange (K : ℝ) : Finset Id :=
  (fullRange K).filter fun D => (Ideal.absNorm D : ℝ) ^ 6 ≤ K

def spanNorm : Eis →* ℝ where
  toFun z := (Ideal.absNorm (Ideal.span {z} : Id) : ℝ)
  map_one' := by simp
  map_mul' a b := by rw [← Ideal.span_singleton_mul_span_singleton, map_mul, Nat.cast_mul]

private theorem norm_ge_one {I : Id} (hI : I ≠ 0) : (1 : ℝ) ≤ Ideal.absNorm I := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

private theorem primary_size {I : Id} (hI : Supported I) :
    spanNorm (primaryGenerator I) = (Ideal.absNorm I : ℝ) := by
  have h := OAI.PrimaryIdealUnitReindex.primaryGenerator_ne_zero_of_good_factors I hI.1
    (fun P hP => (hI.2 P hP).1)
  change (Ideal.absNorm (Ideal.span {primaryGenerator I} : Id) : ℝ) = Ideal.absNorm I
  rw [(primaryGenerator_spec I h).1]

private theorem powerNorm_pow_le {K : ℝ} {D : Id} (hD : D ∈ powerRange K) :
    (Ideal.absNorm D : ℝ) ^ 6 ≤ K := (Finset.mem_filter.mp hD).2

private theorem power_supported {K : ℝ} {D : Id} (hD : D ∈ powerRange K) :
    Supported D := (mem_fullRange.mp (Finset.mem_filter.mp hD).1).1

private theorem one_le_fibre_scale {K : ℝ} {D : Id} (hD : D ∈ powerRange K) :
    1 ≤ K / (Ideal.absNorm D : ℝ) ^ 6 := by
  apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le (norm_ge_one (power_supported hD).1)) 6)).2
  simpa only [one_mul] using powerNorm_pow_le hD

/-- Complete the supported lattice rows using the free-ideal estimate on each sixth-power fibre. -/
theorem supportedDisk_energy_le {J : Type*} (cols : Finset J) (χ : J → Eis →* ℂ)
    (hχ : ∀ j ∈ cols, ∀ z : Eis, ‖χ j z‖ ≤ 1) (K : ℝ) (hK : 1 ≤ K)
    (bound : ℝ → ℝ) (hbound : ∀ X : ℝ, 1 ≤ X → 0 ≤ bound X)
    (hfree : ∀ X : ℝ, 1 ≤ X → ∀ c : J → ℂ,
      (∑ I ∈ freeRange X, ‖∑ j ∈ cols, χ j (primaryGenerator I) * c j‖ ^ 2) ≤
        bound X * ∑ j ∈ cols, ‖c j‖ ^ 2)
    (coeff : J → ℂ) :
    (∑ z ∈ supportedDisk K, ‖∑ j ∈ cols, χ j z * coeff j‖ ^ 2) ≤
      6 * (∑ D ∈ powerRange K, bound (K / (Ideal.absNorm D : ℝ) ^ 6)) *
        ∑ j ∈ cols, ‖coeff j‖ ^ 2 := by
  let : Finite Eisˣ := OAI.PrimaryIdealUnitReindex.finite_units
  let : Fintype Eisˣ := Fintype.ofFinite _
  let units : Finset Eisˣ := Finset.univ
  let liftUnit (z : Eis) : Eisˣ :=
    if hz : Supported (Ideal.span {z} : Id) then (exists_unit_mul_powerPart_freePart z hz).choose else 1
  let decompose (z : Eis) : Eisˣ × (Σ _ : Id, Id) :=
    (liftUnit z, ⟨powerPart (Ideal.span {z} : Id), freePart (Ideal.span {z} : Id)⟩)
  have hSize (z : Eis) (hz : z ∈ supportedDisk K) : spanNorm z ≤ K := by
    change (Ideal.absNorm (Ideal.span {z} : Id) : ℝ) ≤ K
    have h := (mem_rowNormDisk.mp (Finset.mem_filter.mp hz).1).2
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (zero_le_one.trans hK))
  have hdecomp (z : Eis) (hz : z ∈ supportedDisk K) :
      z = (decompose z).1.val * primaryGenerator (decompose z).2.1 ^ 6 *
        primaryGenerator (decompose z).2.2 := by
    have hs := (Finset.mem_filter.mp hz).2
    simpa only [decompose, liftUnit, dite_eq_left hs] using
      (exists_unit_mul_powerPart_freePart z hs).choose_spec
  have hmem (z : Eis) (hz : z ∈ supportedDisk K) : (decompose z).1 ∈ units ∧
      (decompose z).2.1 ∈ powerRange K ∧ (decompose z).2.2 ∈ freeRange K := by
    let I : Id := Ideal.span {z}
    let D := powerPart I
    let F := freePart I
    have hs := (Finset.mem_filter.mp hz).2
    have hp : (Ideal.absNorm D : ℝ) ^ 6 ≤ (Ideal.absNorm I : ℝ) := by
      exact_mod_cast absNorm_powerPart_pow_le hs.1
    have hf : (Ideal.absNorm D : ℝ) ^ 6 * (Ideal.absNorm F : ℝ) = (Ideal.absNorm I : ℝ) := by
      exact_mod_cast absNorm_powerPart_pow_mul_freePart hs.1
    have hpOne : (1 : ℝ) ≤ (Ideal.absNorm D : ℝ) ^ 6 := one_le_pow₀ (norm_ge_one (powerPart_ne_zero I))
    have hpNorm : (Ideal.absNorm D : ℝ) ≤ (Ideal.absNorm D : ℝ) ^ 6 := by
      simpa only [pow_one] using pow_le_pow_right₀ (norm_ge_one (powerPart_ne_zero I)) (by decide : 1 ≤ 6)
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨mem_fullRange.mpr ⟨powerPart_supported hs,
        hpNorm.trans (hp.trans (hSize z hz))⟩, hp.trans (hSize z hz)⟩
    · exact Finset.mem_filter.mpr ⟨mem_fullRange.mpr ⟨freePart_supported hs,
        (le_mul_of_one_le_left (Nat.cast_nonneg _) hpOne).trans (hf.le.trans (hSize z hz))⟩,
        freePart_isSixthPowerFree I⟩
  have hU (u : Eisˣ) (_ : u ∈ units) : spanNorm (u : Eis) = 1 := by
    change (Ideal.absNorm (Ideal.span {(u : Eis)} : Id) : ℝ) = 1
    rw [Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.absNorm_top, Nat.cast_one]
  have hPower (D : Id) (hD : D ∈ powerRange K) : 0 < spanNorm (primaryGenerator D) := by
    rw [primary_size (power_supported hD)]
    exact zero_lt_one.trans_le (norm_ge_one (power_supported hD).1)
  have hBound (D : Id) (hD : D ∈ powerRange K) :
      0 ≤ bound (K / spanNorm (primaryGenerator D) ^ 6) := by
    rw [primary_size (power_supported hD)]
    exact hbound _ (one_le_fibre_scale hD)
  have hOp (D : Id) (hD : D ∈ powerRange K) (c : J → ℂ) :
      (∑ a ∈ (freeRange K).filter (fun a => spanNorm (primaryGenerator a) ≤
        K / spanNorm (primaryGenerator D) ^ 6), ‖∑ j ∈ cols, χ j (primaryGenerator a) * c j‖ ^ 2) ≤
          bound (K / spanNorm (primaryGenerator D) ^ 6) * ∑ j ∈ cols, ‖c j‖ ^ 2 := by
    rw [primary_size (power_supported hD)]
    apply le_trans _ (hfree _ (one_le_fibre_scale hD) c)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro a ha
    obtain ⟨ha, hsize⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha, haf⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨mem_fullRange.mpr ⟨(mem_fullRange.mp ha).1,
      (primary_size (mem_fullRange.mp ha).1).symm.le.trans hsize⟩, haf⟩
  have hmain := GoldbachSexticSixthPowerCompletion.monoid_energy_le_card_mul_sum
    (supportedDisk K) units (powerRange K) (freeRange K) cols decompose
    (fun u : Eisˣ => (u : Eis)) primaryGenerator primaryGenerator hdecomp hmem
    spanNorm K hSize hU hPower χ (fun u _ j hj => hχ j hj u.val)
    (fun D _ j hj => hχ j hj (primaryGenerator D)) bound hBound hOp coeff
  have hcard : units.card = 6 := by
    rw [show units = Finset.univ from rfl, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact OAI.PrimaryIdealUnitReindex.card_units_eq_six
  rw [hcard, Nat.cast_ofNat] at hmain
  refine hmain.trans_eq ?_
  congr 2
  apply Finset.sum_congr rfl
  intro D hD
  rw [primary_size (power_supported hD)]

private theorem power_card_le {K : ℝ} (hK : 1 ≤ K) :
    ((powerRange K).card : ℝ) ≤ 128 * K ^ (1 / 6 : ℝ) := by
  apply OAI.DescentFiberCost.finite_ideal_count_real _ _ (Real.one_le_rpow hK (by norm_num))
  · exact fun D hD => (power_supported hD).1
  · intro D hD
    have h := (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg (Ideal.absNorm D))
      (zero_le_one.trans hK) (by norm_num : (0 : ℝ) < 6)).2
      (by simpa only [Real.rpow_ofNat] using powerNorm_pow_le hD)
    simpa only [one_div] using h

private def reciprocalSquareMass : ℝ := ∑' I : Id, ‖OAI.CubicEisenstein.fullIdealWeight 2 I‖

private theorem reciprocalSquareMass_nonneg : 0 ≤ reciprocalSquareMass :=
  tsum_nonneg fun _ => norm_nonneg _

private theorem reciprocalSquare_sum_le (powers : Finset Id) (h : ∀ I ∈ powers, I ≠ 0) :
    (∑ I ∈ powers, (Ideal.absNorm I : ℝ) ^ (-2 : ℝ)) ≤ reciprocalSquareMass := by
  have hs := OAI.CubicEisenstein.fullIdealWeight_summable_norm 2 (by norm_num)
  refine le_trans ?_ (hs.sum_le_tsum powers (fun _ _ => norm_nonneg _))
  apply Finset.sum_le_sum
  intro I hI
  rw [OAI.CubicEisenstein.fullIdealWeight, ite_eq_right (h I hI)]
  have hn := zero_lt_one.trans_le (norm_ge_one (h I hI))
  change (Ideal.absNorm I : ℝ) ^ (-2 : ℝ) ≤ ‖((Ideal.absNorm I : ℕ) : ℂ) ^ (-2 : ℂ)‖
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn]
  norm_num

private theorem fibre_scale_power_sum_le {K p : ℝ} (hK : 1 ≤ K) (hp : 1 / 3 ≤ p) :
    (∑ D ∈ powerRange K, (K / (Ideal.absNorm D : ℝ) ^ 6) ^ p) ≤
      reciprocalSquareMass * K ^ p := by
  have hK0 := zero_le_one.trans hK
  have hpp : 0 ≤ K ^ p := Real.rpow_nonneg hK0 _
  calc
    _ ≤ ∑ D ∈ powerRange K, (Ideal.absNorm D : ℝ) ^ (-2 : ℝ) * K ^ p := by
      refine Finset.sum_le_sum fun D hD => ?_
      have hN := norm_ge_one (power_supported hD).1
      have hN0 := zero_le_one.trans hN
      have hnorm : ((Ideal.absNorm D : ℝ) ^ 6) ^ p =
          (Ideal.absNorm D : ℝ) ^ ((6 : ℝ) * p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
        norm_num
      rw [Real.div_rpow hK0 (pow_nonneg hN0 _), hnorm, div_eq_mul_inv, ← Real.rpow_neg hN0,
        mul_comm (K ^ p)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hp])) hpp
    _ = (∑ D ∈ powerRange K, (Ideal.absNorm D : ℝ) ^ (-2 : ℝ)) * K ^ p := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (reciprocalSquare_sum_le _ (fun D hD => (power_supported hD).1)) hpp

private theorem mixed_le {K L α p q : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hp : p ≤ α * (1 - q) + q / 6) :
    K ^ p * L ^ q ≤ K ^ α + K ^ (1 / 6 : ℝ) * L := by
  have hK0 := zero_le_one.trans hK
  have hL0 := zero_le_one.trans hL
  have hαpos : 0 ≤ K ^ α := Real.rpow_nonneg hK0 _
  have hLpos : 0 ≤ K ^ (1 / 6 : ℝ) * L := mul_nonneg (Real.rpow_nonneg hK0 _) hL0
  calc
    _ ≤ K ^ (α * (1 - q) + q / 6) * L ^ q :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK hp) (Real.rpow_nonneg hL0 _)
    _ = (K ^ α) ^ (1 - q) * (K ^ (1 / 6 : ℝ) * L) ^ q := by
      rw [Real.mul_rpow (Real.rpow_nonneg hK0 _) hL0, ← Real.rpow_mul hK0,
        ← Real.rpow_mul hK0, ← mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hK)]
      congr 1
      ring_nf
    _ ≤ (1 - q) * K ^ α + q * (K ^ (1 / 6 : ℝ) * L) :=
      Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hq1) hq hαpos hLpos (by ring)
    _ ≤ _ := add_le_add (mul_le_of_le_one_left hαpos (by linarith only [hq]))
      (mul_le_of_le_one_left hLpos hq1)

private def transposedEnvelope (α X L : ℝ) : ℝ :=
  X ^ α + L + X ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) + X ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ)

private theorem transposedEnvelope_nonneg (α : ℝ) {X L : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ L) :
    0 ≤ transposedEnvelope α X L := by unfold transposedEnvelope; positivity

private theorem summed_envelope_le {α K L : ℝ} (hα : 7 / 6 ≤ α) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    (∑ D ∈ powerRange K, transposedEnvelope α (K / (Ideal.absNorm D : ℝ) ^ 6) L) ≤
      (3 * reciprocalSquareMass + 128) * (K ^ α + K ^ (1 / 6 : ℝ) * L) := by
  have hpot := fibre_scale_power_sum_le hK (by linarith only [hα] : 1 / 3 ≤ α)
  have hcard := mul_le_mul_of_nonneg_right (power_card_le hK) (zero_le_one.trans hL)
  have hA := mul_le_mul_of_nonneg_right (fibre_scale_power_sum_le hK (by norm_num : (1 : ℝ) / 3 ≤ 5 / 6))
    (Real.rpow_nonneg (zero_le_one.trans hL) (1 / 3 : ℝ))
  have hB := mul_le_mul_of_nonneg_right (fibre_scale_power_sum_le hK (le_rfl : (1 : ℝ) / 3 ≤ 1 / 3))
    (Real.rpow_nonneg (zero_le_one.trans hL) (5 / 6 : ℝ))
  have hmixA := mixed_le hK hL (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    (by linarith only [hα] : (5 : ℝ) / 6 ≤ α * (1 - 1 / 3) + (1 / 3) / 6)
  have hmixB := mixed_le hK hL (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num)
    (by linarith only [hα] : (1 : ℝ) / 3 ≤ α * (1 - 5 / 6) + (5 / 6) / 6)
  simp only [transposedEnvelope, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    nsmul_eq_mul]
  nlinarith only [hpot, hcard, hA, hB,
    mul_le_mul_of_nonneg_left hmixA reciprocalSquareMass_nonneg,
    mul_le_mul_of_nonneg_left hmixB reciprocalSquareMass_nonneg,
    mul_nonneg reciprocalSquareMass_nonneg (mul_nonneg
      (Real.rpow_nonneg (zero_le_one.trans hK) (1 / 6 : ℝ)) (zero_le_one.trans hL)),
    Real.rpow_nonneg (zero_le_one.trans hK) α]

/-- The transposed free-row bound implies the completed `K^α + K^(1/6) L` bound. -/
theorem supportedDisk_energy_le_of_transposed {α ε : ℝ} (hα : 7 / 6 ≤ α) (hε : 0 ≤ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J : Type*} (cols : Finset J) (χ : J → Eis →* ℂ)
      (_hχ : ∀ j ∈ cols, ∀ z : Eis, ‖χ j z‖ ≤ 1) (K L U : ℝ)
      (_hK : 1 ≤ K) (_hL : 1 ≤ L) (_hU : 0 ≤ U)
      (_hfree : ∀ X : ℝ, 1 ≤ X → ∀ c : J → ℂ,
        (∑ I ∈ freeRange X, ‖∑ j ∈ cols, χ j (primaryGenerator I) * c j‖ ^ 2) ≤
          U * (X * L) ^ ε * (X ^ α + L + X ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) +
            X ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ)) * ∑ j ∈ cols, ‖c j‖ ^ 2)
      (coeff : J → ℂ),
        (∑ z ∈ supportedDisk K, ‖∑ j ∈ cols, χ j z * coeff j‖ ^ 2) ≤
          C * U * (K * L) ^ ε * (K ^ α + K ^ (1 / 6 : ℝ) * L) * ∑ j ∈ cols, ‖coeff j‖ ^ 2 := by
  refine ⟨6 * (3 * reciprocalSquareMass + 128), ?_, ?_⟩
  · have := reciprocalSquareMass_nonneg
    positivity
  intro J cols χ hχ K L U hK hL hU hfree coeff
  let bound (X : ℝ) := U * (X * L) ^ ε * transposedEnvelope α X L
  have hbound (X : ℝ) (hX : 1 ≤ X) : 0 ≤ bound X :=
    mul_nonneg (mul_nonneg hU (by positivity)) (transposedEnvelope_nonneg _ hX hL)
  have hsum : (∑ D ∈ powerRange K, bound (K / (Ideal.absNorm D : ℝ) ^ 6)) ≤
      U * (K * L) ^ ε * ((3 * reciprocalSquareMass + 128) * (K ^ α + K ^ (1 / 6 : ℝ) * L)) := by
    have hUL : 0 ≤ U * (K * L) ^ ε := by positivity
    calc
      _ ≤ ∑ D ∈ powerRange K, U * (K * L) ^ ε *
          transposedEnvelope α (K / (Ideal.absNorm D : ℝ) ^ 6) L := by
        apply Finset.sum_le_sum
        intro D hD
        let X := K / (Ideal.absNorm D : ℝ) ^ 6
        have hX : 1 ≤ X := one_le_fibre_scale hD
        have hXK : X ≤ K := div_le_self (zero_le_one.trans hK)
          (one_le_pow₀ (norm_ge_one (power_supported hD).1))
        have hpow : (X * L) ^ ε ≤ (K * L) ^ ε :=
          Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hXK (by positivity)) hε
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hU)
          (transposedEnvelope_nonneg _ hX hL)
      _ = U * (K * L) ^ ε * ∑ D ∈ powerRange K,
          transposedEnvelope α (K / (Ideal.absNorm D : ℝ) ^ 6) L := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (summed_envelope_le hα hK hL) hUL
  have hmain := supportedDisk_energy_le cols χ hχ K hK bound hbound hfree coeff
  refine hmain.trans ?_
  calc
    _ ≤ 6 * (U * (K * L) ^ ε * ((3 * reciprocalSquareMass + 128) *
        (K ^ α + K ^ (1 / 6 : ℝ) * L))) * ∑ j ∈ cols, ‖coeff j‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num))
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    _ = _ := by ring

end

end GoldbachSexticEisensteinCompletion


namespace GoldbachSexticBadRowCompletion

open OAI.ActualEisensteinCubic (lambda)
open OAI.CanonicalQuadraticSieve
open OAI.CompletedGauss (primaryGenerator primaryGenerator_spec)
open OAI.ConcretePrimeRowBridge (rowNormDisk mem_rowNormDisk)
open UniqueFactorizationMonoid
open scoped Classical

noncomputable section

local notation "Eis" => OAI.ActualEisensteinCubic.O
local notation "Id" => Ideal Eis
local notation "Pλ" => (Ideal.span (Set.singleton lambda) : Id)
local notation "P₂" => (Ideal.span (Set.singleton (2 : Eis)) : Id)

def badFactor (a b : ℕ) : Eis := lambda ^ a * (2 : Eis) ^ b

def goodPart (I : Id) : Id := ((normalizedFactors I).filter fun P => P ∉ fixedBadPrimes).prod

private theorem lambda_ideal_ne_two : Pλ ≠ P₂ := by
  intro h
  have hc := fixedBadPrimes_card
  change ({Pλ, P₂} : Finset Id).card = 2 at hc
  rw [h] at hc
  simp at hc

private theorem badFactor_ne_zero (a b : ℕ) : badFactor a b ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ OAI.PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero)
    (pow_ne_zero _ (by norm_num))

theorem goodPart_supported (I : Id) : Supported (goodPart I) := by
  dsimp only [goodPart]
  have hsub := Multiset.filter_subset (fun P => P ∉ fixedBadPrimes) (normalizedFactors I)
  refine ⟨prod_ne_zero_of_subset_normalizedFactors hsub, ?_⟩
  rw [normalizedFactors_prod_eq_self_of_subset hsub]
  intro P hP
  have hp := prime_of_normalized_factor P (hsub hP)
  let : P.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  exact (prime_good_iff_not_bad P).2 (Multiset.mem_filter.mp hP).2

private theorem factorization_bad_good {I : Id} (hI : I ≠ 0) :
    Pλ ^ (normalizedFactors I).count Pλ * P₂ ^ (normalizedFactors I).count P₂ * goodPart I = I := by
  let s := normalizedFactors I
  have hbad : (s.filter fun P => P ∈ fixedBadPrimes) =
      Multiset.replicate (s.count Pλ) Pλ + Multiset.replicate (s.count P₂) P₂ := by
    apply Multiset.ext'
    intro P
    have hmem : P ∈ fixedBadPrimes ↔ P = Pλ ∨ P = P₂ := by
      change P ∈ ({Pλ, P₂} : Finset Id) ↔ _
      simp
    by_cases hl : P = Pλ
    · subst P
      simp [Multiset.count_filter_of_pos (hmem.mpr (Or.inl rfl)), Multiset.count_replicate,
        Ne.symm lambda_ideal_ne_two]
    by_cases h2 : P = P₂
    · subst P
      simp [Multiset.count_filter_of_pos (hmem.mpr (Or.inr rfl)), Multiset.count_replicate,
        lambda_ideal_ne_two]
    simp [Multiset.count_filter_of_neg (fun hp => (hmem.mp hp).elim hl h2), Multiset.count_replicate,
      Ne.symm hl, Ne.symm h2]
  have hprod := congrArg Multiset.prod (Multiset.filter_add_not (fun P => P ∈ fixedBadPrimes) s)
  rw [hbad, Multiset.prod_add, Multiset.prod_add, Multiset.prod_replicate,
    Multiset.prod_replicate] at hprod
  exact hprod.trans (Ideal.prod_normalizedFactors_eq_self hI)

theorem exists_badFactor_mul_supported {z : Eis} (hz : z ≠ 0) :
    ∃ w : Eis, Supported (Ideal.span {w} : Id) ∧
      z = badFactor ((normalizedFactors (Ideal.span {z} : Id)).count Pλ)
        ((normalizedFactors (Ideal.span {z} : Id)).count P₂) * w := by
  let I : Id := Ideal.span {z}
  let G := goodPart I
  let a := (normalizedFactors I).count Pλ
  let b := (normalizedFactors I).count P₂
  have hG := goodPart_supported I
  have hg := OAI.PrimaryIdealUnitReindex.primaryGenerator_ne_zero_of_good_factors _ hG.1
    (fun P hP => (hG.2 P hP).1)
  have hspan : Ideal.span {badFactor a b * primaryGenerator G} = Ideal.span {z} := by
    rw [← Ideal.span_singleton_mul_span_singleton, (primaryGenerator_spec G hg).1,
      badFactor, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
      ← Ideal.span_singleton_pow]
    exact factorization_bad_good (Ideal.span_singleton_eq_bot.not.mpr hz)
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  refine ⟨u.val * primaryGenerator G, ?_, hu.symm.trans (by ac_rfl)⟩
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, (primaryGenerator_spec G hg).1]
  exact hG

/-- The two exponents are the respective valuations, and the supported scalar is unique. -/
theorem existsUnique_badFactor_mul_supported {z : Eis} (hz : z ≠ 0) :
    ∃! p : ℕ × ℕ × Eis,
      Supported (Ideal.span {p.2.2} : Id) ∧ z = badFactor p.1 p.2.1 * p.2.2 := by
  let a := (normalizedFactors (Ideal.span {z} : Id)).count Pλ
  let b := (normalizedFactors (Ideal.span {z} : Id)).count P₂
  obtain ⟨w, hw, heq⟩ := exists_badFactor_mul_supported hz
  refine ⟨(a, b, w), ⟨hw, heq⟩, ?_⟩
  rintro ⟨i, j, v⟩ ⟨hv, hvz⟩
  change z = badFactor i j * v at hvz
  have hLambda0 : Pλ ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr
    OAI.PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero
  have h₂0 : P₂ ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr (by norm_num)
  have hspan : Ideal.span {z} = Pλ ^ i * P₂ ^ j * Ideal.span {v} := by
    rw [hvz, badFactor, ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
    rfl
  have hFact : normalizedFactors (Ideal.span {z} : Id) =
      Multiset.replicate i Pλ + Multiset.replicate j P₂ + normalizedFactors (Ideal.span {v} : Id) := by
    rw [hspan, normalizedFactors_mul (mul_ne_zero (pow_ne_zero i hLambda0) (pow_ne_zero j h₂0)) hv.1,
      normalizedFactors_mul (pow_ne_zero i hLambda0) (pow_ne_zero j h₂0),
      normalizedFactors_of_irreducible_pow (Ideal.prime_of_isPrime hLambda0 lambdaIdeal_maximal.isPrime).irreducible,
      normalizedFactors_of_irreducible_pow (Ideal.prime_of_isPrime h₂0 twoIdeal_maximal.isPrime).irreducible,
      normalize_eq, normalize_eq]
  have hno (P : Id) (hP : P ∈ fixedBadPrimes) :
      (normalizedFactors (Ideal.span {v} : Id)).count P = 0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro hfac
    let hp := prime_of_normalized_factor P hfac
    let : P.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
    exact (prime_good_iff_not_bad P).1 (hv.2 P hfac) hP
  have hai : a = i := by
    dsimp only [a]
    rw [hFact, Multiset.count_add, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_replicate, ite_eq_right (Ne.symm lambda_ideal_ne_two), hno]
    · simp
    · change Pλ ∈ ({Pλ, P₂} : Finset Id)
      simp
  have hbj : b = j := by
    dsimp only [b]
    rw [hFact, Multiset.count_add, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_replicate, ite_eq_right lambda_ideal_ne_two, hno]
    · simp
    · change P₂ ∈ ({Pλ, P₂} : Finset Id)
      simp
  subst i
  subst j
  have hvw : v = w := mul_left_cancel₀ (badFactor_ne_zero a b) (hvz.symm.trans heq)
  rw [hvw]

def rowSize (z : Eis) : ℝ := (Ideal.absNorm (Ideal.span {z} : Id) : ℝ)

theorem rowSize_mul (z w : Eis) : rowSize (z * w) = rowSize z * rowSize w := by
  simp only [rowSize, ← Ideal.span_singleton_mul_span_singleton, map_mul, Nat.cast_mul]

private theorem rowSize_pow (z : Eis) (a : ℕ) : rowSize (z ^ a) = (rowSize z) ^ a := by
  simp only [rowSize, ← Ideal.span_singleton_pow, map_pow, Nat.cast_pow]

private theorem rowSize_ge_one {z : Eis} (hz : z ≠ 0) : 1 ≤ rowSize z := by
  change (1 : ℝ) ≤ Ideal.absNorm (Ideal.span {z} : Id)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr
    (fun h => hz (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h)))

private theorem rowSize_ge_two {z : Eis} (hz : z ≠ 0) (hproper : (Ideal.span {z} : Id) ≠ ⊤) :
    2 ≤ rowSize z := by
  have hzero : Ideal.absNorm (Ideal.span {z} : Id) ≠ 0 := fun h =>
    hz (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h))
  have hone : Ideal.absNorm (Ideal.span {z} : Id) ≠ 1 := fun h =>
    hproper (Ideal.absNorm_eq_one_iff.mp h)
  change (2 : ℝ) ≤ Ideal.absNorm (Ideal.span {z} : Id)
  exact_mod_cast (show 2 ≤ Ideal.absNorm (Ideal.span {z} : Id) by omega)

private theorem badSize_ge_power (a b : ℕ) : (2 : ℝ) ^ (a + b) ≤ rowSize (badFactor a b) := by
  unfold badFactor
  rw [rowSize_mul, rowSize_pow, rowSize_pow, pow_add]
  have hLambda : 2 ≤ rowSize lambda :=
    rowSize_ge_two OAI.PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero lambdaIdeal_maximal.ne_top
  have h₂ : 2 ≤ rowSize (2 : Eis) := rowSize_ge_two (by norm_num) twoIdeal_maximal.ne_top
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hLambda _) (pow_le_pow_left₀ (by norm_num) h₂ _)
    (by positivity) (pow_nonneg (by positivity) _)

private theorem badSize_ge_one (a b : ℕ) : 1 ≤ rowSize (badFactor a b) :=
  rowSize_ge_one (badFactor_ne_zero a b)

def badWeight : ℝ := (2 : ℝ) ^ (-(1 / 6 : ℝ))

def badCompletionConstant : ℝ := ((1 - badWeight)⁻¹) ^ 2

theorem badCompletionConstant_nonneg : 0 ≤ badCompletionConstant := sq_nonneg _

private theorem badWeight_nonneg : 0 ≤ badWeight := by unfold badWeight; positivity

private theorem badWeight_lt_one : badWeight < 1 := by
  unfold badWeight
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

private theorem badSize_decay (a b : ℕ) (p : ℝ) (hp : 1 / 6 ≤ p) :
    rowSize (badFactor a b) ^ (-p) ≤ badWeight ^ a * badWeight ^ b := by
  calc
    _ ≤ rowSize (badFactor a b) ^ (-(1 / 6 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (badSize_ge_one _ _) (neg_le_neg hp)
    _ ≤ ((2 : ℝ) ^ (a + b)) ^ (-(1 / 6 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (badSize_ge_power _ _) (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_comm,
        Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast, pow_add]
      rfl

private theorem badWeights_sum_le (tags : Finset (ℕ × ℕ)) :
    (∑ t ∈ tags, badWeight ^ t.1 * badWeight ^ t.2) ≤ badCompletionConstant := by
  let a := tags.image Prod.fst
  let b := tags.image Prod.snd
  have hnonneg (n : ℕ) : 0 ≤ badWeight ^ n := pow_nonneg badWeight_nonneg _
  have hsum (s : Finset ℕ) : (∑ n ∈ s, badWeight ^ n) ≤ (1 - badWeight)⁻¹ := by
    rw [← tsum_geometric_of_lt_one badWeight_nonneg badWeight_lt_one]
    exact (summable_geometric_of_lt_one badWeight_nonneg badWeight_lt_one).sum_le_tsum s (fun n _ => hnonneg n)
  calc
    _ ≤ ∑ t ∈ a ×ˢ b, badWeight ^ t.1 * badWeight ^ t.2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t _ _ => ?_)
      · exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht, Finset.mem_image_of_mem _ ht⟩
      · exact mul_nonneg (hnonneg _) (hnonneg _)
    _ = (∑ n ∈ a, badWeight ^ n) * ∑ n ∈ b, badWeight ^ n := by
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [badCompletionConstant, pow_two]
      exact mul_le_mul (hsum _) (hsum _) (Finset.sum_nonneg fun n _ => hnonneg n)
        (inv_nonneg.mpr (sub_nonneg.mpr badWeight_lt_one.le))

def unrestrictedDisk (K : ℝ) : Finset Eis := rowNormDisk ⌊K⌋₊

def supportedDisk (K : ℝ) : Finset Eis :=
  (unrestrictedDisk K).filter fun z => Supported (Ideal.span {z} : Id)

private theorem mem_unrestrictedDisk {K : ℝ} (hK : 0 ≤ K) {z : Eis} :
    z ∈ unrestrictedDisk K ↔ z ≠ 0 ∧ rowSize z ≤ K := by
  unfold unrestrictedDisk rowSize
  rw [mem_rowNormDisk, Nat.le_floor_iff hK, Nat.pos_iff_ne_zero,
    ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]

private theorem scaledBound_le (K L ε α : ℝ) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hε : 0 ≤ ε) (hα : 1 / 6 ≤ α) (a b : ℕ) :
    (K / rowSize (badFactor a b) * L) ^ ε *
        ((K / rowSize (badFactor a b)) ^ α + (K / rowSize (badFactor a b)) ^ (1 / 6 : ℝ) * L)
      ≤ ((K * L) ^ ε * (K ^ α + K ^ (1 / 6 : ℝ) * L)) * (badWeight ^ a * badWeight ^ b) := by
  let N := rowSize (badFactor a b)
  have hN : 1 ≤ N := badSize_ge_one a b
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hscale : (K / N * L) ^ ε ≤ (K * L) ^ ε :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right (div_le_self hKp.le hN) hL0) hε
  have hpow (p : ℝ) (hp : 1 / 6 ≤ p) :
      (K / N) ^ p ≤ K ^ p * (badWeight ^ a * badWeight ^ b) := by
    rw [Real.div_rpow hKp.le hNp.le, div_eq_mul_inv, ← Real.rpow_neg hNp.le]
    exact mul_le_mul_of_nonneg_left (badSize_decay a b p hp) (by positivity)
  have htotal : (K / N) ^ α + (K / N) ^ (1 / 6 : ℝ) * L ≤
      (K ^ α + K ^ (1 / 6 : ℝ) * L) * (badWeight ^ a * badWeight ^ b) := by
    calc
      _ ≤ K ^ α * (badWeight ^ a * badWeight ^ b) +
          K ^ (1 / 6 : ℝ) * (badWeight ^ a * badWeight ^ b) * L :=
        add_le_add (hpow _ hα) (mul_le_mul_of_nonneg_right (hpow _ le_rfl) hL0)
      _ = _ := by ring
  simpa only [mul_assoc] using mul_le_mul hscale htotal (by positivity) (by positivity)

open scoped BigOperators

set_option maxHeartbeats 1200000 in
/-- A disk estimate with power at least `1/6` survives adding the two bad row primes. -/
theorem unrestrictedDisk_energy_le {J : Type*} (cols : Finset J) (χ : J → Eis → ℂ)
    (hmul : ∀ j ∈ cols, ∀ z w, χ j (z * w) = χ j z * χ j w)
    (hχ : ∀ j ∈ cols, ∀ z, ‖χ j z‖ ≤ 1)
    (K L C ε α : ℝ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hα : 1 / 6 ≤ α)
    (hgood : ∀ X : ℝ, 1 ≤ X → ∀ c : J → ℂ,
      (∑ z ∈ supportedDisk X, ‖∑ j ∈ cols, χ j z * c j‖ ^ 2) ≤
        C * ((X * L) ^ ε * (X ^ α + X ^ (1 / 6 : ℝ) * L)) * ∑ j ∈ cols, ‖c j‖ ^ 2)
    (c : J → ℂ) :
    (∑ z ∈ unrestrictedDisk K, ‖∑ j ∈ cols, χ j z * c j‖ ^ 2) ≤
      badCompletionConstant * C * ((K * L) ^ ε * (K ^ α + K ^ (1 / 6 : ℝ) * L)) *
        ∑ j ∈ cols, ‖c j‖ ^ 2 := by
  let rows := unrestrictedDisk K
  let val : Eis → ℕ × ℕ := fun z =>
    ((normalizedFactors (Ideal.span {z} : Id)).count Pλ,
      (normalizedFactors (Ideal.span {z} : Id)).count P₂)
  let core (z : Eis) : Eis := if hz : z ≠ 0 then (exists_badFactor_mul_supported hz).choose else 1
  let tags := rows.image val
  let bad (t : ℕ × ℕ) := badFactor t.1 t.2
  let scale (t : ℕ × ℕ) := K / rowSize (bad t)
  let weight (t : ℕ × ℕ) := badWeight ^ t.1 * badWeight ^ t.2
  let fibres (t : ℕ × ℕ) := rows.filter (fun z => val z = t)
  let coeff (t : ℕ × ℕ) (j : J) := χ j (bad t) * c j
  let energy (t : ℕ × ℕ) (w : Eis) := ‖∑ j ∈ cols, χ j w * coeff t j‖ ^ 2
  let orig (z : Eis) := ‖∑ j ∈ cols, χ j z * c j‖ ^ 2
  have hK0 := zero_le_one.trans hK
  have hParts (z : Eis) (hz : z ∈ rows) :
      Supported (Ideal.span {core z} : Id) ∧ z = bad (val z) * core z := by
    have hne := ((mem_unrestrictedDisk hK0).mp hz).1
    simpa only [core, dite_eq_left hne, bad, val] using (exists_badFactor_mul_supported hne).choose_spec
  have hCore (z : Eis) (hz : z ∈ rows) : 1 ≤ scale (val z) ∧ core z ∈ supportedDisk (scale (val z)) := by
    have h := hParts z hz
    have hn : core z ≠ 0 := Ideal.span_singleton_eq_bot.not.mp h.1.1
    have hpos : 0 < rowSize (bad (val z)) := zero_lt_one.trans_le (badSize_ge_one _ _)
    have hsize : rowSize (core z) ≤ scale (val z) := by
      apply (le_div_iff₀ hpos).mpr
      rw [mul_comm, ← rowSize_mul, ← h.2]
      exact ((mem_unrestrictedDisk hK0).mp hz).2
    have hs := (rowSize_ge_one hn).trans hsize
    exact ⟨hs, Finset.mem_filter.mpr ⟨(mem_unrestrictedDisk (zero_le_one.trans hs)).2 ⟨hn, hsize⟩, h.1⟩⟩
  have hscale (t : ℕ × ℕ) (ht : t ∈ tags) : 1 ≤ scale t := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    exact (hCore z hz).1
  have hFibre (t : ℕ × ℕ) :
      (∑ z ∈ fibres t, orig z) ≤ ∑ w ∈ supportedDisk (scale t), energy t w := by
    have hrec (z : Eis) (hz : z ∈ fibres t) : z = bad t * core z := by
      obtain ⟨hz, ht⟩ := Finset.mem_filter.mp hz
      simpa only [ht] using (hParts z hz).2
    have hinj : Set.InjOn core ↑(fibres t) := by
      intro z hz w hw h
      rw [hrec z hz, hrec w hw, h]
    have hsubset : (fibres t).image core ⊆ supportedDisk (scale t) := by
      intro w hw
      obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hw
      obtain ⟨hz, ht⟩ := Finset.mem_filter.mp hz
      rw [← heq, ← ht]
      exact (hCore z hz).2
    calc
      _ = ∑ z ∈ fibres t, energy t (core z) := by
        refine Finset.sum_congr rfl (fun z hz => ?_)
        apply congrArg (fun u : ℂ => ‖u‖ ^ 2)
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [show χ j z = χ j (bad t) * χ j (core z) from
          (congrArg (χ j) (hrec z hz)).trans (hmul j hj _ _)]
        dsimp only [coeff]
        ring
      _ = ∑ w ∈ (fibres t).image core, energy t w := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => sq_nonneg _)
  let B := (K * L) ^ ε * (K ^ α + K ^ (1 / 6 : ℝ) * L)
  let E := ∑ j ∈ cols, ‖c j‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B := by unfold B; positivity
  have hcoeff (t : ℕ × ℕ) : (∑ j ∈ cols, ‖coeff t j‖ ^ 2) ≤ E := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    dsimp only [coeff]
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hχ j hj _)) _
  have hSector (t : ℕ × ℕ) (ht : t ∈ tags) :
      (∑ z ∈ supportedDisk (scale t), energy t z) ≤ (C * B * E) * weight t := by
    let X := scale t
    have hX := hscale t ht
    let A := (X * L) ^ ε * (X ^ α + X ^ (1 / 6 : ℝ) * L)
    have hA : 0 ≤ A := by unfold A; positivity
    have hAb : A ≤ B * weight t := scaledBound_le K L ε α hK hL hε hα t.1 t.2
    calc
      _ ≤ C * A * ∑ j ∈ cols, ‖coeff t j‖ ^ 2 := hgood X hX _
      _ ≤ C * (B * weight t) * E := mul_le_mul
        (mul_le_mul_of_nonneg_left hAb hC) (hcoeff t) (by positivity) (mul_nonneg hC (hA.trans hAb))
      _ = _ := by ring
  have hmaps : Set.MapsTo val ↑rows ↑tags := fun _ hz => Finset.mem_image_of_mem _ hz
  calc
    _ = ∑ t ∈ tags, ∑ z ∈ fibres t, orig z := (Finset.sum_fiberwise_of_maps_to hmaps orig).symm
    _ ≤ ∑ t ∈ tags, ∑ z ∈ supportedDisk (scale t), energy t z := Finset.sum_le_sum fun t _ => hFibre t
    _ ≤ ∑ t ∈ tags, (C * B * E) * weight t := Finset.sum_le_sum hSector
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ (C * B * E) * badCompletionConstant :=
          mul_le_mul_of_nonneg_left (badWeights_sum_le tags) (mul_nonneg (mul_nonneg hC hB) hE)
        _ = _ := by dsimp [B, E]; ring

/-- Specialization to the exact argument character occurring in the completed row sum. -/
theorem idealRowHom_unrestrictedDisk_energy_le (cols : Finset Id)
    (K L C ε α : ℝ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hα : 1 / 6 ≤ α)
    (hgood : ∀ X : ℝ, 1 ≤ X → ∀ c : Id → ℂ,
      (∑ z ∈ supportedDisk X, ‖∑ j ∈ cols, OAI.CanonicalRowCompletion.idealRowHom z j * c j‖ ^ 2) ≤
        C * ((X * L) ^ ε * (X ^ α + X ^ (1 / 6 : ℝ) * L)) * ∑ j ∈ cols, ‖c j‖ ^ 2)
    (c : Id → ℂ) :
    (∑ z ∈ unrestrictedDisk K, ‖∑ j ∈ cols, OAI.CanonicalRowCompletion.idealRowHom z j * c j‖ ^ 2) ≤
      badCompletionConstant * C * ((K * L) ^ ε * (K ^ α + K ^ (1 / 6 : ℝ) * L)) *
        ∑ j ∈ cols, ‖c j‖ ^ 2 :=
  unrestrictedDisk_energy_le cols (fun j z => OAI.CanonicalRowCompletion.idealRowHom z j)
    (fun _ _ z w => OAI.CanonicalRowCompletion.idealRowHom_argument_mul z w _)
    (fun _ _ z => OAI.CanonicalRowCompletion.idealRowHom_norm z _)
    K L C ε α hK hL hC hε hα hgood c

theorem unrestrictedDisk_eq_firstFrequencyDisk_erase (K : ℝ) (hK : 0 ≤ K) :
    unrestrictedDisk K = (OAI.SecondPassArithmetic.firstFrequencyDisk K).erase 0 := by
  ext z
  rw [mem_unrestrictedDisk hK, Finset.mem_erase, OAI.SecondPassArithmetic.mem_firstFrequencyDisk,
    OAI.ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span, rowSize]

open OAI.CompletedGauss in
/-- The completed series vanishes whenever the whole positive norm lattice misses the window. -/
theorem completedT_eq_zero_of_window_lt_one (Ψ : Eis →* ℂ) (W : ℝ → ℂ) (b Y : ℝ)
    (hY : 0 < Y) (hW : ∀ t, W t ≠ 0 → t ≤ b) (hwindow : b * Y < 1) :
    OAI.CompletedGauss.completedT Ψ W Y = 0 := by
  suffices h : ∀ I J : Id, summand Ψ W Y I J = 0 by
    simp only [completedT, h, tsum_zero]
  intro I J
  rcases eq_or_ne I 0 with rfl | hI
  · exact summand_zero_left Ψ W Y J
  rcases eq_or_ne J 0 with rfl | hJ
  · exact summand_zero_right Ψ W Y I
  apply summand_zero_window
  by_contra hn
  have hlower : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) * (Ideal.absNorm J : ℝ) ^ 3 :=
    one_le_mul_of_one_le_of_one_le (norm_at_least_one I hI) (one_le_pow₀ (norm_at_least_one J hJ))
  exact (not_le_of_gt (hwindow.trans_le hlower)) ((div_le_iff₀ hY).mp (hW _ hn))

end

end GoldbachSexticBadRowCompletion
