import SexticRectangularBand
import GbSexticRowCompletionBundle

/-!
# Completing the operator for an actual rectangular sextic band

The input is the transposed initial estimate for supported sixth-power-free
rows and supported squarefree columns. The two completion theorems supply an
operator estimate on the unrestricted shifted rows.
-/

namespace GoldbachSexticBandOperatorCompletion
open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.CanonicalRowCompletion
open OAI.CompletedGauss (primaryGenerator)
open OAI.ConcretePrimeRowBridge (rowNormDisk)
open GoldbachSexticPhaseBins GoldbachSexticHandleRectangle GoldbachSexticRectangularBand
open scoped BigOperators Classical

noncomputable section
local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

def completedEnvelope (α ε X L : ℝ) : ℝ :=
  (X * L) ^ ε * (X ^ α + X ^ (1 / 6 : ℝ) * L)

/-- The analytic input, stated for the exact argument character and using
the original sixth-power-free row set. -/
def TransposedFreeCapacity (α ε T : ℝ) : Prop :=
  ∀ (cols : Finset Id), (∀ J ∈ cols, Supported J ∧ Squarefree J) →
    ∀ (L : ℝ), 1 ≤ L → (∀ J ∈ cols, N[J] ≤ L) →
      ∀ (X : ℝ), 1 ≤ X → ∀ c : Id → ℂ,
        (∑ I ∈ GoldbachSexticEisensteinCompletion.freeRange X,
          ‖∑ J ∈ cols, idealRowHom (primaryGenerator I) J * c J‖ ^ 2) ≤
          T * (X * L) ^ ε * (X ^ α + L +
            X ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) +
            X ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ)) * ∑ J ∈ cols, ‖c J‖ ^ 2

private def argumentMonoid (J : Id) : O →* ℂ :=
  if hJ : Supported J then
    { toFun := fun z => idealRowHom z J
      map_one' := idealRowHom_one_supported J hJ
      map_mul' := fun z w => idealRowHom_argument_mul z w J }
  else 1

private theorem argumentMonoid_apply (J : Id) (hJ : Supported J) (z : O) :
    argumentMonoid J z = idealRowHom z J := by
  rw [argumentMonoid, dite_eq_left hJ]
  rfl

private theorem supportedDisks_eq (X : ℝ) :
    GoldbachSexticEisensteinCompletion.supportedDisk X =
      GoldbachSexticBadRowCompletion.supportedDisk X := by
  ext z
  simp [GoldbachSexticEisensteinCompletion.supportedDisk, GoldbachSexticBadRowCompletion.supportedDisk,
    GoldbachSexticBadRowCompletion.unrestrictedDisk]

private theorem badCompletionConstant_pos :
    0 < GoldbachSexticBadRowCompletion.badCompletionConstant := by
  unfold GoldbachSexticBadRowCompletion.badCompletionConstant GoldbachSexticBadRowCompletion.badWeight
  exact sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))))

/-- First remove sixth powers, then complete at both bad row primes. -/
theorem unrestricted_energy_of_transposed {α ε : ℝ} (hα : 7 / 6 ≤ α) (hε : 0 ≤ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 ≤ T → TransposedFreeCapacity α ε T →
      ∀ (cols : Finset Id), (∀ J ∈ cols, Supported J ∧ Squarefree J) →
        ∀ (X L : ℝ), 1 ≤ X → 1 ≤ L → (∀ J ∈ cols, N[J] ≤ L) → ∀ c : Id → ℂ,
          (∑ z ∈ rowNormDisk ⌊X⌋₊, ‖∑ J ∈ cols, idealRowHom z J * c J‖ ^ 2) ≤
            C * T * completedEnvelope α ε X L * ∑ J ∈ cols, ‖c J‖ ^ 2 := by
  obtain ⟨C, hC, hSix⟩ := GoldbachSexticEisensteinCompletion.supportedDisk_energy_le_of_transposed hα hε
  refine ⟨GoldbachSexticBadRowCompletion.badCompletionConstant * C,
    mul_pos badCompletionConstant_pos hC, ?_⟩
  intro T hT hcap cols hcols X L hX hL hnorm c
  have hsum (z : O) (d : Id → ℂ) :
      (∑ J ∈ cols, argumentMonoid J z * d J) = ∑ J ∈ cols, idealRowHom z J * d J := by
    apply Finset.sum_congr rfl
    intro J hJ
    rw [argumentMonoid_apply J (hcols J hJ).1 z]
  have hχ (J : Id) (hJ : J ∈ cols) (z : O) : ‖argumentMonoid J z‖ ≤ 1 := by
    rw [argumentMonoid_apply J (hcols J hJ).1 z]
    exact idealRowHom_norm z J
  have hFree (Y : ℝ) (hY : 1 ≤ Y) (d : Id → ℂ) :
      (∑ I ∈ GoldbachSexticEisensteinCompletion.freeRange Y,
        ‖∑ J ∈ cols, argumentMonoid J (primaryGenerator I) * d J‖ ^ 2) ≤
        T * (Y * L) ^ ε * (Y ^ α + L +
          Y ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) +
          Y ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ)) * ∑ J ∈ cols, ‖d J‖ ^ 2 := by
    simp_rw [hsum]
    exact hcap cols hcols L hL hnorm Y hY d
  have hGood (Y : ℝ) (hY : 1 ≤ Y) (d : Id → ℂ) :
      (∑ z ∈ GoldbachSexticBadRowCompletion.supportedDisk Y,
        ‖∑ J ∈ cols, idealRowHom z J * d J‖ ^ 2) ≤
        C * T * completedEnvelope α ε Y L * ∑ J ∈ cols, ‖d J‖ ^ 2 := by
    have h := hSix cols argumentMonoid hχ Y L T hY hL hT hFree d
    simp_rw [hsum] at h
    simpa only [supportedDisks_eq, completedEnvelope, mul_assoc] using h
  have hα' : (1 : ℝ) / 6 ≤ α := by linarith
  have h := GoldbachSexticBadRowCompletion.idealRowHom_unrestrictedDisk_energy_le cols
    X L (C * T) ε α hX hL (mul_nonneg hC.le hT) hε hα'
    (fun Y hY d => by simpa only [completedEnvelope] using hGood Y hY d) c
  simpa only [GoldbachSexticBadRowCompletion.unrestrictedDisk, completedEnvelope, mul_assoc] using h

private def extendCoeff (cols : Finset Id) (v : cols → ℂ) (A : Id) : ℂ :=
  if hA : A ∈ cols then v ⟨A, hA⟩ else 0

private theorem sum_extendCoeff {M : Type*} [AddCommMonoid M]
    (cols : Finset Id) (v : cols → ℂ) (f : Id → ℂ → M) :
    (∑ J ∈ cols, f J (extendCoeff cols v J)) = ∑ J : cols, f J.val (v J) := by
  calc
    _ = ∑ J : cols, f J.val (extendCoeff cols v J.val) :=
      (Finset.sum_coe_sort cols (fun J => f J (extendCoeff cols v J))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro J _
      rw [extendCoeff, dite_eq_left J.property]

theorem unrestricted_operator_of_transposed {α ε : ℝ} (hα : 7 / 6 ≤ α) (hε : 0 ≤ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 ≤ T → TransposedFreeCapacity α ε T →
      ∀ (cols : Finset Id), (∀ J ∈ cols, Supported J ∧ Squarefree J) →
        ∀ (X L : ℝ), 1 ≤ X → 1 ≤ L → (∀ J ∈ cols, N[J] ≤ L) → ∀ v : cols → ℂ,
          (∑ z : rowNormDisk ⌊X⌋₊, ‖∑ J : cols, idealRowHom z.val J.val * v J‖ ^ 2) ≤
            C * T * completedEnvelope α ε X L * ∑ J : cols, ‖v J‖ ^ 2 := by
  obtain ⟨C, hC, hEnergy⟩ := unrestricted_energy_of_transposed hα hε
  refine ⟨C, hC, ?_⟩
  intro T hT hh cols hcols X L hX hL hnorm v
  have h := hEnergy T hT hh cols hcols X L hX hL hnorm (extendCoeff cols v)
  have hrow (z : O) :
      (∑ J ∈ cols, idealRowHom z J * extendCoeff cols v J) =
        ∑ J : cols, idealRowHom z J.val * v J :=
    sum_extendCoeff cols v (fun J q => idealRowHom z J * q)
  have hmass :
      (∑ J ∈ cols, ‖extendCoeff cols v J‖ ^ 2) = ∑ J : cols, ‖v J‖ ^ 2 :=
    sum_extendCoeff cols v (fun _ q => ‖q‖ ^ 2)
  rw [hmass] at h
  simp_rw [hrow] at h
  exact (Finset.sum_coe_sort (rowNormDisk ⌊X⌋₊)
    (fun z => ‖∑ J : cols, idealRowHom z J.val * v J‖ ^ 2)).le.trans h

abbrev bandRowCap (l : BinKey) (j : ℕ) : ℝ :=
  4 * excessScale l * (2 : ℝ) ^ j

abbrev bandColumnCap (B : ℝ) (k : BinKey) (R : ℝ) : ℝ :=
  2 * radicalScale B k / R

theorem one_le_bandRowCap (l : BinKey) (j : ℕ) : 1 ≤ bandRowCap l j := by
  have hP : 1 ≤ excessScale l := by
    unfold excessScale
    exact one_le_pow₀ (by norm_num)
  have hj : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  calc
    1 ≤ (4 : ℝ) * 1 * 1 := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hj
      (by norm_num) (mul_nonneg (by norm_num) (zero_le_one.trans hP))

theorem bandQuotient_support_squarefree {B : ℝ} {cols common : Finset Id} {k : BinKey}
    (hcols : ∀ A ∈ cols, Supported A) {U : Id} (hu : U ∈ BinQuotient B cols k common) :
    Supported U ∧ Squarefree U := by
  have hs (A : Id) (hA : A ∈ binCols B cols k) : Supported A :=
    hcols A (Finset.mem_filter.mp hA).1
  exact ⟨quotientProjection_supported hs hu, quotientProjection_squarefree hs hu⟩

theorem bandQuotient_cap {B R : ℝ} {cols common : Finset Id} {k : BinKey}
    (hB : 0 < B) (hR : 0 < R) (hcols : ∀ A ∈ cols, Supported A)
    (hdyad : ∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B))
    (hcommon : ∀ r ∈ common, N[r] ∈ Set.Icc R (2 * R))
    {U : Id} (hu : U ∈ BinQuotient B cols k common) :
    N[U] ≤ bandColumnCap B k R :=
  (quotientProjection_bin_window hB hR hcols hdyad hcommon hu).2

theorem bandQuotient_empty_of_cap_lt_one {B R : ℝ} {cols common : Finset Id} {k : BinKey}
    (hB : 0 < B) (hR : 0 < R) (hcols : ∀ A ∈ cols, Supported A)
    (hdyad : ∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B))
    (hcommon : ∀ r ∈ common, N[r] ∈ Set.Icc R (2 * R))
    (hsmall : bandColumnCap B k R < 1) : BinQuotient B cols k common = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro U hu
  have hs := (bandQuotient_support_squarefree hcols hu).1
  have hlo : 1 ≤ N[U] := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hs.1 (Ideal.absNorm_eq_zero_iff.mp h))
  exact (not_le_of_gt hsmall) (hlo.trans (bandQuotient_cap hB hR hcols hdyad hcommon hu))

theorem completedEnvelope_nonneg {α ε X L : ℝ} (hX : 0 ≤ X) (hL : 0 ≤ L) :
    0 ≤ completedEnvelope α ε X L := by unfold completedEnvelope; positivity

/-- The two completion steps give the actual band operator with its raw
column scale `2 S / R`. The completion estimate is applied at `max 1 (2 S / R)`
and the small-column case has zero energy. -/
theorem band_operator_of_transposed {α ε : ℝ} (hα : 7 / 6 ≤ α) (hε : 0 ≤ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 ≤ T → TransposedFreeCapacity α ε T →
      ∀ {B R : ℝ} {cols common : Finset Id} {k l : BinKey} {j : ℕ},
        0 < B → 0 < R → (∀ A ∈ cols, Supported A) →
        (∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B)) →
        (∀ r ∈ common, N[r] ∈ Set.Icc R (2 * R)) →
        ∀ v : BinQuotient B cols k common → ℂ,
          (∑ z : ShiftedRows l j, ‖∑ U : BinQuotient B cols k common,
            idealRowHom z.val U.val * v U‖ ^ 2) ≤
            C * T * completedEnvelope α ε (bandRowCap l j) (bandColumnCap B k R) *
              ∑ U : BinQuotient B cols k common, ‖v U‖ ^ 2 := by
  obtain ⟨C, hC, hOp⟩ := unrestricted_operator_of_transposed hα hε
  refine ⟨C, hC, ?_⟩
  intro T hT hcapacity B R cols common k l j hB hR hcols hdyad hcommon v
  let Q := BinQuotient B cols k common
  let L := bandColumnCap B k R
  have hcert : ∀ U ∈ Q, Supported U ∧ Squarefree U :=
    fun _ hu => bandQuotient_support_squarefree hcols hu
  have hnorm : ∀ U ∈ Q, N[U] ≤ max 1 L := fun U hu =>
    (bandQuotient_cap hB hR hcols hdyad hcommon hu).trans (le_max_right _ _)
  have h := hOp T hT hcapacity Q hcert (bandRowCap l j) (max 1 L)
    (one_le_bandRowCap l j) (le_max_left _ _) hnorm v
  by_cases hL : 1 ≤ L
  · simpa only [max_eq_right hL] using h
  · have hempty : Q = ∅ :=
      bandQuotient_empty_of_cap_lt_one hB hR hcols hdyad hcommon (lt_of_not_ge hL)
    let : IsEmpty (↥Q) := ⟨fun U => Finset.notMem_empty U.val (hempty ▸ U.property)⟩
    change (∑ z : ShiftedRows l j, ‖∑ U : Q, idealRowHom z.val U.val * v U‖ ^ 2) ≤
      C * T * completedEnvelope α ε (bandRowCap l j) L * ∑ U : Q, ‖v U‖ ^ 2
    simp

open GoldbachSexticCrossedFourierBlock (SideBounds)

/-- Applying the completed operator to the rectangular side gives its
energy factor in the original band scales. -/
theorem bandSide_bounds_of_transposed {α ε δ : ℝ}
    (hα : 7 / 6 ≤ α) (hε : 0 ≤ ε) (hδ : 0 < δ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (T : ℝ), 0 ≤ T → TransposedFreeCapacity α ε T →
      ∀ {ι : Type*} [Fintype ι] {B B' R : ℝ}
        {cols other common : Finset Id} {k l : BinKey} {j : ℕ}
        (d : ι ≃ Outer (BinSharp B cols k common) (BinSharp B' other l common) common j)
        (hB : 0 < B) (hB' : 0 < B') (hR : 0 < R)
        (hcols : ∀ A ∈ cols, Supported A) (hs : ∀ A ∈ other, Supported A)
        (hc : ∀ r ∈ common, Supported r)
        (hcap : ∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B))
        (hd : ∀ A ∈ other, N[A] ∈ Set.Icc B' (2 * B'))
        (hRdyad : ∀ r ∈ common, N[r] ∈ Set.Icc R (2 * R))
        (g : Id → ℂ) (hg : ∀ A, ‖g A‖ ≤ 1) (conj : Bool),
        ∃ b : SideBounds (bandSide d hB' hs hd g conj),
          b.energyFactor = (D * bandRowCap l j ^ δ) *
            (C * T * completedEnvelope α ε (bandRowCap l j) (bandColumnCap B k R)) *
            (2 * excessScale k / B) * (D * (8 * B) ^ δ) := by
  obtain ⟨C, hC, hOp⟩ := band_operator_of_transposed hα hε
  obtain ⟨D, hD, hSide⟩ := bandSide_bounds δ hδ
  refine ⟨C, D, hC, hD, ?_⟩
  intro T hT hcapacity ι instι B B' R cols other common k l j d hB hB' hR
    hcols hs hc hcap hd hRdyad g hg conj
  have hRow : 0 ≤ bandRowCap l j := zero_le_one.trans (one_le_bandRowCap l j)
  have hCol : 0 ≤ bandColumnCap B k R :=
    div_nonneg (mul_nonneg (by norm_num) (radicalScale_pos hB k).le) hR.le
  have hM : 0 ≤ C * T * completedEnvelope α ε (bandRowCap l j) (bandColumnCap B k R) :=
    mul_nonneg (mul_nonneg hC.le hT) (completedEnvelope_nonneg hRow hCol)
  exact hSide d hB hB' hR hM hcols hs hc hcap hd hRdyad g hg conj
    (hOp T hT hcapacity hB hR hcols hcap hRdyad)

end
end GoldbachSexticBandOperatorCompletion

#print axioms GoldbachSexticBandOperatorCompletion.unrestricted_energy_of_transposed
#print axioms GoldbachSexticBandOperatorCompletion.unrestricted_operator_of_transposed
#print axioms GoldbachSexticBandOperatorCompletion.band_operator_of_transposed
#print axioms GoldbachSexticBandOperatorCompletion.bandSide_bounds_of_transposed
