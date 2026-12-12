import GbSexticRectangularFourier
import GbSexticCommonDyads

open scoped BigOperators Classical SchwartzMap
open OAI.ActualEisensteinCubic (O)
open OAI.CanonicalQuadraticSieve (Supported)
open GoldbachSexticPhaseBins (BinKey binKeys binCols sum_two_binCols)
open GoldbachSexticRectangularBand (Outer BinSharp BinQuotient)
open GoldbachSexticRectangularFourier (maskedBandPoint actual_mobius_band_eq_rectangle)
open GoldbachSexticBandKernel (bandKernel coprime_band_eq_mobius_handles coprime_band_add_unit_eq_sum)
open GoldbachSexticCommonDyads (commonBins commonDyad sum_commonDyads)

namespace GoldbachSexticGlobalBandPartition

noncomputable section
local notation "Id" => Ideal O

def maskedBandRectangle (W : 𝓢(ℝ, ℂ)) (X : ℝ) (j : ℕ) (B₁ B₂ : ℝ)
    (left right : Finset Id) (k l : BinKey) (common : Finset Id) (a : Id → ℂ) : ℂ :=
  ∑ i : Outer (BinSharp B₁ left k common) (BinSharp B₂ right l common) common j,
    ∑ u : BinQuotient B₁ left k common, ∑ v : BinQuotient B₂ right l common,
      maskedBandPoint W X (binCols B₁ left k) (binCols B₂ right l) a
        i.2.2.1.val i.1.val i.2.1.val u.val v.val i.2.2.2.val

theorem coprime_band_eq_sum_masked_rectangles (W : 𝓢(ℝ, ℂ)) (X : ℝ) (j : ℕ) (B₁ B₂ : ℝ)
    (left right : Finset Id) (hleft : ∀ A ∈ left, Supported A) (hright : ∀ B ∈ right, Supported B)
    (a : Id → ℂ) :
    (∑ A ∈ left, ∑ B ∈ right,
      if IsCoprime A B then (a A * star (a B)) * bandKernel W X j A B else 0) =
      ∑ k ∈ binKeys B₁ left, ∑ l ∈ binKeys B₂ right,
        ∑ g ∈ commonBins (binCols B₁ left k) (binCols B₂ right l),
          maskedBandRectangle W X j B₁ B₂ left right k l
            (commonDyad (binCols B₁ left k) (binCols B₂ right l) g) a := by
  let f (A B : Id) := if IsCoprime A B then (a A * star (a B)) * bandKernel W X j A B else 0
  change (∑ A ∈ left, ∑ B ∈ right, f A B) = _
  rw [sum_two_binCols B₁ B₂ left right f]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  let L := binCols B₁ left k
  let R := binCols B₂ right l
  have hsL : ∀ A ∈ L, Supported A := fun A hA => hleft A (Finset.mem_filter.mp hA).1
  have hsR : ∀ B ∈ R, Supported B := fun B hB => hright B (Finset.mem_filter.mp hB).1
  change (∑ A ∈ L, ∑ B ∈ R,
    if IsCoprime A B then (a A * star (a B)) * bandKernel W X j A B else 0) = _
  rw [coprime_band_eq_mobius_handles W X j L R hsL hsR a, sum_commonDyads]
  apply Finset.sum_congr rfl
  intro g _
  exact actual_mobius_band_eq_rectangle W X a B₁ B₂ left right (commonDyad L R g) k l j

theorem coprime_offDiag_band_add_unit_eq_sum_masked_rectangles
    (W : 𝓢(ℝ, ℂ)) (X : ℝ) (j : ℕ) (B₁ B₂ : ℝ)
    (cols : Finset Id) (hs : ∀ A ∈ cols, Supported A) (a : Id → ℂ) :
    (∑ p ∈ cols.offDiag.filter (fun p => IsCoprime p.1 p.2),
      (a p.1 * star (a p.2)) * bandKernel W X j p.1 p.2) +
      (if (⊤ : Id) ∈ cols then (a ⊤ * star (a ⊤)) * bandKernel W X j ⊤ ⊤ else 0) =
      ∑ k ∈ binKeys B₁ cols, ∑ l ∈ binKeys B₂ cols,
        ∑ g ∈ commonBins (binCols B₁ cols k) (binCols B₂ cols l),
          maskedBandRectangle W X j B₁ B₂ cols cols k l
            (commonDyad (binCols B₁ cols k) (binCols B₂ cols l) g) a := by
  rw [coprime_band_add_unit_eq_sum cols (fun A B => (a A * star (a B)) * bandKernel W X j A B)]
  exact coprime_band_eq_sum_masked_rectangles W X j B₁ B₂ cols cols hs hs a

end
end GoldbachSexticGlobalBandPartition

#print axioms GoldbachSexticGlobalBandPartition.coprime_band_eq_sum_masked_rectangles
#print axioms GoldbachSexticGlobalBandPartition.coprime_offDiag_band_add_unit_eq_sum_masked_rectangles
