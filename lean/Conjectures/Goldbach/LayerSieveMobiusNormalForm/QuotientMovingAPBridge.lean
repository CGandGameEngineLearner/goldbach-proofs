import Mathlib
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.FrozenLayerDecomposition
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.QuotientClassImage
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.MovingAPReindex
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.ActualLayerPrimeFactorSlotCertificate

/-!
Bridge actual least-factor quotient classes to the moving progression
N = s*K + r.  This file establishes only exact finite reindexing identities;
it contains no AP prime-counting estimate.
-/
namespace MobiusQuotientMovingAP20261218

open MobiusFrozenLayer20261215
open MobiusQuotientClassImage20261218
open MobiusMovingAPRound4
open MobiusAPSlotRoute20261218

/-- A point in the official layer has quotient coordinate b ≤ K, and its
original prime p is exactly the shifted AP output s*(K-b)+r. -/
theorem layer_point_eq_shiftedOutput
    (N s K r p : ℕ) (hN : N = s * K + r) (hr : r < s)
    (hs : s ∈ stripF N) (hp : p ∈ layer N s) :
    quotientCoordinate N s p ≤ K ∧
      p = shiftedOutput s K r (quotientCoordinate N s p) := by
  have hpPrime : p.Prime := (quotientCoordinate_interval_and_prime hp).2.2
  have hpPos : 0 < p := hpPrime.pos
  have hpN : p < N := by
    have hpI : p ∈ centralI N := (Finset.mem_filter.mp hp).1
    have hpP : p ∈ (Finset.range N).filter Nat.Prime :=
      (Finset.mem_filter.mp hpI).1
    exact Finset.mem_range.mp (Finset.mem_filter.mp hpP).1
  have hbFactor : N - p = s * quotientCoordinate N s p :=
    layer_quotient_reconstructs hp
  have hNrepr : N = p + s * quotientCoordinate N s p := by omega
  have hsPrime : s.Prime := by
    exact (Finset.mem_filter.mp hs).2.1
  have hsPos : 0 < s := hsPrime.pos
  have hb_le : quotientCoordinate N s p ≤ K := by
    by_contra hnot
    have hKb : K + 1 ≤ quotientCoordinate N s p := by omega
    have hmul : s * (K + 1) ≤ s * quotientCoordinate N s p :=
      Nat.mul_le_mul_left s hKb
    have hmul' : s * K + s ≤ s * quotientCoordinate N s p := by
      simpa [Nat.mul_add] using hmul
    have hsb_lt_N : s * quotientCoordinate N s p < N := by omega
    rw [hN] at hsb_lt_N
    omega
  have hsub : N - s * quotientCoordinate N s p = p := by omega
  have hshift := subtract_mul_eq_shiftedOutput N s K r
    (quotientCoordinate N s p) hN hr hb_le
  exact ⟨hb_le, hsub.symm.trans hshift⟩

/-- For every factor count j, the quotient-coordinate image of the official
class maps back exactly to that same class under shiftedOutput. -/
theorem quotientClass_shiftedOutput_image_eq
    (N s K r j : ℕ) (hN : N = s * K + r) (hr : r < s)
    (hs : s ∈ stripF N) :
    ((quotientClass N s j).image (quotientCoordinate N s)).image
        (shiftedOutput s K r) = quotientClass N s j := by
  classical
  ext p
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
    have hroute := layer_point_eq_shiftedOutput N s K r q hN hr hs
      (Finset.mem_filter.mp hq).1
    rw [← hroute.2]
    exact hq
  · intro hp
    refine Finset.mem_image.mpr ⟨quotientCoordinate N s p, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    · exact (layer_point_eq_shiftedOutput N s K r p hN hr hs
        (Finset.mem_filter.mp hp).1).2.symm

/-- Reindex a sum over an actual quotientClass by its quotient coordinates,
then rewrite the original complementary variable as the moving AP output.
The all-j statement includes j=1,2,3,4 without separate case assumptions. -/
theorem quotientClass_sum_reindexed_by_shiftedOutput
    (N s K r j : ℕ) (hN : N = s * K + r) (hr : r < s)
    (hs : s ∈ stripF N) (f : ℕ → ℝ) :
    (∑ p ∈ quotientClass N s j, f p) =
      ∑ b ∈ (quotientClass N s j).image (quotientCoordinate N s),
        f (N - s * b) := by
  classical
  let B : Finset ℕ := (quotientClass N s j).image (quotientCoordinate N s)
  have hB : ∀ b ∈ B, b ≤ K := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
    exact (layer_point_eq_shiftedOutput N s K r p hN hr hs
      (Finset.mem_filter.mp hp).1).1
  calc
    (∑ p ∈ quotientClass N s j, f p) =
        ∑ p ∈ B.image (shiftedOutput s K r), f p := by
          rw [← quotientClass_shiftedOutput_image_eq N s K r j hN hr hs]
    _ = ∑ b ∈ B, f (N - s * b) :=
      sum_sub_mul_eq_sum_shiftedOutput_image N s K r hN hr B hB f


end MobiusQuotientMovingAP20261218

