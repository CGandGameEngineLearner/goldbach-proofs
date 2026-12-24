import Mathlib
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.ActualLayerSieveEquiv
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.QuotientClassImage
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.QuotientMovingAPBridge

/-!
Exact finite bridge from the official least-factor layer to quotient coordinates
of the moving AP after the product-modulus sieve characterization.  This file
contains no prime-distribution or asymptotic estimate.
-/
namespace MobiusMovingAPSieveBridge20261218

open MobiusFrozenLayer20261215
open MobiusActualLayerSieveEquiv20261218
open MobiusQuotientClassImage20261218
open MobiusQuotientMovingAP20261218
open MobiusMovingAPRound4

/-- Quotient coordinates whose moving AP output belongs to the exact
product-modulus-sieved central-prime set. -/
noncomputable def movingAPProductSievedQuotients
    (N s K r : ℕ) : Finset ℕ :=
  (Finset.range (K + 1)).filter (fun b =>
    shiftedOutput s K r b ∈ productSievedCentralPrimes N s)

/-- The same moving coordinates written with the quotient roughness condition. -/
noncomputable def movingAPQuotientRoughQuotients
    (N s K r : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.range (K + 1)).filter (fun b =>
      shiftedOutput s K r b ∈ centralI N ∧
        quotientRoughCondition N s (shiftedOutput s K r b))

/-- The quotient-coordinate image of an official layer is exactly the finite
set of moving AP coordinates whose output satisfies the product sieve. -/
theorem layer_quotient_image_eq_movingAPProductSievedQuotients
    (N s K r : ℕ) (hN : N = s * K + r) (hr : r < s)
    (hs : s ∈ stripF N) :
    (layer N s).image (quotientCoordinate N s) =
      movingAPProductSievedQuotients N s K r := by
  classical
  ext b
  constructor
  · intro hb
    rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
    have hroute := layer_point_eq_shiftedOutput N s K r p hN hr hs hp
    have hpSieved : p ∈ productSievedCentralPrimes N s := by
      rw [← layer_eq_productSievedCentralPrimes N s]
      exact hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [← hroute.2]
    exact hpSieved
  · intro hb
    rcases Finset.mem_filter.mp hb with ⟨hbRange, hpSieved⟩
    have hb_le : b ≤ K := by
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hbRange)
    have hpLayer : shiftedOutput s K r b ∈ layer N s := by
      exact (layer_eq_productSievedCentralPrimes N s).symm ▸ hpSieved
    refine Finset.mem_image.mpr ⟨shiftedOutput s K r b, hpLayer, ?_⟩
    have hsub := subtract_mul_eq_shiftedOutput N s K r b hN hr hb_le
    have hmul : s * b ≤ s * K := Nat.mul_le_mul_left s hb_le
    have hsb_le : s * b ≤ N := by
      rw [hN]
      omega
    have hfactor : N - shiftedOutput s K r b = s * b := by
      rw [← hsub]
      omega
    have hspos : 0 < s := (Finset.mem_filter.mp hs).2.1.pos
    have hrec := layer_quotient_reconstructs hpLayer
    unfold quotientCoordinate
    apply Nat.mul_left_cancel hspos
    exact hrec.symm.trans hfactor

/-- On the moving range, product-modulus sieving and quotient roughness are
equivalent pointwise, so the two quotient-coordinate finite sets coincide. -/
theorem movingAPProductSievedQuotients_eq_movingAPQuotientRoughQuotients
    (N s K r : ℕ) (hN : N = s * K + r) (hr : r < s) :
    movingAPProductSievedQuotients N s K r =
      movingAPQuotientRoughQuotients N s K r := by
  classical
  ext b
  constructor
  · intro hb
    rw [movingAPQuotientRoughQuotients]
    rcases Finset.mem_filter.mp hb with ⟨hbRange, hpSieved⟩
    have hb_le : b ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hbRange)
    have hsub := subtract_mul_eq_shiftedOutput N s K r b hN hr hb_le
    have hmul : s * b ≤ s * K := Nat.mul_le_mul_left s hb_le
    have hsb_le : s * b ≤ N := by
      rw [hN]
      omega
    have hfactor : N - shiftedOutput s K r b = s * b := by
      rw [← hsub]
      omega
    have hsdiv : s ∣ N - shiftedOutput s K r b := by
      rw [hfactor]
      exact ⟨b, by simp⟩
    apply Finset.mem_filter.mpr
    refine ⟨hbRange, ?_⟩
    have hpCentral : shiftedOutput s K r b ∈ centralI N :=
      (Finset.mem_filter.mp hpSieved).1
    have hpProduct : productSieveCondition N s (shiftedOutput s K r b) :=
      (Finset.mem_filter.mp hpSieved).2
    exact ⟨hpCentral,
      (productSieveCondition_iff_quotientRoughCondition
        N s (shiftedOutput s K r b) hsdiv).mp hpProduct⟩
  · intro hb
    rw [movingAPQuotientRoughQuotients] at hb
    rcases Finset.mem_filter.mp hb with ⟨hbRange, ⟨hpCentral, hrough⟩⟩
    have hb_le : b ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hbRange)
    have hsub := subtract_mul_eq_shiftedOutput N s K r b hN hr hb_le
    have hmul : s * b ≤ s * K := Nat.mul_le_mul_left s hb_le
    have hsb_le : s * b ≤ N := by
      rw [hN]
      omega
    have hfactor : N - shiftedOutput s K r b = s * b := by
      rw [← hsub]
      omega
    have hsdiv : s ∣ N - shiftedOutput s K r b := by
      rw [hfactor]
      exact ⟨b, by simp⟩
    apply Finset.mem_filter.mpr
    refine ⟨hbRange, ?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨hpCentral,
      (productSieveCondition_iff_quotientRoughCondition
        N s (shiftedOutput s K r b) hsdiv).mpr hrough⟩


end MobiusMovingAPSieveBridge20261218
