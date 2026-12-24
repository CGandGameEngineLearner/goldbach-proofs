import Mathlib
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.FrozenLayerDecomposition
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.QuotientClassImage
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.QuotientMovingAPBridge

/-!
Round 26: combine the actual-layer Möbius identity with the quotient and
moving-AP coordinates.  The result is an exact finite Mertens-type sum over
the quotient values whose complementary prime lies in the official layer.
No distribution estimate is assumed.
-/
namespace MobiusQuotientMobiusWeightBridge20261218

open scoped BigOperators
open MobiusFrozenLayer20261215
open MobiusQuotientClassImage20261218
open MobiusQuotientMovingAP20261218
open MobiusMovingAPRound4

/-- Quotient values coming from squarefree complements in the actual layer. -/
def squarefreeQuotientSupport (N s : ℕ) : Finset ℕ :=
  ((layer N s).filter (fun p => Squarefree (N - p))).image
    (quotientCoordinate N s)

/-- The transported support consists of squarefree quotients that are rough
at the least-factor threshold and have between one and four prime factors. -/
theorem squarefreeQuotientSupport_member_data {N s b : ℕ}
    (hs : s ∈ stripF N) (hb : b ∈ squarefreeQuotientSupport N s) :
    Squarefree b ∧ s < b.minFac ∧
      1 ≤ ArithmeticFunction.cardFactors b ∧
      ArithmeticFunction.cardFactors b ≤ 4 := by
  classical
  rcases Finset.mem_image.mp hb with ⟨p, hp, hpb⟩
  have hpLayer : p ∈ layer N s := (Finset.mem_filter.mp hp).1
  have hsf : Squarefree (N - p) := (Finset.mem_filter.mp hp).2
  obtain ⟨_, hsq, hrough, hlow, hhigh, _⟩ :=
    actual_layer_quotient_data N p s hpLayer hs hsf
  have hsq' : Squarefree b := by
    rw [← hpb]
    simpa [quotientCoordinate] using hsq
  have hrough' : s < b.minFac := by
    rw [← hpb]
    simpa [quotientCoordinate] using hrough
  have hlow' : 1 ≤ ArithmeticFunction.cardFactors b := by
    rw [← hpb]
    simpa [quotientCoordinate] using hlow
  have hhigh' : ArithmeticFunction.cardFactors b ≤ 4 := by
    rw [← hpb]
    simpa [quotientCoordinate] using hhigh
  exact ⟨hsq', hrough', hlow', hhigh'⟩

/-- The official layer signed sum is exactly the Möbius sum over its
squarefree quotient support.  Non-squarefree complements vanish, and the
quotient map is injective on the fixed least-factor layer. -/
theorem layerSignedSum_eq_squarefree_quotient_mobius_sum
    (N s : ℕ) (hs : s ∈ stripF N) :
    layerSignedSum N s =
      ∑ b ∈ squarefreeQuotientSupport N s,
        (ArithmeticFunction.moebius b : ℝ) := by
  classical
  let S : Finset ℕ := (layer N s).filter (fun p => Squarefree (N - p))
  have hinj : ∀ p ∈ S, ∀ q ∈ S,
      quotientCoordinate N s p = quotientCoordinate N s q → p = q := by
    intro p hp q hq heq
    exact quotientCoordinate_injective_on_layer
      (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 heq
  calc
    layerSignedSum N s =
        ∑ p ∈ layer N s, -(ArithmeticFunction.moebius (N - p) : ℝ) := by
      simp [layerSignedSum, Finset.sum_neg_distrib]
    _ = ∑ p ∈ layer N s,
          (if Squarefree (N - p) then
            (ArithmeticFunction.moebius (quotientCoordinate N s p) : ℝ)
           else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hsf : Squarefree (N - p)
      · obtain ⟨_, _, _, _, _, hmu⟩ :=
          actual_layer_quotient_data N p s hp hs hsf
        have hmuR : -(ArithmeticFunction.moebius (N - p) : ℝ) =
            (ArithmeticFunction.moebius (quotientCoordinate N s p) : ℝ) := by
          simpa [quotientCoordinate] using (show
            -(ArithmeticFunction.moebius (N - p) : ℝ) =
              (ArithmeticFunction.moebius ((N - p) / s) : ℝ) by exact_mod_cast hmu)
        rw [ite_eq_left hsf]
        exact hmuR
      · have hzero : ArithmeticFunction.moebius (N - p) = 0 := by
          by_contra hne
          exact hsf (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
        simp [hsf, hzero]
    _ = ∑ p ∈ S,
          (ArithmeticFunction.moebius (quotientCoordinate N s p) : ℝ) := by
      rw [← Finset.sum_filter]
    _ = ∑ b ∈ S.image (quotientCoordinate N s),
          (ArithmeticFunction.moebius b : ℝ) := by
      symm
      rw [Finset.sum_image hinj]
    _ = ∑ b ∈ squarefreeQuotientSupport N s,
          (ArithmeticFunction.moebius b : ℝ) := by
      rfl

/-- The quotient support can be read directly on the moving progression
`p = s*(K-b)+r`: its terms are exactly the indices whose AP output lies in
the official layer and whose complement `s*b` is squarefree. -/
theorem squarefreeQuotientSupport_eq_movingAP_filter
    (N s K r : ℕ) (hN : N = s * K + r) (hr : r < s)
    (hs : s ∈ stripF N) :
    squarefreeQuotientSupport N s =
      (Finset.range (K + 1)).filter (fun b =>
        shiftedOutput s K r b ∈ layer N s ∧ Squarefree (s * b)) := by
  classical
  ext b
  constructor
  · intro hb
    rcases Finset.mem_image.mp hb with ⟨p, hp, hpb⟩
    have hpLayer : p ∈ layer N s := (Finset.mem_filter.mp hp).1
    have hsf : Squarefree (N - p) := (Finset.mem_filter.mp hp).2
    obtain ⟨hbK, hshift⟩ :=
      layer_point_eq_shiftedOutput N s K r p hN hr hs hpLayer
    have hbK' : b ≤ K := by simpa [hpb] using hbK
    have hshift' : shiftedOutput s K r b ∈ layer N s := by
      rw [← hpb, ← hshift]
      exact hpLayer
    have hfactor : N - p = s * quotientCoordinate N s p :=
      layer_quotient_reconstructs hpLayer
    have hsf' : Squarefree (s * b) := by
      rw [← hpb, ← hfactor]
      exact hsf
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hshift', hsf'⟩
  · intro hb
    rcases Finset.mem_filter.mp hb with ⟨hbRange, ⟨hpLayer, hsf⟩⟩
    have hbK : b ≤ K := by
      have := Finset.mem_range.mp hbRange
      omega
    have hsub := subtract_mul_eq_shiftedOutput N s K r b hN hr hbK
    have hspos : 0 < s := (Finset.mem_filter.mp hs).2.1.pos
    have hmul_le : s * b ≤ N := by
      rw [hN]
      have h := Nat.mul_le_mul_left s hbK
      omega
    have hfactor : N - shiftedOutput s K r b = s * b := by
      rw [← hsub]
      omega
    have hcoord :
        quotientCoordinate N s (shiftedOutput s K r b) = b := by
      have hrec := layer_quotient_reconstructs hpLayer
      unfold quotientCoordinate
      apply Nat.mul_left_cancel hspos
      exact hrec.symm.trans hfactor
    have hsfN : Squarefree (N - shiftedOutput s K r b) := by
      rw [hfactor]
      exact hsf
    have hpFiltered :
        shiftedOutput s K r b ∈
          (layer N s).filter (fun p => Squarefree (N - p)) :=
      Finset.mem_filter.mpr ⟨hpLayer, hsfN⟩
    have hbImage : b ∈ squarefreeQuotientSupport N s := by
      unfold squarefreeQuotientSupport
      exact Finset.mem_image.mpr ⟨shiftedOutput s K r b, hpFiltered, hcoord⟩
    exact hbImage

/-- Exact moving-AP Mertens identity for each actual least-factor layer. -/
theorem layerSignedSum_eq_movingAP_mobius_sum
    (N s K r : ℕ) (hN : N = s * K + r) (hr : r < s)
    (hs : s ∈ stripF N) :
    layerSignedSum N s =
      ∑ b ∈ (Finset.range (K + 1)).filter (fun b =>
        shiftedOutput s K r b ∈ layer N s ∧ Squarefree (s * b)),
        (ArithmeticFunction.moebius b : ℝ) := by
  rw [layerSignedSum_eq_squarefree_quotient_mobius_sum N s hs,
    squarefreeQuotientSupport_eq_movingAP_filter N s K r hN hr hs]


end MobiusQuotientMobiusWeightBridge20261218
