import Mathlib
import Conjectures.Goldbach.LayerSieveMobiusNormalForm.FrozenLayerDecomposition

/-!
Round 26: exact finite-set transfer from the actual least-factor layer to the
quotient variable b = (N-p)/s.  This makes the squarefree factor classes
available as a genuine quotient-side set, without asserting any asymptotic
count or prime/AP distribution estimate.
-/
namespace MobiusQuotientClassImage20261218

open MobiusFrozenLayer20261215

/-- Quotient coordinate attached to a point in a fixed least-factor layer. -/
def quotientCoordinate (N s p : ℕ) : ℕ := (N - p) / s

/-- The `j`th squarefree quotient factor class, represented in quotient
coordinates.  The condition `Squarefree (s*b)` is chosen so it is exactly
equivalent to the original squarefree condition on `N-p` along the layer. -/
def quotientFactorClass (N s j : ℕ) : Finset ℕ :=
  ((layer N s).image (quotientCoordinate N s)).filter (fun b =>
    Squarefree (s * b) ∧ ArithmeticFunction.cardFactors b = j)

/-- On the actual layer, the quotient reconstructs `N-p` exactly. -/
theorem layer_quotient_reconstructs {N s p : ℕ}
    (hp : p ∈ layer N s) :
    N - p = s * quotientCoordinate N s p := by
  have hmin : (N - p).minFac = s := (Finset.mem_filter.mp hp).2
  have hdiv : s ∣ N - p := hmin ▸ Nat.minFac_dvd (N - p)
  exact (Nat.mul_div_cancel' hdiv).symm

/-- Quotient coordinates are injective on a fixed least-factor layer. -/
theorem quotientCoordinate_injective_on_layer {N s : ℕ} {p q : ℕ}
    (hp : p ∈ layer N s) (hq : q ∈ layer N s)
    (heq : quotientCoordinate N s p = quotientCoordinate N s q) : p = q := by
  have hpN : p < N := by
    have hpC : p ∈ centralI N := (Finset.mem_filter.mp hp).1
    have hpPrimeFiltered := (Finset.mem_filter.mp hpC).1
    exact Finset.mem_range.mp (Finset.mem_filter.mp hpPrimeFiltered).1
  have hqN : q < N := by
    have hqC : q ∈ centralI N := (Finset.mem_filter.mp hq).1
    have hqPrimeFiltered := (Finset.mem_filter.mp hqC).1
    exact Finset.mem_range.mp (Finset.mem_filter.mp hqPrimeFiltered).1
  have hsub : N - p = N - q := by
    calc
      N - p = s * quotientCoordinate N s p := layer_quotient_reconstructs hp
      _ = s * quotientCoordinate N s q := by rw [heq]
      _ = N - q := (layer_quotient_reconstructs hq).symm
  omega

/-- The official central prime window becomes the exact quotient interval
`N < 3*s*b < 2*N`, while primality remains the condition on `p`. -/
theorem quotientCoordinate_interval_and_prime {N s p : ℕ}
    (hp : p ∈ layer N s) :
    N < 3 * s * quotientCoordinate N s p ∧
      3 * s * quotientCoordinate N s p < 2 * N ∧ p.Prime := by
  have hpI : p ∈ centralI N := (Finset.mem_filter.mp hp).1
  have hpPrimeSet := (Finset.mem_filter.mp hpI).1
  have hwindow := (Finset.mem_filter.mp hpI).2
  have hpPrime := (Finset.mem_filter.mp hpPrimeSet).2
  have hpN := Finset.mem_range.mp (Finset.mem_filter.mp hpPrimeSet).1
  rcases hwindow with ⟨_hleft, hright, _hgap⟩
  have hsum : p + (N - p) = N := Nat.add_sub_of_le (Nat.le_of_lt hpN)
  have hfactor := layer_quotient_reconstructs hp
  have hlow : N < 3 * (N - p) := by omega
  have hhigh : 3 * (N - p) < 2 * N := by omega
  constructor
  · calc
      N < 3 * (N - p) := hlow
      _ = 3 * s * quotientCoordinate N s p := by rw [hfactor]; ring
  constructor
  · calc
      3 * s * quotientCoordinate N s p = 3 * (N - p) := by rw [hfactor]; ring
      _ < 2 * N := hhigh
  · exact hpPrime

/-- Exact set equality: filtering the image layer by the quotient factor count
and squarefreeness is the image of the original `quotientClass`. -/
theorem quotientFactorClass_eq_image_quotientClass (N s j : ℕ) :
    quotientFactorClass N s j =
      (quotientClass N s j).image (quotientCoordinate N s) := by
  classical
  ext b
  constructor
  · intro hb
    rcases Finset.mem_filter.mp hb with ⟨hbImage, hbData⟩
    rcases Finset.mem_image.mp hbImage with ⟨p, hpLayer, rfl⟩
    have hsf : Squarefree (N - p) := by
      have hrec := layer_quotient_reconstructs hpLayer
      exact hrec ▸ hbData.1
    apply Finset.mem_image.mpr
    refine ⟨p, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨hpLayer, ⟨hsf, hbData.2⟩⟩
  · intro hb
    rcases Finset.mem_image.mp hb with ⟨p, hpClass, rfl⟩
    rcases Finset.mem_filter.mp hpClass with ⟨hpLayer, hpData⟩
    have hrec := layer_quotient_reconstructs hpLayer
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_image.mpr ⟨p, hpLayer, rfl⟩
    · constructor
      · exact hrec.symm ▸ hpData.1
      · exact hpData.2

/-- The BJS-style quotient class is an exact cardinality-preserving copy of
the original Möbius class; no multiplicities are lost because the quotient
map is injective on a fixed layer. -/
theorem quotientFactorClass_card_eq (N s j : ℕ) :
    (quotientFactorClass N s j).card = (quotientClass N s j).card := by
  classical
  rw [quotientFactorClass_eq_image_quotientClass]
  exact Finset.card_image_iff.mpr (by
    intro p hp q hq heq
    exact quotientCoordinate_injective_on_layer
      (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 heq)

/-- The actual signed Möbius layer sum is exactly the alternating count of
squarefree rough quotient integers with one through four prime factors. -/
theorem layer_signed_sum_eq_alternating_quotient_counts
    (N s : ℕ) (hs : s ∈ stripF N) :
    -(∑ p ∈ layer N s, (ArithmeticFunction.moebius (N - p) : ℝ)) =
      -((quotientFactorClass N s 1).card : ℝ) +
       ((quotientFactorClass N s 2).card : ℝ) -
       ((quotientFactorClass N s 3).card : ℝ) +
       ((quotientFactorClass N s 4).card : ℝ) := by
  rw [actual_layer_signed_sum N s hs]
  rw [← quotientFactorClass_card_eq N s 1,
      ← quotientFactorClass_card_eq N s 2,
      ← quotientFactorClass_card_eq N s 3,
      ← quotientFactorClass_card_eq N s 4]

/-- Every quotient point in the transported class is squarefree and `s`-rough,
with exactly `j` prime factors counted with multiplicity. -/
theorem quotientFactorClass_member_rough_data {N s j b : ℕ}
    (hs : s ∈ stripF N) (hb : b ∈ quotientFactorClass N s j) :
    Squarefree b ∧ s < b.minFac ∧
      ArithmeticFunction.cardFactors b = j := by
  classical
  rcases Finset.mem_filter.mp hb with ⟨hbImage, hbData⟩
  rcases Finset.mem_image.mp hbImage with ⟨p, hpLayer, hpb⟩
  have hrec := layer_quotient_reconstructs hpLayer
  have hsf : Squarefree (N - p) := by
    rw [hrec]
    simpa [hpb] using hbData.1
  obtain ⟨_, hsq, hrough, _, _, _⟩ :=
    actual_layer_quotient_data N p s hpLayer hs hsf
  constructor
  · rw [← hpb]
    simpa [quotientCoordinate] using hsq
  constructor
  · rw [← hpb]
    simpa [quotientCoordinate] using hrough
  · exact hbData.2


end MobiusQuotientClassImage20261218
