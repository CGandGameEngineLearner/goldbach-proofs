-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.GaloisMarks.UniformErrorLevels

noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G]
  {w n : ℕ} {a b e d h H ℓ ξ ξ' ξ₀ P M x ε : ℝ} {X : L.Sub Unit} {v : L.Place} {ω : PrimePlace L} {p : Nat.Primes}

theorem cost_lengthBound_expect {f : G → L.Place → ℝ → ℝ} (k : ∀ g, HasTotalLengthLeCost H (f g)) : HasTotalLengthLeCost H fun v a => 𝔼 g, f g v a := by
  simpa [Fintype.expect_eq_sum_div_card, inv_mul_eq_div] using (HasTotalLengthLeCost.sum (s := .univ) fun g _ => k g).const_mul (c := (Fintype.card G : ℝ)⁻¹) (by positivity)

namespace Setup
variable (A : Setup D G)

def value (w : ℕ) (ξ ℓ H : ℝ) (X : L.Sub Unit) : ℝ := (𝔼 g, exc X (A.K w ξ ℓ H g)) / co G w ℓ H

def gap (h ξ : ℝ) (k : ℕ) (ω : PrimePlace L) : ℝ := flagDist ω.2 (D.thick h (ξ - A.t) ω) (A.Y ξ 1) (A.Y (ξ + k * log ω.1) (A.F ω ^ k))

structure IsGrid (d : ℝ) (n : ℕ) (τ : ℕ → ℝ) : Prop where
  pos : 0 < d
  mem (k : ℕ) : τ k ∈ Icc (-(2 * A.b) - d + k * d) (-(2 * A.b) + k * d)
  long : 4 * A.b ≤ n * d

variable {A}

variable [Averages L]

omit [Fintype G] in
theorem IsGrid.flagDist {τ} (i : A.IsGrid d n τ) (k : A.BoundsData M) (f : Beyond M ξ) (f' : Beyond M ξ') (r : RegularPlace v) (p : 0 < a) (g u) :
    |flagDist v a (A.Y ξ 1) (A.Y ξ' u) - 2 * (d * ∑ j ∈ .range n, exc (redAt v a (A.Y ξ g (τ j))) (redAt v a (A.Y ξ' (g * u) (τ j))))| ≤ 4 * d := by
  have s {ξ} (f : Beyond M ξ) (g) := ((k.markingAverage_lawSupportedIn f g).map (redMap v a)).mono (Icc_subset_Icc_right (by linarith [i.long] : 2 * A.b ≤ -(2 * A.b) + n * d))
  rw [← Aut.flagDist_smul (A.γ g), A.smul_Y, A.smul_Y, mul_one, r.flagDist_eq p]
  exact (rounds_of_mem i.mem _).dist (by simp) (rounds_of_mem i.mem _) i.pos.le (s f _) (s f' _) (by simp [(isSpec_redMap v a).mean])

namespace Scale
variable [Stepanov L] (c : A.Scale w e) (m : h ∈ Icc e e⁻¹) (f : Beyond (w ^ 5) ξ)
include c m

omit [Averages L] [Stepanov L] [Locals L] [Fintype G] in
theorem const_le (f : Beyond (w ^ 5) P) (k : MeanLE (window D (e ^ 5) P) (x * e ^ 5) fun _ => a) (p : 0 ≤ x) : a ≤ 2 * x := by
  have u := k.integral_le (integrable_const _)
  have := c.gap 5 10
  have v : e ^ 5 / 2 ≤ (window D (e ^ 5) P).real univ := by linarith [c.le.window_mem (c.short m) f]
  obtain n | n := le_total a 0
  · linarith
  · grw [integral_const, smul_eq_mul, ← v] at u; exact le_of_mul_le_mul_left (by linarith) (pow_pos c.pos 5)

include f

end Scale
end Setup
end GaussianFoundations.Motives.Marks
