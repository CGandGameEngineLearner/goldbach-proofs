
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.SchurCharacter
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.SchurHecke


/-!
# The Casselman–Shalika formula on the torus

The Hecke recursions are evaluated at dominant coweights. The value at
the identity fixes the normalization, including when the product of root
factors vanishes. We never divide by that product.
-/

noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ} {Q : ℂ} {z : Fin n → ℂ}

/-- Product over positive roots in the Jacquet normalization. -/
def gk (q : ℂ) (z : Fin n → ℂ) : ℂ :=
  ∏ i, ∏ j, if i < j then 1 - q⁻¹ * z i * (z j)⁻¹ else 1

/-- Casselman–Shalika candidate on all integral coweights. -/
def cs (Q : ℂ) (z : Fin n → ℂ) : (Fin n → ℤ) → ℂ :=
  twist Q (fun μ => gk (Q ^ 2) z * χ z μ)

theorem cs_value (Q : ℂ) (z : Fin n → ℂ) (μ : Fin n → ℤ) :
    cs Q z μ = halfModulus Q μ * gk (Q ^ 2) z * χ z μ :=
  (mul_assoc _ _ _).symm

theorem cs_weyl (Q : ℂ) (hz : ∀ i, z i ≠ 0) (hinj : Function.Injective z)
    {μ : Fin n → ℤ} (hμ : Antitone μ) :
    cs Q z μ = halfModulus Q μ * gk (Q ^ 2) z * (weyl z μ / weyl z 0) := by
  rw [cs_value, weyl_formula hz hinj hμ]

theorem cs_zero (Q : ℂ) (hz : ∀ i, z i ≠ 0) :
    cs Q z 0 = gk (Q ^ 2) z := by
  rw [cs_value, χ_zero hz, halfModulus_zero, one_mul, mul_one]

theorem cs_off (Q : ℂ) (hz : ∀ i, z i ≠ 0) (μ : Fin n → ℤ) (hμ : ¬Antitone μ) :
    cs Q z μ = 0 := by rw [cs_value, χ_off hz μ hμ, mul_zero]

/-- All minuscule Hecke equations, with the q^(r(n-r)/2) normalization. -/
theorem cs_eigen (hQ : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (r : ℕ) :
    hecke Q r (cs Q z) μ = Q ^ (r * (n-r)) * e z r * cs Q z μ := by
  rw [cs, eigen_iff hQ, ← mul_sum, pieri hz μ hμ]
  exact mul_left_comm _ _ _

/-- Undo the modular twist. This step only divides by powers of Q. -/
def untwist (Q : ℂ) (W : (Fin n → ℤ) → ℂ) (μ : Fin n → ℤ) : ℂ :=
  W μ / halfModulus Q μ

theorem twist_untwist (hQ : Q ≠ 0) (W : (Fin n → ℤ) → ℂ) :
    twist Q (untwist Q W) = W := by
  funext μ
  exact mul_div_cancel₀ (W μ) (halfModulus_ne hQ μ)

/-- A spherical eigenfunction is determined by its seed. This version
also applies to Whittaker functionals in other normalizations. -/
theorem hecke_formula (hn : n ≠ 0) (hQ : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    {W : (Fin n → ℤ) → ℂ} (hW : ∀ μ, ¬Antitone μ → W μ = 0)
    (hr : ∀ μ, Antitone μ → ∀ r, 1 ≤ r → r ≤ n →
      hecke Q r W μ = Q ^ (r * (n-r)) * e z r * W μ) :
    W = twist Q (fun μ => W 0 * χ z μ) := by
  have hu : untwist Q W = fun μ => W 0 * χ z μ := by
    refine unique hn (e_ne hz) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [untwist, hW μ hμ, zero_div]
    · intro μ hμ
      rw [χ_off hz μ hμ, mul_zero]
    · intro μ hμ r hr1 hrn
      rw [← eigen_iff hQ, twist_untwist hQ]
      exact hr μ hμ r hr1 hrn
    · intro μ hμ r _ _
      rw [← mul_sum, pieri hz μ hμ]
      exact mul_left_comm _ _ _
    · rw [untwist, halfModulus_zero, χ_zero hz, div_one, mul_one]
  rw [← hu, twist_untwist hQ]

theorem cs_unique (hn : n ≠ 0) (hQ : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    {W : (Fin n → ℤ) → ℂ} (hW : ∀ μ, ¬Antitone μ → W μ = 0)
    (hr : ∀ μ, Antitone μ → ∀ r, 1 ≤ r → r ≤ n →
      hecke Q r W μ = Q ^ (r * (n-r)) * e z r * W μ)
    (h0 : W 0 = gk (Q^2) z) : W = cs Q z := by
  exact (hecke_formula hn hQ hz hW hr).trans (by rw [h0]; rfl)

end LanglandsAutomorphic.GodementJacquetCS.CS
