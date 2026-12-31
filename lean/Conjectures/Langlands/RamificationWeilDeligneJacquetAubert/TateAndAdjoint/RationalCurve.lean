
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.Residue
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The finite part of an effective divisor of the rational function field
is specified by a monic polynomial. The second coordinate counts infinity. -/
noncomputable section
open Filter Topology
namespace LanglandsAutomorphic.TateAndAdjoint

namespace RationalCurve

variable (k : Type*) [Field k] [Fintype k]

def finitePart (n : ℕ) := {p : Polynomial k // p.Monic ∧ p.natDegree = n}

theorem count (n : ℕ) : Nat.card (finitePart k n) = Fintype.card k ^ n := by
  unfold finitePart
  rw [Nat.card_congr ((Polynomial.monicEquivDegreeLT (R := k) n).trans
    (Polynomial.degreeLTEquiv k n).toEquiv), Nat.card_fun]
  simp

def weight (u : ℂ) (nm : ℕ × ℕ) :=
  (Nat.card (finitePart k nm.1) : ℂ) * u ^ (nm.1 + nm.2)

def zeta (q u : ℂ) := 1 / ((1 - u) * (1 - q * u))

theorem divisor_series {u : ℂ} (hu : ‖u‖ < 1)
    (hqu : ‖(Fintype.card k : ℂ) * u‖ < 1) :
    HasSum (weight k u) (zeta (Fintype.card k) u) := by
  have A := hasSum_geometric_of_norm_lt_one hqu
  have B := hasSum_geometric_of_norm_lt_one hu
  have C := A.mul B (summable_mul_of_summable_norm (by
    simp only [norm_pow]; exact (hasSum_geometric_of_lt_one (norm_nonneg _) hqu).summable)
    (by simp only [norm_pow]; exact (hasSum_geometric_of_lt_one (norm_nonneg _) hu).summable))
  rw [zeta, one_div, mul_inv, mul_comm]
  refine C.congr_fun (fun p => ?_)
  simp [weight, count, pow_add, mul_pow, mul_assoc]

variable {q u : ℂ}

theorem functional_equation (hq : q ≠ 0) (hu : u ≠ 0) :
    zeta q (q⁻¹ * u⁻¹) = q * u ^ 2 * zeta q u := by
  have e : (1 - q⁻¹ * u⁻¹) * (1 - q * (q⁻¹ * u⁻¹)) =
      (1 - u) * (1 - q * u) / (q * u ^ 2) := by field_simp; ring
  rw [zeta, zeta, e, one_div, inv_div, div_eq_mul_inv, one_div]

theorem ordinary_residues (hq : q ≠ 0) (hn : q ≠ 1) :
    SimplePart (zeta q) 1 (1 / (q - 1)) ∧
    SimplePart (zeta q) q⁻¹ (-(1 / (q - 1))) := by
  have h₁ := SimplePart.pullback (δ := 1) one_ne_zero (a := 1) one_ne_zero 1 1 (by simp)
  have h₂ := SimplePart.pullback (δ := 1) one_ne_zero (inv_ne_zero hq) q 1 (by simp [hq])
  have c₁ : ContinuousAt (fun x : ℂ => (1 - q * x)⁻¹) 1 := by
    have e : 1 - q * 1 ≠ 0 := by rw [mul_one]; exact sub_ne_zero.mpr hn.symm
    fun_prop (disch := assumption)
  have c₂ : ContinuousAt (fun x : ℂ => (1 - x)⁻¹) q⁻¹ := by
    have e : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt inv_eq_one.mp hn))
    fun_prop (disch := assumption)
  unfold SimplePart at *
  constructor
  · have h := h₁.mul (c₁.continuousWithinAt (s := {1}ᶜ)).tendsto
    simp only [pow_one, one_mul, Nat.cast_one, div_one, mul_one, one_div] at h
    rw [show 1 / (q - 1) = -1 * (1 - q)⁻¹ by rw [← neg_sub 1 q, one_div, inv_neg, neg_one_mul]]
    simpa only [zeta, one_div, mul_inv, mul_assoc] using h
  · have h := h₂.mul (c₂.continuousWithinAt (s := {q⁻¹}ᶜ)).tendsto
    simp only [pow_one, Nat.cast_one, div_one, mul_one, one_div] at h
    have he : -(1 / (q - 1)) = -q⁻¹ * (1 - q⁻¹)⁻¹ := by
      rw [show 1 - q⁻¹ = (q - 1) / q by field_simp, inv_div]
      field_simp
    rw [he]
    apply h.congr'
    exact Eventually.of_forall fun x => by simp only [zeta, one_div, mul_inv]; ring

/-- The proposed signs fail already over the binary field. -/
theorem binary_sign_obstruction :
    ¬ SimplePart (zeta 2) 1 (-1) ∧ ¬ SimplePart (zeta 2) (2 : ℂ)⁻¹ 1 := by
  obtain ⟨a,b⟩ := ordinary_residues (q := 2) (by norm_num) (by norm_num)
  constructor
  · intro h
    have := a.unique h
    norm_num at this
  · intro h
    have := b.unique h
    norm_num at this

/-- The unitary degree character (-1)^deg moves the residue to -1. -/
theorem twist_obstruction :
    SimplePart (fun x => zeta 2 (-x)) (-1) (-1) := by
  have h := (ordinary_residues (q := 2) (by norm_num) (by norm_num)).1
  unfold SimplePart at *
  have t : Tendsto (fun x : ℂ => -x) (𝓝[≠] (-1)) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using ((continuousAt_neg (x := (-1 : ℂ))).continuousWithinAt (s := {-1}ᶜ)).tendsto
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa [neg_eq_iff_eq_neg] using hx
  have ht := (h.comp t).neg
  rw [show -(1 / ((2 : ℂ) - 1)) = -1 by norm_num] at ht
  apply ht.congr'
  exact Eventually.of_forall fun x => by simp; ring

end RationalCurve

end LanglandsAutomorphic.TateAndAdjoint

