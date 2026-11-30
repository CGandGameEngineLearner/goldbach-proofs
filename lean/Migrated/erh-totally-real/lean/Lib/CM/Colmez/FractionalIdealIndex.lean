import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Basic

/-!
# The index of one fractional ideal in another is the absolute norm of the quotient ideal

For fractional ideals `I' ⊆ J ≠ 0` of a number field `E`, the index `[J : I']` of additive groups
is the absolute norm `𝔑(I' J⁻¹)` (`relIndex_eq_absNorm`). This is the degree of the isogeny
"multiplication by `α`" between the complex tori with period lattices `Φ(I)`, `Φ(J)`
(`I' = α I`).
-/

open NumberField FractionalIdeal
open scoped nonZeroDivisors

namespace New.Arakelov

variable {E : Type*} [Field E] [NumberField E]

/-- **The index of a fractional ideal in a larger one.** -/
theorem relIndex_eq_absNorm (I' J : FractionalIdeal (𝓞 E)⁰ E) (hJ : J ≠ 0) (hle : I' ≤ J) :
    (((I' : Submodule (𝓞 E) E).toAddSubgroup.relIndex
      (J : Submodule (𝓞 E) E).toAddSubgroup : ℕ) : ℚ) = absNorm (I' * J⁻¹) := by
  obtain ⟨d, J₀, hd, hJ₀⟩ := exists_eq_spanSingleton_mul J
  have hdE : (algebraMap (𝓞 E) E d) ≠ 0 := by
    rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    exact hd
  -- the integral quotient ideal
  have h𝔞le : I' * J⁻¹ ≤ 1 := by
    calc I' * J⁻¹ ≤ J * J⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hJ
  obtain ⟨𝔞₀, h𝔞₀⟩ := le_one_iff_exists_coeIdeal.mp h𝔞le
  have hI' : I' = spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E d)⁻¹ *
      ((𝔞₀ * J₀ : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) := by
    calc I' = I' * J⁻¹ * J := by rw [mul_assoc, inv_mul_cancel₀ hJ, mul_one]
      _ = (𝔞₀ : FractionalIdeal (𝓞 E)⁰ E) *
          (spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E d)⁻¹ * J₀) := by rw [← h𝔞₀, ← hJ₀]
      _ = spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E d)⁻¹ *
          ((𝔞₀ * J₀ : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) := by
        rw [coeIdeal_mul]
        ring
  have hJ₀0 : J₀ ≠ ⊥ := by
    rintro rfl
    apply hJ
    rw [hJ₀]
    simp
  -- the additive embedding `x ↦ d⁻¹ x` of `𝓞 E` into `E`
  let ψ : 𝓞 E →+ E :=
    (AddMonoidHom.mulLeft (algebraMap (𝓞 E) E d)⁻¹).comp (algebraMap (𝓞 E) E).toAddMonoidHom
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have h : (algebraMap (𝓞 E) E d)⁻¹ * algebraMap (𝓞 E) E x =
        (algebraMap (𝓞 E) E d)⁻¹ * algebraMap (𝓞 E) E y := hxy
    exact FaithfulSMul.algebraMap_injective (𝓞 E) E (mul_left_cancel₀ (inv_ne_zero hdE) h)
  have hmap (K₀ : Ideal (𝓞 E)) :
      ((spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E d)⁻¹ * (K₀ : FractionalIdeal (𝓞 E)⁰ E) :
        FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E).toAddSubgroup =
      K₀.toAddSubgroup.map ψ := by
    ext y
    change y ∈ (spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E d)⁻¹ *
      (K₀ : FractionalIdeal (𝓞 E)⁰ E)) ↔ _
    rw [mem_singleton_mul, AddSubgroup.mem_map]
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨x, hx, rfl⟩ := (mem_coeIdeal _).mp hy'
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨algebraMap (𝓞 E) E x, (mem_coeIdeal _).mpr ⟨x, hx, rfl⟩, rfl⟩
  have h1 : (I' : Submodule (𝓞 E) E).toAddSubgroup = (𝔞₀ * J₀).toAddSubgroup.map ψ := by
    conv_lhs => rw [hI']
    exact hmap _
  have h2 : (J : Submodule (𝓞 E) E).toAddSubgroup = J₀.toAddSubgroup.map ψ := by
    conv_lhs => rw [hJ₀]
    exact hmap _
  rw [h1, h2, AddSubgroup.relIndex_map_map_of_injective _ _ hψ]
  -- indices of ideals are absolute norms
  have hmul := AddSubgroup.relIndex_mul_index
    (H := (𝔞₀ * J₀).toAddSubgroup) (K := J₀.toAddSubgroup)
    (fun _ hx ↦ (Ideal.mul_le_inf.trans inf_le_right) hx)
  have : Infinite (𝓞 E) := Infinite.of_injective (fun n : ℕ ↦ (n : 𝓞 E)) Nat.cast_injective
  have hidx (K₀ : Ideal (𝓞 E)) : K₀.toAddSubgroup.index = Ideal.absNorm K₀ := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot]
  rw [hidx, hidx, map_mul] at hmul
  have hN : Ideal.absNorm J₀ ≠ 0 := fun h ↦ hJ₀0 (Ideal.absNorm_eq_zero_iff.mp h)
  have hrel : (𝔞₀ * J₀).toAddSubgroup.relIndex J₀.toAddSubgroup = Ideal.absNorm 𝔞₀ :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hN) hmul
  rw [hrel, ← h𝔞₀, coeIdeal_absNorm]

end New.Arakelov
