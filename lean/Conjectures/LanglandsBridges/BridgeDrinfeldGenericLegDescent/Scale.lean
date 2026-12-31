import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.BoundNorm
namespace GD

variable {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
    (B : IntermediateField k Ω) (t : Ω) (σ : Ω ≃ₐ[k] Ω)
    (hb : ∀ b ∈ B, σ b = b ^ Fintype.card k) (hs : σ t = t)
open scoped Pointwise

theorem scale (ht : Transcendental B t) (z : Ω) (ha : IsAlgebraic (Algebra.adjoin B {t}) z) :
    ∃ (c : Ω) (d : ℕ), c ≠ 0 ∧ c ∈ Algebra.adjoin B {t} ∧
      IsIntegral (Algebra.adjoin B {t}) (c*z) ∧
      IsIntegral (Algebra.adjoin B {t⁻¹}) ((t⁻¹)^d*(c*z)) := by
  let A := Algebra.adjoin B ({t} : Set Ω)
  let R := Algebra.adjoin B ({t⁻¹} : Set Ω)
  obtain ⟨a,ha0,haz⟩ := ha.exists_integral_multiple
  change IsIntegral A (a.val*z) at haz
  have h' : IsAlgebraic R (a.val*z) := by
    apply IntermediateField.isAlgebraic_adjoin_iff.mp
    rw [invField]
    exact IntermediateField.isAlgebraic_adjoin_iff.mpr haz.isAlgebraic
  obtain ⟨b,hb0,hbz⟩ := h'.exists_integral_multiple
  change IsIntegral R (b.val*(a.val*z)) at hbz
  have ht0 := ht.ne_zero
  have hsub : t • ({t⁻¹} : Set Ω) ⊆ (A : Set Ω) := by
    rw [Set.smul_set_singleton,smul_eq_mul,mul_inv_cancel₀ ht0]
    exact Set.singleton_subset_iff.mpr A.one_mem
  obtain ⟨n,hn⟩ := Algebra.pow_smul_mem_of_smul_subset_of_mem_adjoin
    t {t⁻¹} A hsub b.property (Algebra.self_mem_adjoin_singleton B t)
  have he : t^n * b.val ∈ A := hn n le_rfl
  refine ⟨t^n * b.val * a.val,n,mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht0)
    (fun h => hb0 (Subtype.ext h))) (fun h => ha0 (Subtype.ext h)), A.mul_mem he a.property,?_,?_⟩
  · rw [mul_assoc]
    exact (show IsIntegral A (algebraMap A Ω (⟨_,he⟩ : A)) from isIntegral_algebraMap).mul haz
  · rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_pow,inv_mul_cancel₀ ht0,one_pow,one_mul,mul_assoc]
    exact hbz

include hb hs in
theorem mapsAdjoin : ∀ b ∈ Algebra.adjoin B {t}, σ b ∈ Algebra.adjoin B {t} := by
  let A := Algebra.adjoin B ({t} : Set Ω)
  intro b h
  induction h using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx,hs]; exact Algebra.self_mem_adjoin_singleton B t
  | algebraMap a =>
    change σ a.val ∈ A
    rw [hb _ a.property]
    exact A.pow_mem (A.algebraMap_mem a) _
  | add x y _ _ h1 h2 => rw [map_add]; exact A.add_mem h1 h2
  | mul x y _ _ h1 h2 => rw [map_mul]; exact A.mul_mem h1 h2

include hb hs in
theorem mapsIntegral (x : Ω) (h : IsIntegral (Algebra.adjoin B {t}) x) :
    IsIntegral (Algebra.adjoin B {t}) (σ x) := by
  let A := Algebra.adjoin B ({t} : Set Ω)
  let r : A →+* A := (σ.toRingEquiv.toRingHom.comp A.val.toRingHom).codRestrict
    A.toSubring (fun a => mapsAdjoin B t σ hb hs _ a.property)
  exact IsIntegral.map_of_comp_eq r σ.toRingEquiv.toRingHom rfl h

include hb hs in
theorem integralIterate {z : Ω} {d : ℕ}
    (h1 : IsIntegral (Algebra.adjoin B {t}) z)
    (h2 : IsIntegral (Algebra.adjoin B {t⁻¹}) ((t⁻¹)^d*z)) (n : ℕ) :
    IsIntegral (Algebra.adjoin B {t}) ((σ ^ n) z) ∧
    IsIntegral (Algebra.adjoin B {t⁻¹}) ((t⁻¹)^d * (σ ^ n) z) := by
  induction n with
  | zero => exact ⟨h1,h2⟩
  | succ n ih =>
    rw [pow_succ',AlgEquiv.mul_apply]
    refine ⟨mapsIntegral B t σ hb hs _ ih.1,?_⟩
    have e := mapsIntegral B t⁻¹ σ hb (by rw [map_inv₀,hs]) _ ih.2
    rwa [map_mul,map_pow,map_inv₀,hs] at e
end GD
