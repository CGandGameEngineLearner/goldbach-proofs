import Specialize182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open PowerSeries
noncomputable section
variable {k R : Type} [Field k] [CommRing R]

variable [IsDomain R]
theorem series_injective (f : PowerSeries k →+* R) (hx : f X ≠ 0) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro p hp
  by_contra hn
  have h : IsUnit p.divXPowOrder := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    exact constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hn
  apply (mul_ne_zero (pow_ne_zero p.order.toNat hx) (h.map f).ne_zero)
  rw [← map_pow,← map_mul,X_pow_order_mul_divXPowOrder,hp]

variable (I : Ideal R) [IsAdicComplete I R] (j : k →+* R) (u : R)
  (hu : u ∈ I) (hn : u ≠ 0) (hg : Ideal.span {u} = I)
  (hs : Function.Surjective ((Ideal.Quotient.mk I).comp j))

omit [IsDomain R] in
include hg hs in
theorem series_surjective : Function.Surjective (develop I j u hu) := by
  let J : Ideal (PowerSeries k) := Ideal.span {X}
  have h : J.map (develop I j u hu) = I := by
    unfold J
    rw [Ideal.map_span,Set.image_singleton,develop_X,hg]
  have hh : IsHausdorff (J.map (develop I j u hu)) R := by rw [h]; infer_instance
  apply surjective_of_mk_map_comp_surjective (I := J)
  rw [h]
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨C x,by rw [RingHom.comp_apply,develop_C]; rfl⟩

def coordinate (hn : u ≠ 0) (hg : Ideal.span {u} = I)
    (hs : Function.Surjective ((Ideal.Quotient.mk I).comp j)) :
    PowerSeries k ≃+* R :=
  RingEquiv.ofBijective (develop I j u hu)
    ⟨series_injective _ (by rw [develop_X]; exact hn),series_surjective I j u hu hg hs⟩
#print axioms coordinate
