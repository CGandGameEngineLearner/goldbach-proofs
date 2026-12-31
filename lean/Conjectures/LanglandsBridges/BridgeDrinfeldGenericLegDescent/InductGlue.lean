import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.ExtendCore
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Tensor

namespace GD
open scoped TensorProduct

theorem algUnder {C L Ω : Type} [Field C] [Field L] [Field Ω] [Algebra C L] [Algebra C Ω]
    (u : L →ₐ[C] Ω) (t a : L)
    (ha : IsAlgebraic (Algebra.adjoin C {u t}) (u a)) :
    IsAlgebraic (Algebra.adjoin C {t}) a := by
  let A := Algebra.adjoin C ({t} : Set L)
  let B := Algebra.adjoin C ({u t} : Set Ω)
  have h : A.map u = B := u.map_adjoin_singleton t
  let f : A →+* B := ((u.comp A.val).codRestrict B
    (fun z => h.le ⟨z.val,z.property,rfl⟩)).toRingHom
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨z,hz,he⟩ := h.ge y.property
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  exact ha.of_ringHom_of_comp_eq f u.toRingHom hf u.injective rfl

set_option maxHeartbeats 400000 in
theorem legGlue {C D Ω : Type} [Field C] [Field D] [Field Ω]
    [Algebra C D] [Algebra C Ω] [Algebra D Ω] [IsScalarTower C D Ω]
    [IsAlgClosed C] [IsAlgClosed Ω] (t : Ω) (ht : Transcendental D t)
    (hΩ : ∀ z : Ω, IsAlgebraic (Algebra.adjoin D {t}) z)
    (τ : Ω ≃ₐ[C] Ω) (hτ : τ t = t) :
    ∃ g : Ω ≃ₐ[D] Ω, ∀ y : Ω, IsAlgebraic (Algebra.adjoin C {t}) y → g y = τ y := by
  let K := IntermediateField.adjoin C ({t} : Set Ω)
  let L := algebraicClosure K Ω
  have hfix (z : Ω) (hz : z ∈ K) : τ z = z := by
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz => rwa [Set.mem_singleton_iff.mp hz]
    | algebraMap => exact τ.commutes _
    | inv z _ ih => rw [map_inv₀,ih]
    | add z w _ _ ih jh => rw [map_add,ih,jh]
    | mul z w _ _ ih jh => rw [map_mul,ih,jh]
  let τ' : Ω ≃ₐ[K] Ω := { τ.toRingEquiv with commutes' := fun z => hfix z.val z.property }
  let v := (τ'.restrictNormal L).restrictScalars C
  let u : L →ₐ[C] Ω := L.val.restrictScalars C
  let t' : L := ⟨t,mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap
    (⟨t,IntermediateField.subset_adjoin C _ (Set.mem_singleton _)⟩ : K))⟩
  have hL (a : L) : IsAlgebraic (Algebra.adjoin C {t'}) a :=
    algUnder u t' a (IntermediateField.isAlgebraic_adjoin_iff.mp
      (mem_algebraicClosure_iff.mp a.property))
  haveI : IsDomain (D ⊗[C] L) := tensorDomain C D L
  obtain ⟨g,hg⟩ := lift_one u t' hL ht hΩ v
  refine ⟨g, fun y hy => ?_⟩
  let b : L := ⟨y,mem_algebraicClosure_iff.mpr
    (IntermediateField.isAlgebraic_adjoin_iff.mpr hy)⟩
  exact (hg b).trans (τ'.restrictNormal_commutes L b)

end GD
