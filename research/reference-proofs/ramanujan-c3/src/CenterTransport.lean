import BijectiveTransport
namespace ResearchSupport.Defs.Ramanujan.C3.UnitaryTransport
open GroupModel Module MeasureTheory
noncomputable section
variable {A H V W : Type} [Group A] [TopologicalSpace A]
    [Group H] [TopologicalSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : A →* End ℂ V} {σ : H →* End ℂ W}

def centerMap (e : A ≃ₜ* H) : (A ⧸ Subgroup.center A) →* (H ⧸ Subgroup.center H) :=
  QuotientGroup.map _ _ e.toMonoidHom (by
    intro z hz
    apply Subgroup.mem_center_iff.mpr
    intro b
    obtain ⟨a,rfl⟩ := e.surjective b
    change e a * e z = e z * e a
    rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hz a])

theorem center_continuous (e : A ≃ₜ* H) : Continuous (centerMap e) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp e.continuous

def centerEquiv (e : A ≃ₜ* H) : (A ⧸ Subgroup.center A) ≃ₜ* (H ⧸ Subgroup.center H) where
  toFun := centerMap e
  invFun := centerMap e.symm
  map_mul' := map_mul _
  continuous_toFun := center_continuous e
  continuous_invFun := center_continuous e.symm
  left_inv := by
    intro q
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg QuotientGroup.mk (e.symm_apply_apply a)
  right_inv := by
    intro q
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg QuotientGroup.mk (e.apply_symm_apply a)
