import Conjectures.LanglandsBridges.Assembly.Core.Effective
open LiuInput
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft
attribute [local instance] productTopology
set_option maxHeartbeats 2400000
set_option Elab.async false

/-- Function-field input to the v1 route. A section of the source L-group
and compatibility of the Jordan operation are still required. The image
in the effective target and the exact good locus are constructed here. -/
theorem v1_transfer (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    {G H D : Type} [Group G] [Group H] [Group D] [Finite D]
    [TopologicalSpace H] [T2Space H] [TopologicalSpace D] [DiscreteTopology D]
    (d : W k F →* D) (hd : Continuous d)
    (α : W k F →* MulAut G) (β : D →* MulAut H)
    [TopologicalSpace β.range] [DiscreteTopology β.range]
    (r : SemidirectProduct G (W k F) α →* SemidirectProduct H (W k F) (β.comp d))
    (hr : ∀ x, (r x).right = x.right)
    (hc : Continuous fun w => (r ⟨1,w⟩).left)
    (ha : IsOpen (α.ker : Set (W k F)))
    {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    (π : H →* A) (hp : Continuous π) (hi : Function.Injective π)
    (S R : Set (Point F k)) (hS : (Sᶜ).Finite) (hR : S ⊆ R)
    (s : W k F →* SemidirectProduct G (W k F) α)
    (hs : ∀ w, (s w).right = w)
    (hu : ∀ v ∈ S, ∀ i ∈ inertiaAt k F v, (s i).left = 1)
    (hcont : Continuous fun w => (r (s w)).left)
    (ss : SemidirectProduct G (W k F) α → G)
    (tt : ImageGroup β → ImageGroup β) :
    let p := (projection β).comp (fromWeil β d)
    let ρ := (p.comp r).comp s
    let U := inputPlaces k F α (β.comp d) r S
    let V := goodFor k F R ρ
    let t := fun v => tt (ρ (standardLift k F v).geometric)
    (∀ w, tt (ρ w) = p (r ⟨ss (s w),w⟩)) →
    U.Infinite ∧ (Uᶜ).Finite ∧ U ⊆ V ∧ Continuous ρ ∧
    (∀ w, (ρ w).left = (r (s w)).left ∧ (ρ w).right = β.rangeRestrict (d w)) ∧
    (∀ u, Set.BijOn (projection β) {x | x.right = u} {y | y.right = β.rangeRestrict u}) ∧
    (∀ x y : SemidirectProduct H D β, x.right = y.right →
      ∀ h : H, (projection β y = projection β ⟨h,1⟩ * projection β x *
        (projection β ⟨h,1⟩)⁻¹ ↔ y = (⟨h,1⟩ : SemidirectProduct H D β) * x *
          (⟨h,1⟩ : SemidirectProduct H D β)⁻¹)) ∧
    (∀ v ∈ U, ∀ z : LiftAt k F v, ∀ x,
      Twisted (α (standardLift k F v).geometric)
        (ss (s (standardLift k F v).geometric)) x →
      Twisted ((β.comp d) (standardLift k F v).geometric)
        (t v).left (r ⟨x,z.geometric⟩).left) ∧
    (∃! τ : WeilOver k F (basePlace F k '' V) →* ImageGroup β, Continuous τ ∧
      τ.comp (project k F (basePlace F k '' V)) = ρ) ∧
    Matches k F V ρ tt t ∧ OrdinaryLocal k F V ρ tt t ∧ CuspidalLocal k F V ρ tt t := by
  intro p ρ U V t hj
  have hb : IsOpen ((β.comp d).ker : Set (W k F)) :=
    (isOpen_discrete (β.ker : Set D)).preimage hd
  obtain ⟨hinf,hfin,hsub,hgood⟩ := all_input_places k F α (β.comp d) r π hp hi hr hc ha hb S hS
  have he (w) : (ρ w).left = (r (s w)).left ∧ (ρ w).right = β.rangeRestrict (d w) := by
    refine ⟨rfl,?_⟩
    change β.rangeRestrict (d (r (s w)).right) = _
    rw [hr,hs]
  have hρ : Continuous ρ := by
    apply continuous_induced_rng.mpr
    apply Continuous.prodMk hcont
    change Continuous (fun w => (ρ w).right)
    simp_rw [fun w => (he w).2]
    exact (continuous_of_discreteTopology (f := β.rangeRestrict)).comp hd
  have hur (v) (hv : v ∈ U) : inertiaAt k F v ≤ ρ.ker := by
    intro i hi'
    have hy := hv.2 i hi'
    have hsi : s i = ⟨1,i⟩ := SemidirectProduct.ext (hu v (hsub hv) i hi') (hs i)
    apply MonoidHom.mem_ker.mpr
    apply SemidirectProduct.ext
    · rw [(he i).1,hsi]
      exact hy.2.2
    · rw [(he i).2]
      exact Subtype.ext hy.2.1
  let : T2Space (ImageGroup β) := hausdorff β
  obtain ⟨hinc,ht,hm,ho,hu'⟩ := parameter_local k F full R U
    (hfin.subset (Set.compl_subset_compl.mpr (Set.Subset.trans hsub hR))) hfin ρ hρ tt hur
  refine ⟨hinf,hfin,fun _ h => hinc ⟨hR (hsub h),h⟩,hρ,he,(fibre β).2.1,(fibre β).2.2,?_,ht,hm,ho,hu'⟩
  intro v hv z x hx
  unfold t
  rw [hj]
  exact ((hgood v hv).2 (standardLift k F v) z).2.2.2.2 _ x hx
end DanusWeil.Places
#print axioms DanusWeil.Places.v1_transfer
