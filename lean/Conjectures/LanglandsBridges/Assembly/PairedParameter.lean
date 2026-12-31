import Conjectures.LanglandsBridges.Assembly.Component
import Conjectures.LanglandsBridges.Assembly.MinimalSupport
open V1Assembly
open scoped Classical
open LiuJordan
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

open scoped Matrix.Norms.Operator

theorem pairedParameter (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    {G H D : Type} [Group G] [Group H] [Group D] [Finite D]
    [TopologicalSpace H] [T2Space H] [TopologicalSpace D] [DiscreteTopology D]
    (d : W k F →* D) (hd : Continuous d)
    (α : D →* MulAut G) (β : D →* MulAut H)
    [TopologicalSpace β.range] [DiscreteTopology β.range]
    (r : SemidirectProduct G (W k F) (α.comp d) →* SemidirectProduct H (W k F) (β.comp d))
    (hr : ∀ x, (r x).right = x.right)
    (hc : Continuous fun w => (r ⟨1,w⟩).left)
    (S : Set (Point F k)) (hS : (Sᶜ).Finite)
    (s : W k F →* SemidirectProduct G (W k F) (α.comp d))
    (hs : ∀ w, (s w).right = w)
    (hu : ∀ v ∈ S, ∀ i ∈ inertiaAt k F v, (s i).left = 1)
    (hcont : Continuous fun w => (r (s w)).left)
    (X : LiuJordan.Realization (SemidirectProduct G D α))
    (Y : LiuJordan.Realization (ImageGroup β))
    (hy : Continuous fun h : H => (Y.ι (SemidirectProduct.inl h)).val) :
    let ss := fun z => (X.part (fromWeil α d z)).left
    let tt := Y.part
    let p := (projection β).comp (fromWeil β d)
    let ρ := (p.comp r).comp s
    let U := inputPlaces k F (α.comp d) (β.comp d) r S
    let V := goodFor k F S ρ
    let t := fun v => tt (ρ (standardLift k F v).geometric)
    (∃ P : Fin Y.n → Fin Y.n → Poly X.n, ∀ x : SemidirectProduct G D α, ∀ i j,
      (Y.ι (p (r ⟨x.left,1⟩))).val i j = eval (X.ι x) (P i j)) →
    (∀ w, Semi (Y.ι (p (r ⟨1,w⟩)))) →
    ∀ A : LeviFamily Y, ∃ T : MinimalSupport A ρ,
      U.Infinite ∧ (Uᶜ).Finite ∧ U ⊆ V ∧ Continuous ρ ∧
      (∀ v ∈ U, inertiaAt k F v ≤ T.parameter.ker) ∧
      (∀ v ∈ U, ∀ z : LiftAt k F v,
        (T.ss z.geometric).val = t v ∧
        (T.ss z.geometric).val.right = β.rangeRestrict (d (standardLift k F v).geometric) ∧
        V1Assembly.Twisted ((β.comp d) (standardLift k F v).geometric)
          (T.ss z.geometric).val.left
          (r ⟨ss (s (standardLift k F v).geometric),z.geometric⟩).left) := by
  intro ss tt p ρ U V t reg hsemi A
  obtain ⟨hinf,hfin,hsub,hcontρ,he,_,_,hloc,_,hm,_,_⟩ :=
    direct_transfer k F full d hd α β r hr hc S S hS (Set.Subset.refl _) s hs hu hcont X Y hy reg hsemi
  obtain ⟨T⟩ := MinimalSupport.existsSupport A ρ
  refine ⟨T,hinf,hfin,hsub,hcontρ,?_,?_⟩
  · intro v hv
    rw [T.exactKernel]
    exact hm.unramified v (hsub hv)
  intro v hv z
  have hz : (T.ss z.geometric).val = t v := hm.value v (hsub hv) z
  refine ⟨hz,?_,?_⟩
  · rw [hz]
    let w := (standardLift k F v).geometric
    let φ := fun x : SemidirectProduct G D α => p (r ⟨x.left,1⟩)
    let τ := (p.comp r).comp (SemidirectProduct.inr :
      W k F →* SemidirectProduct G (W k F) (α.comp d))
    have hm (g : G) (v : W k F) : p (r ⟨g,v⟩) = p (r ⟨g,1⟩) * τ v := by
      have e : (⟨g,v⟩ : SemidirectProduct G (W k F) (α.comp d)) =
          ⟨g,1⟩ * ⟨1,v⟩ := by ext <;> simp
      rw [e,map_mul,map_mul]
      rfl
    have hpow (l : ℕ) : (ρ w)^l = φ ((fromWeil α d (s w))^l) * (τ w)^l := by
      rw [← map_pow,← map_pow,← map_pow,← map_pow]
      change p (r (s (w^l))) = p (r ⟨(s (w^l)).left,1⟩) * τ (w^l)
      exact (congrArg (p.comp r) (show s (w^l) = ⟨(s (w^l)).left,w^l⟩ from
        SemidirectProduct.ext rfl (hs _))).trans (hm _ _)
    have ej : Y.part (ρ w) = p (r ⟨ss (s w),w⟩) :=
      (X.paired_part Y φ reg _ (τ w) (ρ w) (hsemi w) hpow).trans (hm _ w).symm
    change (Y.part (ρ w)).right = _
    rw [ej]
    exact congrArg (fun a => β.rangeRestrict (d a)) (hr ⟨ss (s w),w⟩)
  · rw [hz]
    exact V1Assembly.Twisted.reverse (hloc v hv z _ ⟨1,by simp; rfl⟩)
#print axioms pairedParameter
end DanusWeil.Places
