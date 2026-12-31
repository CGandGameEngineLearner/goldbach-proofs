import Conjectures.LanglandsBridges.Assembly.Core.Effective
import Conjectures.LanglandsBridges.Assembly.Core.SingleLift
open LiuJordan
open LiuInput
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft

set_option maxHeartbeats 2400000
set_option Elab.async false

open scoped Matrix.Norms.Operator

/-- Transport of semisimple parts and all good-place comparisons is algebraic.
Continuity is needed only for the admissible twist and finite action.
The optional descent conclusion is available in any Hausdorff coefficient
topology for which the parameter is continuous. -/
theorem algebraic_transfer (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    {G H D : Type} [Group G] [Group H] [Group D] [Finite D]
    [TopologicalSpace H] [TopologicalSpace D] [DiscreteTopology D]
    (d : W k F →* D) (hd : Continuous d)
    (α : D →* MulAut G) (β : D →* MulAut H)
    (r : SemidirectProduct G (W k F) (α.comp d) →* SemidirectProduct H (W k F) (β.comp d))
    (hr : ∀ x, (r x).right = x.right)
    (hc : Continuous fun w => (r ⟨1,w⟩).left)
    (S R : Set (Point F k)) (hS : (Sᶜ).Finite) (hR : S ⊆ R)
    (s : W k F →* SemidirectProduct G (W k F) (α.comp d))
    (hs : ∀ w, (s w).right = w)
    (hu : ∀ v ∈ inputPlaces k F (α.comp d) (β.comp d) r S, ∀ i ∈ inertiaAt k F v, (s i).left = 1)
    (X : LiuJordan.Realization (SemidirectProduct G D α))
    (Y : LiuJordan.Realization (ImageGroup β))
    (hy : Continuous fun h : H => (Y.ι (SemidirectProduct.inl h)).val) :
    let ss := fun z => (X.part (fromWeil α d z)).left
    let tt := Y.part
    let p := (projection β).comp (fromWeil β d)
    let ρ := (p.comp r).comp s
    let U := inputPlaces k F (α.comp d) (β.comp d) r S
    let V := goodFor k F R ρ
    let t := fun v => tt (ρ (standardLift k F v).geometric)
    (∃ P : Fin Y.n → Fin Y.n → Poly X.n, ∀ x : SemidirectProduct G D α, ∀ i j,
      (Y.ι (p (r ⟨x.left,1⟩))).val i j = eval (X.ι x) (P i j)) →
    (∀ v ∈ U, Semi (Y.ι (p (r ⟨1,(standardLift k F v).geometric⟩)))) →
    U.Infinite ∧ (Uᶜ).Finite ∧ U ⊆ V ∧
    (∀ w, (ρ w).left = (r (s w)).left ∧ (ρ w).right = β.rangeRestrict (d w)) ∧
    (∀ u, Set.BijOn (projection β) {x | x.right = u} {y | y.right = β.rangeRestrict u}) ∧
    (∀ x y : SemidirectProduct H D β, x.right = y.right →
      ∀ h : H, (projection β y = projection β ⟨h,1⟩ * projection β x *
        (projection β ⟨h,1⟩)⁻¹ ↔ y = (⟨h,1⟩ : SemidirectProduct H D β) * x *
          (⟨h,1⟩ : SemidirectProduct H D β)⁻¹)) ∧
    (∀ v ∈ U, ∀ z : LiftAt k F v, ∀ x,
      Twisted ((α.comp d) (standardLift k F v).geometric)
        (ss (s (standardLift k F v).geometric)) x →
      Twisted ((β.comp d) (standardLift k F v).geometric)
        (t v).left (r ⟨x,z.geometric⟩).left) ∧
    (∀ (B : Type) [Group B] [TopologicalSpace B] [T2Space B] (ι : ImageGroup β →* B),
      Continuous (ι.comp ρ) → ∃! τ : WeilOver k F (basePlace F k '' V) →* B, Continuous τ ∧
      τ.comp (project k F (basePlace F k '' V)) = ι.comp ρ) ∧
    Matches k F V ρ tt t ∧ OrdinaryLocal k F V ρ tt t ∧ CuspidalLocal k F V ρ tt t := by
  intro ss tt p ρ U V t reg hsemi
  let π := (Units.coeHom _).comp (Y.ι.comp (SemidirectProduct.inl : H →* ImageGroup β))
  have hi : Function.Injective π := Units.val_injective.comp
    (Y.faithful.comp SemidirectProduct.inl_injective)
  have ha : IsOpen ((α.comp d).ker : Set (W k F)) :=
    (isOpen_discrete (α.ker : Set D)).preimage hd
  have hb : IsOpen ((β.comp d).ker : Set (W k F)) :=
    (isOpen_discrete (β.ker : Set D)).preimage hd
  obtain ⟨hinf,hfin,hsub,hgood⟩ :=
    all_input_places k F (α.comp d) (β.comp d) r π hy hi hr hc ha hb S hS
  have he (w) : (ρ w).left = (r (s w)).left ∧ (ρ w).right = β.rangeRestrict (d w) := by
    refine ⟨rfl,?_⟩
    change β.rangeRestrict (d (r (s w)).right) = _
    rw [hr,hs]
  have inc : U ⊆ V := by
    intro v hv
    refine ⟨hR (hsub hv),?_⟩
    intro i hi'
    have hy' := hv.2 i hi'
    have hsi : s i = ⟨1,i⟩ := SemidirectProduct.ext (hu v hv i hi') (hs i)
    apply MonoidHom.mem_ker.mpr
    apply SemidirectProduct.ext
    · rw [(he i).1,hsi]
      exact hy'.2.2
    · rw [(he i).2]
      exact Subtype.ext hy'.2.1
  have hm' : Matches k F V ρ tt t := by
    refine ⟨hfin.subset (Set.compl_subset_compl.mpr inc),fun _ hv => hv.2,?_,?_⟩
    · intro v hv z
      exact congrArg tt (ArithmeticLift.independent (fun i => (charts k F (Atlas.R (reciprocalChart k F)) i).valuation)
        v ρ hv.2 z (standardLift k F v))
    · intro v hv A hA
      obtain ⟨hne,g,hg⟩ := align_prolongation k F v A hA
      refine ⟨hne,fun z => ⟨g,?_⟩⟩
      rw [← map_inv, ← map_mul, ← map_mul]
      exact aligned_value k F hg ρ hv.2 z (standardLift k F v)
  refine ⟨hinf,hfin,inc,he,(fibre β).2.1,(fibre β).2.2,?_,?_,hm',
    hm'.ordinaryLocal k F,hm'.cuspidalLocal k F⟩
  · intro v hv z x hx
    let w := (standardLift k F v).geometric
    have htw : Semi (Y.ι ((p.comp r) ⟨1,(s w).right⟩)) := by
      rw [hs]
      exact hsemi v hv
    have hj := LiuJordan.single_lift α d (fromWeil α d) (fun _ => rfl) (p.comp r)
      X Y reg (s w) htw
    rw [hs] at hj
    change Twisted _ (Y.part ((p.comp r) (s w))).left _
    rw [hj]
    exact ((hgood v hv).2 (standardLift k F v) z).2.2.2.2 _ x hx
  · intro B _ _ _ ι hc'
    apply (unramified_iff k F full (charts k F (Atlas.R (reciprocalChart k F))) (basePlace F k) V
      (restricts F k) B (ι.comp ρ) hc').mp
    intro v hv i hi'
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hv.2 hi'),map_one]
end DanusWeil.Places
#print axioms DanusWeil.Places.algebraic_transfer
