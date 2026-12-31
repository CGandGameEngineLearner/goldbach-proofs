import Conjectures.LanglandsBridges.Assembly.AdelicRealization
import Conjectures.LanglandsBridges.Assembly.GlobalParameter
open V1Assembly LiuInput LiuJordan
namespace V1Assembly
structure LeviModel {H D : Type} [Group H] [Group D] {β : D →* MulAut H}
    (Y : Realization (ImageGroup β)) (M : Subgroup (ImageGroup β)) (fr : D)
    (G Λ W : Type) [AddCommGroup Λ] [Group W] [Fintype W] where
  σ : W →* MulAut (Multiplicative Λ)
  poly : G → MonoidAlgebra ℂ (Multiplicative Λ)
  ht : Multiplicative Λ → ℕ
  stable : ∀ w m, ht (σ w m) = ht m
  inv : ∀ j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (poly j) = poly j
  tri : ∀ m, ∃ j, (poly j).coeff m ≠ 0 ∧ ∀ x, (poly j).coeff x ≠ 0 →
        ht x < ht m ∨ ∃ w, x = σ w m
  torus : (Multiplicative Λ →* ℂˣ) → H
  weyl : ∀ s t, (∃ w, ∀ m, s m = t (σ w m)) → Twisted (β fr) (torus s) (torus t)
  label : ↥M → Multiplicative Λ →* ℂˣ
  classify : ∀ m : ↥M, Semi (Y.ι m.val) → m.val.right = β.rangeRestrict fr →
    Twisted (β fr) (torus (label m)) m.val.left
end V1Assembly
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
set_option maxHeartbeats 9500000
set_option Elab.async false

open scoped Matrix.Norms.Operator

theorem globalTransfer (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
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
    (∃ P : Poly Y.n, ∀ x : ImageGroup β, eval (Y.ι x) P = if x.right = 1 then 1 else 0) →
    ∀ family : LeviFamily Y, ∃ T : MinimalSupport family ρ,
      U.Infinite ∧ (Uᶜ).Finite ∧ U ⊆ V ∧ Continuous ρ ∧
      Continuous T.parameter ∧
      (∃! ψ : WeilOver k F (basePlace F k '' U) →* T.M, Continuous ψ ∧
        ψ.comp (project k F (basePlace F k '' U)) = T.parameter) ∧
      (∀ v ∈ U, inertiaAt k F v ≤ T.parameter.ker) ∧
      (∀ v ∈ U, ∀ z : LiftAt k F v, (T.ss z.geometric).val = t v) ∧
      let Rmap : WeilMap G H (W k F) := ⟨α.comp d,β.comp d,r,hr⟩
      let fr := fun i : U => (standardLift k F i.val).geometric
      ∀ (Groups : Point F k → Type) [∀ i, Group (Groups i)] [∀ i, TopologicalSpace (Groups i)]
        [∀ i, IsTopologicalGroup (Groups i)] [∀ i, T2Space (Groups i)]
        (K : ∀ i, Subgroup (Groups i))
        (Λ Ω : U → Type) [∀ i, AddCommGroup (Λ i)] [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
        (model : ∀ i : U, LeviModel Y T.M (d (fr i)) (Groups i.val) (Λ i) (Ω i)),
      ∃ places : ∀ i : U, UnramifiedChart Rmap (Groups i.val) (Λ i) (Ω i),
      (∀ i, (places i).inertia = inertiaAt k F i.val ∧ (places i).fr = fr i ∧
        (places i).source = ss (s (fr i)) ∧ (places i).z = (model i).label (T.ss (fr i)) ∧
        (places i).torus = (model i).torus ∧ (places i).poly = (model i).poly ∧
        (places i).σ = (model i).σ) ∧
      AdelicRealization (Point F k) Groups K U G H (W k F) Rmap Λ Ω places := by
  classical
  intro ss tt p ρ U V t reg hsemi hcomp family
  obtain ⟨T,hinf,hfin,hsub,hρ,hur,hloc⟩ :=
    minimal_parameter k F full d hd α β r hr hc S hS s hs hu hcont X Y hy reg hsemi hcomp family
  let _ : T2Space (ImageGroup β) := hausdorff β
  have cont : Continuous T.parameter := hρ.subtype_mk _
  have desc := (unramified_iff k F full (charts k F (Atlas.R (reciprocalChart k F))) (basePlace F k) U
    (restricts F k) T.M T.parameter cont).mp hur
  refine ⟨T,hinf,hfin,hsub,hρ,cont,desc,hur,fun v hv z => (hloc v hv z).1,?_⟩
  intro Rmap fr Groups _ _ _ _ K Λ Ω _ _ _ model
  let places : ∀ i : U, UnramifiedChart Rmap (Groups i.val) (Λ i) (Ω i) := fun i => {
    inertia := inertiaAt k F i.val
    fr := fr i
    srcUnram := fun x hx => (i.property.2 x hx).1
    tgtUnram := fun x hx => (i.property.2 x hx).2.1
    mapUnram := fun x hx => (i.property.2 x hx).2.2
    source := ss (s (fr i))
    σ := (model i).σ
    poly := (model i).poly
    ht := (model i).ht
    stable := (model i).stable
    inv := (model i).inv
    tri := (model i).tri
    torus := (model i).torus
    weyl := (model i).weyl
    z := (model i).label (T.ss (fr i))
    levi := by
      obtain ⟨_,hR,hL⟩ := hloc i.val i.property (standardLift k F i.val)
      exact ((model i).classify (T.ss (fr i)) (T.semi (fr i)) hR).join hL }
  refine ⟨places,fun i => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  exact V1Assembly.realize (Point F k) Groups K U G H (W k F) Rmap Λ Ω places
#print axioms globalTransfer
end DanusWeil.Places
