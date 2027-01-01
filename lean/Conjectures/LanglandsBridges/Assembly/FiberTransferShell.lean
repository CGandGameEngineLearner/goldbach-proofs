import Conjectures.LanglandsBridges.Assembly.FiberLocalShell
import Conjectures.LanglandsBridges.Assembly.Core.V1Transfer
import Conjectures.LanglandsBridges.Assembly.Core.LocalRoutes
import Conjectures.LanglandsBridges.Assembly.CuspTransfer
import Conjectures.LanglandsBridges.Assembly.FinitePeriodRealization
import Conjectures.LanglandsBridges.Assembly.MatrixDirections
open LiuSynthesis LiuAssembly Conjectures.LanglandsBridges
open V1Assembly LiuInput LiuJordan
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

/-- The general parameter branch, retaining the entire unramified locus.
Both realization routes are conditional on their geometric data. -/
theorem fiberParameterShell
    (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    {B : Type} [Group B] [TopologicalSpace B] [T2Space B]
    (R D : Set (Point F k)) (hR : (Rᶜ).Finite) (hD : (Dᶜ).Finite)
    (ρ : W k F →* B) (hc : Continuous ρ) (tt : B → B)
    (hi : ∀ v ∈ D, inertiaAt k F v ≤ ρ.ker) :
    let U := goodFor k F R ρ
    let t := fun v => tt (ρ (standardLift k F v).geometric)
    R ∩ D ⊆ U ∧
    (∃! τ : WeilOver k F (basePlace F k '' U) →* B, Continuous τ ∧
      τ.comp (project k F (basePlace F k '' U)) = ρ) ∧
    Matches k F U ρ tt t ∧ FiberLocalShell k F U ρ tt t ∧ CuspidalLocal k F U ρ tt t := by
  obtain ⟨sub,desc,hm,_,cusp⟩ := parameter_local k F full R D hR hD ρ hc tt hi
  exact ⟨sub,desc,hm,hm.fiberLocalShell k F,cusp⟩
#print axioms fiberParameterShell

theorem fiberTransferShell (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    {G H D : Type} [Group G] [Group H] [Group D] [Finite D]
    [TopologicalSpace H] [T2Space H] [TopologicalSpace D] [DiscreteTopology D]
    (d : W k F →* D) (hd : Continuous d)
    (α : D →* MulAut G) (β : D →* MulAut H)
    [TopologicalSpace β.range] [DiscreteTopology β.range]
    (r : SemidirectProduct G (W k F) (α.comp d) →* SemidirectProduct H (W k F) (β.comp d))
    (hr : ∀ x, (r x).right = x.right)
    (hc : Continuous fun w => (r ⟨1,w⟩).left)
    (R : Set (Point F k)) (h₂ : (Rᶜ).Finite)
    (G₁ : Point F k → Type) [∀ v, Group (G₁ v)] (K₁ : ∀ v, Subgroup (G₁ v))
    [∀ v, TopologicalSpace (G₁ v)] [∀ v, IsTopologicalGroup (G₁ v)]
    [Fact (∀ v, IsOpen (K₁ v : Set (G₁ v)))] [DecidableEq (Point F k)]
    (hk : ∀ v, IsCompact (K₁ v : Set (G₁ v)))
    {E₁ X₁ : Type} [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup X₁] [Module ℂ X₁]
    (ρ₁ : Representation ℂ (Adeles G₁ K₁) E₁) (π₁ : Representation ℂ (Adeles G₁ K₁) X₁)
    (hocc : Occurs ρ₁ π₁) (hsim : CyclicSimple π₁) (x₁ : X₁) (hx₁ : x₁ ≠ 0)
    (D₁ : SourceExpansion ρ₁) :
    let S := sourcePlaces G₁ K₁ π₁ ∩ R
    let U := inputPlaces k F (α.comp d) (β.comp d) r S
    (Sᶜ).Finite ∧ ∃ (p₁ : Fin D₁.n) (i₁ : D₁.J p₁), Occurs (D₁.τ p₁ i₁) π₁ ∧
    (LocalPK G₁ K₁ (D₁.P p₁) U →
    ∃ (x : X₁) (u : D₁.C p₁ i₁), x ≠ 0 ∧ u ≠ 0 ∧
      (∀ a ∈ level G₁ K₁ U, π₁ a x = x) ∧
      (∀ r : D₁.P p₁, r.val ∈ level G₁ K₁ U → D₁.σ p₁ i₁ (D₁.m p₁ r) u = u) ∧
    ∀
    (packet : LeviPacket (α.comp d))
    (_unr : ∀ v ∈ U, ∀ i ∈ inertiaAt k F v, packet.res i = 1 ∧ (packet.j ⟨1,i⟩).left = 1),
    Nonempty packet.Label ∧ ∀ label : packet.Label, let B₁ := packet.data label
    ∀
    (X : LiuJordan.Realization (SemidirectProduct G D α))
    (Y : LiuJordan.Realization (ImageGroup β))
    (_hy : Continuous fun h : H => (Y.ι (SemidirectProduct.inl h)).val),
    let s := B₁.source (deg k F) (Fintype.card k : ℝ)
    let ss := fun z => (X.part (fromWeil α d z)).left
    let tt := Y.part
    let p := (projection β).comp (fromWeil β d)
    let ρ := (p.comp r).comp s
    let V := goodFor k F U ρ
    let t := fun v => tt (ρ (standardLift k F v).geometric)
    ((Continuous fun w => (r (s w)).left) ∨
      (Continuous packet.res ∧
       letI : TopologicalSpace packet.J := TopologicalSpace.induced packet.spectrum.r inferInstance
       Continuous fun z : W k F × packet.J =>
         (r (packet.localValue (deg k F) (Fintype.card k : ℝ) z.1 z.2)).left)) →
    (∃ P : Fin Y.n → Fin Y.n → Poly X.n, ∀ x : SemidirectProduct G D α, ∀ i j,
      (Y.ι (p (r ⟨x.left,1⟩))).val i j = eval (X.ι x) (P i j)) →
    (∀ w, Semi (Y.ι (p (r ⟨1,w⟩)))) →
    ∀ (test : ∀ v : U, G₁ v.val → G → ℂ) (cl : U → G),
    let src := fun v : U => ss (s (standardLift k F v.val).geometric)
    (∀ v : U, SourceClass π₁ hk v.val (test v) (cl v)) →
    (∀ v : U, ∀ u : D₁.C p₁ i₁,
      (∀ r : D₁.P p₁, r.val ∈ level G₁ K₁ U → D₁.σ p₁ i₁ (D₁.m p₁ r) u = u) →
      ((CoalInput packet (standardLift k F v.val).geometric (G₁ v.val) (D₁.C p₁ i₁)
        ((D₁.P p₁).comap (RestrictedProduct.mulSingleMonoidHom K₁ v.val))
        (K₁ v.val) u (fun y =>
          let z : D₁.P p₁ := ⟨RestrictedProduct.mulSingle K₁ v.val y.val,y.property⟩
          Complex.exp ((D₁.realization p₁ i₁).height z) • D₁.σ p₁ i₁ (D₁.m p₁ z) u)
        (fun a j => test v a (ss (packet.localValue (deg k F) (Fintype.card k : ℝ)
          (standardLift k F v.val).geometric j)))))) →
    (∀ v : U, ∃ (L W₀ : Type) (_ : AddCommGroup L) (_ : Group W₀) (_ : Fintype W₀)
      (C : SourceChart (G₁ v.val) L W₀ G ((α.comp d) (standardLift k F v.val).geometric)),
      C.Represents (test v) (cl v) ∧ ∀ j : packet.J,
        j.right = packet.δ (packet.res (standardLift k F v.val).geometric) →
        C.Represents (test v) (ss (packet.localValue (deg k F) (Fintype.card k : ℝ)
          (standardLift k F v.val).geometric j))) →
    (∀ v, V1Assembly.Twisted ((α.comp d) (standardLift k F v.val).geometric) (src v) (cl v)) ∧
    ∃ T : MinimalSupport (centralFamily Y) ρ,
      (∃ a : ℂˣ →* H, AlgebraicCochar Y (SemidirectProduct.inl.comp a) ∧
        T.M = coCentral (SemidirectProduct.inl.comp a)) ∧
      (∀ b : ℂˣ →* ImageGroup β, AlgebraicCochar Y b → (∀ u, b u ∈ T.M) →
        (∀ u w, b u * ρ w = ρ w * b u) → ∀ u, ∀ x ∈ T.M, b u * x = x * b u) ∧
      U.Infinite ∧ (Uᶜ).Finite ∧ U ⊆ V ∧ Continuous ρ ∧
      Continuous T.parameter ∧
      (∃! ψ : WeilOver k F (basePlace F k '' U) →* T.M, Continuous ψ ∧
        ψ.comp (project k F (basePlace F k '' U)) = T.parameter) ∧
      (∀ v ∈ U, inertiaAt k F v ≤ T.parameter.ker) ∧
      (∀ v ∈ U, ∀ z : LiftAt k F v, (T.ss z.geometric).val = t v) ∧
      (∀ R' : Set (Point F k), U ⊆ R' →
        let V' := goodFor k F R' ρ
        U ⊆ V' ∧ Matches k F V' ρ tt t ∧ FiberLocalShell k F V' ρ tt t ∧
        CuspidalLocal k F V' ρ tt t) ∧
      MatrixDirections Y ρ ∧
      (Function.Surjective d → Elliptic ρ →
        T.M = ⊤ ∧ ∀ P : StandardPosition T.M, coCentral P.b = ⊤) ∧
      (BruhatInput Y → Function.Surjective d →
      ∃ C : DominantChamber Y, ∃ P : StandardPosition T.M, P.b ∈ C.dom ∧
      ∃ τ : W k F →* P.Target,
      τ.ker = ρ.ker ∧
      (∀ w, (τ w).right = β.rangeRestrict (d w) ∧
        (τ w).left.val = P.g * (ρ w).left * (β (d w) P.g)⁻¹) ∧
      (∀ v ∈ U, inertiaAt k F v ≤ τ.ker) ∧
      let Rmap : WeilMap G H (W k F) := ⟨α.comp d,β.comp d,r,hr⟩
      let fr := fun i : U => (standardLift k F i.val).geometric
      ∀ (Groups : Point F k → Type) [∀ i, Group (Groups i)] [∀ i, TopologicalSpace (Groups i)]
        [∀ i, IsTopologicalGroup (Groups i)] [∀ i, T2Space (Groups i)]
        (K : ∀ i, Subgroup (Groups i))
        (Λ Ω : U → Type) [∀ i, AddCommGroup (Λ i)] [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
        (model : ∀ i : U, SphericalModel Y T.M P (d (fr i)) (K i.val) (Λ i) (Ω i)),
      ∃ places : ∀ i : U, UnramifiedChart Rmap (Groups i.val) (Λ i) (Ω i),
      (∀ i, (places i).inertia = inertiaAt k F i.val ∧ (places i).fr = fr i ∧
        (places i).source = ss (s (fr i)) ∧ (places i).z = (model i).label (P.iso (T.ss (fr i))) ∧
        (places i).torus = (model i).torus ∧ (places i).poly = (model i).seed.poly ∧
        (places i).σ = (model i).σ) ∧
      (∀ i, ∀ w : W k F, (places i).fr⁻¹ * w ∈ (places i).inertia →
        V1Assembly.Twisted (Rmap.α w) (places i).chart.source (cl i)) ∧
      (∀ i : U, let s := (model i).seed
        ∀ (n : Groups i.val → ℕ) (p : ∀ j, Fin (n j) → Groups i.val),
          (∀ j, Reps (K i.val) j (n j) (p j)) →
          Nonempty (MinimalChart (K i.val) s.B (places i).poly n p) ∧
          (∀ j x, (∑ a, s.f (x*p j a)) = s.f x * (places i).poly j) ∧
          (∀ j x, ((places i).poly j).coeff x ≠ 0 ↔ ∃ a, s.l (s.b (p j a)) = x)) ∧
      FinitePeriodRealization (Point F k) Groups K U G H (W k F) Rmap Λ Ω places cl ρ)) := by
  intro S U
  obtain ⟨hS,p₁,i₁,occ,rest⟩ := cuspTransfer k F full d hd α β r hr hc R h₂
    G₁ K₁ hk ρ₁ π₁ hocc hsim x₁ hx₁ D₁
  refine ⟨hS,p₁,i₁,occ,?_⟩
  intro pk
  obtain ⟨x,u,hx,hu,fx,fu,main⟩ := rest pk
  refine ⟨x,u,hx,hu,fx,fu,?_⟩
  intro packet unr
  obtain ⟨ne,useLabel⟩ := main packet unr
  refine ⟨ne,?_⟩
  intro label B₁ X Y hy s ss tt p ρ V t hcont reg semi test cl src hc₁ ht sep
  obtain ⟨cmp,T,hco,hcent,hi,hfin,hsub,hρ,hpar,hdes,hur,hss,finish⟩ :=
    useLabel label X Y hy hcont reg semi test cl hc₁ ht sep
  refine ⟨cmp,T,hco,hcent,hi,hfin,hsub,hρ,hpar,hdes,hur,hss,?_,matrixDirections Y ρ,?_,?_⟩
  · intro R' sub
    let : T2Space (ImageGroup β) := hausdorff β
    obtain ⟨incl,_,hm,ord,cusp⟩ := fiberParameterShell k F full R' U
      (hfin.subset (Set.compl_subset_compl.mpr sub)) hfin ρ hρ tt (fun v hv => (hsub hv).2)
    exact ⟨fun _ hv => incl ⟨sub hv,hv⟩,hm,ord,cusp⟩
  · intro onto he
    let _ : Finite β.range := Finite.of_surjective β.rangeRestrict (by
      rintro ⟨x,y,rfl⟩; exact ⟨y,rfl⟩)
    have hs : ∀ w, (s w).right = w := B₁.source_over _ _
    apply ellipticFull Y ρ T _ he
    rintro ⟨_,y,rfl⟩
    obtain ⟨w,rfl⟩ := onto y
    refine ⟨w,?_⟩
    change β.rangeRestrict (d (r (s w)).right) = _
    rw [hr,hs]
    rfl
  intro bru onto
  obtain ⟨C,P,hP,τ,hτ,hτ',hτ'',last⟩ := finish bru onto
  refine ⟨C,P,hP,τ,hτ,hτ',hτ'',?_⟩
  intro Rmap fr Groups _ _ _ _ K Λ Ω _ _ _ model
  obtain ⟨places,hplaces,comparison,localLaw,_⟩ := last Groups K Λ Ω model
  exact ⟨places,hplaces,comparison,localLaw,finitePeriodRealize (Point F k) Groups K U G H
    (W k F) Rmap Λ Ω places cl ρ comparison⟩
#print axioms fiberTransferShell
theorem fiberV1Shell (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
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
    Matches k F V ρ tt t ∧ FiberLocalShell k F V ρ tt t ∧ CuspidalLocal k F V ρ tt t := by
  intro p ρ U V t hj
  obtain ⟨hi',hf,sub,ct,hp',fib,conj,localLaw,des,matchV,_,cusp⟩ :=
    v1_transfer k F full d hd α β r hr hc ha π hp hi S R hS hR s hs hu hcont ss tt hj
  exact ⟨hi',hf,sub,ct,hp',fib,conj,localLaw,des,matchV,matchV.fiberLocalShell k F,cusp⟩
#print axioms fiberV1Shell
end DanusWeil.Places
end
