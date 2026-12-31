import Conjectures.LanglandsBridges.Assembly.Core.LeviNorm
import Conjectures.LanglandsBridges.Assembly.Core.ChartCusp
import Conjectures.LanglandsBridges.Assembly.Core.SourceClass
open LiuPairCount LiuTrace
open scoped Classical
open LiuSynthesis LiuAssembly Conjectures.LanglandsBridges
open LiuJordan
open LiuInput
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft

set_option maxHeartbeats 4600000
set_option Elab.async false

open scoped Matrix.Norms.Operator

/-- One source support is selected before the Weil and target data.
The expansion, local Satake input and geometric construction remain hypotheses. -/
theorem source_to_cusp (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    {G₀ H D : Type} [Group G₀] [Group H] [Group D] [Finite D]
    [TopologicalSpace H] [TopologicalSpace D] [DiscreteTopology D]
    (d₀ : W k F →* D) (hd : Continuous d₀)
    (α : D →* MulAut G₀) (β : D →* MulAut H)
    (r₀ : SemidirectProduct G₀ (W k F) (α.comp d₀) →* SemidirectProduct H (W k F) (β.comp d₀))
    (hr₀ : ∀ x, (r₀ x).right = x.right)
    (hc₀ : Continuous fun w => (r₀ ⟨1,w⟩).left)
    (R₁ R : Set (Point F k)) (h₁ : (R₁ᶜ).Finite) (h₂ : (Rᶜ).Finite)
    (G₁ : Point F k → Type) [∀ v, Group (G₁ v)] (K₁ : ∀ v, Subgroup (G₁ v))
    [∀ v, TopologicalSpace (G₁ v)] [∀ v, IsTopologicalGroup (G₁ v)]
    [Fact (∀ v, IsOpen (K₁ v : Set (G₁ v)))] [DecidableEq (Point F k)]
    (hk : ∀ v, IsCompact (K₁ v : Set (G₁ v)))
    {E₁ X₁ : Type} [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup X₁] [Module ℂ X₁]
    (ρ₁ : Representation ℂ (Adeles G₁ K₁) E₁) (π₁ : Representation ℂ (Adeles G₁ K₁) X₁)
    (hocc : Occurs ρ₁ π₁) (hsim : CyclicSimple π₁) (x₁ : X₁) (hx₁ : x₁ ≠ 0)
    (D₁ : SourceExpansion ρ₁) :
    let S := (sourcePlaces G₁ K₁ π₁ ∩ R₁) ∩ R
    let U := inputPlaces k F (α.comp d₀) (β.comp d₀) r₀ S
    (Sᶜ).Finite ∧ ∃ (p₁ : Fin D₁.n) (i₁ : D₁.J p₁), Occurs (D₁.τ p₁ i₁) π₁ ∧
    (LocalPK G₁ K₁ (D₁.P p₁) U →
    ∃ (x : X₁) (u : D₁.C p₁ i₁), x ≠ 0 ∧ u ≠ 0 ∧
      (∀ a ∈ level G₁ K₁ U, π₁ a x = x) ∧
      (∀ r : D₁.P p₁, r.val ∈ level G₁ K₁ U → D₁.σ p₁ i₁ (D₁.m p₁ r) u = u) ∧
    ∀
    (B₁ : LeviSectionData (α.comp d₀))
    (_unr : ∀ v ∈ U, ∀ i ∈ inertiaAt k F v, (B₁.ζ i).left = 1 ∧ (B₁.j ⟨1,i⟩).left = 1)
    (X₀ : LiuJordan.Realization (SemidirectProduct G₀ D α))
    (Y₀ : LiuJordan.Realization (ImageGroup β))
    (_hy : Continuous fun h : H => (Y₀.ι (SemidirectProduct.inl h)).val),
    let s := B₁.source (deg k F) (Fintype.card k : ℝ)
    let ss := fun z => (X₀.part (fromWeil α d₀ z)).left
    let tt := Y₀.part
    let p := (projection β).comp (fromWeil β d₀)
    let ρ := (p.comp r₀).comp s
    let V := goodFor k F R ρ
    let t := fun v => tt (ρ (standardLift k F v).geometric)
    (∃ P : Fin Y₀.n → Fin Y₀.n → Poly X₀.n, ∀ x : SemidirectProduct G₀ D α, ∀ i j,
      (Y₀.ι (p (r₀ ⟨x.left,1⟩))).val i j = eval (X₀.ι x) (P i j)) →
    (∀ v ∈ U, Semi (Y₀.ι (p (r₀ ⟨1,(standardLift k F v).geometric⟩)))) →
    ∀ (test : ∀ v : U, G₁ v.val → G₀ → ℂ) (cl : U → G₀),
    let src := fun v : U => ss (s (standardLift k F v.val).geometric)
    (∀ v : U, SourceClass π₁ hk v.val (test v) (cl v)) →
    (∀ v, (D₁.realization p₁ i₁).ConstantTransform hk v (test v) (src v)) →
    (∀ v, (∀ a, test v a (cl v) = test v a (src v)) →
      Twisted ((α.comp d₀) (standardLift k F v.val).geometric) (src v) (cl v)) →
    ∀ (G : Point F k → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  [∀ i, T2Space (G i)] (L : ∀ i, Subgroup (G i))
  (Γ : Subgroup (Adeles G K)) [DiscreteTopology Γ]
  {Par : Type} (data : Par → RadicalData Γ),
  let periods := fun p => (data p).period
  ∀
  (X : Point F k → Type) [∀ v, CommGroup (X v)]
  (χ : ∀ v, ImageGroup β → X v →* ℂˣ)
  (hK : ∀ i, IsCompact (K i : Set (G i)))
  (T : ∀ v : V, BorelData (K v.val) (X v.val)),
  let M := productLevel G K L
  let poly := satakePolynomial G K hK V X T
  let ev := satakeValue G K hK V X T
  let _zeta := fun v : V => standardLift k F v.val
  let _b := fun (v : V) (j : G v.val) => (cells G K hK v.val j).b
  let q := fun (v : V) (j : G v.val) => (cells G K hK v.val j⁻¹).b
  ∀
    (_hgood : ∀ i ∈ (V), L i = K i)
    (_hbad : ∀ i ∉ (V), IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (_hr : ReductionBound periods)
    (σ : ∀ v : (V), G v.val → G v.val) (_hi : ∀ v, Function.Involutive (σ v))
    (_hmul : ∀ v g h, σ v (g * h) = σ v h * σ v g)
    (_hc : ∀ v g, σ v g ∈ DoubleCoset.doubleCoset g (K v.val) (K v.val))
    (Ω : Point F k → Type) [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
    (ω : ∀ i, Ω i →* MulAut (X i))
    (height : ∀ i, X i → ℕ)
    (_hht : ∀ (v : V) w x, height v.val (ω v.val w x) = height v.val x)
    (_hinv : ∀ (v : V) j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ
      (ω v.val w).toMonoidHom (poly v.val j) = poly v.val j)
    (_htri : ∀ (v : V) m, ∃ j, (poly v.val j).coeff m ≠ 0 ∧ ∀ x,
      (poly v.val j).coeff x ≠ 0 → height v.val x < height v.val m ∨ ∃ w, x = ω v.val w m)
    (_classify : ∀ (u : V), u.val ∈ U → ∀ b' : H,
        Twisted ((β.comp d₀) (standardLift k F u.val).geometric) (t u.val).left b' →
        ∃ w, ∀ m, χ u.val ⟨b',(t u.val).right⟩ m = χ u.val (t u.val) (ω u.val w m)),
    let Z := Σ v : V, G v.val
    let c := fun z : Z => ev z.1.val z.2 (χ z.1.val (t z.1.val))
    let B := fun (z : Z) (i : Fin (cells G K hK z.1.val z.2⁻¹).n) =>
      RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)
    ∀ {L₀ R₀ : Type} [Field L₀] [Algebra k L₀] [Algebra.IsAlgebraic k L₀] [IsAlgClosed L₀]
      [CommRing R₀] [Algebra k R₀] {A : Scaling k L₀ (R := R₀)} {E : EquivariantStalk A}
      (stalk : Q Γ M → ComplexData) (route : ChartRoute E stalk) (_seed : GenericInput route.generic),
    (∀ v ∈ U, ∀ z : LiftAt k F v, s z.geometric =
      B₁.j ⟨(B₁.z ((Fintype.card k : ℝ) ^ localDegree k F (Atlas.R (reciprocalChart k F)) v)).val *
        (B₁.ζ z.geometric).left,z.geometric⟩) ∧
    (∀ v : U, Twisted ((α.comp d₀) (standardLift k F v.val).geometric) (src v) (cl v)) ∧
    U.Infinite ∧ (Uᶜ).Finite ∧ U ⊆ V ∧
    ∃ (ho : IsOpen (M : Set (Adeles G K))) (S₀ : Finset (Adeles G K)),
      (∀ g, (∃ s ∈ S₀, g ∈ DoubleCoset.doubleCoset s Γ M) ∨
        (∃ p, ∀ u : (periods p).N, u.val * g ∈ DoubleCoset.doubleCoset g Γ M)) ∧
    (∃ y : R₀ →ₐ[k] k, str (stalk (route.chart.bundle y)) ≠ 0) ∧
    ∃ (T₀ : Finset ((Par ⊕ Z) × Adeles G K)), T₀.card ≤ S₀.card + 1 ∧
      ∃ W₀ : Finset (Par × Adeles G K),
      let f := fun x => str (stalk x)
      (fun g => f (cls Γ M g)) ≠ 0 ∧
      ((∀ z ∈ W₀, (data z.1).average M ho (fun g => f (cls Γ M g)) z.2 = 0) →
       (∀ z ∈ T₀, scalarCheck Γ M data ho c (fun z => (cells G K hK z.1.val z.2⁻¹).n) B f z) →
    ∃ τ : Representation ℂ (Adeles G K) (cuspSpace periods), (∀ a f g, (τ a f).val g = f.val (g * a)) ∧
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
      (π : Representation ℂ (Adeles G K) P), Occurs τ π ∧ CyclicSimple π ∧
      (∃ ξ : Subgroup.center (Adeles G K) →* ℂˣ, IsLocallyConstant ξ ∧
        (∀ z y, π z.val y = (ξ z : ℂ) • y) ∧
        (∀ z, z.val ∈ Γ → ξ z = 1)) ∧
      ∃ x : P, x ≠ 0 ∧ (∀ g ∈ level G K (V), π g x = x) ∧
        ∀ v : V,
        let sat := Spherical (K v.val) id (ev v.val)
          (fun g => π (RestrictedProduct.mulSingle K v.val g))
        sat (χ v.val (t v.val)) ∧
        (∀ u, sat u → orbit (ω v.val) u = orbit (ω v.val) (χ v.val (t v.val)))
        ∧ (∀ hv : v.val ∈ U, ∀ z : LiftAt k F v.val,
          sat (χ v.val (p (r₀ ⟨cl ⟨v.val,hv⟩,z.geometric⟩)))))) := by
  intro S U
  have hS : (Sᶜ).Finite := by
    unfold S
    rw [Set.compl_inter,Set.compl_inter]
    exact ((sourceCofinite G₁ K₁ x₁ hx₁ (hocc.2.1 x₁)).union h₁).union h₂
  obtain ⟨p₁,i₁,occ,first⟩ := D₁.oneSupport hocc hsim hx₁ hk
  refine ⟨hS,p₁,i₁,occ,?_⟩
  intro pk
  obtain ⟨x,u,hx,hu',fx,fu,hm⟩ := first U (fun _ h => h.1.1.1) pk
  refine ⟨x,u,hx,hu',fx,fu,?_⟩
  intro B₁ unr X₀ Y₀ hy s ss tt p ρ V t reg semi test cl src hc₁ ht sep
    G _ K _ _ _ _ L Γ _ Par ds periods X _ χ hK T M poly ev zeta b q hgood hbad hr σ hi hmul hc
    Ω _ _ ω height hht hinv htri classify Z c B L₀ R₀ _ _ _ _ _ _ A E stalk route seed
  have hs : ∀ w, (s w).right = w := B₁.source_over _ _
  have hu (v) (hv : v ∈ U) (i) (hi : i ∈ inertiaAt k F v) : (s i).left = 1 :=
    B₁.source_inertia _ _ i hi.1 (unr v hv i hi).1 (unr v hv i hi).2
  have cmp (v : U) := sep v ((D₁.realization p₁ i₁).compareSource hk v hx fx hm (hc₁ v) (ht v))
  obtain ⟨hinf,hfin,inc,ho,S₀,hS₀,point,T₀,hT,W₀,hne,finish⟩ :=
    chart_cusp_transfer k F full d₀ hd α β r₀ hr₀ hc₀ S R hS (fun _ h => h.2)
      s hs hu X₀ Y₀ hy reg semi G K L Γ ds X χ hK T hgood hbad hr σ hi hmul hc
      Ω ω height hht hinv htri classify stalk route seed
  refine ⟨fun v _ z => B₁.source_frob _ _ z.geometric _ z.degree,cmp,hinf,hfin,inc,ho,S₀,hS₀,point,T₀,hT,W₀,hne,?_⟩
  intro van checks
  obtain ⟨τ,hτ,P,addP,modP,π,ho',hs',hξ,y,h₀,fy,all⟩ := finish van checks
  refine ⟨τ,hτ,P,addP,modP,π,ho',hs',hξ,y,h₀,fy,fun v =>
    ⟨(all v).1,(all v).2.1,fun hv z => ?_⟩⟩
  exact (all v).2.2 hv z _ (cmp ⟨v.val,hv⟩)
end DanusWeil.Places
#print axioms DanusWeil.Places.source_to_cusp
