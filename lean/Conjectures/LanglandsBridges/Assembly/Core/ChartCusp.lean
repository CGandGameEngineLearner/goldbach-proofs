import Conjectures.LanglandsBridges.Assembly.Core.OriginalTests
import Conjectures.LanglandsBridges.Assembly.Core.ChartChecks
import Conjectures.LanglandsBridges.Assembly.Core.BoundedCusp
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

set_option maxHeartbeats 2400000
set_option Elab.async false

open scoped Matrix.Norms.Operator

/-- Conditional all-place transfer with the projected parameter of the
actual input representative at every choice of geometric Frobenius. -/
theorem chart_cusp_transfer (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    {G₀ H D : Type} [Group G₀] [Group H] [Group D] [Finite D]
    [TopologicalSpace H] [TopologicalSpace D] [DiscreteTopology D]
    (d₀ : W k F →* D) (hd : Continuous d₀)
    (α : D →* MulAut G₀) (β : D →* MulAut H)
    (r₀ : SemidirectProduct G₀ (W k F) (α.comp d₀) →* SemidirectProduct H (W k F) (β.comp d₀))
    (hr₀ : ∀ x, (r₀ x).right = x.right)
    (hc₀ : Continuous fun w => (r₀ ⟨1,w⟩).left)
    (S R : Set (Point F k)) (hS : (Sᶜ).Finite) (hR : S ⊆ R)
    (s : W k F →* SemidirectProduct G₀ (W k F) (α.comp d₀))
    (hs : ∀ w, (s w).right = w)
    (hu : ∀ v ∈ inputPlaces k F (α.comp d₀) (β.comp d₀) r₀ S, ∀ i ∈ inertiaAt k F v, (s i).left = 1)
    (X₀ : LiuJordan.Realization (SemidirectProduct G₀ D α))
    (Y₀ : LiuJordan.Realization (ImageGroup β))
    (hy : Continuous fun h : H => (Y₀.ι (SemidirectProduct.inl h)).val) :
    let ss := fun z => (X₀.part (fromWeil α d₀ z)).left
    let tt := Y₀.part
    let p := (projection β).comp (fromWeil β d₀)
    let ρ := (p.comp r₀).comp s
    let U := inputPlaces k F (α.comp d₀) (β.comp d₀) r₀ S
    let V := goodFor k F R ρ
    let t := fun v => tt (ρ (standardLift k F v).geometric)
    (∃ P : Fin Y₀.n → Fin Y₀.n → Poly X₀.n, ∀ x : SemidirectProduct G₀ D α, ∀ i j,
      (Y₀.ι (p (r₀ ⟨x.left,1⟩))).val i j = eval (X₀.ι x) (P i j)) →
    (∀ v ∈ U, Semi (Y₀.ι (p (r₀ ⟨1,(standardLift k F v).geometric⟩)))) →
    ∀ (G : Point F k → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq (Point F k)]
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
        ∧ (v.val ∈ U → ∀ (z : LiftAt k F v.val) (g : G₀),
            Twisted ((α.comp d₀) (standardLift k F v.val).geometric)
              (ss (s (standardLift k F v.val).geometric)) g →
            sat (χ v.val (p (r₀ ⟨g,z.geometric⟩))))) := by
  intro ss tt p ρ U V t reg semi G _ K _ _ _ _ _ L Γ _ Par ds periods X _ χ hK T
    M poly ev zeta b q hgood hbad hr σ hi hmul hc
    Ω _ _ ω height hht hinv htri classify Z c B
    L₀ R₀ _ _ _ _ _ _ A E stalk route seed
  obtain ⟨hinf,hfin,inc,S₀,hS₀,T₀,_,_,finish⟩ :=
    bounded_cusp_transfer k F full d₀ hd α β r₀ hr₀ hc₀ S R hS hR s hs hu X₀ Y₀ hy reg semi
      G K L Γ ds X χ hK T hgood hbad hr σ hi hmul hc Ω ω height hht hinv htri classify
  have ho := (product_compact G K L V hK
    (hfin.subset (Set.compl_subset_compl.mpr inc)) hgood hbad).1
  obtain ⟨y,J,hJ,hne,he⟩ := chartChecks Γ M ds ho c
    (fun z => (cells G K hK z.1.val z.2⁻¹).n) B stalk route seed (S₀.image (cls Γ M))
  obtain ⟨W₀,hW₀⟩ := originalTests Γ M ds ho c (fun z => (cells G K hK z.1.val z.2⁻¹).n)
    B S₀ hS₀ (route.chart.bundle y) J
  refine ⟨hinf,hfin,inc,ho,S₀,hS₀,route.point seed,J,hJ.trans (Nat.add_le_add_right Finset.card_image_le 1),W₀,?_,?_⟩
  · intro hz
    apply hne
    funext g
    unfold cutTrace
    split
    · exact congrFun hz g
    · rfl
  intro van checks
  obtain ⟨hf,hall⟩ := he.mp (hW₀ stalk van checks)
  exact finish ⟨_,hf,hne,fun z _ => hall z.1 z.2⟩
end DanusWeil.Places
#print axioms DanusWeil.Places.chart_cusp_transfer
