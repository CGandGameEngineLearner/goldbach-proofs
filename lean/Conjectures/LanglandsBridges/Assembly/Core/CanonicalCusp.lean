import Conjectures.LanglandsBridges.Assembly.Core.CentralCharacter
import Conjectures.LanglandsBridges.Assembly.Core.LocalFamily
import Conjectures.LanglandsBridges.Assembly.Core.Radical
import Conjectures.LanglandsBridges.Assembly.Core.ProjectedCusp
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
theorem canonical_cusp_transfer (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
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
  let zeta := fun v : V => standardLift k F v.val
  let _b := fun (v : V) (j : G v.val) => (cells G K hK v.val j).b
  let q := fun (v : V) (j : G v.val) => (cells G K hK v.val j⁻¹).b
  ∀
    (_hgood : ∀ i ∈ (V), L i = K i)
    (_hbad : ∀ i ∉ (V), IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (_hr : ReductionBound periods)
    (σ : ∀ v : (V), G v.val → G v.val) (_hi : ∀ v, Function.Involutive (σ v))
    (_hmul : ∀ v g h, σ v (g * h) = σ v h * σ v g)
    (_hc : ∀ v g, σ v g ∈ DoubleCoset.doubleCoset g (K v.val) (K v.val))
    {C : Type} [AddCommGroup C] [Module ℂ C]
    (φ : Module.Dual ℂ C) (d : Adeles G K → C)
    (_hne : φ ≠ 0) (_hgen : Submodule.span ℂ (Set.range d) = ⊤)
    (_hleft : ∀ γ ∈ Γ, ∀ g, d (γ * g) = d g)
    (_hright : ∀ u ∈ M, ∀ g, d (g * u) = d g)
    (r : (Σ v : (V), G v.val) → ℕ) (legs : ∀ z, Fin (r z) → ℕ)
    (packet : ∀ z j, LiuRepair.ExcursionPacket ℂ (Fin (legs z j) → W k F) C φ)
    (w : ∀ z j, Fin (legs z j) → W k F) (wt : ∀ z, Fin (r z) → ℂ)
    (_hop : ∀ z g, ∑ j, wt z j • (packet z j).op (w z j) (d g) =
      ∑ i, d (g * RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)))
    (_hval : ∀ z, ∑ j, wt z j * (packet z j).value (w z j) =
      ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric))))
    (Z₀ : ProperLevi.CentralData) (I₀ : Par → Set Z₀.data.I)
    (_proper : ∀ p, I₀ p ⊂ (Z₀.data.b.support : Set Z₀.data.I))
    (_stable : ∀ p, ProperLevi.Stable Z₀.data.b (I₀ p) Z₀.data.δ)
    (Ω : Point F k → Type) [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
    (ω : ∀ i, Ω i →* MulAut (X i))
    (height : ∀ i, X i → ℕ)
    (_hht : ∀ (v : V) w x, height v.val (ω v.val w x) = height v.val x)
    (_hinv : ∀ (v : V) j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ
      (ω v.val w).toMonoidHom (poly v.val j) = poly v.val j)
    (_htri : ∀ (v : V) m, ∃ j, (poly v.val j).coeff m ≠ 0 ∧ ∀ x,
      (poly v.val j).coeff x ≠ 0 → height v.val x < height v.val m ∨ ∃ w, x = ω v.val w m)
    (Fr : V → Z₀.data.Λ)
    (μ : ∀ v : V, Fin Z₀.data.d → X v.val)
    (Frob : ∀ _v : V, Matrix (Fin Z₀.data.d) (Fin Z₀.data.d) ℂ)
    (_matchU : ∀ v : V, ProperLevi.OrbitMatch (ω v.val) (μ v) (Frob v)
      Z₀.data.ι (Z₀.data.U (Fr v))
      (χ v.val (tt (ρ (zeta v).geometric))))
    (_detect : ∀ p, ∀ f ∈ locallyConstantQuotient Γ,
      (∀ u ∈ M, ∀ g, f (g * u) = f g) →
      (∀ (z : Σ v : (V), G v.val) g,
        ∑ i, f (g * RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)) =
          ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric))) * f g) →
      (periods p).term f ≠ 0 →
      ∃ (A : MatParam Z₀.data.k Z₀.data.Λ Z₀.data.d) (S : Set V) (ℓ : Module.Dual ℂ (Adeles G K → ℂ)),
        Continuous A ∧ CompletelyReducible A ∧
        (∀ g, A g ∈ Submonoid.closure (Z₀.data.generators (I₀ p))) ∧
        Dense {g : Z₀.data.Λ | ∃ (v : S) (h : Z₀.data.Λ), g = h * Fr v.val * h⁻¹} ∧
        ℓ ((periods p).term f) ≠ 0 ∧
        ∀ v ∈ S, ∃ u : X v.val →* ℂˣ,
          ProperLevi.OrbitMatch (ω v.val) (μ v) (Frob v) Z₀.data.ι (A (Fr v)) u ∧
          ∀ j, ℓ (rightSumOp (fun i => RestrictedProduct.mulSingle K v.val
            (q v j i)) ((periods p).term f)) =
              ev v.val j u * ℓ ((periods p).term f))
    (_classify : ∀ (u : V), u.val ∈ U → ∀ b' : H,
        Twisted ((β.comp d₀) (standardLift k F u.val).geometric) (t u.val).left b' →
        ∃ w, ∀ m, χ u.val ⟨b',(t u.val).right⟩ m = χ u.val (t u.val) (ω u.val w m)),
    U.Infinite ∧ (Uᶜ).Finite ∧ U ⊆ V ∧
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
            sat (χ v.val (p (r₀ ⟨g,z.geometric⟩)))) := by
  intro ss tt p ρ U V t reg semi G _ K _ _ _ _ _ L Γ _ Par ds periods X _ χ hK T
    M poly ev zeta b q hgood hbad hr σ hi hmul hc C _ _ φ d hne hgen hleft
    hright r legs packet w wt hop hval Z₀ I₀ proper stable Ω _ _ ω height hht hinv
    htri Fr μ Frob matchU detect classify
  obtain ⟨hinf,hfin,_,_,_,_,_,_,hm,_,_⟩ :=
    algebraic_transfer k F full d₀ hd α β r₀ hr₀ hc₀ S R hS hR s hs hu X₀ Y₀ hy reg semi
  have cover (v : V) (g : G v.val) : ∃ j : G v.val, g ∈ DoubleCoset.doubleCoset (id j) (K v.val) (K v.val) :=
    ⟨g,DoubleCoset.mem_doubleCoset.mpr ⟨1,one_mem _,1,one_mem _,by simp⟩⟩
  let n (v : V) (j : G v.val) := (cells G K hK v.val j).n
  have hb (v : V) (j : G v.val) : Reps (K v.val) j (n v j) (b v j) :=
    (cells G K hK v.val j).reps
  let m (v : V) (j : G v.val) := (cells G K hK v.val j⁻¹).n
  have hq (v : V) (j : G v.val) : Reps (K v.val) j⁻¹ (m v j) (q v j) :=
    (cells G K hK v.val j⁻¹).reps
  obtain ⟨ho,hcomp⟩ := product_compact G K L V hK
    (hm.cofinite_goodFor k F (R := R) (fun _ h => h.1)) hgood hbad
  obtain ⟨_,_,inc,τ,hτ,P,addP,modP,π,hocc,hsimple,x,hx,hfix,hall⟩ :=
    projected_cusp_transfer k F full d₀ hd α β r₀ hr₀ hc₀ S R hS hR s hs hu X₀ Y₀ hy reg semi
      G K L Γ periods G X (fun _ => id) ev χ zeta n m b q hK hgood hbad hr cover hb hq σ hi hmul hc
      M ho (fun _ => Iff.rfl) φ d hne hgen hleft hright r legs packet w wt hop hval Z₀ I₀ proper stable
      Ω ω poly height (fun _ _ _ => rfl) hht hinv htri Fr μ Frob matchU detect classify
  obtain ⟨ξ,hξ,ha,htr⟩ := hocc.centralCharacter hsimple hx M ho hcomp
  refine ⟨hinf,hfin,inc,τ,hτ,P,addP,modP,π,hocc,hsimple,⟨ξ,hξ,ha,?_⟩,x,hx,hfix,hall⟩
  intro z hz
  apply htr
  intro f
  apply Subtype.ext
  funext g
  rw [hτ,Subgroup.mem_center_iff.mp z.property g]
  exact cuspSpace_left periods f.val f.property _ hz g
end DanusWeil.Places
#print axioms DanusWeil.Places.canonical_cusp_transfer
