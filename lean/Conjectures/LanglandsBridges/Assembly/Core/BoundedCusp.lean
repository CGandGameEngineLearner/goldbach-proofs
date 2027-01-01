import Conjectures.LanglandsBridges.Assembly.Core.ScalarTests
import Conjectures.LanglandsBridges.Assembly.Core.CentralCharacter
import Conjectures.LanglandsBridges.Assembly.Core.LocalFamily
import Conjectures.LanglandsBridges.Assembly.Core.Radical
import Conjectures.LanglandsBridges.Assembly.Core.CuspBridge
import Conjectures.LanglandsBridges.Assembly.Core.AlgebraicTransfer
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
theorem bounded_cusp_transfer (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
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
    U.Infinite ∧ (Uᶜ).Finite ∧ U ⊆ V ∧
    ∃ S₀ : Finset (Adeles G K),
      (∀ g, (∃ s ∈ S₀, g ∈ DoubleCoset.doubleCoset s Γ M) ∨
        (∃ p, ∀ u : (periods p).N, u.val * g ∈ DoubleCoset.doubleCoset g Γ M)) ∧
    ∃ T₀ : Finset (Z × Adeles G K), T₀.card ≤ S₀.card ∧
      (∀ f ∈ fixedKernel periods M,
        (∀ z ∈ T₀, ∑ j, f (z.2 * B z.1 j) = c z.1 * f z.2) ↔
        ∀ i g, ∑ j, f (g * B i j) = c i * f g) ∧
      ((∃ f ∈ fixedKernel periods M, f ≠ 0 ∧
        ∀ z ∈ T₀, ∑ j, f (z.2 * B z.1 j) = c z.1 * f z.2) →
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
  obtain ⟨hinf,hfin,inc,_,_,_,tw,_,hm,_,_⟩ :=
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
  obtain ⟨S₀,hS₀⟩ := hr M ho hcomp
  obtain ⟨T₀,hT₀,ht⟩ := finiteScalarTests periods M S₀ hS₀ c (fun z => m z.1 z.2) B
  refine ⟨hinf,hfin,inc,S₀,hS₀,T₀,hT₀,fun f hf => ⟨ht f hf,fun hh z _ => hh z.1 z.2⟩,?_⟩
  rintro ⟨f,hf,hne,hfinTest⟩
  obtain ⟨hf',hvan⟩ := (mem_periodKernel periods f).mp hf.1
  have he := ht f hf hfinTest
  obtain ⟨τ,hτ,P,addP,modP,π,hocc,hsimple,x,hx,hfix,hall⟩ :=
    hm.fromVanishingPeriods k F (fun _ h => h.1) G K L Γ periods G X (fun _ => id) ev χ zeta
      n m b q hK hgood hbad hr cover hb hq σ hi hmul hc
      (fun _ => ⟨f,hf',hne,hvan,fun y hy => hf.2 y hy,fun z _ => he z⟩)
      Ω ω poly height (fun _ _ _ => rfl) hht hinv htri
  obtain ⟨ξ,hξ,ha,htr⟩ := hocc.centralCharacter hsimple hx M ho hcomp
  refine ⟨τ,hτ,P,addP,modP,π,hocc,hsimple,⟨ξ,hξ,ha,?_⟩,x,hx,hfix,?_⟩
  · intro z hz
    apply htr
    intro f
    apply Subtype.ext
    funext g
    rw [hτ,Subgroup.mem_center_iff.mp z.property g]
    exact cuspSpace_left periods f.val f.property _ hz g
  intro v
  refine ⟨(hall v).1,(hall v).2,?_⟩
  intro hv z g hg
  let w₀ := (standardLift k F v.val).geometric
  have htw : Semi (Y₀.ι ((p.comp r₀) ⟨1,(s w₀).right⟩)) := by
    rw [hs]
    exact semi v.val hv
  have hj := LiuJordan.single_lift α d₀ (fromWeil α d₀) (fun _ => rfl)
    (p.comp r₀) X₀ Y₀ reg (s w₀) htw
  have tr : (t v.val).right = (ρ w₀).right := by
    change (Y₀.part ((p.comp r₀) (s w₀))).right = _
    rw [hj]
    change β.rangeRestrict (d₀ (r₀ _).right) = β.rangeRestrict (d₀ (r₀ (s w₀)).right)
    rw [hr₀,hr₀]
  have hsame : ρ z.geometric = ρ w₀ :=
    ArithmeticLift.independent (fun i => (charts k F (Atlas.R (reciprocalChart k F)) i).valuation)
      v.val ρ (hm.unramified v.val v.property) z (standardLift k F v.val)
  have e : p (r₀ ⟨g,z.geometric⟩) =
      ⟨(r₀ ⟨g,z.geometric⟩).left,(t v.val).right⟩ := by
    refine SemidirectProduct.ext rfl ?_
    change β.rangeRestrict (d₀ (r₀ _).right) = (t v.val).right
    rw [tr,← hsame]
    change β.rangeRestrict (d₀ (r₀ _).right) = β.rangeRestrict (d₀ (r₀ (s z.geometric)).right)
    rw [hr₀,hr₀,hs]
  rw [e]
  have orb := classify v hv _ (tw v.val hv z g hg)
  have eq := (AssemblySatakeTriangularOrbits (X v.val) (Ω v.val) (G v.val)
    (ω v.val) (poly v.val) (height v.val) (hht v) (hinv v) (htri v)
    (χ v.val ⟨(r₀ ⟨g,z.geometric⟩).left,(t v.val).right⟩) (χ v.val (t v.val))).mpr orb
  intro y hy j l r hr
  have eqn := (hall v).1 y hy j l r hr
  change _ = BorelData.eval _ (poly v.val j) • y at eqn ⊢
  unfold BorelData.eval at eqn ⊢
  rw [eq j]
  exact eqn
end DanusWeil.Places
#print axioms DanusWeil.Places.bounded_cusp_transfer
