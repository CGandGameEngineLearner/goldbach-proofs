import Conjectures.LanglandsBridges.Assembly.ShellSection
import Conjectures.LanglandsBridges.Assembly.V3AtProduct
import Conjectures.LanglandsBridges.Assembly.FiberRealizeOpen
import Conjectures.LanglandsBridges.Assembly.Core.OrdinaryLocal
open LiuEisenstein LiuMass LiuPairCount

open LiuSynthesis LiuAssembly Conjectures.LanglandsBridges
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft
local notation "O₁" => (Atlas.R (reciprocalChart k F))

set_option maxHeartbeats 4800000
set_option Elab.async false

def FiberLocalShell {B : Type} [Group B] (U : Set (Point F k))
    (ρ : W k F →* B) (tt : B → B) (target : Point F k → B) : Prop :=
  ∀ (R : Set (Point F k)) (_ : U ⊆ R) (G : Point F k → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq (Point F k)]
  [∀ i, T2Space (G i)] (L : ∀ i, Subgroup (G i))
  (Γ : Subgroup (Adeles G K))
  {Par : Type} [Fintype Par] (ds : Par → RadicalData Γ) (Z : Par → Subgroup (Adeles G K))
  (X : Point F k → Type) [∀ v, CommGroup (X v)]
  (χ : ∀ v, B → X v →* ℂˣ)
  (hK : ∀ i, IsCompact (K i : Set (G i)))
  (T : ∀ v : goodFor k F R ρ, BorelData (K v.val) (X v.val)),
  let V := goodFor k F R ρ
  let M := productLevel G K L
  let poly := satakePolynomial G K hK V X T
  let ev := satakeValue G K hK V X T
  let zeta := fun v : V => standardLift k F v.val
  ∀ (_hgood : ∀ i ∈ (goodFor k F R ρ), L i = K i)
    (_hbad : ∀ i ∉ (goodFor k F R ρ), IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (heightG : Adeles G K → ℝ) (_red : V3Reduction ds Z heightG)
    (v₀ : U) (_one : ParabolicAt G K ds Z v₀.val (poly v₀.val)
      (fun j : G v₀.val => (cells G K hK v₀.val j).n) (fun j => (cells G K hK v₀.val j).b))
    (Q : Subgroup (Adeles G K)) (_hQ : IsClosed (Q : Set (Adeles G K)))
    {r : ℕ} {D : Chart r} (S : LeviSection D Γ M Q)
    (_shell : Γ ≤ Q ∨ ∃ b : ∀ g, ShellBounds S g, ∃ g₀ i₀,
      (∀ i, (b g₀).h i = 0 ↔ i = i₀) ∧ (∀ x, (b g₀).term x i₀ = 1) ∧
      Continuous (b g₀).r ∧ ∀ ε : ℝ, 0 < ε → ∃ x, (b g₀).r x < ε)
    (Z₀ : Realization G K S)
    (_loc : ∀ v : V, LeviDatum G K v.val (T v)
      (χ v.val (tt (ρ (zeta v).geometric))) Z₀)
    (Ω : Point F k → Type) [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
    (ω : ∀ i, Ω i →* MulAut (X i))
    (height : ∀ i, X i → ℕ)
    (_hht : ∀ (v : U) w x, height v.val (ω v.val w x) = height v.val x)
    (_hinv : ∀ (v : U) j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ
      (ω v.val w).toMonoidHom (poly v.val j) = poly v.val j)
    (_htri : ∀ (v : U) m, ∃ j, (poly v.val j).coeff m ≠ 0 ∧ ∀ x,
      (poly v.val j).coeff x ≠ 0 → height v.val x < height v.val m ∨ ∃ w, x = ω v.val w m),
    ∃ (A : Directions Γ Par) (w : A.Coeff ℂ), A.D = ds ∧ A.Z = Z ∧
    (∀ f : A.forms w, V3Growth heightG f.val) ∧
    (∀ (f : A.forms w) (p : Par),
      ∃ B : Submodule ℂ (Adeles G K → ℂ), FiniteDimensional ℂ B ∧
        ∀ z : Z p, (fun g => (ds p).period.term f.val (z.val * g)) ∈ B) ∧
    let τ := A.action w
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
      (π : Representation ℂ (Adeles G K) P), Occurs τ π ∧ CyclicSimple π ∧
      ∃ x : P, x ≠ 0 ∧ (∀ g ∈ level G K (goodFor k F R ρ), π g x = x) ∧
        ∀ v : U,
        let sat := Spherical (K v.val) id (ev v.val)
          (fun g => π (RestrictedProduct.mulSingle K v.val g))
        sat (χ v.val (target v.val)) ∧
        ∀ t, sat t → orbit (ω v.val) t = orbit (ω v.val) (χ v.val (target v.val))


variable {B : Type} [Group B] {U : Set (Point F k)} {ρ : W k F →* B} {tt : B → B}
    {target : Point F k → B} (hm : Matches k F U ρ tt target)

include hm in
theorem Matches.fiberLocalShell : FiberLocalShell k F U ρ tt target := by
  intro R hR G _ K _ _ _ _ _ L Γ Par _ ds Z X _ χ hK T V M poly ev zeta
    hgood hbad heightG red v₀ one Q hQ r chart sect shell Z₀ loc Ω _ _ ω height hht hinv htri
  have analytic : (∀ x g, Summable (fun y : Cosets Γ Q => sect.induce x (y.out.val⁻¹*g))) ∧
      (∃ W : Set (Fin r → ℂ), IsOpen W ∧ W.Nonempty ∧ W ⊆ chart.Ω ∧
        ∀ x : chart.Ω, x.val ∈ W → ∃ g, series Γ Q (sect.induce x) g ≠ 0) := by
    rcases shell with h | ⟨b,g₀,i₀,unique,unit,cont,small⟩
    · exact ⟨(sect.fullSeries h).1, (sect.fullSeries h).2.2⟩
    · exact ⟨fun x g => (b g).converges x, (b g₀).nonzeroOpen i₀ unique unit cont small⟩
  obtain ⟨conv,seed⟩ := analytic
  choose A₀ hC using fun v : V => LeviDatum.build G K v.val _ _ (loc v)
  let C := fun v : V => Classical.choice (hC v)
  let b := fun (v : V) (j : G v.val) => (cells G K hK v.val j).b
  have cover (v : V) (g : G v.val) : ∃ j : G v.val, g ∈ DoubleCoset.doubleCoset (id j) (K v.val) (K v.val) :=
    ⟨g,DoubleCoset.mem_doubleCoset.mpr ⟨1,one_mem _,1,one_mem _,by simp⟩⟩
  let n (v : V) (j : G v.val) := (cells G K hK v.val j).n
  have hb (v : V) (j : G v.val) : Reps (K v.val) j (n v j) (b v j) :=
    (cells G K hK v.val j).reps
  obtain ⟨val,hsect,hval⟩ := section_polynomials G K L V X T hK
    (hm.cofinite_goodFor k F hR) hgood hbad hQ sect
    (fun v : V => χ v.val (tt (ρ (zeta v).geometric))) A₀ C
  obtain ⟨ho,hc⟩ := product_compact G K L V hK (hm.cofinite_goodFor k F hR) hgood hbad
  have atM : ∀ i, ∀ u ∈ L i, RestrictedProduct.mulSingle K i u ∈ M := by
    intro i u hu j
    by_cases e : j = i
    · subst j
      simpa using hu
    · simp [e]
  let v' : V := ⟨v₀.val,hR v₀.property,hm.unramified _ v₀.property⟩
  have vp := atProduct G K L ds Z v₀.val (hgood _ v'.property)
    (ω v₀.val) (poly v₀.val) (height v₀.val) (hht v₀) (hinv v₀) (htri v₀)
    (n v') (b v') (hb v') one
  obtain ⟨m,u,w,growth,real⟩ := fiberRealizeOpen G K V hK (hm.cofinite_goodFor k F hR)
    (fun v => G v.val) (fun v => X v.val) (fun _ => id) (fun v => ev v.val)
    (fun v => χ v.val (tt (ρ (zeta v).geometric))) n b cover hb ho hc L hgood hbad atM
    sect.invariant_left sect.invariant_right conv seed
    (fun v j => ⟨val v j,hval v j,hsect v j⟩) ds Z heightG red v' vp
  let A := Directions.mk ds Z m u
  refine ⟨A,w,rfl,rfl,growth,fun f p => A.finiteExponent w f p,?_⟩
  exact hm.triangularOrbits k F hR G K (A.action w) G X (fun _ => id) ev χ zeta n b hb Ω ω poly height
    (fun _ _ _ => rfl) hht hinv htri real

end DanusWeil.Places
#print axioms DanusWeil.Places.Matches.fiberLocalShell
