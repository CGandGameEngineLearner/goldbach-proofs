import Conjectures.LanglandsBridges.Assembly.Core.Triangular
import Conjectures.LanglandsBridges.Assembly.ConstantTerm.Tests

open LiuSynthesis LiuAssembly Conjectures.LanglandsBridges
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft
local notation "O₁" => (Atlas.R (reciprocalChart k F))

variable {B : Type} [Group B] {U R : Set (Point F k)} {ρ : W k F →* B}
  {tt : B → B} {target : Point F k → B}
  (hm : Matches k F U ρ tt target) (hR : U ⊆ R)

variable (G : Point F k → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq (Point F k)]
  [∀ i, T2Space (G i)] (L : ∀ i, Subgroup (G i))
  (Γ : Subgroup (Adeles G K)) [DiscreteTopology Γ]
  {Par : Type} (periods : Par → Period Γ)
  (J X : Point F k → Type) [∀ v, CommGroup (X v)]
  (a : ∀ v, J v → G v)
  (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
  (χ : ∀ v, B → X v →* ℂˣ)
  (zeta : ∀ v : goodFor k F R ρ, LiftAt k F v.val)

variable (n m : ∀ v : (goodFor k F R ρ), J v.val → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)
  (q : ∀ v j, Fin (m v j) → G v.val)

set_option maxHeartbeats 2200000
set_option Elab.async false
include hm hR
/-- A criterion, not an existence theorem for the finite tests. In an application
to cuspidality the periods must include the radicals of all proper parabolics
and the reduction bound must be verified after handling the split center.
The place set is not shrunk and the representation is chosen only once. -/
theorem Matches.fromVanishingPeriods
    (hK : ∀ i, IsCompact (K i : Set (G i)))
    (hgood : ∀ i ∈ (goodFor k F R ρ), L i = K i)
    (hbad : ∀ i ∉ (goodFor k F R ρ), IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (hr : ReductionBound periods)
    (cover : ∀ (v : (goodFor k F R ρ)) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v.val j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v.val j) (n v j) (b v j))
    (hq : ∀ v j, Reps (K v.val) (a v.val j)⁻¹ (m v j) (q v j))
    (σ : ∀ v : (goodFor k F R ρ), G v.val → G v.val) (hi : ∀ v, Function.Involutive (σ v))
    (hmul : ∀ v g h, σ v (g * h) = σ v h * σ v g)
    (hc : ∀ v g, σ v g ∈ DoubleCoset.doubleCoset g (K v.val) (K v.val))
    (htest : ∀ D : Finset (Σ v : (goodFor k F R ρ), J v.val), ∃ f ∈ locallyConstantQuotient Γ, f ≠ 0 ∧
      (∀ p g, (periods p).term f g = 0) ∧
      (∀ y : Adeles G K, (∀ i, y i ∈ L i) → ∀ g, f (g * y) = f g) ∧
      ∀ z ∈ D, ∀ g, ∑ i, f (g * RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)) =
        ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric))) * f g)

    (Ω : Point F k → Type) [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
    (ω : ∀ i, Ω i →* MulAut (X i))
    (poly : ∀ i, J i → MonoidAlgebra ℂ (X i))
    (height : ∀ i, X i → ℕ)
    (heval : ∀ (v : U) j t, ev v.val j t =
      MonoidAlgebra.lift ℂ ℂ (X v.val) ((Units.coeHom ℂ).comp t) (poly v.val j))
    (hht : ∀ (v : U) w x, height v.val (ω v.val w x) = height v.val x)
    (hinv : ∀ (v : U) j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ
      (ω v.val w).toMonoidHom (poly v.val j) = poly v.val j)
    (htri : ∀ (v : U) m, ∃ j, (poly v.val j).coeff m ≠ 0 ∧ ∀ x,
      (poly v.val j).coeff x ≠ 0 → height v.val x < height v.val m ∨ ∃ w, x = ω v.val w m) :
    ∃ τ : Representation ℂ (Adeles G K) (cuspSpace periods), (∀ a f g, (τ a f).val g = f.val (g * a)) ∧
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
      (π : Representation ℂ (Adeles G K) P), Occurs τ π ∧ CyclicSimple π ∧
      ∃ x : P, x ≠ 0 ∧ (∀ g ∈ level G K (goodFor k F R ρ), π g x = x) ∧
        ∀ v : U,
        let sat := Spherical (K v.val) (a v.val) (ev v.val)
          (fun g => π (RestrictedProduct.mulSingle K v.val g))
        sat (χ v.val (target v.val)) ∧
        ∀ t, sat t → orbit (ω v.val) t = orbit (ω v.val) (χ v.val (target v.val)) := by
  obtain ⟨τ,hτ,h⟩ := cuspidalInverseTests G K L (goodFor k F R ρ) Γ periods (fun v => J v.val)
    (fun v => X v.val) (fun v => a v.val) (fun v => ev v.val)
    (fun v => χ v.val (tt (ρ (zeta v).geometric))) n m b q hK
    (hm.cofinite_goodFor k F hR) hgood hbad hr
    cover hb hq σ hi hmul hc htest
  exact ⟨τ,hτ,hm.triangularOrbits k F hR G K τ J X a ev χ zeta n b hb Ω ω poly height heval hht hinv htri h⟩

end DanusWeil.Places
#print axioms DanusWeil.Places.Matches.fromVanishingPeriods
