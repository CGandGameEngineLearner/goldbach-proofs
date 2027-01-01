import Conjectures.LanglandsBridges.Assembly.Core.InverseTests
import Conjectures.LanglandsBridges.Assembly.CoherentFrobenius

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
  (A : Submodule ℂ (Adeles G K → ℂ))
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
/-- Conditional on the arithmetic comparison, the local transforms, and
nonvanishing tests in the stated function space at a common level.
The same irreducible representation works at every required place. -/
theorem Matches.fromInverseTests
    (hK : ∀ i, IsCompact (K i : Set (G i)))
    (hgood : ∀ i ∈ (goodFor k F R ρ), L i = K i)
    (hbad : ∀ i ∉ (goodFor k F R ρ), IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (hleft : ∀ f ∈ A, ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (hright : ∀ f ∈ A, ∀ z, (fun g => f (g * z)) ∈ A)
    (hstar : ∀ f ∈ A, (fun g => star (f g)) ∈ A)
    (hloc : ∀ f ∈ A, IsLocallyConstant f)
    (hmod : ∀ f ∈ A, ∃ C : Set (Adeles G K), IsCompact C ∧
        ∀ g, f g ≠ 0 → ∃ γ ∈ Γ, ∃ c ∈ C, g = γ * c)
    (hfinite : ∀ M : Subgroup (Adeles G K), IsOpen (M : Set (Adeles G K)) →
      IsCompact (M : Set (Adeles G K)) →
      ∃ S : Finset (Adeles G K), ∀ f ∈ A, (∀ l ∈ M, ∀ g, f (g * l) = f g) →
        ∀ g, f g ≠ 0 → ∃ s ∈ S, g ∈ DoubleCoset.doubleCoset s Γ M)
    (cover : ∀ (v : (goodFor k F R ρ)) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v.val j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v.val j) (n v j) (b v j))
    (hq : ∀ v j, Reps (K v.val) (a v.val j)⁻¹ (m v j) (q v j))
    (σ : ∀ v : (goodFor k F R ρ), G v.val → G v.val) (hi : ∀ v, Function.Involutive (σ v))
    (hmul : ∀ v g h, σ v (g * h) = σ v h * σ v g)
    (hc : ∀ v g, σ v g ∈ DoubleCoset.doubleCoset g (K v.val) (K v.val))
    (htest : ∀ D : Finset (Σ v : (goodFor k F R ρ), J v.val), ∃ f ∈ A, f ≠ 0 ∧
      (∀ i, ∀ k ∈ L i, ∀ g, f (g * RestrictedProduct.mulSingle K i k) = f g) ∧
      ∀ z ∈ D, ∀ g, ∑ i, f (g * RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)) =
        ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric))) * f g)

    (Ω : Point F k → Type) [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
    (ω : ∀ i, Ω i →* MulAut (X i))
    (hspan : ∀ (v : U) (m : X v.val), ∃ D : Finset (J v.val), ∃ c : J v.val → ℂ,
      ∀ t : X v.val →* ℂˣ,
        ∑ w : Ω v.val, (t (ω v.val w m) : ℂ) = ∑ j ∈ D, c j * ev v.val j t) :
    ∃ τ : Representation ℂ (Adeles G K) A, (∀ a f g, (τ a f).val g = f.val (g * a)) ∧
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
      (π : Representation ℂ (Adeles G K) P), Occurs τ π ∧ CyclicSimple π ∧
      ∃ x : P, x ≠ 0 ∧ (∀ g ∈ level G K (goodFor k F R ρ), π g x = x) ∧
        ∀ v : U,
        let sat := Spherical (K v.val) (a v.val) (ev v.val)
          (fun g => π (RestrictedProduct.mulSingle K v.val g))
        sat (χ v.val (target v.val)) ∧
        ∀ t, sat t → orbit (ω v.val) t = orbit (ω v.val) (χ v.val (target v.val)) := by
  obtain ⟨τ,hτ,h⟩ := inverseTests G K L (goodFor k F R ρ) Γ A (fun v => J v.val)
    (fun v => X v.val) (fun v => a v.val) (fun v => ev v.val)
    (fun v => χ v.val (tt (ρ (zeta v).geometric))) n m b q hK
    (hm.cofinite_goodFor k F hR) hgood hbad hleft hright hstar hloc hmod hfinite
    cover hb hq σ hi hmul hc htest
  exact ⟨τ,hτ,hm.satake_orbits k F hR G K τ J X a ev χ zeta n b hb Ω ω hspan h⟩

end DanusWeil.Places
#print axioms DanusWeil.Places.Matches.fromInverseTests
