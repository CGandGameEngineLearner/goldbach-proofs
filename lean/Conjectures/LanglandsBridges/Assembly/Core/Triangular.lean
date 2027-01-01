import Conjectures.LanglandsBridges.AssemblySatakeTriangularOrbits
import Conjectures.LanglandsBridges.Assembly.Core.MainBridge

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
  {A : Type} [AddCommGroup A] [Module ℂ A]
  (ρA : Representation ℂ (Adeles G K) A)
  (J X : Point F k → Type) [∀ v, CommGroup (X v)]
  (a : ∀ v, J v → G v)
  (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
  (χ : ∀ v, B → X v →* ℂˣ)
  (z : ∀ v : goodFor k F R ρ, LiftAt k F v.val)


variable (n : ∀ v : goodFor k F R ρ, J v.val → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)
  (hb : ∀ v j, Reps (K v.val) (a v.val j) (n v j) (b v j))


set_option Elab.async false
set_option maxHeartbeats 1500000
omit [∀ i, IsTopologicalGroup (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))] in
include hm hR hb in
/-- Orbit identification using triangularity on the required places.
No spanning result for all orbit sums is assumed. -/
theorem Matches.triangularOrbits
    (Ω : Point F k → Type) [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
    (σ : ∀ i, Ω i →* MulAut (X i))
    (poly : ∀ i, J i → MonoidAlgebra ℂ (X i))
    (height : ∀ i, X i → ℕ)
    (heval : ∀ (v : U) j t, ev v.val j t =
      MonoidAlgebra.lift ℂ ℂ (X v.val) ((Units.coeHom ℂ).comp t) (poly v.val j))
    (hht : ∀ (v : U) w x, height v.val (σ v.val w x) = height v.val x)
    (hinv : ∀ (v : U) j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ
      (σ v.val w).toMonoidHom (poly v.val j) = poly v.val j)
    (htri : ∀ (v : U) m, ∃ j, (poly v.val j).coeff m ≠ 0 ∧ ∀ x,
      (poly v.val j).coeff x ≠ 0 → height v.val x < height v.val m ∨ ∃ w, x = σ v.val w m)
    (h : (Realizes G K (goodFor k F R ρ) ρA (fun v => J v.val) (fun v => X v.val)
    (fun v => a v.val) (fun v => ev v.val) (fun v => χ v.val (tt (ρ (z v).geometric))))) :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
      (π : Representation ℂ (Adeles G K) P), Occurs ρA π ∧ CyclicSimple π ∧
      ∃ x : P, x ≠ 0 ∧ (∀ g ∈ level G K (goodFor k F R ρ), π g x = x) ∧
        ∀ v : U,
        let sat := Spherical (K v.val) (a v.val) (ev v.val)
          (fun g => π (RestrictedProduct.mulSingle K v.val g))
        sat (χ v.val (target v.val)) ∧
        ∀ t, sat t → orbit (σ v.val) t = orbit (σ v.val) (χ v.val (target v.val)) := by
  obtain ⟨P,iP,mP,π,hπ,hi,⟨x,hx,hfix⟩,hs⟩ := h
  refine ⟨P,iP,mP,π,hπ,hi,x,hx,hfix,?_⟩
  intro v
  let w : (goodFor k F R ρ) := ⟨v.val,hm.subset_goodFor k F hR v.property⟩
  have fixed : ∀ k' ∈ K v.val, π (RestrictedProduct.mulSingle K v.val k') x = x :=
    fun k' hk => hfix _ (fixedSingle G K (goodFor k F R ρ) w k' hk)
  let t₀ := χ v.val (target v.val)
  have hs₀ : Spherical (K v.val) (a v.val) (ev v.val)
      (fun g => π (RestrictedProduct.mulSingle K v.val g)) t₀ := by
    dsimp only [t₀]
    rw [← hm.value v.val v.property (z w)]
    exact hs w
  refine ⟨hs₀,?_⟩
  intro t ht
  have eq (j : J v.val) : ev v.val j t = ev v.val j t₀ := by
    apply smul_left_injective ℂ hx
    exact (ht x fixed j (n w j) (b w j) (hb w j)).symm.trans
      (hs₀ x fixed j (n w j) (b w j) (hb w j))
  apply orbit_eq
  apply (AssemblySatakeTriangularOrbits (X v.val) (Ω v.val) (J v.val)
    (σ v.val) (poly v.val) (height v.val) (hht v) (hinv v) (htri v) t t₀).mp
  intro j
  exact (heval v j t).symm.trans ((eq j).trans (heval v j t₀))
end DanusWeil.Places
#print axioms DanusWeil.Places.Matches.triangularOrbits
#print axioms Conjectures.LanglandsBridges.AssemblySatakeTriangularOrbits
