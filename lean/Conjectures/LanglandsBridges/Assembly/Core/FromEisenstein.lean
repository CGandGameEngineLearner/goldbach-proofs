import Conjectures.LanglandsBridges.Assembly.Core.Induced
import Conjectures.LanglandsBridges.Assembly.Core.Triangular
import Conjectures.LanglandsBridges.AdelicUniformBadLevel
open LiuEisenstein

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
  (Γ : Subgroup (Adeles G K))
  {Par : Type} [Fintype Par] (A : Directions Γ Par)
  (J X : Point F k → Type) [∀ v, CommGroup (X v)]
  (a : ∀ v, J v → G v)
  (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
  (χ : ∀ v, B → X v →* ℂˣ)
  (zeta : ∀ v : goodFor k F R ρ, LiftAt k F v.val)

variable (n : ∀ v : (goodFor k F R ρ), J v.val → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)


set_option maxHeartbeats 2200000
set_option Elab.async false
include hm hR
/-- The Eisenstein branch of 3.7. The presentation, convergence, constant
term identities, and the local induced Hecke calculation remain inputs.
The resulting space need not be cuspidal or compactly supported. -/
theorem Matches.fromEisenstein
    (hK : ∀ i, IsCompact (K i : Set (G i)))
    (hgood : ∀ i ∈ (goodFor k F R ρ), L i = K i)
    (hbad : ∀ i ∉ (goodFor k F R ρ), IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (hr : A.Reduces)
    (cover : ∀ (v : (goodFor k F R ρ)) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v.val j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v.val j) (n v j) (b v j))
    (M Q : Subgroup (Adeles G K)) (hM : ∀ y, y ∈ M ↔ ∀ i, y i ∈ L i)
    {r : ℕ} {D : Chart r} (T : Family A D M Q)
    (val : ∀ v : goodFor k F R ρ, J v.val → TorusRing r)
    (hsect : ∀ v j x g,
      ∑ i, T.s x (g * RestrictedProduct.mulSingle K v.val (b v j i)) =
        D.ev x (val v j) * T.s x g)
    (hval : ∀ v j, atOne r (val v j) =
      ev v.val j (χ v.val (tt (ρ (zeta v).geometric))))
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
    let τ := A.action T.center
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
      (π : Representation ℂ (Adeles G K) P), Occurs τ π ∧ CyclicSimple π ∧
      ∃ x : P, x ≠ 0 ∧ (∀ g ∈ level G K (goodFor k F R ρ), π g x = x) ∧
        ∀ v : U,
        let sat := Spherical (K v.val) (a v.val) (ev v.val)
          (fun g => π (RestrictedProduct.mulSingle K v.val g))
        sat (χ v.val (target v.val)) ∧
        ∀ t, sat t → orbit (ω v.val) t = orbit (ω v.val) (χ v.val (target v.val)) := by
  have hop : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
  obtain ⟨N,ho,hcN,hN,_⟩ := AdelicUniformBadLevel (Point F k) G K (goodFor k F R ρ)
    ℂ (1 : Representation ℂ (Adeles G K) ℂ) (fun i => ⟨hop i,hK i⟩)
    (hm.cofinite_goodFor k F hR)
    (fun x => IsLocallyConstant.const x)
    (fun _ _ _ => ⟨⊤,inferInstance,fun _ => ⟨fun _ _ _ => rfl, fun _ => trivial⟩⟩)
    L hgood hbad
  have eq : N = M := Subgroup.ext (fun y => (hN y).trans (hM y).symm)
  subst N
  obtain ⟨u,hu,hfix,he⟩ := T.specialize ho
  let τ := A.action T.center
  have ht := A.admissible T.center hr
  have hs : SolvableAtOneLevel G K (goodFor k F R ρ) τ
      (fun v => J v.val) (fun v => X v.val) (fun v => ev v.val)
      (fun v => χ v.val (tt (ρ (zeta v).geometric))) n b := by
    refine ⟨_,inferInstance,inferInstance,τ,ht,L,hgood,hbad,fun _ => ⟨u,hu,?_,?_⟩⟩
    · intro i a ha
      apply hfix
      apply (hM _).mpr
      intro j
      by_cases e : j = i
      · subst j
        simpa using ha
      · simp [e]
    · rintro ⟨v,j⟩ _
      have e := he (n v j) (fun i => RestrictedProduct.mulSingle K v.val (b v j i))
        (val v j) (hsect v j)
      rw [hval v j] at e
      exact e
  have h := realize G K (goodFor k F R ρ) τ (fun v => J v.val) (fun v => X v.val)
    (fun v => a v.val) (fun v => ev v.val) (fun v => χ v.val (tt (ρ (zeta v).geometric)))
    n b hK (hm.cofinite_goodFor k F hR) cover hb hs
  exact hm.triangularOrbits k F hR G K τ J X a ev χ zeta n b hb Ω ω poly height heval hht hinv htri h

end DanusWeil.Places
#print axioms DanusWeil.Places.Matches.fromEisenstein
