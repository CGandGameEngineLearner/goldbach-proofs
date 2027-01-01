import Conjectures.LanglandsBridges.Assembly.Core.PeriodTransfer
import Conjectures.LanglandsBridges.Assembly.Core.FromEisenstein
import Conjectures.LanglandsBridges.Assembly.Core.CentralRows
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

set_option maxHeartbeats 3000000
set_option Elab.async false

/-- The ordinary branch in 3.7, using a single Eisenstein family on the
full good set. The cuspidal branch has distinct geometric requirements. -/
def EisensteinCriterion {B : Type} [Group B] (U : Set (Point F k))
    (ρ : W k F →* B) (tt : B → B) (target : Point F k → B) : Prop :=
  ∀ (R : Set (Point F k)) (_ : U ⊆ R) (G : Point F k → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq (Point F k)]
  [∀ i, T2Space (G i)] (L : ∀ i, Subgroup (G i))
  (Γ : Subgroup (Adeles G K))
  {Par : Type} [Fintype Par] (ds : Par → RadicalData Γ) (Z : Par → Subgroup (Adeles G K))
  (J X : Point F k → Type) [∀ v, CommGroup (X v)]
  (a : ∀ v, J v → G v)
  (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
  (χ : ∀ v, B → X v →* ℂˣ)
  (zeta : ∀ v : goodFor k F R ρ, LiftAt k F v.val)

  (n : ∀ v : (goodFor k F R ρ), J v.val → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)
    (_hK : ∀ i, IsCompact (K i : Set (G i)))
    (_hgood : ∀ i ∈ (goodFor k F R ρ), L i = K i)
    (_hbad : ∀ i ∉ (goodFor k F R ρ), IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (_hr : ∀ L' : Subgroup (Adeles G K), IsOpen (L' : Set (Adeles G K)) →
      IsCompact (L' : Set (Adeles G K)) → ∃ C : Finset (Adeles G K), ∀ g,
        (∃ c ∈ C, g ∈ DoubleCoset.doubleCoset c Γ L') ∨
        ∃ (p : Par) (z : Z p), ∃ c ∈ C, ∀ u : (ds p).N,
          u.val * (z.val * c) ∈ DoubleCoset.doubleCoset g Γ L')
    (_cover : ∀ (v : (goodFor k F R ρ)) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v.val j) (K v.val) (K v.val))
    (_hb : ∀ v j, Reps (K v.val) (a v.val j) (n v j) (b v j))
    (M Q : Subgroup (Adeles G K)) (_hM : ∀ y, y ∈ M ↔ ∀ i, y i ∈ L i)
    {r : ℕ} {D : Chart r} (S : LeviSection D Γ M Q)
    (_conv : ∀ x g, Summable (fun y : Cosets Γ Q => S.induce x (y.out.val⁻¹*g)))
    (_expand : Expansion D Γ Q S.induce)
    (_reg : Regularity D (fun x => series Γ Q (S.induce x)))
    (_central : CentralExpansion (D := D) ds Z (fun x => series Γ Q (S.induce x)))
    (val : ∀ v : goodFor k F R ρ, J v.val → TorusRing r)
    (_hsect : ∀ v j x g,
      ∑ i, S.induce x (g * RestrictedProduct.mulSingle K v.val (b v j i)) =
        D.ev x (val v j) * S.induce x g)
    (_hval : ∀ v j, atOne r (val v j) =
      ev v.val j (χ v.val (tt (ρ (zeta v).geometric))))
    (Ω : Point F k → Type) [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
    (ω : ∀ i, Ω i →* MulAut (X i))
    (poly : ∀ i, J i → MonoidAlgebra ℂ (X i))
    (height : ∀ i, X i → ℕ)
    (_heval : ∀ (v : U) j t, ev v.val j t =
      MonoidAlgebra.lift ℂ ℂ (X v.val) ((Units.coeHom ℂ).comp t) (poly v.val j))
    (_hht : ∀ (v : U) w x, height v.val (ω v.val w x) = height v.val x)
    (_hinv : ∀ (v : U) j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ
      (ω v.val w).toMonoidHom (poly v.val j) = poly v.val j)
    (_htri : ∀ (v : U) m, ∃ j, (poly v.val j).coeff m ≠ 0 ∧ ∀ x,
      (poly v.val j).coeff x ≠ 0 → height v.val x < height v.val m ∨ ∃ w, x = ω v.val w m),
    ∃ (A : Directions Γ Par) (w : A.Coeff ℂ), A.D = ds ∧ A.Z = Z ∧
    (∀ (f : A.forms w) (p : Par),
      ∃ B : Submodule ℂ (Adeles G K → ℂ), FiniteDimensional ℂ B ∧
        ∀ z : Z p, (fun g => (ds p).period.term f.val (z.val * g)) ∈ B) ∧
    let τ := A.action w
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
      (π : Representation ℂ (Adeles G K) P), Occurs τ π ∧ CyclicSimple π ∧
      ∃ x : P, x ≠ 0 ∧ (∀ g ∈ level G K (goodFor k F R ρ), π g x = x) ∧
        ∀ v : U,
        let sat := Spherical (K v.val) (a v.val) (ev v.val)
          (fun g => π (RestrictedProduct.mulSingle K v.val g))
        sat (χ v.val (target v.val)) ∧
        ∀ t, sat t → orbit (ω v.val) t = orbit (ω v.val) (χ v.val (target v.val))

/-- Produce one arithmetic transfer first. The test space and periods may then
be constructed for that parameter on its entire unramified locus. -/
theorem two_routes : (by
  classical
  exact
    ∀ (A B C D : Type)
      (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
      [Group A] [TopologicalSpace A] [T2Space A]
      [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
      [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C] [Group D]
      (S Uπ : Set (Point F k))
      (r : (W k F) →* A) (a : (W k F) →* C) (ι : C ≃* B)
      (p : A →* D) (q : B →* D) (f : A → B)
      (L : Subgroup (A × B)) (T : Subgroup B)
      (Ua : Set A) (Ub : Set B)
      (E : ℕ → Subgroup A) (H : ℕ → Subgroup B)
      (ss : A → A) (tt : B → B)
      (s : (Point F k) → A),
      let d := localDegree k F O₁
      let ν := fun i => (charts k F O₁ i).valuation
      let I := inertia k F ν
      let b := ι.toMonoidHom.comp a
      let pair := fun w => (r w, b w)
      let eval := fun x : A × B => f x.1 * x.2
      let U := {v | v ∈ S ∧ I v ≤ a.ker}
      let red := fun {G : Type} [Group G] (H : Subgroup G) (V : Set G) =>
        ∀ N : Subgroup G, N ≤ H → (N : Set G) ⊆ V →
          (∀ h ∈ H, ∀ n ∈ N, h*n*h⁻¹ ∈ N) → N = ⊥
      (Sᶜ).Finite → S ⊆ Uπ →
      (∃ O : Set C, IsOpen O ∧ 1 ∈ O ∧
        ∀ H : Subgroup C, (H : Set C) ⊆ O → H = ⊥) →
      Continuous a → Continuous r → Continuous f →
      (∀ v ∈ Uπ, I v ≤ r.ker) →
      (∀ w, p (r w) = q (b w)) →
      (∀ x, q (f x) = 1) →
      Monotone H → (∀ y, ∃ n, y ∈ H n) →
      (∃ n, ∀ w, r w ∈ E n) → (∀ n, ∃ m, ∀ x ∈ E n, f x ∈ H m) →
      (∀ w, pair w ∈ L) →
      (∀ x ∈ L, ∀ y ∈ L, f (x.1*y.1) * x.2 = f x.1 * x.2 * f y.1) →
      red (L.map (MonoidHom.fst A B)) Ua →
      b (Classical.choose (weil_degree k F full).2) ∈ T →
      (∀ x ∈ Ub, ∀ n : ℕ, 0 < n → x^n ∈ T → x = 1) →
      (∀ Z : Finset B, (∀ w, ∃ y ∈ Z, y⁻¹ * b w ∈ T) →
        ∀ x ∈ L, ∃ y ∈ Z, y⁻¹ * x.2 ∈ T) →
      (∀ w, tt (b w) = b w) →
      (∀ h : ↥L →* B, (∀ x, h x = eval x.val) →
        ∀ x : ↥L, tt (h x) = eval (ss x.val.1,tt x.val.2)) →
      (∀ v ∈ Uπ, ∀ z : ArithmeticLift k F (ν v) (d v), ss (r z.geometric) = s v) →
      ∃ ρ : W k F →* B, Continuous ρ ∧
        (∀ w, ρ w = f (r w) * b w) ∧
        (∃ n, ∀ w, ρ w ∈ H n ∧ q (ρ w) = q (b w)) ∧
        Matches k F U ρ tt (fun v => f (s v) * b (standardLift k F v).geometric) ∧
        FinitePeriodCriterion k F U ρ tt (fun v => f (s v) * b (standardLift k F v).geometric) ∧
        EisensteinCriterion k F U ρ tt (fun v => f (s v) * b (standardLift k F v).geometric)) := by
  classical
  intro A B C D full _ _ _ _ _ _ _ _ _ _ _ S Uπ r a ι p q f L T Ua Ub E H ss tt s d ν I b pair ev U red
    hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss


  obtain ⟨ρ,hρ,eρ,hbnd,hmatch,hper⟩ :=
    period_transfer k F A B C D full S Uπ r a ι p q f L T Ua Ub E H ss tt s
      hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss
  refine ⟨ρ,hρ,eρ,hbnd,hmatch,hper,?_⟩
  intro R hR G _ K _ _ _ _ _ L Γ Par _ ds Z J X _ a' ev χ zeta n b' hK
    hgood hbad hred' cover hb M Q hM r' chart sect hconv expand reg central val hsect hval
    Ω _ _ ω poly height heval' hht hinv htri
  obtain ⟨m,t,w,hw⟩ := generate (D := chart) central
  let dirs : Directions Γ Par := ⟨ds,Z,m,t⟩
  let fam : Family dirs chart M Q := ⟨sect,hconv,expand,reg,w,hw⟩
  refine ⟨dirs,fam.center,rfl,rfl,fun f p => dirs.finiteExponent fam.center f p,?_⟩
  exact hmatch.fromEisenstein k F hR G K L Γ dirs J X a' ev χ zeta n b'
    hK hgood hbad hred' cover hb M Q hM fam val hsect hval Ω ω poly height heval' hht hinv htri

end DanusWeil.Places
#print axioms DanusWeil.Places.two_routes
