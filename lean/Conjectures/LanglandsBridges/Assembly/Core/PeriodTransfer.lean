import Conjectures.LanglandsBridges.Assembly.Core.TraceTransfer
import Conjectures.LanglandsBridges.Assembly.Core.Radical
open LiuMass LiuPairCount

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

/-- Explicit remaining geometric hypotheses. This implication does not supply
the geometric data or the Satake correspondence for a given group. -/
def FinitePeriodCriterion {B : Type} [Group B] (U : Set (Point F k))
    (ρ : W k F →* B) (tt : B → B) (target : Point F k → B) : Prop :=
  ∀ (R : Set (Point F k)) (_ : U ⊆ R) (G : Point F k → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq (Point F k)]
  [∀ i, T2Space (G i)] (L : ∀ i, Subgroup (G i))
  (Γ : Subgroup (Adeles G K)) [DiscreteTopology Γ]
  {Par : Type} (data : Par → RadicalData Γ),
  let periods := fun p => (data p).period
  ∀
  (J X : Point F k → Type) [∀ v, CommGroup (X v)]
  (a : ∀ v, J v → G v)
  (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
  (χ : ∀ v, B → X v →* ℂˣ)
  (zeta : ∀ v : goodFor k F R ρ, LiftAt k F v.val)

  (n m : ∀ v : (goodFor k F R ρ), J v.val → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)
  (q : ∀ v j, Fin (m v j) → G v.val)
    (_hK : ∀ i, IsCompact (K i : Set (G i)))
    (_hgood : ∀ i ∈ (goodFor k F R ρ), L i = K i)
    (_hbad : ∀ i ∉ (goodFor k F R ρ), IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (_hr : ReductionBound periods)
    (_cover : ∀ (v : (goodFor k F R ρ)) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v.val j) (K v.val) (K v.val))
    (_hb : ∀ v j, Reps (K v.val) (a v.val j) (n v j) (b v j))
    (_hq : ∀ v j, Reps (K v.val) (a v.val j)⁻¹ (m v j) (q v j))
    (σ : ∀ v : (goodFor k F R ρ), G v.val → G v.val) (_hi : ∀ v, Function.Involutive (σ v))
    (_hmul : ∀ v g h, σ v (g * h) = σ v h * σ v g)
    (_hc : ∀ v g, σ v g ∈ DoubleCoset.doubleCoset g (K v.val) (K v.val))
    (M : Subgroup (Adeles G K)) (_hM : ∀ y, y ∈ M ↔ ∀ i, y i ∈ L i)
    (stalk : Q Γ M → LiuTrace.ComplexData)
    (route : LiuTrace.Route stalk) (_seed : LiuTrace.GenericInput route.generic)
    (r : (Σ v : (goodFor k F R ρ), J v.val) → ℕ) (legs : ∀ z, Fin (r z) → ℕ)
    (packet : ∀ z j, LiuRepair.ExcursionPacket ℂ (Fin (legs z j) → W k F) (Test Γ M) (tracePair Γ M (fun y => LiuTrace.str (stalk y))))
    (w : ∀ z j, Fin (legs z j) → W k F) (wt : ∀ z, Fin (r z) → ℂ)
    (_hgeo : ∀ z (u : Test Γ M) (x : Q Γ M),
      ∑ j, wt z j * ((packet z j).op (w z j) u) x =
      ∑ i, u (cls Γ M (x.out * RestrictedProduct.mulSingle K z.1.val (b z.1 z.2 i))))
    (_hval : ∀ z, ∑ j, wt z j * (packet z j).value (w z j) =
      ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric))))
    (_hsep : ∀ (ho : IsOpen (M : Set (Adeles G K))) p, BoundaryCriterion
      (fun z : (Σ v : (goodFor k F R ρ), J v.val) =>
        rightSumOp (fun i => RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)))
      (fun z => ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric))))
      ((data p).finiteBoundary M ho))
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
    ∃ τ : Representation ℂ (Adeles G K) (cuspSpace periods), (∀ a f g, (τ a f).val g = f.val (g * a)) ∧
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
theorem period_transfer : (by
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
        FinitePeriodCriterion k F U ρ tt (fun v => f (s v) * b (standardLift k F v).geometric)) := by
  classical
  intro A B C D full _ _ _ _ _ _ _ _ _ _ _ S Uπ r a ι p q f L T Ua Ub E H ss tt s d ν I b pair ev U red
    hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss


  obtain ⟨ρ,hρ,eρ,hbnd,hmatch,htr⟩ :=
    trace_transfer k F A B C D full S Uπ r a ι p q f L T Ua Ub E H ss tt s
      hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss
  refine ⟨ρ,hρ,eρ,hbnd,hmatch,?_⟩
  intro R hR G _ K _ _ _ _ _ L Γ _ Par data periods J X _ a' ev χ zeta n m b' q' hK
    hgood hbad hred' cover hb hq' σ hi hmul' hc M hM stalk route seed
    r' legs packet w wt hgeo hval hsep
  have hop : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
  obtain ⟨N,ho,_,hN,_⟩ := AdelicUniformBadLevel (Point F k) G K (goodFor k F R ρ)
    ℂ (1 : Representation ℂ (Adeles G K) ℂ) (fun i => ⟨hop i,hK i⟩)
    (hmatch.cofinite_goodFor k F hR)
    (fun x => IsLocallyConstant.const x)
    (fun _ _ _ => ⟨⊤,inferInstance,fun _ => ⟨fun _ _ _ => rfl, fun _ => trivial⟩⟩)
    L hgood hbad
  have eq : N = M := Subgroup.ext (fun y => (hN y).trans (hM y).symm)
  subst N
  refine htr R hR G K L Γ periods J X a' ev χ zeta n m b' q'
    hK hgood hbad hred' cover hb hq' σ hi hmul' hc M hM stalk route seed
    r' legs packet w wt hgeo hval ?_
  intro p
  have heq := (data p).finiteBoundary_eq M ho
  have hs := hsep ho p
  rw [heq] at hs
  exact hs

end DanusWeil.Places

#print axioms DanusWeil.Places.period_transfer
