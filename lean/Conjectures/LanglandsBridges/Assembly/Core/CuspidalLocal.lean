import Conjectures.LanglandsBridges.Assembly.Core.Modular
import Conjectures.LanglandsBridges.Assembly.Core.BoundaryDual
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

def CuspidalLocal {B : Type} [Group B] (U : Set (Point F k))
    (ρ : W k F →* B) (tt : B → B) (target : Point F k → B) : Prop :=
  ∀ (R : Set (Point F k)) (_ : U ⊆ R) (G : Point F k → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq (Point F k)]
  [∀ i, T2Space (G i)] (L : ∀ i, Subgroup (G i))
  (Γ : Subgroup (Adeles G K)) [DiscreteTopology Γ]
  {Par : Type} (data : Par → RadicalData Γ),
  let periods := fun p => (data p).period
  ∀
  (X : Point F k → Type) [∀ v, CommGroup (X v)]
  (χ : ∀ v, B → X v →* ℂˣ)
  (hK : ∀ i, IsCompact (K i : Set (G i)))
  (T : ∀ v : goodFor k F R ρ, BorelData (K v.val) (X v.val)),
  let V := goodFor k F R ρ
  let M := productLevel G K L
  let poly := satakePolynomial G K hK V X T
  let ev := satakeValue G K hK V X T
  let zeta := fun v : V => standardLift k F v.val
  let b := fun (v : V) (j : G v.val) => (cells G K hK v.val j).b
  let q := fun (v : V) (j : G v.val) => (cells G K hK v.val j⁻¹).b
  ∀ (_hgood : ∀ i ∈ (goodFor k F R ρ), L i = K i)
    (_hbad : ∀ i ∉ (goodFor k F R ρ), IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (_hr : ReductionBound periods)
    (σ : ∀ v : (goodFor k F R ρ), G v.val → G v.val) (_hi : ∀ v, Function.Involutive (σ v))
    (_hmul : ∀ v g h, σ v (g * h) = σ v h * σ v g)
    (_hc : ∀ v g, σ v g ∈ DoubleCoset.doubleCoset g (K v.val) (K v.val))
    (stalk : Q Γ M → LiuTrace.ComplexData)
    (route : LiuTrace.Route stalk) (_seed : LiuTrace.GenericInput route.generic)
    (r : (Σ v : (goodFor k F R ρ), G v.val) → ℕ) (legs : ∀ z, Fin (r z) → ℕ)
    (packet : ∀ z j, LiuRepair.ExcursionPacket ℂ (Fin (legs z j) → W k F) (Test Γ M) (tracePair Γ M (fun y => LiuTrace.str (stalk y))))
    (w : ∀ z j, Fin (legs z j) → W k F) (wt : ∀ z, Fin (r z) → ℂ)
    (_hgeo : ∀ z (u : Test Γ M) (x : Q Γ M),
      ∑ j, wt z j * ((packet z j).op (w z j) u) x =
      ∑ i, u (cls Γ M (x.out * RestrictedProduct.mulSingle K z.1.val (b z.1 z.2 i))))
    (_hval : ∀ z, ∑ j, wt z j * (packet z j).value (w z j) =
      ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric))))
    (_hsep : ∀ (ho : IsOpen (M : Set (Adeles G K))) p, BoundaryCriterion
      (fun z : (Σ v : (goodFor k F R ρ), G v.val) =>
        rightSumOp (fun i => RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)))
      (fun z => ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric))))
      ((data p).finiteBoundary M ho) ∨
      ((∀ v, (T v).Normalized) ∧ BoundaryCriterion
      (fun z : (Σ v : (goodFor k F R ρ), G v.val) =>
        rightSumOp (fun i => RestrictedProduct.mulSingle K z.1.val (b z.1 z.2 i)))
      (fun z => ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric)))⁻¹)
      ((data p).finiteBoundary M ho)))
    (Ω : Point F k → Type) [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
    (ω : ∀ i, Ω i →* MulAut (X i))
    (height : ∀ i, X i → ℕ)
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
        let sat := Spherical (K v.val) id (ev v.val)
          (fun g => π (RestrictedProduct.mulSingle K v.val g))
        sat (χ v.val (target v.val)) ∧
        ∀ t, sat t → orbit (ω v.val) t = orbit (ω v.val) (χ v.val (target v.val))


variable {B : Type} [Group B] {U : Set (Point F k)} {ρ : W k F →* B} {tt : B → B}
    {target : Point F k → B} (hm : Matches k F U ρ tt target)

include hm in
theorem Matches.cuspidalLocal : CuspidalLocal k F U ρ tt target := by
  intro R hR G _ K _ _ _ _ _ L Γ _ Par ds periods X _ χ hK T V M poly ev zeta b q
    hgood hbad hr σ hi hmul hc stalk route seed r legs packet w wt hgeo hval hsep
    Ω _ _ ω height hht hinv htri
  have cover (v : V) (g : G v.val) : ∃ j : G v.val, g ∈ DoubleCoset.doubleCoset (id j) (K v.val) (K v.val) :=
    ⟨g,DoubleCoset.mem_doubleCoset.mpr ⟨1,one_mem _,1,one_mem _,by simp⟩⟩
  let n (v : V) (j : G v.val) := (cells G K hK v.val j).n
  have hb (v : V) (j : G v.val) : Reps (K v.val) j (n v j) (b v j) :=
    (cells G K hK v.val j).reps
  let m (v : V) (j : G v.val) := (cells G K hK v.val j⁻¹).n
  have hq (v : V) (j : G v.val) : Reps (K v.val) j⁻¹ (m v j) (q v j) :=
    (cells G K hK v.val j⁻¹).reps
  have ho := (product_compact G K L V hK (hm.cofinite_goodFor k F hR) hgood hbad).1
  refine hm.fromSpecializations k F hR G K L Γ periods G X (fun _ => id) ev χ zeta n m b q
    hK hgood hbad hr cover hb hq σ hi hmul hc M (fun _ => Iff.rfl) stalk route seed.nonzero
    r legs packet w wt hgeo hval ?_ Ω ω poly height (fun _ _ _ => rfl) hht hinv htri
  intro p
  have hs := hsep ho p
  rw [(ds p).finiteBoundary_eq M ho] at hs
  rcases hs with h | ⟨hd,h⟩
  · exact h
  let flip (z : Σ v : V, G v.val) : Σ v : V, G v.val := ⟨z.1,z.2⁻¹⟩
  apply BoundaryCriterion.pullTests flip
  let H (z : Σ v : V, G v.val) :=
    rightSumOp (fun i => RestrictedProduct.mulSingle K z.1.val (b z.1 z.2 i))
  have hi' : (fun z : Σ v : V, G v.val => H (flip z)) ∘ flip = H := by
    funext z
    exact congrArg H (by simp [flip])
  let c (z : Σ v : V, G v.val) := ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric)))
  have ht : c ∘ flip = fun z : Σ v : V, G v.val =>
      ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric)))⁻¹ := by
    funext z
    exact satake_inversion G K hK V X T z.1
      ((T z.1).half_of_normalized ((Fact.out : ∀ i, IsOpen (K i : Set (G i))) z.1.val)
        (hK z.1.val) (hd z.1)) _ _
  change BoundaryCriterion ((fun z => H (flip z)) ∘ flip) (c ∘ flip) _
  rw [hi',ht]
  exact h

end DanusWeil.Places
#print axioms DanusWeil.Places.Matches.cuspidalLocal
