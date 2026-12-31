import Conjectures.LanglandsBridges.Assembly.Core.AdjointTrace
import Conjectures.LanglandsBridges.Assembly.Core.CuspBridge
import Conjectures.LanglandsBridges.Assembly.Core.Excursion
import Conjectures.LanglandsBridges.Assembly.ConstantTerm.RightSums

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
/-- Conditional cuspidal assembly. Only the actual constant terms of level
eigenfunctions need detection. The only numerical test compares adjoint
traces. Proper Levi fixed-space growth is derived from the root pairing. -/
theorem Matches.fromAdjointTrace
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
    (M : Subgroup (Adeles G K)) (ho : IsOpen (M : Set (Adeles G K)))
    (hM : ∀ y, y ∈ M ↔ ∀ i, y i ∈ L i)
    {C : Type} [AddCommGroup C] [Module ℂ C]
    (φ : Module.Dual ℂ C) (d : Adeles G K → C)
    (hne : φ ≠ 0) (hgen : Submodule.span ℂ (Set.range d) = ⊤)
    (hleft : ∀ γ ∈ Γ, ∀ g, d (γ * g) = d g)
    (hright : ∀ u ∈ M, ∀ g, d (g * u) = d g)
    (r : (Σ v : (goodFor k F R ρ), J v.val) → ℕ) (legs : ∀ z, Fin (r z) → ℕ)
    (packet : ∀ z j, LiuRepair.ExcursionPacket ℂ (Fin (legs z j) → W k F) C φ)
    (w : ∀ z j, Fin (legs z j) → W k F) (wt : ∀ z, Fin (r z) → ℂ)
    (hop : ∀ z g, ∑ j, wt z j • (packet z j).op (w z j) (d g) =
      ∑ i, d (g * RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)))
    (hval : ∀ z, ∑ j, wt z j * (packet z j).value (w z j) =
      ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric))))
    (D : ProperLevi.Adjoint) (I₀ : Par → Set D.I)
    (proper : ∀ p, I₀ p ⊂ (D.b.support : Set D.I))
    (stable : ∀ p, ProperLevi.Stable D.b (I₀ p) D.δ)
    {Y : Type} (Fr : Y → D.Λ)
    (T : Y → HeckeTest (Σ v : (goodFor k F R ρ), J v.val))
    (ht : ∀ v, (T v).eval (fun z => ev z.1.val z.2
      (χ z.1.val (tt (ρ (zeta z.1).geometric)))) = D.ι ((D.U (Fr v)).trace))
    (detect : ∀ p, ∀ f ∈ locallyConstantQuotient Γ,
      (∀ u ∈ M, ∀ g, f (g * u) = f g) →
      (∀ (z : Σ v : (goodFor k F R ρ), J v.val) g,
        ∑ i, f (g * RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)) =
          ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric))) * f g) →
      (periods p).term f ≠ 0 →
      D.LeviWitness Fr T
        (fun z => rightSumOp (fun i => RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)))
        (I₀ p) ((periods p).term f))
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
  let c (z : (Σ v : (goodFor k F R ρ), J v.val)) :=
    ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric)))
  let b' (z : (Σ v : (goodFor k F R ρ), J v.val)) (i : Fin (m z.1 z.2)) :=
    RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)
  obtain ⟨f,hf,hf0,hfix,he⟩ := LiuRepair.eigenFromTransport Γ M φ d c
    (fun z => m z.1 z.2) b' hne hgen hleft hright ho r legs packet w wt hop hval
  have van (p : Par) (g : Adeles G K) : (periods p).term f g = 0 := by
    have hv := D.vanish Fr T (fun z => rightSumOp (b' z)) c ht (I₀ p)
      (proper p) (stable p) ((periods p).term f)
      (fun z => (periods p).term_eigen (rightSumOp (b' z)) (c z) (b' z)
        (fun _ _ => rfl) f hf (funext (he z))) (detect p f hf hfix he)
    exact congrFun hv g
  apply hm.fromVanishingPeriods k F hR G K L Γ periods J X a ev χ zeta n m b q hK
    hgood hbad hr cover hb hq σ hi hmul hc _ Ω ω poly height heval hht hinv htri
  exact fun _ => ⟨f,hf,hf0,van,fun y hy => hfix y ((hM y).mpr hy),fun z _ => he z⟩

end DanusWeil.Places
#print axioms DanusWeil.Places.Matches.fromAdjointTrace
