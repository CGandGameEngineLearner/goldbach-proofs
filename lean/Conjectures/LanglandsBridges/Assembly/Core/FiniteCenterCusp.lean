import Conjectures.LanglandsBridges.Assembly.Core.PinnedLevi
import Conjectures.LanglandsBridges.Assembly.Core.AdjointWeights

noncomputable section
namespace LiuAssembly.ProperLevi
structure CentralData where
  k : Type
  [fieldK : Field k]
  [charK : CharZero k]
  [topK : TopologicalSpace k]
  [ringK : IsTopologicalRing k]
  [hausK : T2Space k]
  Λ : Type
  [grp : Group Λ]
  [topΛ : TopologicalSpace Λ]
  M : Type
  N : Type
  [addM : AddCommGroup M]
  [modM : Module k M]
  [addN : AddCommGroup N]
  [modN : Module k N]
  I : Type
  Δ : Type
  [groupΔ : Group Δ]
  [finΔ : Fintype Δ]
  P : RootPairing I k M N
  b : P.Base
  δ : Representation k Δ N
  ι : k →+* ℂ
  d : ℕ
  U : MatParam k Λ d
  e : N →ₗ[k] (Fin d → k)
  inj : Function.Injective e
  cont : Continuous U
  ss : CompletelyReducible U
  B : Type
  [normB : NormedRing B]
  [algB : NormedAlgebra ℂ B]
  [completeB : CompleteSpace B]
  groupImage : Submonoid B
  parameter : Λ →* Bˣ
  finite : FiniteModuloCenter groupImage parameter
  tangent : (Fin d → k) → B
  exp : ∀ x, ∀ t : ℂ, NormedSpace.exp (t • tangent x) ∈ groupImage
  adj : ∀ g x, tangent ((U g).mulVec x) * (parameter g).val = (parameter g).val * tangent x
  toral : ∀ x, (∀ h ∈ groupImage, Commute (tangent x) h) → ∃ y, e y = x
  root : ∀ i ∈ b.support, ∃ h ∈ groupImage, ∃ z : B, z ≠ 0 ∧
    ∀ y, tangent (e y) * h - h * tangent (e y) = ι (P.toLinearMap (P.root i) y) • z
  pin : ∀ g : Δ, ∃ w : Λ, ∀ y, (∀ i ∈ b.support, P.toLinearMap (P.root i) y = 0) →
    (U w).mulVec (e y) = e (δ g y)

attribute [instance] CentralData.fieldK CentralData.charK CentralData.topK CentralData.ringK CentralData.hausK
  CentralData.grp CentralData.topΛ CentralData.addM CentralData.modM CentralData.addN CentralData.modN
  CentralData.groupΔ CentralData.finΔ

attribute [instance] CentralData.normB CentralData.algB CentralData.completeB

def CentralData.data (R : CentralData) : Adjoint :=
  adjointOfCentralizer R.b R.δ R.ι R.e R.inj R.U R.cont R.ss R.groupImage
    R.parameter R.finite R.tangent R.exp R.adj R.toral R.root R.pin

end LiuAssembly.ProperLevi
end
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
/-- Assembly from a centralizer finite modulo center and matrix comparisons.
The actual automorphic and geometric inputs are still required. -/
theorem Matches.fromFiniteCenter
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
    (Z₀ : ProperLevi.CentralData) (I₀ : Par → Set Z₀.data.I)
    (proper : ∀ p, I₀ p ⊂ (Z₀.data.b.support : Set Z₀.data.I))
    (stable : ∀ p, ProperLevi.Stable Z₀.data.b (I₀ p) Z₀.data.δ)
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
      (poly v.val j).coeff x ≠ 0 → height v.val x < height v.val m ∨ ∃ w, x = ω v.val w m)
    (Fr : U → Z₀.data.Λ)
    (μ : ∀ v : U, Fin Z₀.data.d → X v.val)
    (Frob : ∀ _v : U, Matrix (Fin Z₀.data.d) (Fin Z₀.data.d) ℂ)
    (matchU : ∀ v : U, ProperLevi.OrbitMatch (ω v.val) (μ v) (Frob v)
      Z₀.data.ι (Z₀.data.U (Fr v))
      (χ v.val (tt (ρ (zeta ⟨v.val, hR v.property, hm.unramified _ v.property⟩).geometric))))
    (detect : ∀ p, ∀ f ∈ locallyConstantQuotient Γ,
      (∀ u ∈ M, ∀ g, f (g * u) = f g) →
      (∀ (z : Σ v : (goodFor k F R ρ), J v.val) g,
        ∑ i, f (g * RestrictedProduct.mulSingle K z.1.val (q z.1 z.2 i)) =
          ev z.1.val z.2 (χ z.1.val (tt (ρ (zeta z.1).geometric))) * f g) →
      (periods p).term f ≠ 0 →
      ∃ (A : MatParam Z₀.data.k Z₀.data.Λ Z₀.data.d) (S : Set U) (ℓ : Module.Dual ℂ (Adeles G K → ℂ)),
        Continuous A ∧ CompletelyReducible A ∧
        (∀ g, A g ∈ Submonoid.closure (Z₀.data.generators (I₀ p))) ∧
        Dense {g : Z₀.data.Λ | ∃ (v : S) (h : Z₀.data.Λ), g = h * Fr v.val * h⁻¹} ∧
        ℓ ((periods p).term f) ≠ 0 ∧
        ∀ v ∈ S, ∃ u : X v.val →* ℂˣ,
          ProperLevi.OrbitMatch (ω v.val) (μ v) (Frob v) Z₀.data.ι (A (Fr v)) u ∧
          ∀ j, ℓ (rightSumOp (fun i => RestrictedProduct.mulSingle K v.val
            (q ⟨v.val, hR v.property, hm.unramified _ v.property⟩ j i)) ((periods p).term f)) =
              ev v.val j u * ℓ ((periods p).term f)) :
    ∃ τ : Representation ℂ (Adeles G K) (cuspSpace periods), (∀ a f g, (τ a f).val g = f.val (g * a)) ∧
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
      (π : Representation ℂ (Adeles G K) P), Occurs τ π ∧ CyclicSimple π ∧
      ∃ x : P, x ≠ 0 ∧ (∀ g ∈ level G K (goodFor k F R ρ), π g x = x) ∧
        ∀ v : U,
        let sat := Spherical (K v.val) (a v.val) (ev v.val)
          (fun g => π (RestrictedProduct.mulSingle K v.val g))
        sat (χ v.val (target v.val)) ∧
        ∀ t, sat t → orbit (ω v.val) t = orbit (ω v.val) (χ v.val (target v.val)) := by
  refine hm.fromPinnedLevi k F hR G K L Γ periods J X a ev χ zeta n m b q hK hgood
    hbad hr cover hb hq σ hi hmul hc M ho hM φ d hne hgen hleft hright r legs packet w wt
    hop hval Z₀.data I₀ proper stable Ω ω poly height heval hht hinv htri Fr
    (fun v => ProperLevi.diagonalAverage (ω v.val) (μ v) (Frob v))
    (fun v => ProperLevi.symmetric_average _ _ _)
    (fun v => ProperLevi.evaluate_average _ _ _ _ _ _ (matchU v)) ?_
  intro p f hf hfix he hn
  obtain ⟨A,S,ℓ,ha,sa,gen,dense,hl,h⟩ := detect p f hf hfix he hn
  refine ⟨A,S,ℓ,ha,sa,gen,dense,hl,?_⟩
  intro v hv
  obtain ⟨u,hu,heq⟩ := h v hv
  exact ⟨u,ProperLevi.evaluate_average _ _ _ _ _ _ hu,heq⟩
end DanusWeil.Places
#print axioms DanusWeil.Places.Matches.fromFiniteCenter
