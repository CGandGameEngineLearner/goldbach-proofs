import Conjectures.LanglandsBridges.V3SourceCentralSocleLeviProjection
import Conjectures.LanglandsBridges.V3SourceNormalizedSlicePrescribedQuotient
import Conjectures.LanglandsBridges.Assembly.Core.SourceMatch

/-! liuxiv:2612.0205v3, Proposition 2.4, Step 2, pp. 15–16.
The two source theorems are the imported community proofs, not assumptions.
The output recovers the original representation and vector, not an unspecified
simple quotient.  No claim that the initial automorphic constant term exists.
-/
open Conjectures.LanglandsBridges
namespace LiuSynthesis
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500

/-- The entire projection and normalized model on the *same* projected ψ. -/
theorem sourceSocleLink : (by
  classical
  exact
    ∀ (G M X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [AddCommGroup X] [Module ℂ X]
      (P N K : Subgroup G) (ι : M →* G) (D : Set G) (q : P →* M) (h : M → ℂ)
      (C : Submodule ℂ (M → ℂ)) (φ : G → ℂ) (π : Representation ℂ G X) (x : X),
    let Z := Subgroup.center M
    let shift := fun (b : M) (u : M → ℂ) => fun m => u (m*b)
    let stable := fun (V : Submodule ℂ (M → ℂ)) => ∀ b u, u ∈ V → shift b u ∈ V
    let scalar := fun (χ : ↥Z →* ℂˣ) (V : Submodule ℂ (M → ℂ)) =>
      ∀ z : ↥Z, ∀ u ∈ V, shift z.val u = (χ z : ℂ) • u
    let simple := fun (T : Submodule ℂ (M → ℂ)) => T ≠ ⊥ ∧ stable T ∧
      ∀ U : Submodule ℂ (M → ℂ), U ≤ T → stable U → U = ⊥ ∨ U = T
    let cut := fun (f : G → ℂ) (g : G) (m : M) => f (ι m * g)
    let slices := fun f => Submodule.span ℂ (Set.range (cut f))
    let carries := fun (f : G → ℂ) => ∀ (n : ℕ) (b : Fin n → G) (a : Fin n → ℂ),
      (∀ g, ∑ i, a i * f (g * b i) = 0) → ∑ i, a i • π (b i) x = 0
    IsClosed (P : Set G) → Continuous ι → Continuous q →
    (∀ m, ∃ b : P, b.val = ι m ∧ q b = m) →
    Continuous h → IsLocallyConstant h → (∀ b c, h (b*c) = h b + h c) →
    (∀ b : P, ∃ a ∈ N, b.val = a * ι (q b)) →
    IsCompact D → IsOpen (K : Set G) →
    (∀ g, ∃ p ∈ P, ∃ c ∈ D, g = p*c) →
    (∀ m, ∀ a ∈ N, ι m * a * (ι m)⁻¹ ∈ N) →
    (∀ a ∈ N, ∀ g, φ (a*g) = φ g) → (∀ b ∈ K, ∀ g, φ (g*b) = φ g) →
    stable C → (∀ g, cut φ g ∈ C) →
    (∀ u ∈ C, FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun z : ↥Z => shift z.val u)))) →
    (∀ (χ : ↥Z →* ℂˣ) (V : Submodule ℂ (M → ℂ)), V ≤ C → stable V → scalar χ V →
      V = Submodule.span ℂ {u | ∃ T : Submodule ℂ (M → ℂ), T ≤ V ∧ simple T ∧ u ∈ T}) →
    (∀ y : X, y ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a y)) = ⊤) →
    x ≠ 0 → carries φ →
    ∃ (χ : ↥Z →* ℂˣ) (ζ ψ : G → ℂ) (T : Submodule ℂ (M → ℂ))
      (p : Module.End ℂ (M → ℂ)) (L : Subgroup G),
      ζ ∈ Submodule.span ℂ {f : G → ℂ | ∃ (z : ↥Z) (a : G), ∀ g, f g = φ (ι z.val * g * a)} ∧
      ζ ≠ 0 ∧ carries ζ ∧ slices ζ ≤ C ∧ scalar χ (slices ζ) ∧
      T ≤ slices ζ ∧ simple T ∧ scalar χ T ∧
      (∀ u ∈ T, p u = u) ∧ (∀ u ∈ slices ζ, p u ∈ T ∧ ∀ b, p (shift b u) = shift b (p u)) ∧
      (∀ g, cut ψ g = p (cut ζ g)) ∧ slices ψ = T ∧ ψ ≠ 0 ∧ carries ψ ∧
      IsOpen (L : Set G) ∧ (∀ b ∈ L, ∀ g, ζ (g*b) = ζ g ∧ ψ (g*b) = ψ g) ∧
      (∀ a ∈ N, ∀ g, ζ (a*g) = ζ g ∧ ψ (a*g) = ψ g) ∧
      (∀ a ∈ N, ∀ m g, cut ψ (a * ι m * g) = shift m (cut ψ g)) ∧
    let rg := fun (a : G) (f : G → ℂ) (g : G) => f (g*a)
    let rm := fun (b : M) (u : M → ℂ) (m : M) => u (m*b)
    let twist := fun (u : M → ℂ) (m : M) => Complex.exp (-(h m)) * u m
    let C₀ := Submodule.span ℂ (Set.range (fun g => twist (cut ψ g)))
    let Y := Submodule.span ℂ (Set.range (fun a => rg a ψ))
    ∃ (τ : Representation ℂ G Y) (σ : Representation ℂ M C₀)
      (ev : Y →ₗ[ℂ] (G → C₀)) (proj : Y →ₗ[ℂ] X) (y : Y),
      y.val = ψ ∧ proj y = x ∧ Function.Surjective proj ∧ Function.Injective ev ∧
      (∀ a f, (τ a f).val = rg a f.val ∧ proj (τ a f) = π a (proj f)) ∧
      (∀ m u, (σ m u).val = rm m u.val) ∧
      (∀ f : Y, IsLocallyConstant (fun a => τ a f)) ∧
      (∀ u : C₀, IsLocallyConstant (fun b => σ b u)) ∧
      (∀ u : C₀, u ≠ 0 → Submodule.span ℂ (Set.range fun b => σ b u) = ⊤) ∧
      (∀ f g, (ev f g).val = twist (cut f.val g)) ∧
      (∀ b : P, ∀ f g, ev f (b.val * g) = Complex.exp (h (q b)) • σ (q b) (ev f g)) ∧
      (∀ f a g, ev (τ a f) g = ev f (g*a)) ∧
      ∀ J : Subgroup G, IsCompact (J : Set G) →
      ∀ w : X, w ≠ 0 → (∀ j ∈ J, π j w = w) →
      ∃ f : Y, proj f = w ∧ (∀ j ∈ J, τ j f = f) ∧
        ∀ D : Set G, (∀ g, ∃ b : P, ∃ c ∈ D, ∃ j ∈ J, g = b.val * c * j) →
        ∃ c ∈ D, ev f c ≠ 0 ∧
          ∀ b : P, c⁻¹ * b.val * c ∈ J → σ (q b) (ev f c) = ev f c) := by
  classical
  intro G M X _ _ _ _ _ _ _ _ P N K ι D q h C φ π x Z shift stable scalar simple cut slices carries
    closed hi hq sectionQ hc hl hadd split hD hK cover normal left right st mem fin semi irr hx rel
  have dec : ∀ p ∈ P, ∃ a ∈ N, ∃ m, p = a * ι m := by
    intro p hp
    obtain ⟨a,ha,e⟩ := split ⟨p,hp⟩
    exact ⟨a,ha,q ⟨p,hp⟩,e⟩
  obtain ⟨χ,ζ,ψ,T,p,L,hζ,nζ,cζ,sζ,scζ,hT,simT,scT,pid,peq,pψ,sψ,nψ,cψ,op,fix,linv,cov⟩ :=
    V3SourceCentralSocleLeviProjection G M X P N K ι D C φ π x hD hK cover dec normal left right
      st mem fin semi irr hx rel
  refine ⟨χ,ζ,ψ,T,p,L,hζ,nζ,cζ,sζ,scζ,hT,simT,scT,pid,peq,pψ,sψ,nψ,cψ,op,fix,linv,cov,?_⟩
  have simpleψ : simple (slices ψ) := Eq.mpr (congrArg simple sψ) simT
  have covariance : ∀ b : P, ∀ g, cut ψ (b.val * g) = shift (q b) (cut ψ g) := by
    intro b g
    obtain ⟨a,ha,e⟩ := split b
    exact (congrArg (fun z => cut ψ (z * g)) e).trans (cov a ha (q b) g)
  exact V3SourceNormalizedSlicePrescribedQuotient G M X P L ι q h ψ π x closed hi hq sectionQ
    hc hl hadd op (fun a ha => funext fun g => (fix a ha g).2) covariance
    simpleψ.1 simpleψ.2.1 simpleψ.2.2 hx irr cψ

#print axioms sourceSocleLink

/-- For adeles, the same simple normalized Levi representation works for *all*
subsets of the source spherical locus. The designated vector x is the image of
the projected cyclic generator; the full-level vector may differ from x. -/
theorem sourceSocleAllPlaces : (by
  classical
  exact
    ∀ (I : Type) (A : I → Type) [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
      [∀ i, IsTopologicalGroup (A i)] (J : ∀ i, Subgroup (A i)) [DecidableEq I]
      [Fact (∀ i, IsOpen (J i : Set (A i)))]
      (M X : Type) [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [AddCommGroup X] [Module ℂ X],
    let G := Adeles A J
    ∀ (P N K : Subgroup G) (ι : M →* G) (D : Set G) (q : P →* M) (h : M → ℂ)
      (C : Submodule ℂ (M → ℂ)) (φ : G → ℂ) (π : Representation ℂ G X) (x : X)
      (E : Type) [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ G E),
    Occurs ρ π → (∀ i, IsCompact (J i : Set (A i))) →
    let Z := Subgroup.center M
    let shift := fun (b : M) (u : M → ℂ) => fun m => u (m*b)
    let stable := fun (V : Submodule ℂ (M → ℂ)) => ∀ b u, u ∈ V → shift b u ∈ V
    let scalar := fun (χ : ↥Z →* ℂˣ) (V : Submodule ℂ (M → ℂ)) =>
      ∀ z : ↥Z, ∀ u ∈ V, shift z.val u = (χ z : ℂ) • u
    let simple := fun (T : Submodule ℂ (M → ℂ)) => T ≠ ⊥ ∧ stable T ∧
      ∀ U : Submodule ℂ (M → ℂ), U ≤ T → stable U → U = ⊥ ∨ U = T
    let cut := fun (f : G → ℂ) (g : G) (m : M) => f (ι m * g)
    let slices := fun f => Submodule.span ℂ (Set.range (cut f))
    let carries := fun (f : G → ℂ) => ∀ (n : ℕ) (b : Fin n → G) (a : Fin n → ℂ),
      (∀ g, ∑ i, a i * f (g * b i) = 0) → ∑ i, a i • π (b i) x = 0
    IsClosed (P : Set G) → Continuous ι → Continuous q →
    (∀ m, ∃ b : P, b.val = ι m ∧ q b = m) →
    Continuous h → IsLocallyConstant h → (∀ b c, h (b*c) = h b + h c) →
    (∀ b : P, ∃ a ∈ N, b.val = a * ι (q b)) →
    IsCompact D → IsOpen (K : Set G) →
    (∀ g, ∃ p ∈ P, ∃ c ∈ D, g = p*c) →
    (∀ m, ∀ a ∈ N, ι m * a * (ι m)⁻¹ ∈ N) →
    (∀ a ∈ N, ∀ g, φ (a*g) = φ g) → (∀ b ∈ K, ∀ g, φ (g*b) = φ g) →
    stable C → (∀ g, cut φ g ∈ C) →
    (∀ u ∈ C, FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun z : ↥Z => shift z.val u)))) →
    (∀ (χ : ↥Z →* ℂˣ) (V : Submodule ℂ (M → ℂ)), V ≤ C → stable V → scalar χ V →
      V = Submodule.span ℂ {u | ∃ T : Submodule ℂ (M → ℂ), T ≤ V ∧ simple T ∧ u ∈ T}) →
    (∀ y : X, y ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a y)) = ⊤) →
    x ≠ 0 → carries φ →
    ∃ (ψ : G → ℂ) (T : Submodule ℂ (M → ℂ)) (χ : ↥Z →* ℂˣ),
      T = slices ψ ∧ T ≤ C ∧ simple T ∧ scalar χ T ∧ carries ψ ∧
      let twist := fun (u : M → ℂ) (m : M) => Complex.exp (-(h m)) * u m
      let C₀ := Submodule.span ℂ (Set.range (fun g => twist (cut ψ g)))
      let Y := Submodule.span ℂ (Set.range (fun a g => ψ (g*a)))
      ∃ (τ : Representation ℂ G Y) (σ : Representation ℂ M C₀)
        (R : Inducing τ P q σ) (proj : Y →ₗ[ℂ] X) (y : Y),
        y.val = ψ ∧ proj y = x ∧ Function.Surjective proj ∧
        (∀ a f, proj (τ a f) = π a (proj f)) ∧ Occurs τ π ∧
        (∀ f, IsLocallyConstant (fun a => τ a f)) ∧
        (∀ u, IsLocallyConstant (fun m => σ m u)) ∧ CyclicSimple σ ∧
        (∀ b, R.height b = h (q b)) ∧ (∀ f g, (R.ev f g).val = twist (cut f.val g)) ∧
        (∀ m u, (σ m u).val = shift m u.val) ∧
        ∀ U ⊆ sourcePlaces A J π, LocalPK A J P U →
          ∃ (x₀ : X) (u : C₀), x₀ ≠ 0 ∧ u ≠ 0 ∧
            (∀ a ∈ level A J U, π a x₀ = x₀) ∧
            (∀ p : P, p.val ∈ level A J U → σ (q p) u = u) ∧ R.MatchesSource π U x₀) := by
  classical
  intro I A _ _ _ J _ _ M X _ _ _ _ _ G P N K ι D q h C φ π x E _ _ ρ occ compactJ
    Z shift stable scalar simple cut slices carries closed hi hq sectionQ hc hl hadd split hD hK
    cover normal left right st mem fin semi irr hx rel
  obtain ⟨χ,ζ,ψ,T,p,L,_,_,_,sζ,_,hT,simT,scT,_,_,_,sψ,_,cψ,_,_,_,_,
    τ,σ,ev,proj,y,hy,pry,sur,inj,eq,act,smooth,smoothM,sim,formula,cov,rightEv,_⟩ :=
    sourceSocleLink G M X P N K ι D q h C φ π x closed hi hq sectionQ hc hl hadd split hD hK
      cover normal left right st mem fin semi irr hx rel
  let R : Inducing τ P q σ := {
    closed := closed
    height := fun b => h (q b)
    cont := hc.comp hq
    add := fun b c => by rw [map_mul,hadd]
    ev := ev
    inj := inj
    left := cov
    right := rightEv }
  have sub : Occurs τ π := by
    refine ⟨⟨⊤,fun _ _ _ => Submodule.mem_top,proj.comp (Submodule.subtype ⊤),?_,?_⟩,occ.2⟩
    · intro z
      obtain ⟨v,hv⟩ := sur z
      exact ⟨⟨v,Submodule.mem_top⟩,hv⟩
    · intro a f g e
      change proj g.val = π a (proj f.val)
      rw [e]; exact (eq a _).2
  refine ⟨ψ,T,χ,sψ.symm,hT.trans sζ,simT,scT,cψ,τ,σ,R,proj,y,hy,pry,sur,
    fun a f => (eq a f).2,sub,smooth,smoothM,sim,fun _ => rfl,formula,act,?_⟩
  exact R.source sub irr smooth compactJ hx

#print axioms sourceSocleAllPlaces
end LiuSynthesis
