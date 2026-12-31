import Conjectures.LanglandsBridges.Assembly.ProjectedPeriod
import Conjectures.LanglandsBridges.Assembly.HeckeDescent
import Conjectures.LanglandsBridges.Assembly.ExplicitLift
namespace V1Assembly.TraceRoute
open MeasureTheory
set_option maxHeartbeats 7000000
theorem leviOrbitInput :
  (by
  classical
  exact
    ∀ (I : Type) [Fintype I] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      (p : E →* (∀ i, G i)) (χ : E →* ℂˣ)
      (Γ K : Subgroup E) (D : ∀ i, Subgroup (G i))
      (f : ∀ i, G i → ℂ),
    Continuous p → IsLocallyConstant χ →
    (∀ i, IsLocallyConstant (f i)) →
    (∀ i, ∃ x ∈ D i, f i x ≠ 0) →
    (∀ y : ∀ i, G i, (∀ i, y i ∈ D i) → ∃ x, p x = y) →
    (∀ γ ∈ Γ, χ γ = 1 ∧ ∀ i x, f i (p γ i * x) = f i x) →
    (∀ k ∈ K, χ k = 1 ∧ ∀ i x, f i (x * p k i) = f i x) →
    let F := fun x => (χ x : ℂ) * ∏ i, f i (p x i)

    ∀ (Q W M k P R : Type)
    [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [Group M] [TopologicalSpace M]
    [Field k] [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] [IsAlgClosed k]
    (Ka : Subgroup E) (β : E →* Q)
    (_kc : IsCompact (Ka : Set E)) (_cb : Continuous β)
    (_kernel : LevelKernel Ka β p χ f)
    (_stab : ∀ i, ∃ J : Subgroup (G i), IsOpen (J : Set (G i)) ∧
      ∀ a ∈ J, ∀ x, f i (x*a) = f i x)
    (fr : P → W) (place : P) (Iv : Subgroup W) (param : (Q →* ℂˣ) → W →* M)
    (reg : R → M → k) (ι : ℂ ≃+* k)
    (T : P → R → Module.End k (E → k))
    (num : P → R → ℕ) (reps : ∀ w i, Fin (num w i) → E)
    (coeff : ∀ w i, Fin (num w i) → ℂ) (z : P → R → Q)
    (_formula : ∀ w i (h : E → ℂ) x, T w i (ι ∘ h) x =
      ι (∑ j, coeff w i j * h (x * reps w i j)))
    (exc : (Q →* ℂˣ) → Finset P)
    (_away : ∀ ψ, FiniteTwist ψ → ∀ w, w ∉ exc ψ → ∀ i,
      (∀ j, β (reps w i j) = z w i) ∧
      (∀ j, ∀ a ∈ Ka, Commute (reps w i j) a) ∧
      reg i (param ψ (fr w)) = ι (ψ (z w i) : ℂ) * reg i (param 1 (fr w)) ∧
      ∀ x, ∑ j, coeff w i j * F (x*reps w i j) = ι.symm (reg i (param 1 (fr w))) * F x)
    (_spectral : ∀ ψ, FiniteTwist ψ → ∀ g ∈ Submodule.span ℂ
        (Set.range (fun a : Ka => fun x : E => F (x*a.val))),
      let h := fun x => (ψ (β x) : ℂ) * g x
      h ≠ 0 → IsLocallyConstant h → (∀ a ∈ Ka, ∀ x, h (x*a) = h x) →
      PeriodsFrom β F h → SpectralInput fr place Iv (param ψ) reg T (ι ∘ h) (exc ψ))
    (_units : ArtinUnits Ka β Iv param),
    let Kall := K ⊔ Ka
    ∀ (H B : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
      (π : E →* H) (Δ J : Subgroup H) (S : Set E)
      (bad : π.ker →* B) (L : Subgroup B),
    Function.Surjective π → Topology.IsQuotientMap π →
    Γ.map π = Δ → Kall.map π = J → π.ker ≤ Subgroup.center E →
    IsOpen (L : Set B) →
    DenseRange (fun z : ↥(Γ ⊓ π.ker : Subgroup E) => bad ⟨z.val,z.property.2⟩) →
    (∀ z : π.ker, bad z ∈ L →
      z.val ∈ (Subgroup.closure ((Kall : Set E) ∪ S)).topologicalClosure) →
    (∀ z ∈ S, ∀ x, F (x*z) = F x) →
    IsOpen (J : Set H) → IsCompact (J : Set H) → HasVolume Δ →
    CoverFor Δ (FactorPeriod p χ f π) →
    let tests := testSpan p π χ f J (num place) (reps place) (coeff place)
          (fun i => ι.symm (reg i (param 1 (fr place))))
    Iv ≤ (param 1).ker ∧
    ∃ (y : H → ℂ), Realized J y ∧
    (∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) (w : Y → H),
      FactorPeriod p χ f π Y ν w → ∀ g ∈ orbit y, ZeroPeriod g Y ν w) ∧
    (∀ d ∈ Δ, ∀ w ∈ orbit y, ∀ a, w (d * a) = w a) ∧
    (∀ (H' : Type) [Group H'] [TopologicalSpace H'] (L' : Subgroup H') (φ : H' →* H)
      (T : Type) (_ : Group T) (_ : TopologicalSpace T) (_ : IsTopologicalGroup T)
    (_ : T2Space T) (_ : LocallyCompactSpace T) (_ : SecondCountableTopology T)
    (_ : MeasurableSpace T) (_ : BorelSpace T) (Γ : Subgroup T) (_ : Countable (↥Γ))
    (_ : DiscreteTopology (↥Γ)) (D : Set T) (μ : Measure D) (_ : IsProbabilityMeasure μ)
    (v : Measure T) (_ : v.IsHaarMeasure) (_ : v.IsMulRightInvariant)
    (E : (↥Γ) × D ≃ᵐ T) (p' : H' →* T) (incl : T →* H),
    IsCompact D → IsOpen D → (∀ g y, E (g,y) = g.val * y.val) → Continuous E.symm →
    MeasurePreserving E (Measure.count.prod μ) v → Continuous p' → Function.Surjective p' →
    (∀ l ∈ L', p' l ∈ Γ) → (∀ h, φ h = incl (p' h)) →
    (∀ g ∈ Γ, incl g ∈ Δ) → FactorPeriod p χ f π D μ (fun x => incl x.val) →
    ProjectedPeriod L' φ (fun v : orbit y => v.val)) ∧
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (P Γ : Subgroup G) (q : ↥P →* H) (s : H → ↥P)
    (_cq : Continuous q) (_oq : IsOpenMap q) (_cs : Continuous s) (_sec : ∀ a, q (s a) = a)
    (N : ℕ) (h : ↥P →* Multiplicative (Fin N → ℤ)) (η : Fin N → ℂˣ)
    (_rat : ∀ g : ↥P, g.val ∈ Γ → q g ∈ Δ ∧ h g = 1)
    (_split : ∀ d ∈ Δ, ∃ a : ↥P, a.val ∈ Γ ∧ (q a)⁻¹*d ∈ Δ ⊓ Subgroup.center H)
    (_lc : ∀ j, IsLocallyConstant (fun p => (h p).toAdd j)),
    ∃ (τ : Representation ℂ (↥P) (orbit y)) (ℓ : orbit y →ₗ[ℂ] ℂ) (v : orbit y),
      v.val = y ∧ v ≠ 0 ∧
      (∀ w, ℓ w = w.val 1) ∧
      (∀ p w a, (τ p w).val a = (degreeChar h η p : ℂ) * w.val (a * q p)) ∧
      ParabolicLift Δ (Γ.comap P.subtype) q (degreeChar h η) τ ℓ ∧
      Chamber P Γ τ ℓ h ∧
      (∀ (L : Subgroup G) (O : Type) [CommRing O] [Algebra ℂ O]
        (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (pt ev : O →ₐ[ℂ] ℂ),
        (∀ p : ↥P, p.val ∈ L → h p = 1 ∧ q p ∈ J) →
        let mon := fun p : ↥P => e (AddMonoidAlgebra.single (h p).toAdd 1)
        ∃ F : G → orbit y, F 1 = v ∧ F ≠ 0 ∧
          (∀ p : ↥P, ∀ g, F (p.val*g) = (ev (mon p) / pt (mon p)) • τ p (F g)) ∧
          ∀ g, ∀ k ∈ L, F (g*k) = F g) ∧
      ∀ (A Λ W S B : Type) [Group A] [AddCommGroup Λ] [Group W] [Fintype W]
        [Group S] [Group B] (φ : S →* B) (C : SatakeChart A Λ W S B φ)
        (P₀ K : Subgroup A) (j : ↥P₀ → ↥P),
        LocalLift J tests q (degreeChar h η) C P₀ K j →
        C.LeviData P₀ K v (fun x => τ (j x) v)) := by
  classical
  intro I _ E _ _ _ G _ _ p χ Γ K D f cp lc lf nz lift ga ka F
    Q W M k P R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ka β kc cb der stab fr place Iv param reg ι T num reps coeff z formula0 exc away spectral recip Kall H B _ _ _ _ _ _ π Δ J S bad L onto quot hg hk cen op dense good trans jo jc vol cov
  obtain ⟨h₀,y,hπ,hy,real,ur,per,he⟩ := heckeDescent I E G p χ Γ K D f cp lc lf nz lift ga ka
    Q W M k P R Ka β kc cb der stab fr place Iv param reg ι T num reps coeff z formula0 exc
    away spectral recip H B π Δ J S bad L onto quot hg hk cen op dense good trans jo jc vol cov
  intro tests
  have left (d : H) (hd : d ∈ Δ) (w : H → ℂ) (hw : w ∈ orbit y) :=
    (hy.2.2.2.2.2.2.1 w hw).2.1 d hd
  refine ⟨ur,y,real,per,left,?_,?_⟩
  · intro H' _ _ L' φ T g t a b c d e₁ e₂ Γ' count disc D' μ pr v haar right E' p' incl
      cp op he ce me cont onto rat fac mem fact
    exact ⟨T,g,t,a,b,c,d,e₁,e₂,Γ',count,disc,D',μ,pr,v,haar,right,E',p',incl,
      cp,op,he,ce,me,cont,onto,rat,fac,
      fun j hj w => left _ (mem j hj) w.val w.property,
      fun w => per D' μ _ fact w.val w.property⟩
  intro G' _ _ _ _ P' Γ' q s cq oq cs sec N h η rat split lc'
  exact explicitInduction hy real tests he P' Γ' q s cq oq cs sec N h η rat split lc'
#print axioms leviOrbitInput
end V1Assembly.TraceRoute
