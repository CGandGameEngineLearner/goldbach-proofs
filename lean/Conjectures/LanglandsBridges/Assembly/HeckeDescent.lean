import Conjectures.LanglandsBridges.Assembly.LeviDescent
import Conjectures.LanglandsBridges.Assembly.TestSpan
namespace V1Assembly.TraceRoute
open MeasureTheory
set_option maxHeartbeats 7000000
theorem heckeDescent :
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
    ∃ (h y : H → ℂ), h ∘ π = F ∧ Constituent Δ J h y ∧ Realized J y ∧ Iv ≤ (param 1).ker ∧
    (∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) (w : Y → H),
      FactorPeriod p χ f π Y ν w → ∀ g ∈ orbit y, ZeroPeriod g Y ν w) ∧
    ∀ (m : ℕ) (r : Fin m → H) (b : ℂ),
      (testSum J r (fun _ => 1), b) ∈
        testSpan p π χ f J (num place) (reps place) (coeff place)
          (fun i => ι.symm (reg i (param 1 (fr place)))) →
      ∀ x, ∑ j, y (x*r j) = b * y x) := by
  classical
  intro I _ E _ _ _ G _ _ p χ Γ K D f cp lc lf nz lift ga ka F
    Q W M k P R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ka β kc cb der stab fr place Iv param reg ι T num reps coeff z formula0 exc away spectral recip Kall H B _ _ _ _ _ _ π Δ J S bad L onto quot hg hk cen op dense good trans jo jc vol cov
  obtain ⟨h,hn,hl,hπ,left,fix,ur,aux,other,per⟩ := artinDescent I E G p χ Γ K D f cp lc lf nz lift ga ka
    Q W M k P R Ka β kc cb der stab
    fr place Iv param reg ι T num reps coeff z formula0 exc away spectral
    recip H B π Δ J S bad L onto quot hg hk cen op dense good trans
  obtain ⟨z,y,zπ,hy,real,_,periods,_⟩ := leviDescent I E G p χ Γ K D f cp lc lf nz lift ga ka
    Q W M k P R Ka β kc cb der stab fr place Iv param reg ι T num reps coeff z formula0 exc
    away spectral recip H B π Δ J S bad L onto quot hg hk cen op dense good trans jo jc vol cov
  have eq : z = h := by
    funext x
    obtain ⟨w,rfl⟩ := onto x
    exact congrFun (zπ.trans hπ.symm) w
  subst z
  refine ⟨h,y,hπ,hy,real,ur,periods,?_⟩
  intro m r b hm x
  have raw := testSpan.scalar p π χ f J (num place) (reps place) (coeff place)
    (fun i => ι.symm (reg i (param 1 (fr place)))) h onto fix (congrFun hπ) aux r b hm
  simpa using hy.2.2.2.2.2.2.2.2.2 m r (fun _ => 1) b (by simpa using raw) x
#print axioms heckeDescent
end V1Assembly.TraceRoute
