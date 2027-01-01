import Conjectures.LanglandsBridges.Assembly.HeckeDescent
import Conjectures.LanglandsBridges.Assembly.AllPlaceTwist
namespace V1Assembly.TraceRoute
open MeasureTheory
set_option maxHeartbeats 8500000
set_option maxRecDepth 6000
theorem leviMatching :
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
    ∀ (Γ : Subgroup H) (_inc : Γ ≤ Δ) (L : Type) [CommGroup L] [TopologicalSpace L] [DiscreteTopology L] [IsMulTorsionFree L]
    (d : H →* L) (b : L →* ℂˣ) (_hd : Continuous d) (_rat : Γ ≤ d.ker)
    (P : Type) (Y : P → Type) [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (Y i)) (u : ∀ i, Y i → H)
    (_hu : ∀ i z, d (u i z) = 1) (_zero : ∀ i, FactorPeriod p χ f π (Y i) (μ i) (u i))
    (X : Type) [DecidableEq X] (G : X → Type) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
    (K : ∀ i, Subgroup (G i)) [Fact (∀ i, IsOpen (K i : Set (G i)))]
    (U : Set X) (_hc : ∀ i, IsCompact (K i : Set (G i)))
    (e : (RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite) ≃ₜ* H)
    (S T : Type) [Group S] [Group T] (φ : S →* T)
    (Λ Ω : U → Type) [∀ i, AddCommGroup (Λ i)] [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
    (C : ∀ i : U, SatakeChart (G i.val) (Λ i) (Ω i) S T φ)
    (n : ∀ i : U, G i.val → ℕ) (r : ∀ i : U, ∀ a, Fin (n i a) → G i.val)
    (s : ∀ i : U, G i.val → ℂ)
    (_reps : ∀ i a, (∀ x, x ∈ DoubleCoset.doubleCoset a (K i.val) (K i.val) ↔
      ∃ j, (r i a j)⁻¹*x ∈ K i.val) ∧
      (∀ j l, (r i a j)⁻¹*r i a l ∈ K i.val → j = l)),
    let loc := fun i => RestrictedProduct.mulSingleMonoidHom K i
    let level := fun a : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite =>
      (∀ i ∈ U, a i ∈ K i) ∧ (∀ i ∉ U, a i = 1)
    (∀ a, level a → e a ∈ J) →
    (∀ i : U, ∀ a, (testSum J (fun j => e (loc i.val (r i a j))) (fun _ => 1), s i a) ∈ tests) →
    (∀ i : U, ∀ a, (b (d (e (loc i.val a))) : ℂ) * s i a = (C i).eval a (C i).z) →
    ∃ (h : H → ℂ) (ρ : Representation ℂ H (orbit h)) (v : orbit h),
      v.val = h ∧ v ≠ 0 ∧ (∀ g z x, (ρ g z).val x = z.val (x*g)) ∧
      (∀ z, IsLocallyConstant (fun g => ρ g z)) ∧
      (∀ z, z ≠ 0 → Submodule.span ℂ (Set.range (fun g => ρ g z)) = ⊤) ∧
      (∀ M : Subgroup H, IsOpen (M : Set H) → FiniteDimensional ℂ (Invariants (orbit h) M)) ∧
      (∀ z ∈ orbit h, (∀ γ ∈ Γ, ∀ x, z (γ*x) = z x) ∧ SupportMod Δ z ∧
        ∀ i, ZeroPeriod z (Y i) (μ i) (u i)) ∧
      (∀ a, level a → ρ (e a) v = v) ∧
      ∀ i : U, let π := fun a => ρ (e (loc i.val a))
        (C i).Spherical (K i.val) π (C i).z ∧
        ∀ t, (C i).Spherical (K i.val) π t → ∀ x, Twisted (C i).frob (C i).source x →
          Twisted (C i).phi ((C i).torus t) (φ x * (C i).twist)) := by
  classical
  intro I _ E _ _ _ G _ _ p χ Γ K D f cp lc lf nz lift ga ka F
    Q W M k P R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ka β kc cb der stab fr place Iv param reg ι T num reps coeff z formula0 exc away spectral recip Kall H B _ _ _ _ _ _ π Δ J S bad L onto quot hg hk cen op dense good trans jo jc vol cov
  obtain ⟨h,y,hπ,hy,real,ur,periods,ht⟩ := heckeDescent I E G p χ Γ K D f cp lc lf nz lift ga ka
    Q W M k P R Ka β kc cb der stab fr place Iv param reg ι T num reps coeff z formula0 exc
    away spectral recip H B π Δ J S bad L onto quot hg hk cen op dense good trans jo jc vol cov
  intro tests Γ' inc L' _ _ _ _ d b hd rat P' Y _ μ u hu zero X _ G' _ _ _ _ K' _ U hc e
    S' T' _ _ φ Λ Ω _ _ _ C n r s rrep loc level lev test sat
  have yy : y ∈ orbit y := Submodule.subset_span ⟨1,by simp⟩
  exact allPlaceTwist hy jo jc inc d b hd rat Y μ u hu
    (fun i => periods _ _ _ (zero i) y yy) G' K' U hc e φ Λ Ω C n r s rrep lev
    (fun i a => ht _ _ _ (test i a)) sat
#print axioms leviMatching
end V1Assembly.TraceRoute
