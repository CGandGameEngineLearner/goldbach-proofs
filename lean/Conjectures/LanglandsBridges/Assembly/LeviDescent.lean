import Conjectures.LanglandsBridges.Assembly.LeviRepresentation
import Conjectures.LanglandsBridges.Assembly.ArtinDescent
namespace V1Assembly.TraceRoute
open MeasureTheory
set_option maxHeartbeats 6000000
def FactorPeriod {I E H : Type} [Fintype I] [Group E] [Group H] [TopologicalSpace H]
    {G : I → Type} [∀ i, Group (G i)] (p : E →* (∀ i, G i))
    (χ : E →* ℂˣ) (f : ∀ i, G i → ℂ) (π : E →* H)
    (Y : Type) [MeasurableSpace Y] (ν : Measure Y) (w : Y → H) : Prop :=
  ∃ (A : I → Type) (_ : ∀ i, MeasurableSpace (A i))
    (μ : ∀ i, Measure (A i)) (_ : ∀ i, IsProbabilityMeasure (μ i))
    (u : (∀ i, A i) → E) (v : ∀ i, A i → G i) (q : (∀ i, A i) → Y),
    (∀ y i, p (u y) i = v i (y i)) ∧ (∀ y, χ (u y) = 1) ∧
    (∀ i x, Integrable (fun z => f i (v i z * x)) (μ i)) ∧
    (∃ i, ∀ x, (∫ z, f i (v i z * x) ∂(μ i)) = 0) ∧
    (∀ l : H → ℂ, Continuous l → AEStronglyMeasurable (l ∘ w) ν) ∧
    MeasurePreserving q (Measure.pi μ) ν ∧ (∀ y, π (u y) = w (q y))

theorem leviDescent :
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
    (∀ i x, ∑ j, coeff place i j * y (x * π (reps place i j)) =
      ι.symm (reg i (param 1 (fr place))) * y x) ∧
    (∀ (n : I → ℕ) (r : ∀ i, Fin (n i) → G i)
      (t : (∀ i, Fin (n i)) → E) (c : ∀ i, Fin (n i) → ℂ)
      (b : I → ℂ) (a : ℂ),
      (∀ j i, p (t j) i = r i (j i)) →
      (∀ j, (χ (t j) : ℂ) = a) →
      (∀ i x, ∑ j, c i j * f i (x * r i j) = b i * f i x) →
      ∀ x, ∑ j, (∏ i, c i (j i)) * y (x * π (t j)) = (a * ∏ i, b i) * y x)) := by
  classical
  intro I _ E _ _ _ G _ _ p χ Γ K D f cp lc lf nz lift ga ka F
    Q W M k P R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ka β kc cb der stab fr place Iv param reg ι T num reps coeff z formula0 exc away spectral recip Kall H B _ _ _ _ _ _ π Δ J S bad L onto quot hg hk cen op dense good trans jo jc vol cov
  obtain ⟨h,hn,hl,hπ,left,fix,ur,aux,other,per⟩ := artinDescent I E G p χ Γ K D f cp lc lf nz lift ga ka
    Q W M k P R Ka β kc cb der stab
    fr place Iv param reg ι T num reps coeff z formula0 exc away spectral
    recip H B π Δ J S bad L onto quot hg hk cen op dense good trans
  have vanish : ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) (w : Y → H),
      FactorPeriod p χ f π Y ν w → ZeroPeriod h Y ν w := by
    rintro Y _ ν w ⟨A,_,μ,_,u,v,q,hp,hu,integr,zero,meas,mp,comm⟩
    have hi : ∀ x, Integrable (fun b => h (w b*x)) ν := by
      intro x
      obtain ⟨z,rfl⟩ := onto x
      rw [← mp.map_eq]
      have hmeas : AEStronglyMeasurable (fun b => h (w b * π z)) (Measure.map q (Measure.pi μ)) := by
        rw [mp.map_eq]
        exact meas (fun a => h (a * π z)) (hl.continuous.comp (continuous_id.mul continuous_const))
      apply (integrable_map_measure hmeas mp.measurable.aemeasurable).mpr
      have eq : ∀ a, h (π a) = F a := congrFun hπ
      have pull : ∀ b, h (w (q b) * π z) =
          (χ z : ℂ) * ∏ i, f i (v i (b i) * p z i) := by
        intro b
        rw [← comm,← map_mul,eq]
        simp only [F,map_mul,hu,one_mul,Pi.mul_apply,hp]
      simp only [Function.comp_def,pull]
      exact (Integrable.fintype_prod_dep (f := fun i b => f i (v i b * p z i))
        (fun i => integr i (p z i))).const_mul _
    exact fun x => ⟨hi x,per A μ u v hp hu integr zero Y ν q w mp comm hi x⟩
  obtain ⟨y,hy⟩ := extractConstituent (cov.toDomain vanish) vol jo jc left fix hl.continuous hn
  refine ⟨h,y,hπ,hy,hy.realize,ur,?_,?_,?_⟩
  · intro Y _ ν w hw g hg
    exact orbitPeriods (hy.2.2.1 hg) ν w (vanish Y ν w hw)
  · intro i
    exact hy.2.2.2.2.2.2.2.2.2 _ _ _ _ (aux i)
  intro n r t c b a hr ht he
  let e := (Fintype.equivFin (∀ i, Fin (n i))).symm
  have rel := hy.2.2.2.2.2.2.2.2.2 _ (fun i => π (t (e i)))
    (fun i => ∏ l, c l (e i l)) (a * ∏ i, b i)
  intro x
  rw [← Equiv.sum_comp e]
  apply rel
  intro z
  have hv := other n r t c b a hr ht he z
  rw [← Equiv.sum_comp e] at hv
  exact hv
#print axioms leviDescent
end V1Assembly.TraceRoute
