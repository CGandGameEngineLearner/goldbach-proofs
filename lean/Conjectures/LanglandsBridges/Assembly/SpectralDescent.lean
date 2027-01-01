import Conjectures.LanglandsBridges.Assembly.TraceLevel
import Conjectures.LanglandsBridges.Assembly.KernelApprox
import Conjectures.LanglandsBridges.BridgeV2CentralCoverCuspidalDescent
import Conjectures.LanglandsBridges.BridgeV2FactorCuspidalPullback
namespace V1Assembly.TraceRoute
open Conjectures.LanglandsBridges
set_option maxHeartbeats 4000000
theorem completeLevelDescent :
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
    (_der : ∀ a ∈ Ka, β a = 1 → ∀ x, F (x*a) = F x)
    (_stab : ∃ J : Subgroup E, IsOpen (J : Set E) ∧ ∀ a ∈ J, ∀ x, F (x*a) = F x)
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
    (_recip : ∀ ψ, FiniteTwist ψ → Iv ≤ (param ψ).ker → ∀ a ∈ Ka, ψ (β a) = 1),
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
    ∃ h : H → ℂ, h ≠ 0 ∧ IsLocallyConstant h ∧ h ∘ π = F ∧
      (∀ a ∈ Δ, ∀ x, h (a*x) = h x) ∧
      (∀ j ∈ J, ∀ x, h (x*j) = h x) ∧
    Iv ≤ (param 1).ker ∧
    (∀ i x, ∑ j, coeff place i j * h (x * π (reps place i j)) =
      ι.symm (reg i (param 1 (fr place))) * h x) ∧
    (∀ (n : I → ℕ) (r : ∀ i, Fin (n i) → G i)
      (t : (∀ i, Fin (n i)) → E) (c : ∀ i, Fin (n i) → ℂ)
      (b : I → ℂ) (a : ℂ),
      (∀ j i, p (t j) i = r i (j i)) →
      (∀ j, (χ (t j) : ℂ) = a) →
      (∀ i x, ∑ j, c i j * f i (x * r i j) = b i * f i x) →
      ∀ x, ∑ j, (∏ i, c i (j i)) * h (x * π (t j)) = (a * ∏ i, b i) * h x) ∧

    (∀ (A : I → Type) [∀ i, MeasurableSpace (A i)]
      (μ : ∀ i, MeasureTheory.Measure (A i)) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
      (u : (∀ i, A i) → E) (v : ∀ i, A i → G i),
      (∀ y i, p (u y) i = v i (y i)) → (∀ y, χ (u y) = 1) →
      (∀ i x, MeasureTheory.Integrable (fun z => f i (v i z * x)) (μ i)) →
      (∃ i, ∀ x, (∫ z, f i (v i z * x) ∂(μ i)) = 0) →

      ∀ (Y : Type) [MeasurableSpace Y] (ν : MeasureTheory.Measure Y)
        (q : (∀ i, A i) → Y) (w : Y → H),
        MeasureTheory.MeasurePreserving q (MeasureTheory.Measure.pi μ) ν →
        (∀ y, π (u y) = w (q y)) →
        (∀ x, MeasureTheory.Integrable (fun b => h (w b*x)) ν) →
        ∀ x, (∫ b, h (w b*x) ∂ν) = 0)) := by
  classical
  intro I _ E _ _ _ G _ _ p χ Γ K D f cp lc lf nz lift ga ka F
    Q W M k P R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ka β kc cb der stab fr place Iv param reg ι T num reps coeff z formula0 exc away spectral recip Kall H B _ _ _ _ _ _ π Δ J S bad L onto quot hg hk cen op dense good trans
  obtain ⟨ne,loc,left,right,hecke,period⟩ :=
    BridgeV2FactorCuspidalPullback I E G p χ Γ K D f cp lc lf nz lift ga ka
  obtain ⟨fix,ur,tests⟩ := fullLevel Ka β F kc cb loc ne der stab fr place Iv param reg ι T num reps coeff z formula0 exc away spectral recip
  let fixed : Subgroup E := {
    carrier := {a | ∀ x, F (x*a) = F x}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb x
      rw [← mul_assoc, hb, ha]
    inv_mem' := by
      intro a ha x
      simpa using (ha (x*a⁻¹)).symm }
  have inc : Kall ≤ fixed := sup_le (fun _ h => right _ h) (fun _ h => fix _ h)
  have allfix : ∀ a ∈ Kall, ∀ x, F (x*a) = F x := fun _ h => inc h
  obtain ⟨h,hn,hl,hf,ha,hj,ht,hu,_⟩ :=
    BridgeV2CentralCoverCuspidalDescent E H π Γ Kall Δ J S F onto quot hg hk cen
      (kernelApprox π Γ Kall S bad L op dense good) ne loc left allfix trans
  refine ⟨h,hn,hl,hf,ha,hj,ur,?_,?_,?_⟩
  · intro i
    exact (ht _ _ _ _).mp (tests i)
  · intro n r t c b a hr ht' he x
    obtain ⟨y,rfl⟩ := onto x
    have eq : ∀ z, h (π z) = F z := congrFun hf
    simp_rw [← map_mul, eq]
    exact hecke n r t c b a hr ht' he y
  intro A _ μ _ u v uv ch integ zero Y _ ν q w mp comm hi
  exact (hu _ _ _ ν q u w mp comm hi).mp (period A μ u v uv ch integ zero)
#print axioms BridgeV2FactorCuspidalPullback
#print axioms BridgeV2CentralCoverCuspidalDescent
#print axioms completeLevelDescent
end V1Assembly.TraceRoute
