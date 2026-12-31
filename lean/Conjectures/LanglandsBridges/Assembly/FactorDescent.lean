import Conjectures.LanglandsBridges.Assembly.KernelApprox
import Conjectures.LanglandsBridges.BridgeV2CentralCoverCuspidalDescent
import Conjectures.LanglandsBridges.BridgeV2FactorCuspidalPullback
namespace V1Assembly
open Conjectures.LanglandsBridges
theorem factorDescent :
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

    ∀ (H B : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
      (π : E →* H) (Δ J : Subgroup H) (S : Set E)
      (bad : π.ker →* B) (L : Subgroup B),
    Function.Surjective π → Topology.IsQuotientMap π →
    Γ.map π = Δ → K.map π = J → π.ker ≤ Subgroup.center E →
    IsOpen (L : Set B) →
    DenseRange (fun z : ↥(Γ ⊓ π.ker : Subgroup E) => bad ⟨z.val,z.property.2⟩) →
    (∀ z : π.ker, bad z ∈ L →
      z.val ∈ (Subgroup.closure ((K : Set E) ∪ S)).topologicalClosure) →
    (∀ z ∈ S, ∀ x, F (x*z) = F x) →
    ∃ h : H → ℂ, h ≠ 0 ∧ IsLocallyConstant h ∧ h ∘ π = F ∧
      (∀ a ∈ Δ, ∀ x, h (a*x) = h x) ∧
      (∀ j ∈ J, ∀ x, h (x*j) = h x) ∧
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
  intro I _ E _ _ _ G _ _ p χ Γ K D f cp lc lf nz lift ga ka F H B _ _ _ _ _ _ π Δ J S bad L onto quot hg hk cen op dense good trans
  obtain ⟨ne,loc,left,right,hecke,period⟩ :=
    BridgeV2FactorCuspidalPullback I E G p χ Γ K D f cp lc lf nz lift ga ka
  obtain ⟨h,hn,hl,hf,ha,hj,ht,hu,_⟩ :=
    BridgeV2CentralCoverCuspidalDescent E H π Γ K Δ J S F onto quot hg hk cen
      (kernelApprox π Γ K S bad L op dense good) ne loc left right trans
  refine ⟨h,hn,hl,hf,ha,hj,?_,?_⟩
  · intro n r t c b a hr ht' he x
    obtain ⟨y,rfl⟩ := onto x
    have eq : ∀ z, h (π z) = F z := congrFun hf
    simp_rw [← map_mul, eq]
    exact hecke n r t c b a hr ht' he y
  intro A _ μ _ u v uv ch integ zero Y _ ν q w mp comm hi
  exact (hu _ _ _ ν q u w mp comm hi).mp (period A μ u v uv ch integ zero)
#print axioms BridgeV2FactorCuspidalPullback
#print axioms BridgeV2CentralCoverCuspidalDescent
#print axioms factorDescent
end V1Assembly
