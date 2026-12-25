module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 ResidueGeometry
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ τ : Type}

namespace RadialMetricAction.SmulBoxMatrixInfixlData
variable {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦)
include h
theorem spanIdentity_28 {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hvImpl : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, conePairing z (u i) = ∑ i ∈ t, conePairing z (v i)) : boxSum s u = boxSum t v :=
  h.ext (h.spanMembership hu) (h.spanMembership hvImpl) fun z hz => by rw [h.matrixBound_2 hz hu, h.matrixBound_2 hz hvImpl, e z hz]
theorem spanIdentity_33 {s : Finset σ} {t : Finset τ} {u : σ → τ → X} (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (boxSum s fun i => boxSum t fun k => u i k) = boxSum t fun k => boxSum s fun i => u i k := by
  refine h.spanIdentity_28 (fun i hi => h.spanMembership (hu i hi)) (fun k hk => h.spanMembership fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.matrixBound_2 hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.matrixBound_2 hz fun i hi => hu i hi k hk, Finset.sum_comm]
theorem spanIdentity_29 [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) :
    boxSum (s ∪ t) u = boxSum s u ⊞₂ boxSum t u := by
  have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_left t hi)
  have ht : ∀ i ∈ t, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.spanMembership hu) (h.box _ (h.spanMembership hs) _ (h.spanMembership ht)) fun z hz => ?_
  rw [h.add _ (h.spanMembership hs) _ (h.spanMembership ht) _ hz, h.matrixBound_2 hz hu, h.matrixBound_2 hz hs, h.matrixBound_2 hz ht,
    Finset.sum_union hd]
theorem spanIdentity_7 (f : τ ↪ σ) {t : Finset τ} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    boxSum (t.map f) u = boxSum t fun i => u (f i) :=
  h.spanIdentity_28 (by simpa using hu) hu fun z _ => Finset.sum_map t f fun i => conePairing z (u i)
theorem matrixIdentity_76 {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hvImpl : ∀ i ∈ t, v i ∈ 𝒦) : conePairing (boxSum s u) (boxSum t v) = ∑ i ∈ s, ∑ k ∈ t, conePairing (u i) (v k) := by
  rw [matrixIdentity, h.matrixBound_2 (h.spanMembership hvImpl) hu]
  exact Finset.sum_congr rfl fun i hi => by rw [matrixIdentity, h.matrixBound_2 (hu i hi) hvImpl]
end RadialMetricAction.SmulBoxMatrixInfixlData

namespace ResidueGeometry
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
theorem spanEqCard (s : Finset σ) (x : M.F) : (boxSum s fun _ => x) = (s.card : ℝ≥0) • x := by
  have flat := smulBoxIdentityGe x x
  have mem : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := ⟨1, 0, by simp⟩
  refine flat.ext (flat.spanMembership fun _ _ => mem) (flat.smul _ _ mem) fun z hz => ?_
  rw [flat.matrixBound_2 hz fun _ _ => mem, matrixIdentity_2]
  simp
theorem spanIdentity_23 (u : Fin 2 → M.F) : boxSum Finset.univ u = u 0 ⊞₂ u 1 := by
  have flat := smulBoxIdentityGe (u 0) (u 1)
  have m₀ : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨1, 0, by simp⟩
  have m₁ : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨0, 1, by simp⟩
  have mem := fun (i : Fin 2) (_ : i ∈ Finset.univ) => (Fin.forall_fin_two (p := fun i => u i ∈ _)).2 ⟨m₀, m₁⟩ i
  refine flat.ext (flat.spanMembership mem) (flat.box _ m₀ _ m₁) fun z hz => ?_
  rw [flat.matrixBound_2 hz mem, flat.add _ m₀ _ m₁ _ hz, Fin.sum_univ_two]
end ResidueGeometry

end ArithmeticProofFramework
