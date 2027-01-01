import Conjectures.LanglandsBridges.Assembly.Core.Radical
namespace LiuAssembly
open MeasureTheory TopologicalSpace LiuSynthesis
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3500000
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SecondCountableTopology H]

theorem uniqueCompactOrbit (A K : Subgroup H) [CompactSpace K]
    [MeasurableSpace (H ⧸ A)] [BorelSpace (H ⧸ A)]
    (cover : Function.Surjective (fun k : K => (↑k.val : H ⧸ A)))
    (μ ν : Measure (H ⧸ A)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ g : H, MeasurePreserving (fun x : H ⧸ A => g • x) μ μ)
    (hn : ∀ g : H, MeasurePreserving (fun x : H ⧸ A => g • x) ν ν) :
    μ = ν := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let m := Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by
    change (interior (Set.univ : Set K)).Nonempty
    simp⟩ : PositiveCompacts K)
  have : IsProbabilityMeasure m := ⟨Measure.haarMeasure_self⟩
  have : m.IsHaarMeasure := by unfold m; infer_instance
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  let F := fun (k : K) (x : H ⧸ A) => f (k.val⁻¹ • x)
  have hF : Measurable (Function.uncurry F) := by
    have h : Continuous (fun p : K × (H ⧸ A) => p.1.val⁻¹ • p.2) :=
      (continuous_subtype_val.comp continuous_fst).inv.smul continuous_snd
    exact hf.comp h.measurable
  let base := fun k : K => f (↑(k.val⁻¹) : H ⧸ A)
  have hk (x : H ⧸ A) : ∫⁻ k, F k x ∂m = ∫⁻ k, base k ∂m := by
    obtain ⟨a,rfl⟩ := cover x
    have h (k : K) : F k ↑a.val = base (a⁻¹*k) := by
      change f (↑(k.val⁻¹*a.val) : H ⧸ A) = f (↑((a⁻¹*k : K).val⁻¹) : H ⧸ A)
      simp
    simp only [h]
    exact lintegral_mul_left_eq_self base a⁻¹
  have calcInt (ρ : Measure (H ⧸ A)) [IsProbabilityMeasure ρ]
      (hr : ∀ g : H, MeasurePreserving (fun x : H ⧸ A => g • x) ρ ρ) :
      (∫⁻ x, f x ∂ρ) = ∫⁻ k, base k ∂m := by
    have hx (k : K) : ∫⁻ x, F k x ∂ρ = ∫⁻ x, f x ∂ρ :=
      (hr k.val⁻¹).lintegral_comp hf
    have e := lintegral_lintegral_swap (μ := m) (ν := ρ) (f := F) hF.aemeasurable
    simpa only [hx,hk,lintegral_const,measure_univ,mul_one] using e
  exact (calcInt μ hm).trans (calcInt ν hn).symm
#print axioms uniqueCompactOrbit
end
end LiuAssembly
