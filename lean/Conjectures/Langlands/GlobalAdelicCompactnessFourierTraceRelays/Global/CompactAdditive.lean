import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.ArchimedeanLattice
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.PrincipalDiscrete
import Mathlib.MeasureTheory.Measure.Haar.Basic

namespace LanglandsBCKit.GlobalInterfaces

/-! The number-field additive quotient is compact. The Haar measure
can thus be normalized to probability without assuming a covolume. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain HeightOneSpectrum Topology
open scoped NumberField.AdeleRing RestrictedProduct
variable (K : Type*) [Field K] [NumberField K]
open MeasureTheory

abbrev AdditiveSpace := 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K

def integralFinite : Set 𝔸ᶠ[K] :=
  {x | ∀ v : HeightOneSpectrum (𝓞 K), x v ∈ v.adicCompletionIntegers K}

theorem integralCompact : IsCompact (integralFinite K) := by
  let R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K
  let A := fun v : HeightOneSpectrum (𝓞 K) => (v.adicCompletionIntegers K : Set (R v))
  let _ : ∀ v, CompactSpace (A v) := fun v => isCompact_iff_compactSpace.mp (compactIntegers K v)
  have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R := R) (A := A) (𝓕 := Filter.cofinite)).continuous
  rw [RestrictedProduct.range_structureMap] at h
  exact h

theorem integralOpen : IsOpen (integralFinite K) :=
  RestrictedProduct.isOpen_forall_mem
    (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (A := fun v => v.adicCompletionIntegers K) (fun _ => Valued.isOpen_valuationSubring _)

theorem reduceFinite (x : 𝔸[K]) : ∃ a : K, (x - algebraMap K 𝔸[K] a).2 ∈ integralFinite K :=
  finiteApproximation K x.2

theorem reduceIntegral {x : 𝔸[K]} (hx : x.2 ∈ integralFinite K) (b : 𝓞 K) :
    (x - algebraMap K 𝔸[K] (b : K)).2 ∈ integralFinite K := by
  intro v
  apply (v.adicCompletionIntegers K).sub_mem (hx v)
  exact (v.valuedAdicCompletion_eq_valuation' (b : K)).trans_le (v.valuation_le_one _)

theorem compactReduction :
    ∃ C : Set 𝔸[K], IsCompact C ∧ ∀ x : 𝔸[K], ∃ a : K, x - algebraMap K 𝔸[K] a ∈ C := by
  obtain ⟨B,hB,h⟩ := infiniteReduction K
  refine ⟨B ×ˢ integralFinite K,hB.prod (integralCompact K),fun x => ?_⟩
  obtain ⟨a,ha⟩ := reduceFinite K x
  obtain ⟨b,hb⟩ := h (x - algebraMap K 𝔸[K] a).1
  refine ⟨a + (b : K),?_⟩
  rw [map_add, ← sub_sub]
  exact ⟨hb,reduceIntegral K ha b⟩

theorem additiveCompact : CompactSpace (AdditiveSpace K) := by
  let H := AdeleRing.principalSubgroup (𝓞 K) K
  let p := QuotientAddGroup.mk' H
  obtain ⟨C,hc,h⟩ := compactReduction K
  have eq : p '' C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H q
    obtain ⟨a,ha⟩ := h x
    have he : p (algebraMap K 𝔸[K] a) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
    exact ⟨_,ha, by rw [map_sub,he,sub_zero]⟩
  exact isCompact_univ_iff.mp (eq ▸ hc.image (show Continuous p from QuotientAddGroup.continuous_mk))

theorem additiveProbability [MeasurableSpace (AdditiveSpace K)] [BorelSpace (AdditiveSpace K)] :
    ∃ μ : Measure (AdditiveSpace K), μ.IsAddHaarMeasure ∧ IsProbabilityMeasure μ := by
  let _ := additiveCompact K
  let T : TopologicalSpace.PositiveCompacts (AdditiveSpace K) :=
    ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  exact ⟨Measure.addHaarMeasure T,inferInstance,⟨Measure.addHaarMeasure_self (K₀ := T)⟩⟩

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
