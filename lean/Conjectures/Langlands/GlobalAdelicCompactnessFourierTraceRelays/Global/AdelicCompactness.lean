import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.AdelicTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact

namespace LanglandsBCKit.GlobalInterfaces

/-! Residue finiteness and local compactness for number-field adeles.
Approximation at one finite place suffices to cover its residue field. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain HeightOneSpectrum Topology
open scoped NumberField.AdeleRing RestrictedProduct

variable (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem approx (z : v.adicCompletionIntegers K) :
    ∃ a : 𝓞 K, Valued.v ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) a).val - z.val) < 1 := by
  let f := algebraMap K (v.adicCompletion K)
  obtain ⟨x, hx⟩ := (v.denseRange_algebraMap K).exists_dist_lt z.val (by norm_num : (0 : ℝ) < 1)
  rw [dist_comm, dist_eq_norm, Valued.toNormedField.norm_lt_one_iff] at hx
  have hv : Valued.v (f x) ≤ 1 := by
    simpa only [sub_add_cancel] using Valued.v.map_add_le hx.le
      (show Valued.v z.val ≤ 1 from z.property)
  have h : v.valuation K x ≤ 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation' x]
    exact hv
  obtain ⟨a,ha⟩ := v.exists_valuation_sub_lt_of_integer h 1
  refine ⟨a, ?_⟩
  have hb : Valued.v (f (algebraMap (𝓞 K) K a) - f x) < 1 := by
    rw [← map_sub]
    exact (v.valuedAdicCompletion_eq_valuation' _).trans_lt ha
  change Valued.v (f (algebraMap (𝓞 K) K a) - z.val) < 1
  rw [← sub_add_sub_cancel _ (f x)]
  exact (Valued.v.map_add _ _).trans_lt (max_lt hb hx)

theorem reduceZero (a : v.adicCompletionIntegers K) (h : Valued.v a.val < 1) :
    IsLocalRing.residue (v.adicCompletionIntegers K) a = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
  exact fun u => h.ne (adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u)

theorem finiteResidue : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  let f := (IsLocalRing.residue (v.adicCompletionIntegers K)).comp
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have surj : Function.Surjective f := by
    intro t
    obtain ⟨z,rfl⟩ := IsLocalRing.residue_surjective t
    obtain ⟨a,ha⟩ := approx K v z
    refine ⟨a, ?_⟩
    rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub]
    exact reduceZero K v _ ha
  have ker : ∀ a ∈ v.asIdeal, f a = 0 := by
    intro a ha
    apply reduceZero
    rw [algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation']
    exact (v.valuation_lt_one_iff_mem _).mpr ha
  exact Finite.of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective v.asIdeal ker surj)

theorem properPlace : ProperSpace (v.adicCompletion K) := by
  apply Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mpr
  exact ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K)),
    finiteResidue K v⟩

theorem compactIntegers : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
  isCompact_iff_compactSpace.mpr
    (Valued.integer.properSpace_iff_compactSpace_integer.mp (properPlace K v))

theorem adeleLocallyCompact : LocallyCompactSpace 𝔸[K] := by
  let _ := properPlace K
  let _ : T2Space 𝔸ᶠ[K] := inferInstanceAs
    (T2Space (Πʳ v : HeightOneSpectrum (𝓞 K), [v.adicCompletion K, v.adicCompletionIntegers K]))
  let _ : WeaklyLocallyCompactSpace 𝔸ᶠ[K] :=
    RestrictedProduct.weaklyLocallyCompactSpace_of_cofinite
      (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v => v.adicCompletionIntegers K) (fun _ => Valued.isOpen_valuationSubring _)
      (Filter.Eventually.of_forall (compactIntegers K))
  exact inferInstanceAs (LocallyCompactSpace (K∞ × 𝔸ᶠ[K]))

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
