import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.FiniteApproximation
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

namespace LanglandsBCKit.GlobalInterfaces

/-! Compact reduction by the integral lattice at the infinite places.
Use the mixed embedding and the floor map for its real basis. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain HeightOneSpectrum Topology
open scoped NumberField.AdeleRing RestrictedProduct
variable (K : Type*) [Field K] [NumberField K]

open NumberField.InfinitePlace.Completion

omit [NumberField K] in
theorem continuousMixed : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace K) := by
  apply Continuous.prodMk
  · exact continuous_pi fun v => (isometry_extensionEmbeddingOfIsReal v.property).continuous.comp
      (continuous_apply v.val)
  · exact continuous_pi fun v => (isometry_extensionEmbedding v.val).continuous.comp
      (continuous_apply v.val)

theorem continuousMixedInverse : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm := by
  classical
  let _ := infiniteSecond K
  let _ : SecondCountableTopology (InfiniteAdeleRing K) :=
    inferInstanceAs (SecondCountableTopology (∀ v : InfinitePlace K, v.Completion))
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  have h := e.toAddEquiv.toAddMonoidHom.isOpenMap_of_sigmaCompact e.surjective (continuousMixed K)
  exact (e.toEquiv.toHomeomorphOfContinuousOpen (continuousMixed K) h).symm.continuous

theorem infiniteReduction :
    ∃ C : Set (InfiniteAdeleRing K), IsCompact C ∧
      ∀ x, ∃ a : 𝓞 K, x - algebraMap K (InfiniteAdeleRing K) (a : K) ∈ C := by
  classical
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let b := mixedEmbedding.latticeBasis K
  let B := Metric.closedBall (0 : mixedEmbedding.mixedSpace K) (∑ i, ‖b i‖)
  refine ⟨e.symm '' B,(isCompact_closedBall _ _).image (continuousMixedInverse K),fun x => ?_⟩
  obtain ⟨a,ha⟩ := (mixedEmbedding.mem_span_latticeBasis K).mp (ZSpan.floor b (e x)).property
  change mixedEmbedding K (a : K) = _ at ha
  refine ⟨a,ZSpan.fract b (e x),?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact ZSpan.norm_fract_le b _
  · apply e.injective
    rw [RingEquiv.apply_symm_apply,map_sub, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,
      ha,ZSpan.fract_apply]

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
