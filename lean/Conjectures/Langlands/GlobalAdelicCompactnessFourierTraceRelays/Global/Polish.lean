import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Selector
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Metrizable.Urysohn

namespace LanglandsBCKit.GlobalInterfaces

/-! Polish models for second countable locally compact spaces, and
the measurable inverse of a Borel bijection via Lusin–Souslin. -/

noncomputable section
namespace LanglandsBCGlobal.Automorphic

open Topology TopologicalSpace Filter MeasureTheory

theorem polish (X : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] : PolishSpace X := by
  let _ := metrizableSpace_of_t3_secondCountable X
  let _ := metrizableSpaceMetric X
  let e : X → UniformSpace.Completion X := (↑)
  have hd : DenseRange e := UniformSpace.Completion.denseRange_coe
  have he : IsEmbedding e := UniformSpace.Completion.isDenseEmbedding_coe.isEmbedding
  let _ := hd.separableSpace he.continuous
  have ho : IsOpen (Set.range e) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨K, hk, hx⟩ := exists_compact_mem_nhds x
    rw [he.isInducing.nhds_eq_comap] at hx
    obtain ⟨U, hu, huK⟩ := mem_comap.mp hx
    obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp hu
    apply mem_of_superset (ho.mem_nhds hx)
    exact (hd.subset_closure_image_preimage_of_isOpen ho).trans
      ((closure_minimal (Set.image_mono ((Set.preimage_mono hv).trans huK))
        (hk.image he.continuous).isClosed).trans (Set.image_subset_range _ _))
  let _ := ho.polishSpace
  exact he.toHomeomorph.isClosedEmbedding.polishSpace

def bimeasurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [MeasurableSpace.CountablySeparated Y]
    (f : X → Y) (hm : Measurable f) (hb : Function.Bijective f) : X ≃ᵐ Y := by
  let e := Equiv.ofBijective f hb
  refine ⟨e,hm,(hm.measurableEmbedding hb.1).measurable_comp_iff.mp ?_⟩
  exact (show f ∘ e.symm = id from funext e.apply_symm_apply).symm ▸ measurable_id

end LanglandsBCGlobal.Automorphic
end

end LanglandsBCKit.GlobalInterfaces
