import Mathlib
import Conjectures.Bsd.ClosureP02DomChargeSpec
import Conjectures.Bsd.ClosureP02EvalTheory.Transport
import Conjectures.Bsd.ClosureP02EvalTheory.Law
 
/- Adapted and modified from openai/math, BSD/RADCOM/C04/Eval/Law.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Reworked for the verified SeedC03 structures. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace EvalReduction.Core

namespace Space
open MeasureTheory Set Topology Sheet.Map.Total
variable {W : Coh} [W.Strict] {v : W.Place} [Layers v]
variable {V : Coh} [V.Strict] {w : V.Place} [Layers w]
  {F : W.Map V} (p : F.Places v w)

def pull (p : F.Places v w) (ω : Space w) : Space v where
  val X := ω.val (F.c.ob X)
  state := {
    nonneg := fun _ => ω.state.nonneg _
    off := fun _ nx => ω.state.off ((mapped_local p).not.mpr nx)
    add := by
      intro A X B ses hx
      obtain ⟨i,q,hi,hq,he⟩ := ses
      exact ω.state.add ⟨_,_,F.c.arr_on hi,F.c.arr_on hq,F.c.shortExact_arr he (all _) (all _) (all _)⟩ ((mapped_local p).mpr hx)
    bundle := by
      intro A X ha hx
      rw [ob_mul F, ω.state.bundle (F.bundle ha) ((mapped_local p).mpr hx), rank_map F]
    norm := by rw [mapped_tape p zero_le_one, ω.state.norm]
  }
  cross := by
    intro s X Y hs hx hy
    dsimp only
    rw [ob_mul F, ob_mul F, mapped_red p hs.le, mapped_red p hs.le,
      ob_sub F (power_le hs.le v Y), mapped_power p hs.le]
    exact ω.cross hs ((mapped_killed p).mpr hx) ((mapped_local p).mpr hy)

include p

theorem continuous_pull : Continuous (pull p) := by
  rw [embedding.continuous_iff]
  exact continuous_pi fun X => continuous_coord w (F.c.ob X)

theorem map_pull : (law w).map (pull p) = law v := by
  have c := continuous_pull p
  have : IsProbabilityMeasure ((law w).map (pull p)) :=
    (Measure.isProbabilityMeasure_map_iff c.measurable.aemeasurable).mpr inferInstance
  have : ((law w).map (pull p)).InnerRegular :=
    Measure.InnerRegular.map_of_continuous c
  refine eq_law _ ?_
  intro X hx
  rw [integral_map c.measurable.aemeasurable (continuous_coord v X).aestronglyMeasurable]
  change (∫ ω, ω.val (F.c.ob X) ∂law w) = _
  rw [avg, ordinary_eq ((mapped_local p).mpr hx), ordinary_eq hx, weight_eq p, F.d]

theorem mapsTo_pull : MapsTo (pull p) (law w).support (law v).support := by
  have c := continuous_pull p
  have cl := (law v).isClosed_support
  change (law w).support ⊆ pull p ⁻¹' (law v).support
  refine Measure.support_subset_of_isClosed (cl.preimage c) ?_
  rw [mem_ae_iff, ← preimage_compl, ← Measure.map_apply c.measurable
    cl.measurableSet.compl, map_pull]
  exact conull v

def restrict (ω : Ω w) : Ω v :=
  ⟨pull p ω.1, mapsTo_pull p ω.2⟩

theorem continuous_restrict : Continuous (restrict p) :=
  ((continuous_pull p).comp continuous_subtype_val).subtype_mk _

theorem map_restrict : (prob w).map (restrict p) = prob v := by
  apply (MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe (continuous_restrict p).measurable]
  change (prob w).map (pull p ∘ Subtype.val) = _
  rw [← Measure.map_map (continuous_pull p).measurable measurable_subtype_coe,
    map_prob, map_prob, map_pull]

theorem surjective_restrict : Function.Surjective (restrict p) := by
  have := compact w
  have op := (isCompact_range (continuous_restrict p)).isClosed.isOpen_compl
  intro x
  change x ∈ Set.range (restrict p)
  by_contra hx
  have pos := op.measure_pos (prob v) ⟨x,hx⟩
  rw [← map_restrict p, Measure.map_apply (continuous_restrict p).measurable op.measurableSet,
    Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty] at pos
  exact lt_irrefl _ pos


end Space

end EvalReduction.Core
