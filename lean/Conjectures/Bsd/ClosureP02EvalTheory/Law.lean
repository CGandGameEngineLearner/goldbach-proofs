import Mathlib
import Conjectures.Bsd.ClosureP02DomChargeSpec
import Conjectures.Bsd.ClosureP02EvalTheory.Density
 
/- Adapted and modified from openai/math, BSD/RADCOM/C04/Eval/Law.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Reworked for the verified SeedC03 structures. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace EvalReduction.Core
open MeasureTheory Set Topology

variable {W : Coh}

namespace Space
variable {v : W.Place} [Layers v]

def mean (μ : Measure (Space v)) (X : W.C.Ob) : ℝ :=
  ∫ ω, ω.val X ∂μ

theorem integrable_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    {f : K → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact

private theorem int_cont (μ : Measure (Space v)) [IsProbabilityMeasure μ] :
    Continuous fun f : C(Space v,ℝ) => ∫ ω, f ω ∂μ := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
  intro f g
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      ← integral_sub (integrable_compact f.continuous) (integrable_compact g.continuous)]
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall (f-g).norm_coe_le_norm)

private theorem convex (v : W.Place) [Layers v] :
    Convex ℝ (Set.range fun μ : ProbabilityMeasure (Space v) => mean μ.toMeasure) := by
  rintro _ ⟨μ,rfl⟩ _ ⟨ν,rfl⟩ a b ha hb ab
  let m : Measure (Space v) := ENNReal.ofReal a • μ.toMeasure +
    ENNReal.ofReal b • ν.toMeasure
  have p : IsProbabilityMeasure m := by
    constructor
    simp [m, ← ENNReal.ofReal_add ha hb, ab]
  refine ⟨⟨m,p⟩, ?_⟩
  ext X
  change mean m X = a * mean μ.toMeasure X + b * mean ν.toMeasure X

  unfold m mean
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
  all_goals
    exact (integrable_compact (continuous_coord v X)).smul_measure ENNReal.ofReal_ne_top

private theorem exists_pre (v : W.Place) [Layers v] :
    ordinary v ∈ Set.range (fun μ : ProbabilityMeasure (Space v) => mean μ.toMeasure) := by
  have c : Continuous (fun μ : ProbabilityMeasure (Space v) => mean μ.toMeasure) :=
    continuous_pi (fun X => ProbabilityMeasure.continuous_integral_continuousMap (coord v X))
  refine closure_minimal (convexHull_min ?_ (convex v)) (isCompact_range c).isClosed
    (ordinary_hull v)
  rw [← range_val]
  rintro _ ⟨ω,rfl⟩
  refine ⟨⟨Measure.dirac ω, inferInstance⟩, ?_⟩
  ext X
  exact integral_dirac _ _

theorem exists_law (v : W.Place) [Layers v] :
    ∃ μ : Measure (Space v),
      IsProbabilityMeasure μ ∧ μ.Regular ∧ mean μ = ordinary v := by
  obtain ⟨ν,e⟩ := exists_pre v
  obtain ⟨μ,r,_,h⟩ := Measure.exists_regular_eq_of_compactSpace ν.toMeasure
  have one : (∫ _ω, (1:ℝ) ∂μ) = ∫ _ω, (1:ℝ) ∂ν.toMeasure :=
    (h 1).symm
  refine ⟨μ, isProbabilityMeasure_iff_real.mpr (by simpa using one), r, ?_⟩
  rw [← e]
  ext X
  exact (h (BoundedContinuousFunction.mkOfCompact (coord v X))).symm

def law (v : W.Place) [Layers v] : Measure (Space v) := (exists_law v).choose

instance : IsProbabilityMeasure (law v) := (exists_law v).choose_spec.1
instance : (law v).Regular := (exists_law v).choose_spec.2.1

theorem avg (v : W.Place) [Layers v] (X) :
    (∫ ω, ω.val X ∂law v) = ordinary v X :=
  congrFun (exists_law v).choose_spec.2.2 X

theorem eq_law (μ : Measure (Space v)) [IsProbabilityMeasure μ] [μ.Regular]
    (h : ∀ X, v.Local X → (∫ ω, ω.val X ∂μ) = ordinary v X) : μ = law v := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  refine continuousMap_induct (fun f => (∫ ω, f ω ∂μ) = ∫ ω, f ω ∂law v)
    (fun X hx => (h X hx).trans (avg v X).symm) (by simp) ?_ ?_
    (isClosed_eq (int_cont _) (int_cont _)) g.toContinuousMap
  · intro a b ha hb
    simp only [ContinuousMap.add_apply, integral_add (integrable_compact a.continuous)
      (integrable_compact b.continuous), ha, hb]
  · intro c a ha
    simp only [ContinuousMap.smul_apply, integral_smul, ha]

end Space

namespace Space

/-- The space of evaluations (support of the representing measure). -/
abbrev Ω (v : W.Place) [Layers v] := ↥(law v).support

variable {v : W.Place} [Layers v]

theorem compact (v : W.Place) [Layers v] : CompactSpace (Ω v) :=
  isCompact_iff_compactSpace.mp Measure.isClosed_support.isCompact

def prob (v : W.Place) [Layers v] : Measure (Ω v) :=
  Measure.comap Subtype.val (law v)

/-- Conull support, without second-countability. -/
theorem conull (v : W.Place) [Layers v] : (law v).support ∈ ae (law v) := by
  rw [mem_ae_iff]
  by_contra h
  obtain ⟨K,sub,hk,pos⟩ := Measure.isOpen_compl_support.exists_lt_isCompact (pos_iff_ne_zero.mpr h)
  apply pos.ne'
  rw [← compl_mem_ae_iff]
  apply hk.isLindelof.compl_mem_sets_of_nhdsWithin
  intro x hx
  obtain ⟨U,u,z⟩ := Measure.notMem_support_iff_exists.mp (sub hx)
  exact ⟨U, mem_nhdsWithin_of_mem_nhds u, compl_mem_ae_iff.mpr z⟩

theorem map_prob (v : W.Place) [Layers v] : (prob v).map Subtype.val = law v := by
  rw [prob, map_comap_subtype_coe Measure.isClosed_support.measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem (conull v)

instance : IsProbabilityMeasure (prob v) := by
  rw [← Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable, map_prob]
  infer_instance

instance : (prob v).IsOpenPosMeasure where
  open_pos := by
    rintro _ ⟨U,u,rfl⟩ ⟨x,hx⟩
    rw [← Measure.map_apply measurable_subtype_coe u.measurableSet, map_prob]
    exact ((Measure.mem_support_iff_forall _).mp x.2 U (u.mem_nhds hx)).ne'

instance : (prob v).Regular := by
  have e := (law v).isClosed_support.isClosedEmbedding_subtypeVal
  have : (prob v).InnerRegular :=
    ⟨Measure.InnerRegular.innerRegular.comap e.measurableEmbedding
      (fun _ hs => e.measurableEmbedding.measurableSet_image' hs)
      (fun _ _ => e.isCompact_preimage)⟩
  infer_instance

theorem avg_prob (v : W.Place) [Layers v] (X) :
    (∫ ω, ω.val.val X ∂prob v) = ordinary v X := by
  have h := avg v X
  rw [← map_prob v, integral_map measurable_subtype_coe.aemeasurable
      (continuous_coord v X).aestronglyMeasurable] at h
  exact h


end Space

end EvalReduction.Core
