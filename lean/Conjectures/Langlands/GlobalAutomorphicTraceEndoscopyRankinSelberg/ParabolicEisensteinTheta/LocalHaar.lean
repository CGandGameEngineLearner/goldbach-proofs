
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.Modulus
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.HaarIndex



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open MeasureTheory MeasureTheory.Measure
open scoped Classical Pointwise NNReal ENNReal
namespace Haar
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {K : Subgroup G} {Z : Type} [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
  (μ : Measure Z) [IsOpenPosMeasure μ] [IsFiniteMeasureOnCompacts μ]
  (z : G → Z) (hz : Topology.IsOpenEmbedding z)

omit [LocallyCompactSpace G] [IsTopologicalGroup G] [BorelSpace Z] in
include hz in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem volume (h : Level K) :
    μ (z '' (K : Set G)) ≠ 0 ∧ μ (z '' (K : Set G)) ≠ ∞ :=
  ⟨((hz.isOpenMap _ h.opened).measure_pos μ ⟨_,1,K.one_mem,rfl⟩).ne',
    (h.compact.image hz.continuous).measure_lt_top.ne⟩

include hz in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Compare group Haar measure to a coordinate measure using compact sets. -/
theorem compare (h : Level K)
    (left : ∀ x : G, ∃ c : ℝ≥0, ∀ s : Set G, IsCompact s →
      μ (z '' (x • s)) = c * μ (z '' s)) (p : G) (d : ℝ≥0)
    (scale : μ (z '' (conjugate K p : Set G)) = d * μ (z '' (K : Set G))) :
    modularCharacter p = d := by
  have idx {A B : Subgroup G} (a : Level A) (b : Level B) :
      μ (z '' (A : Set G)) = B.relIndex A * μ (z '' (↑(A ⊓ B) : Set G)) := by
    refine index_volume a b μ z hz.injective (fun s hs => (hz.isOpenMap _ hs).measurableSet) ?_
    intro x hx s hs
    obtain ⟨c,hc⟩ := left x
    have e : x • (A : Set G) = A := by
      ext y
      constructor
      · rintro ⟨w,hw,rfl⟩; exact A.mul_mem hx hw
      intro hy
      exact ⟨_,A.mul_mem (A.inv_mem hx) hy,mul_inv_cancel_left _ _⟩
    have t := hc _ a.compact
    rw [e] at t
    obtain ⟨u,v⟩ := volume μ z hz a
    have o : (c : ℝ≥0∞) = 1 := (ENNReal.mul_left_inj u v).mp (by rw [← t,one_mul])
    rw [hc s hs,o,one_mul]
  have l := h.conj p
  rw [idx l h,idx h l,inf_comm,← mul_assoc] at scale
  obtain ⟨u,v⟩ := volume μ z hz (h.inf l)
  apply mul_right_cancel₀ (show ((conjugate K p).relIndex K : ℝ≥0) ≠ 0 by
    exact_mod_cast (h.index_pos l).ne')
  rw [ratio h]
  apply ENNReal.coe_injective
  rw [ENNReal.coe_mul,ENNReal.coe_natCast,ENNReal.coe_natCast]
  exact (ENNReal.mul_left_inj u v).mp scale

variable {n k : ℕ} {F : Type} [Field F] (b : Shape n k)
  (v : F →*₀ ℝ≥0)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- The usual additive change of variables for the ground field, in
dimension equal to the number of allowed matrix entries. -/
def LinearVolume [TopologicalSpace F] [MeasurableSpace (Slot b → F)]
    (ν : Measure (Slot b → F)) : Prop :=
  ∀ (M : Matrix (Slot b) (Slot b) F) (s : Set (Slot b → F)), M.det ≠ 0 → IsCompact s →
    ν ((M.mulVec) '' s) = v M.det * ν s

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- No group Haar normalization is imposed on the chart. -/
theorem local_formula [TopologicalSpace F] [MeasurableSpace (Slot b → F)]
    [BorelSpace (Slot b → F)] (ν : Measure (Slot b → F))
    [IsOpenPosMeasure ν] [IsFiniteMeasureOnCompacts ν]
    (jac : LinearVolume b v ν) (m : G →* std b F)
    (chart : Topology.IsOpenEmbedding (coord b ∘ m)) (h : Level K) (p : G) :
    modularCharacter p = productLaw b v (m p) := by
  let f := coord b ∘ m
  have changeVar (a r : G) (s : Set G) (hs : IsCompact s) :
      ν (f '' ((fun x => a*x*r) '' s)) =
        v (action b (m a) (m r)).det * ν (f '' s) := by
    rw [← jac _ _ (action_nz b _ _) (hs.image chart.continuous),Set.image_image,Set.image_image]
    exact congrArg ν (congrArg (fun g => g '' s)
      (funext fun x => by simp only [f,Function.comp_apply,map_mul,coord_action]))
  apply compare ν f chart h _ p
  · rw [← jacobian_abs,← map_inv]
    exact changeVar p p⁻¹ _ h.compact
  intro x
  refine ⟨v (action b (m x) (m 1)).det,fun s hs => ?_⟩
  have t := changeVar x 1 s hs
  simp only [mul_one] at t
  exact t

end Haar

end LFInfra.ParabolicEisensteinTheta
end
