import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Smooth
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace LanglandsBCKit.LocalInterfaces

/-! Compact averaging for algebraic smooth representations. A compact
orbit is finite. Pairing its weighted sum with any algebraic functional
gives an ordinary scalar Haar integral. -/

noncomputable section
namespace LanglandsBCLocal.Compact
open MeasureTheory Topology

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem separate {x y : V} (h : ∀ p : Module.Dual ℂ V, p x = p y) : x = y :=
  Module.eval_apply_injective ℂ (LinearMap.ext h)

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {f : X → V} (hf : IsLocallyConstant f)

def weighted : V := ∑ y ∈ hf.range_finite.toFinset, ((μ.real {x | f x = y} : ℝ) : ℂ) • y

theorem weightedApply (p : Module.Dual ℂ V) : p (weighted μ hf) = ∫ x, p (f x) ∂μ := by
  classical
  let g := fun y : V => {x | f x = y}.indicator (fun _ : X => p y)
  have m (y : V) : MeasurableSet {x | f x = y} := (hf.isOpen_fiber y).measurableSet
  have h (x : X) : p (f x) = ∑ y ∈ hf.range_finite.toFinset, g y x := by
    rw [Finset.sum_eq_single_of_mem (f x) (by simp)]
    · exact (Set.indicator_of_mem (by rfl : x ∈ {u | f u = f x}) (fun _ => p (f x))).symm
    · intro y _ hn
      exact Set.indicator_of_notMem (Ne.symm hn : x ∉ {u | f u = y}) (fun _ => p y)
  simp_rw [h]
  rw [integral_finsetSum _ (fun y _ => (integrable_const _).indicator (m y)),weighted,map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_smul,smul_eq_mul,integral_indicator_const _ (m y),Complex.real_smul]

end

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G W} (s : Smooth ρ)

include s in
theorem orbit (v : V) : IsLocallyConstant fun g : G => ρ g v := by
  obtain ⟨U,hU⟩ := s v
  intro T
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have h : ∀ᶠ y in 𝓝 g, g⁻¹ * y ∈ U :=
    (continuous_const.mul continuous_id').continuousAt.preimage_mem_nhds
      (U.isOpen.mem_nhds (by simp))
  filter_upwards [h] with y hy
  have e : ρ y v = ρ g v := by
    rw [← mul_inv_cancel_left g y,map_mul,mul_apply_eq_comp,hU _ hy]
  change ρ y v ∈ T
  rwa [e]

section
variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

include s in
theorem integrable (p : Module.Dual ℂ V) (v : V) :
    Integrable (fun g => p (ρ g v)) μ :=
  ((orbit s v).comp p).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def mean : Module.End ℂ V where
  toFun v := weighted μ (orbit s v)
  map_add' v w := by
    apply separate
    intro p
    rw [map_add,weightedApply,weightedApply,weightedApply]
    simp only [map_add]
    exact integral_add (integrable s μ p v) (integrable s μ p w)
  map_smul' z v := by
    apply separate
    intro p
    rw [map_smul,weightedApply,weightedApply]
    simp only [map_smul, RingHom.id_apply, smul_eq_mul,integral_const_mul]

theorem meanApply (p : Module.Dual ℂ V) (v : V) :
    p (mean s μ v) = ∫ g, p (ρ g v) ∂μ := weightedApply μ (orbit s v) p

theorem meanFixed [μ.IsMulLeftInvariant] (v : V) (g : G) : ρ g (mean s μ v) = mean s μ v := by
  apply separate
  intro p
  change (p.comp (ρ g)) _ = _
  rw [meanApply,meanApply]
  simpa only [LinearMap.comp_apply,map_mul,mul_apply_eq_comp] using
    (integral_mul_left_eq_self (μ := μ) (fun y => p (ρ y v)) g)

theorem meanConst (f : V →ₗ[ℂ] W) (v : V) (w : W) (h : ∀ g, f (ρ g v) = w) :
    f (mean s μ v) = w := by
  apply separate
  intro p
  change (p.comp f) _ = _
  rw [meanApply]
  simp [h]

theorem meanNatural (r : Smooth τ) (f : ρ.IntertwiningMap τ) (v : V) :
    f (mean s μ v) = mean r μ (f v) := by
  apply separate
  intro p
  change (p.comp f.toLinearMap) _ = _
  rw [meanApply,meanApply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => congrArg p (f.isIntertwining ρ τ g v))

end
section
variable (K : Subgroup G) (hc : IsCompact (K : Set G))

omit [IsTopologicalGroup G] in
include s in
theorem smoothRestriction : Smooth (ρ.comp K.subtype) := by
  intro v
  obtain ⟨U,hU⟩ := s v
  exact ⟨OpenSubgroup.comap K.subtype continuous_subtype_val U,fun g hg => hU _ hg⟩

def probability (K : Subgroup G) (hc : IsCompact (K : Set G)) :
    let _ := borel K
    {μ : Measure K // μ.IsMulLeftInvariant ∧ IsProbabilityMeasure μ} := by
  let _ := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let B : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  exact ⟨Measure.haarMeasure B,inferInstance,⟨Measure.haarMeasure_self (K₀ := B)⟩⟩

def project : Module.End ℂ V :=
  let _ := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let _ := (probability K hc).property.2
  mean (smoothRestriction s K) (probability K hc).val

variable {K}

theorem projectFixed (v : V) (g : G) (hg : g ∈ K) : ρ g (project s K hc v) = project s K hc v := by
  let _ := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let _ := (probability K hc).property.1
  let _ := (probability K hc).property.2
  exact meanFixed (smoothRestriction s K) _ v ⟨g,hg⟩

theorem projectConst (f : V →ₗ[ℂ] W) (v : V) (w : W) (h : ∀ g ∈ K, f (ρ g v) = w) :
    f (project s K hc v) = w := by
  let _ := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let _ := (probability K hc).property.2
  exact meanConst (smoothRestriction s K) _ f v w fun g => h _ g.property

theorem projectNatural (r : Smooth τ) (f : ρ.IntertwiningMap τ) (v : V) :
    f (project s K hc v) = project r K hc (f v) := by
  let _ := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let _ := (probability K hc).property.2
  exact meanNatural (smoothRestriction s K) _ (smoothRestriction r K)
    ⟨f.toLinearMap,fun g => f.isIntertwining' g.val⟩ v

end

end LanglandsBCLocal.Compact
end

end LanglandsBCKit.LocalInterfaces
