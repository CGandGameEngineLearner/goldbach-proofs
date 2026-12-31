import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.CharacterSpan
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace LanglandsBCKit.GlobalInterfaces

/-! Exact Fourier uniqueness for continuous functions under a probability
measure of full support. The test against the conjugate of the function
is obtained by taking closure of a linear kernel. -/

noncomputable section
namespace LanglandsBCGlobal.Fourier

open MeasureTheory Topology
variable {A Q : Type*} [AddCommGroup A] [TopologicalSpace Q]
variable [CompactSpace Q] [MeasurableSpace Q] [OpensMeasurableSpace Q]
  (μ : Measure Q) [IsProbabilityMeasure μ]

theorem compactIntegral (f : C(Q,ℂ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def average : C(Q,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (compactIntegral μ f) (compactIntegral μ g)
      map_smul' := fun z f => integral_const_mul z _ } 1 (by
        intro f
        have h := norm_integral_le_of_norm_le_const (μ := μ)
          (Filter.Eventually.of_forall f.norm_coe_le_norm)
        simpa using h)

def testAgainst (f : C(Q,ℂ)) : C(Q,ℂ) →L[ℂ] ℂ :=
  (average μ).comp (ContinuousLinearMap.mul ℂ C(Q,ℂ) f)

theorem testApply (f g : C(Q,ℂ)) :
    testAgainst μ f g = ∫ x, f x * g x ∂μ := rfl

theorem testSymm (f g : C(Q,ℂ)) : testAgainst μ f g = testAgainst μ g f :=
  congrArg (average μ) (mul_comm f g)

theorem detects [μ.IsOpenPosMeasure] {f : C(Q,ℂ)} (hz : testAgainst μ f (star f) = 0) :
    f = 0 := by
  let g := f * star f
  have eq (x) : RCLike.re (g x) = Complex.normSq (f x) := by
    change (f x * (starRingEnd ℂ) (f x)).re = _
    rw [Complex.mul_conj,Complex.ofReal_re]
  have pos : 0 ≤ (fun x => RCLike.re (g x)) :=
    fun x => (Complex.normSq_nonneg _).trans_eq (eq x).symm
  have hn : ∫ x, RCLike.re (g x) ∂μ = 0 := by
    change (∫ x, g x ∂μ) = 0 at hz
    rw [integral_re (compactIntegral μ g),hz,map_zero]
  have he := (integral_eq_zero_iff_of_nonneg pos (compactIntegral μ g).re).mp hn
  apply DFunLike.coe_injective
  apply (Continuous.ae_eq_iff_eq μ f.continuous continuous_const).mp
  filter_upwards [he] with x hx
  exact Complex.normSq_eq_zero.mp ((eq x).symm.trans hx)

namespace Complete
variable [AddCommGroup Q] {χ : A →+ AddChar Q ℂ} (h : Complete χ)

def coefficient (a : A) : C(Q,ℂ) →L[ℂ] ℂ := testAgainst μ (h.wave (-a))

theorem formula (a : A) (f : C(Q,ℂ)) :
    h.coefficient μ a f = ∫ x, f x * χ a (-x) ∂μ := by
  rw [coefficient,testSymm,testApply]
  change (∫ x, f x * χ (-a) x ∂μ) = _
  simp only [map_neg,AddChar.neg_apply]

theorem uniqueness [μ.IsOpenPosMeasure] {f : C(Q,ℂ)} (hz : ∀ a, h.coefficient μ a f = 0) :
    f = 0 := by
  have sub : Submodule.span ℂ (Set.range h.wave) ≤ (testAgainst μ f).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change testAgainst μ f (h.wave a) = 0
    rw [testSymm]
    simpa only [coefficient,neg_neg] using hz (-a)
  have hc := Submodule.topologicalClosure_minimal _ sub (testAgainst μ f).isClosed_ker
  rw [h.dense] at hc
  exact detects μ (hc (Submodule.mem_top : star f ∈ (⊤ : Submodule ℂ C(Q,ℂ))))

theorem ext [μ.IsOpenPosMeasure] {f g : C(Q,ℂ)}
    (e : ∀ a, h.coefficient μ a f = h.coefficient μ a g) : f = g := by
  apply sub_eq_zero.mp
  exact h.uniqueness μ (fun a => by rw [map_sub,e,sub_self])

end Complete
end LanglandsBCGlobal.Fourier
end

end LanglandsBCKit.GlobalInterfaces
