import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Separation
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.FourierInversion
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace LanglandsBCKit.GlobalInterfaces

/-! Every continuous additive character of the number-field adelic
quotient is uniquely a rational multiple of our chosen character. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain HeightOneSpectrum Topology
open scoped NumberField.AdeleRing RestrictedProduct
variable (K : Type*) [Field K] [NumberField K]
open MeasureTheory
variable (i : CoordinateIndex K)

def frequencies (ψ : AddChar (AdditiveSpace K) ℂ) : K →+ AddChar (AdditiveSpace K) ℂ where
  toFun a := ψ.compAddMonoidHom (scale K a)
  map_zero' := by
    apply AddChar.ext
    intro x
    change ψ (scale K 0 x) = 1
    rw [scaleZero, AddChar.map_zero_eq_one]
  map_add' := by
    intro a b
    apply AddChar.ext
    intro x
    change ψ (scale K (a+b) x) = ψ (scale K a x) * ψ (scale K b x)
    rw [scaleAdd,AddChar.map_add_eq_mul]

abbrev frequency := frequencies K (character K i)

theorem frequencyApply (a : K) (x : AdditiveSpace K) :
    frequency K i a x = character K i (scale K a x) := rfl

theorem frequencyInjective : Function.Injective (frequency K i) := by
  rw [← AddMonoidHom.ker_eq_bot_iff]
  refine eq_bot_iff.mpr ?_
  intro a ha
  rw [AddMonoidHom.mem_ker] at ha
  rw [AddSubgroup.mem_bot]
  by_contra ne
  apply characterNontrivial K i
  apply AddChar.ext
  intro x
  obtain ⟨y,rfl⟩ := (scaleEquiv K (Units.mk0 a ne)).surjective x
  change frequency K i a y = 1
  rw [ha,AddChar.zero_apply]

theorem complete : Fourier.Complete (frequency K i) :=
  ⟨fun a => (characterContinuous K i).comp (continuousScale K a),
    fun a x => Circle.norm_coe (AddCircle.toCircle (circlePhase K i (scale K a x))),
    frequencyInjective K i,separates K i⟩

theorem dual (ψ : AddChar (AdditiveSpace K) ℂ) (hc : Continuous ψ) :
    ∃! a : K, frequency K i a = ψ := by
  let _ := additiveCompact K
  let _ := borel (AdditiveSpace K)
  let _ : BorelSpace (AdditiveSpace K) := ⟨rfl⟩
  obtain ⟨μ,hμ,hp⟩ := additiveProbability K
  exact (complete K i).exhausts μ ψ hc

theorem reindex (ψ : AddChar (AdditiveSpace K) ℂ) (hc : Continuous ψ) (ne : ψ ≠ 0) :
    ∃! a : Kˣ, ∀ x, ψ x = character K i (scale K (a : K) x) := by
  obtain ⟨a,ha,hu⟩ := dual K i ψ hc
  have hn : a ≠ 0 := fun eq => ne (ha.symm.trans (eq.symm ▸ map_zero _))
  refine ⟨Units.mk0 a hn,fun x => DFunLike.congr_fun ha.symm x,fun b hb => ?_⟩
  exact Units.ext (hu _ (AddChar.ext _ _ fun x => (hb x).symm))

theorem completeAny (ψ : AddChar (AdditiveSpace K) ℂ) (hc : Continuous ψ) (ne : ψ ≠ 0) :
    Fourier.Complete (frequencies K ψ) := by
  let i : CoordinateIndex K := Classical.choice inferInstance
  obtain ⟨a,ha,_⟩ := reindex K i ψ hc ne
  have e (t : K) : frequencies K ψ t = frequency K i (a * t) := by
    apply AddChar.ext
    intro x
    change ψ (scale K t x) = character K i (scale K (a * t) x)
    rw [scaleMul,ha]
  refine ⟨fun t => hc.comp (continuousScale K t),?_,?_,?_⟩
  · intro t x
    rw [e]
    exact (complete K i).unit _ _
  · intro t r h
    rw [e,e] at h
    exact mul_left_cancel₀ a.ne_zero (frequencyInjective K i h)
  · intro x y hn
    obtain ⟨t,ht⟩ := (complete K i).separates x y hn
    exact ⟨(a : K)⁻¹ * t,by rw [e,mul_inv_cancel_left₀ a.ne_zero]; exact ht⟩

variable [MeasurableSpace (AdditiveSpace K)] [BorelSpace (AdditiveSpace K)]
  (μ : Measure (AdditiveSpace K)) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

theorem scalePreserving (a : Kˣ) : MeasurePreserving (scale K a) μ μ := by
  let _ := additiveCompact K
  let e := scaleEquiv K a
  let _ := e.isAddHaarMeasure_map μ
  have hm : Measurable e := e.continuous.measurable
  let _ : IsProbabilityMeasure (μ.map e) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  exact ⟨hm,Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (μ.map e) μ⟩

theorem scaledIntegral (a : Kˣ) (f : AdditiveSpace K → ℂ) :
    (∫ x, f (scale K a x) ∂μ) = ∫ x, f x ∂μ :=
  (scalePreserving K μ a).integral_comp
    (scaleEquiv K a).toHomeomorph.toMeasurableEquiv.measurableEmbedding f

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
