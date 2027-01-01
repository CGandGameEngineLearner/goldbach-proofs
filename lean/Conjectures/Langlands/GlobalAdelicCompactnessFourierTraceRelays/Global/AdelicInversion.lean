import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.AdelicDual

namespace LanglandsBCKit.GlobalInterfaces

/-! Fourier inversion with an arbitrary nontrivial continuous character,
including the cuspidal case in which only the nonzero indices occur. -/

noncomputable section
namespace LanglandsBCGlobal.Adelic

open NumberField IsDedekindDomain HeightOneSpectrum Topology
open scoped NumberField.AdeleRing RestrictedProduct
variable (K : Type*) [Field K] [NumberField K]
open MeasureTheory
variable (ψ : AddChar (AdditiveSpace K) ℂ) (hc : Continuous ψ) (ne : ψ ≠ 0)

include hc ne in
theorem dualAny (η : AddChar (AdditiveSpace K) ℂ) (hη : Continuous η) :
    ∃! a : K, (frequencies K ψ) a = η := by
  let _ := additiveCompact K
  let _ := borel (AdditiveSpace K)
  let _ : BorelSpace (AdditiveSpace K) := ⟨rfl⟩
  obtain ⟨μ,hμ,hp⟩ := additiveProbability K
  exact (completeAny K ψ hc ne).exhausts μ η hη

variable [MeasurableSpace (AdditiveSpace K)] (μ : Measure (AdditiveSpace K))
  (f : AdditiveSpace K → ℂ)

def mode (a : K) := ∫ x, f x * ψ (scale K a (-x)) ∂μ

theorem modeZero : mode K ψ μ f 0 = ∫ x, f x ∂μ := by
  change (∫ x, f x * ψ (scale K 0 (-x)) ∂μ) = _
  simp [scaleZero]

variable [BorelSpace (AdditiveSpace K)] [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

include hc ne
theorem inversion (hf : Continuous f) (hs : Summable (mode K ψ μ f)) (x : AdditiveSpace K) :
    HasSum (fun a => mode K ψ μ f a * ψ (scale K a x)) (f x) := by
  let _ := additiveCompact K
  let g : C(AdditiveSpace K,ℂ) := ⟨f,hf⟩
  let h := completeAny K ψ hc ne
  have e : mode K ψ μ f = fun a => h.coefficient μ a g := by
    funext a
    exact (h.formula μ a g).symm
  rw [e] at hs ⊢
  exact h.point μ g hs x

theorem cuspInversion (hf : Continuous f) (hz : (∫ x, f x ∂μ) = 0)
    (hs : Summable fun a : Kˣ => mode K ψ μ f a) :
    HasSum (fun a : Kˣ => mode K ψ μ f a) (f 0) := by
  have h (t : K) (ht : t ∉ Set.range (Units.val : Kˣ → K)) : mode K ψ μ f t = 0 := by
    have e : t = 0 := by_contra fun hn => ht ⟨Units.mk0 t hn,rfl⟩
    rw [e,modeZero,hz]
  have hall := (Units.val_injective.summable_iff h).mp hs
  have he := inversion K ψ hc ne μ f hf hall 0
  simp only [map_zero,AddChar.map_zero_eq_one,mul_one] at he
  exact (Units.val_injective.hasSum_iff h).mpr he

end LanglandsBCGlobal.Adelic
end

end LanglandsBCKit.GlobalInterfaces
