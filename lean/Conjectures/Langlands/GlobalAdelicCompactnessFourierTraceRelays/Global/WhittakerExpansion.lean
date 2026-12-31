import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.AdelicInversion
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Whittaker

namespace LanglandsBCKit.GlobalInterfaces

/-! Number-field Whittaker expansion via continuous Fourier inversion.
There is no finite support assumption. An identically zero Whittaker
coefficient forces a continuous cuspidal profile to vanish even without
a preliminary estimate on its Fourier decay. -/

noncomputable section
namespace LanglandsBCGlobal.Rankin.Frame

open MeasureTheory NumberField Adelic
open scoped NumberField.AdeleRing

variable {K G : Type*} [Field K] [NumberField K] [Group G]
  (D : Frame K (AdditiveSpace K) G)

def Diagonal : Prop :=
  ∀ (a : Kˣ) (x : AdditiveSpace K), ∃ γ ∈ D.rational,
    D.n (scale K a x) * D.t a = γ * (D.t a * D.n x)

def profile (f : G → ℂ) (g : G) (x : AdditiveSpace K) := f (D.n x * g)

variable [MeasurableSpace (AdditiveSpace K)] [BorelSpace (AdditiveSpace K)]
  (μ : Measure (AdditiveSpace K)) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
  {f : G → ℂ} (diag : D.Diagonal) (inv : Invariant D.rational f)

include diag inv

theorem torusMode (g : G) (a : Kˣ) :
    D.coefficient μ f (D.t a * g) = mode K D.psi μ (D.profile f g) a := by
  unfold coefficient mode
  rw [← scaledIntegral K μ a (fun x => f (D.n x * (D.t a * g)) * D.psi (-x))]
  apply integral_congr_ae
  filter_upwards with x
  obtain ⟨γ,hγ,eq⟩ := diag a x
  rw [map_neg (scale K a),← mul_assoc,eq,mul_assoc,inv γ hγ,mul_assoc,inv _ (D.torus a)]
  rfl

variable (hc : ∀ g, Continuous (D.profile f g))
  (hz : ∀ g, (∫ x, D.profile f g x ∂μ) = 0)

include hc hz

theorem expansionOfSummable (hs : ∀ g, Summable fun a => D.coefficient μ f (D.t a * g)) :
    D.Expansion μ f := by
  intro g
  have sm := hs g
  simp only [D.torusMode μ diag inv] at sm ⊢
  have base : D.profile f g 0 = f g := inv _ D.nZero g
  rw [← base]
  exact cuspInversion K D.psi D.continuous D.nontrivial μ _ (hc g) (hz g) sm

theorem whittakerInjective (h : D.coefficient μ f = 0) : f = 0 := by
  have he := D.expansionOfSummable μ diag inv hc hz fun g => by
    rw [h]
    exact summable_zero
  funext g
  have e := he g
  rw [h] at e
  exact e.unique hasSum_zero

end LanglandsBCGlobal.Rankin.Frame
end

end LanglandsBCKit.GlobalInterfaces
