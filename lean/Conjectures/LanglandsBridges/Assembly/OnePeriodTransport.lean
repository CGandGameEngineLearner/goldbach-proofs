import Conjectures.LanglandsBridges.Assembly.PeriodPull
import Conjectures.LanglandsBridges.Assembly.PeriodConjugator
import Conjectures.LanglandsBridges.Assembly.CyclicValues
import Conjectures.LanglandsBridges.Assembly.WeylRange
namespace V1Assembly.TraceRoute
open MeasureTheory
set_option maxHeartbeats 2800000

theorem OnePeriod.transport {H V : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [SecondCountableTopology H] {S Δ : Subgroup H} [DiscreteTopology (↥Δ)]
    {f : H → ℂ} {W : V → H → ℂ} (per : OnePeriod S Δ (fun _ : Unit => f))
    (inv : ∀ g ∈ Δ, ∀ a, f (g*a) = f a) (cyc : ∀ w, W w ∈ orbit f)
    (T : Subgroup H) (a : H) (ha : a ∈ Δ)
    (eq : ∀ t : H, t ∈ T ↔ a⁻¹ * t * a ∈ S) : PeriodOnImage T Δ W := by
  obtain ⟨p,cp,sur,rat,formula⟩ := periodConjugator T S Δ a ha eq
  intro D μ v E ho hc prob haar right one he ce cs mp w
  let : MeasurableSpace (↥T) := borel (↥T)
  have van := per.pull (fun g hg _ => inv g hg) T p cp sur rat D μ v E ho hc prob haar right one he ce cs mp ()
  apply orbitPeriods (cyc w) μ (fun x : D => x.val.val)
  intro x
  have h : (fun t : D => f ((p t.val).val * (a⁻¹*x))) = fun t => f (t.val.val * x) := by
    funext t
    rw [formula,mul_assoc,mul_inv_cancel_left,mul_assoc,inv _ (Δ.inv_mem ha)]
  specialize van (a⁻¹*x)
  change Integrable (fun t : D => f ((p t.val).val * (a⁻¹*x))) μ ∧
    (∫ t : D, f ((p t.val).val * (a⁻¹*x)) ∂μ) = 0 at van
  rw [h] at van
  exact van
#print axioms OnePeriod.transport
end V1Assembly.TraceRoute
