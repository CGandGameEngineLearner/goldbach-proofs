import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Boundary
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.ChamberPolynomial

namespace LanglandsBCKit.GlobalInterfaces

/-! Multivariable matching for a measured pair of compensated
kernels. All translates use the same kernel, coset corrections
and dominating cut. The spectra may include continuous parameters. -/

noncomputable section
namespace LanglandsBCGlobal.Arthur

open MeasureTheory Filter Topology

variable {P A X ι : Type*} [Fintype P] {Coset N : P → Type*}
  [∀ p, MeasurableSpace (N p)] {U : Averages X Coset N} (D : Cuts A X Coset)
  (B : KernelData U) (level : (ι → ℕ) → A) (w : ι → ℕ)

def translated (x : ι → ℕ) : Kernels D U :=
  ⟨fun n => level (x+n • w), B⟩

variable {I J : Type*} [MeasurableSpace X] [MeasurableSpace I] [MeasurableSpace J]
  {μ : Measure X} {ν : Measure I} {ξ : Measure J} [SFinite μ] [SFinite ν] [SFinite ξ]
  (G : ∀ x, Expansion μ ν (translated D B level w x).geometric)
  (S : ∀ x, Expansion μ ξ (translated D B level w x).spectral)
  (positive : ∀ x, Escapes D (fun n => level (x+n • w)))
  {T : A} (bound : Integrable ((translated D B level w 0).envelope T) μ)
  {p q : MvPolynomial ι ℂ}

theorem chamberComparison
    (cut : ∀ x, Tendsto (fun n => ∫ z, ‖(translated D B level w x).boundary n z‖ ∂μ)
      atTop (𝓝 0))
    (geo : Chamber.Pattern w (fun x => (G x).side) (Chamber.value p))
    (spec : Chamber.Pattern w (fun x => (S x).side) (Chamber.value q)) :
    p = q := by
  apply Chamber.faithful
  apply Chamber.comparePattern (Chamber.along p) (Chamber.along q) geo spec
  intro x
  exact (G x).residual (S x) (by simpa only [Kernels.difference] using cut x)

include positive bound in
theorem chamberMatching
    (geo : Chamber.Pattern w (fun x => (G x).side) (Chamber.value p))
    (spec : Chamber.Pattern w (fun x => (S x).side) (Chamber.value q)) :
    p = q := by
  apply Chamber.faithful
  apply Chamber.comparePattern (Chamber.along p) (Chamber.along q) geo spec
  intro x
  exact (translated D B level w x).comparison (G x) (S x) (positive x) (T := T) bound

end LanglandsBCGlobal.Arthur
end

end LanglandsBCKit.GlobalInterfaces
