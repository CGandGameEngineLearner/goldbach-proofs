import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Truncation
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.PolynomialPart

namespace LanglandsBCKit.GlobalInterfaces

/-! A measured trace comparison. Both expansions are made after
parabolic compensation. The outer measure may include a continuous
spectrum. No separate absolute convergence of the uncut terms is used. -/

noncomputable section
namespace LanglandsBCGlobal.Arthur

open MeasureTheory Filter Topology Polynomial

variable {X I J : Type*} [MeasurableSpace X] [MeasurableSpace I] [MeasurableSpace J]

def Expansion (μ : Measure X) (ν : Measure I) (K : ℕ → X → ℂ) :=
  {u : ℕ → X → I → ℂ //
    (∀ᶠ n in atTop, Integrable (Function.uncurry (u n)) (μ.prod ν)) ∧
      ∀ᶠ n in atTop, ∀ᵐ x ∂μ, (∫ i, u n x i ∂ν) = K n x}

namespace Expansion

variable {μ : Measure X} {ν : Measure I} {ξ : Measure J} {K L : ℕ → X → ℂ}
  (E : Expansion μ ν K) (F : Expansion μ ξ L)

abbrev term : ℕ → X → I → ℂ := E.1

theorem finite : ∀ᶠ n in atTop, Integrable (Function.uncurry (E.term n)) (μ.prod ν) := E.2.1

theorem expand : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, (∫ i, E.term n x i ∂ν) = K n x := E.2.2

def block (n : ℕ) (i : I) := ∫ x, E.term n x i ∂μ

def side (n : ℕ) := ∫ i, E.block n i ∂ν

variable [SFinite ν]

include E in
theorem integrable : ∀ᶠ n in atTop, Integrable (K n) μ := by
  filter_upwards [E.finite, E.expand] with n hf he
  exact hf.integral_prod_left.congr he

variable [SFinite μ]

theorem blocks : ∀ᶠ n in atTop,
    (∀ᵐ i ∂ν, Integrable (fun x => E.term n x i) μ) ∧ Integrable (E.block n) ν := by
  filter_upwards [E.finite] with n hf
  exact ⟨hf.prod_left_ae, hf.integral_prod_right⟩

theorem trace : ∀ᶠ n in atTop, E.side n = ∫ x, K n x ∂μ := by
  filter_upwards [E.finite, E.expand] with n hf he
  exact (integral_integral_swap hf).symm.trans (integral_congr_ae he)

theorem discrete [Countable I] [MeasurableSingletonClass I] (D : Expansion μ (Measure.count : Measure I) K) :
    ∀ᶠ n in atTop, HasSum (D.block n) (∫ x, K n x ∂μ) := by
  filter_upwards [D.blocks, D.trace] with n hb ht
  rw [← ht, side, integral_countable hb.2]
  simpa [measureReal_def] using ((integrable_count_iff.mp hb.2).of_norm.hasSum)

variable [SFinite ξ]

theorem residual (h : Tendsto (fun n => ∫ x, ‖K n x - L n x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => E.side n - F.side n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h
  filter_upwards [E.trace, F.trace, E.integrable, F.integrable] with n he hf hi hj
  rw [he, hf, ← integral_sub hi hj]
  exact norm_integral_le_integral_norm _

theorem matching (h : Tendsto (fun n => ∫ x, ‖K n x - L n x‖ ∂μ) atTop (𝓝 0))
    {p q : Polynomial ℂ} (hp : Asymptotic E.side p) (hq : Asymptotic F.side q) : p = q :=
  hp.comparison hq (E.residual F h)

omit [SFinite μ] in
include E F in
theorem dominated {b : X → ℝ} (hb : Integrable b μ)
    (hd : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖K n x - L n x‖ ≤ b x)
    (hz : ∀ᵐ x ∂μ, Tendsto (fun n => K n x - L n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖K n x - L n x‖ ∂μ) atTop (𝓝 0) := by
  have hi : ∀ᶠ n in atTop, AEStronglyMeasurable (fun x => ‖K n x - L n x‖) μ := by
    filter_upwards [E.integrable, F.integrable] with n h₁ h₂
    exact (h₁.sub h₂).norm.aestronglyMeasurable
  have ht := tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
    b hi (by simpa only [norm_norm] using hd) hb (by
      filter_upwards [hz] with x hx
      exact tendsto_zero_iff_norm_tendsto_zero.mp hx)
  simpa only [integral_zero] using ht

end Expansion

variable {P A : Type*} [Fintype P] {Coset N : P → Type*}
  [∀ p, MeasurableSpace (N p)]

def KernelData (U : Averages X Coset N) :=
  {K : X → X → ℂ // ∀ x, U.Regular (K x)} × (∀ p, Coset p → X → ℂ)

def Kernels (_D : Cuts A X Coset) (U : Averages X Coset N) :=
  (ℕ → A) × KernelData U

namespace Kernels

variable {D : Cuts A X Coset} {U : Averages X Coset N} (C : Kernels D U)

abbrev ray : ℕ → A := C.1
abbrev kernel : X → X → ℂ := C.2.1.1
abbrev modified : ∀ p, Coset p → X → ℂ := C.2.2

omit [MeasurableSpace X] [Fintype P] in
theorem regular (x : X) : U.Regular (C.kernel x) := C.2.1.2 x

def geometric (n : ℕ) := D.alternate (C.ray n) (fun x => C.kernel x x) C.modified

def spectral (n : ℕ) := U.diagonal D (C.ray n) C.kernel

def boundary (n : ℕ) (x : X) :=
  ∑ p, (-1 : ℂ) ^ D.corank p * ∑ d ∈ D.active p (C.ray n) x,
    (C.modified p d x - U.term (C.kernel x) p d x)

omit [MeasurableSpace X] in
theorem difference (n : ℕ) (x : X) :
    C.geometric n x - C.spectral n x = C.boundary n x := by
  simp only [geometric, spectral, Averages.diagonal, Averages.truncate,
    Cuts.alternate, boundary, Finset.sum_sub_distrib, mul_sub, add_sub_add_left_eq_sub]

variable {μ : Measure X} {ν : Measure I} {ξ : Measure J} [SFinite μ] [SFinite ν] [SFinite ξ]
  (G : Expansion μ ν C.geometric) (S : Expansion μ ξ C.spectral)

theorem compare (h : Tendsto (fun n => ∫ x, ‖C.boundary n x‖ ∂μ) atTop (𝓝 0))
    {p q : Polynomial ℂ} (hg : Asymptotic G.side p) (hs : Asymptotic S.side q) :
    p = q := G.matching S (by simpa only [difference] using h) hg hs

theorem coefficients {b : X → ℝ} (hb : Integrable b μ)
    (hd : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖C.boundary n x‖ ≤ b x)
    (hz : ∀ᵐ x ∂μ, Tendsto (fun n => C.boundary n x) atTop (𝓝 0))
    {p q : Polynomial ℂ} (hg : Asymptotic G.side p) (hs : Asymptotic S.side q) (k : ℕ) :
    p.coeff k = q.coeff k := by
  have ht := G.dominated S hb (by simpa only [difference] using hd)
    (by simpa only [difference] using hz)
  rw [G.matching S ht hg hs]

end Kernels
end LanglandsBCGlobal.Arthur
end

end LanglandsBCKit.GlobalInterfaces
