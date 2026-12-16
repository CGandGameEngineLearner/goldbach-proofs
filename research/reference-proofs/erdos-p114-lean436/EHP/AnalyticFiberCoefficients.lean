module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section

open Complex Filter Metric Set
open scoped Topology ContDiff

namespace EHP

def fiberDerivative (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  fderiv ℂ f z (0, 1)

def fiberIteratedDerivative (j : ℕ) (f : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ :=
  fiberDerivative^[j] f

theorem fiberDerivative_analyticAt (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ)
    (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fiberDerivative f) z := by
  exact ((hf.fderiv.contDiffAt : ContDiffAt ℂ ω (fderiv ℂ f) z).clm_apply
    contDiffAt_const).analyticAt

theorem fiberIteratedDerivative_analyticAt (j : ℕ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ)
    (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fiberIteratedDerivative j f) z := by
  induction j with
  | zero => exact hf
  | succ j ih =>
      simpa only [fiberIteratedDerivative, Function.iterate_succ_apply'] using
        fiberDerivative_analyticAt _ z ih

theorem fiberDerivative_eq_deriv (f : ℂ × ℂ → ℂ) (b t : ℂ)
    (hf : AnalyticAt ℂ f (b, t)) :
    fiberDerivative f (b, t) = deriv (fun s => f (b, s)) t := by
  have hpair : HasFDerivAt (fun s : ℂ => (b, s))
      (ContinuousLinearMap.inr ℂ ℂ ℂ) t := by
    convert! (hasFDerivAt_const b t).prodMk (hasFDerivAt_id t) using 1
  have hd := hf.differentiableAt.hasFDerivAt.comp t hpair
  simpa only [fiberDerivative, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] using hd.hasDerivAt.deriv.symm

theorem fiberIteratedDerivative_eq_iteratedDeriv
    (j : ℕ) (f : ℂ × ℂ → ℂ) (b t : ℂ) (hf : AnalyticAt ℂ f (b, t)) :
    fiberIteratedDerivative j f (b, t) = iteratedDeriv j (fun s => f (b, s)) t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
      simp only [fiberIteratedDerivative, Function.iterate_succ_apply']
      change fiberDerivative (fiberIteratedDerivative j f) (b, t) = _
      rw [fiberDerivative_eq_deriv _ b t (fiberIteratedDerivative_analyticAt j f _ hf),
        iteratedDeriv_succ]
      apply Filter.EventuallyEq.deriv_eq
      have ha : ∀ᶠ s in 𝓝 t, AnalyticAt ℂ f (b, s) :=
        (continuousAt_const.prodMk continuousAt_id).tendsto hf.eventually_analyticAt
      filter_upwards [ha] with s hs
      exact ih s hs

/-- Spatial Taylor coefficients of a jointly analytic germ are analytic
in the parameter. This is a local statement; no global choice of
inverse branches is part of its hypotheses. -/
theorem analyticAt_fiber_iteratedDeriv (f : ℂ × ℂ → ℂ) (b t : ℂ)
    (hf : AnalyticAt ℂ f (b, t)) (j : ℕ) :
    AnalyticAt ℂ (fun β => iteratedDeriv j (fun s => f (β, s)) t) b := by
  have ha : AnalyticAt ℂ (fun β => fiberIteratedDerivative j f (β, t)) b :=
    (fiberIteratedDerivative_analyticAt j f (b, t) hf).comp
      (f := fun β : ℂ => (β, t)) (x := b)
      (by exact (contDiffAt_id.prodMk contDiffAt_const :
        ContDiffAt ℂ ω (fun β : ℂ => (β, t)) b).analyticAt)
  apply ha.congr
  have he : ∀ᶠ β in 𝓝 b, AnalyticAt ℂ f (β, t) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto hf.eventually_analyticAt
  filter_upwards [he] with β hβ
  exact fiberIteratedDerivative_eq_iteratedDeriv j f β t hβ

end EHP
