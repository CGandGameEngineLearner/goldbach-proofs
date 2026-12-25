import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Endgame

/-! # A marked law at one sufficiently large spatial enlargement

The selected position can be an arbitrary function of all random variables.
The strip estimate is obtained under π before transport to ν.
-/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Peres
variable {Ω E X : Type*} {o : MeasurableSpace Ω} [MeasurableSpace E]
    {ν : Measure Ω} [IsFiniteMeasure ν] {π : Measure E}

theorem integrable_transverseError {ℱ : Filtration ℕ o} (M : TransverseData ν ℱ)
    {q : Ω → ℝ} {h g : ℕ → Ω → ℝ}
    (hq : ∀ᵐ ω ∂ν, |q ω| ≤ 1/2)
    (hh : ∀ j, Integrable (h j) ν) (hg : ∀ j, Integrable (g j) ν) (j : ℕ) :
    Integrable (transverseError M.density g (slope ν ℱ q) h j) ν := by
  have hp : Integrable (slope ν ℱ q j) ν := integrable_condExp
  have hmul : Integrable (fun ω => slope ν ℱ q j ω * h j ω) ν := by
    refine (hh j).mono (hp.aestronglyMeasurable.mul (hh j).aestronglyMeasurable) ?_
    filter_upwards [ae_slope_bound ν ℱ q (by norm_num : (0:ℝ) ≤ 1/2) hq] with ω hw
    simp only [Real.norm_eq_abs, abs_mul]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_trans (hw j) (by norm_num : (1:ℝ)/2 ≤ 1)) (abs_nonneg (h j ω))
  exact ((M.integrable j).sub (hg j)).add hmul

def observed (H : E → X → ℕ → ℝ) (base : Ω → E) (x : Ω → X) (j : ℕ) (ω : Ω) : ℝ :=
  H (base ω) (x ω) j

theorem marked_contradiction {ℱ : Filtration ℕ o}
    (M : TransverseData ν ℱ) {base : Ω → E} {x : Ω → X}
    {H G : E → X → ℕ → ℝ} {b q : Ω → ℝ} {R : Set Ω} {C τ : ℝ}
    (hbase : AEMeasurable base ν) (hdom : ν.map base ≤ π)
    (hR : MeasurableSet R) (hr : 0 < ν R)
    (hC : 0 ≤ C) (hτ : 0 < τ)
    (hb : ∀ᵐ ω ∂ν, b ω ≤ 1/2)
    (hbm : StronglyMeasurable[ℱ 0] b) (hbi : Integrable b ν)
    (hq : ∀ᵐ ω ∂ν, |q ω| ≤ b ω)
    (hh : ∀ j, Integrable (observed H base x j) ν)
    (hg : ∀ j, Integrable (observed G base x j) ν)
    (hcone : ∀ᵐ ω ∂ν, ω ∈ R → ConeWindows (b ω) C
      (H (base ω) (x ω)) (G (base ω) (x ω)))
    (hnet : StripNet π τ H G)
    (hu : WindowUpper ν M.density (observed G base x) (slope ν ℱ q) (observed H base x)
      (τ / 10 / 2 * (ν R).toReal)) : False := by
  have hq' : ∀ᵐ ω ∂ν, |q ω| ≤ 1/2 := hq.and hb |>.mono fun _ h => h.1.trans h.2
  exact incompatible_estimates (h := observed H base x) (g := observed G base x)
    (p := slope ν ℱ q) (m := M.density) hR hr hC hτ hb
    (ae_slope_bound_variable ν ℱ q hbi hbm hq)
    (ae_tendsto_slope ν ℱ q) M.ae_tendsto hcone
    (stripExclusion_marked_ae hbase hdom hτ hnet x)
    (integrable_transverseError M hq' hh hg) hu

end Peres
end
