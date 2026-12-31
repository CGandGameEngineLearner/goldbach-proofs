import Conjectures.EdgePublic.TothHiddenClockThreshold.Testing
import Conjectures.EdgePublic.TothHiddenClockThreshold.HistPairPoisson
namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l n i j : ℕ} {β : ℝ}

open History726

variable {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
  {S : ∀ l, W → Perm (X d l)} {g : ℕ → W → ℝ} {D : ∀ l, E d l → ℝ}
  {b δ : ℕ → ℝ} {M P c : ℝ} {f : (ℕ → ℝ) → ℝ}

def signal (ρ : Measure W) (S : W → Perm (X d l)) (g : W → ℝ) (f : (ℕ → ℝ) → ℝ) :=
  weigh ρ S g (fun σ => f (ranks d l σ))

lemma signal_bound (hg : ∀ l, TestBound (g l)) (hf : bl f) (l : ℕ) :
    |signal ρ (S l) (g l) f| ≤ 1 :=
  weigh_le (hg l) fun _ => hf.1 _

lemma walk_limit (hd : 3 ≤ d) (hβ : 0 ≤ β)
    (h : Mark783.HitSmall d β) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    (hs : ∀ l, Law β ρ (S l)) (hg : ∀ l, TestBound (g l))
    (hp : ∀ l, Prob (D l)) (hb : Tendsto b atTop (𝓝 0)) (hD : ∀ l e, D l e ≤ b l)
    (hδ : Tendsto δ atTop (𝓝 0)) (hi : ∀ l, Shift ρ (S l) (g l) (D l) (δ l))
    (hf : bl f) (n : ℕ) :
    Tendsto (fun l => signal ρ (S l) (g l) f - weigh ρ (S l) (g l) (walk (flat d l) n f))
      atTop (𝓝 0) := by
  have ha := (hδ.const_mul (n:ℝ)).add (diff_zero hd hβ h sp hp hb hD n hf).sqrt
  simp only [Real.sqrt_zero,mul_zero,add_zero] at ha
  apply squeeze_zero_norm (fun l => ?_) ha
  rw [Real.norm_eq_abs]
  refine (abs_sub_le _ (weigh ρ (S l) (g l) (walk (D l) n f)) _).trans
    (add_le_add (iterate_shift (hi l) (hp l) hf n) ?_)
  exact weigh_diff hβ (hs l) (hg l)
    (walk_le (hp l) hf.1 n) (walk_le (flat_prob hd l) hf.1 n)

lemma blend_limit (hd : 3 ≤ d) (hβ : 0 ≤ β)
    (h : Mark783.HitSmall d β) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    (hs : ∀ l, Law β ρ (S l)) (hg : ∀ l, TestBound (g l))
    (hp : ∀ l, Prob (D l)) (hb : Tendsto b atTop (𝓝 0)) (hD : ∀ l e, D l e ≤ b l)
    (hδ : Tendsto δ atTop (𝓝 0)) (hi : ∀ l, Shift ρ (S l) (g l) (D l) (δ l))
    (hf : bl f) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun l => signal ρ (S l) (g l) f -
      ∑' n : ℕ, po T n * weigh ρ (S l) (g l) (walk (flat d l) n f))
      atTop (𝓝 0) := by
  let A (l) := signal ρ (S l) (g l) f
  let B (l n) := weigh ρ (S l) (g l) (walk (flat d l) n f)
  let F (l n) := po T n * (A l - B l n)
  have bv (l n) : |B l n| ≤ 1 := weigh_le (hg l) (walk_le (flat_prob hd l) hf.1 n)
  have hf1 (n) : Tendsto (fun l => F l n) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using
      (walk_limit hd hβ h sp hs hg hp hb hD hδ hi hf n).const_mul (po T n)
  have hb1 (l n) : ‖F l n‖ ≤ po T n * 2 := by
    rw [Real.norm_eq_abs]
    unfold F
    rw [abs_mul,abs_of_nonneg (po_nonneg hT n)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      ((add_le_add (signal_bound hg hf l) (bv l n)).trans (by norm_num))) (po_nonneg hT n)
  have hlim := tendsto_tsum_of_dominated_convergence (f:=F) (g:=fun _ => (0:ℝ))
    ((po_summable T).mul_right 2) hf1 (Eventually.of_forall hb1)
  rw [tsum_zero] at hlim
  apply hlim.congr
  intro l
  change (∑' n, po T n * (A l - B l n)) = A l - ∑' n, po T n * B l n
  simp only [mul_sub]
  rw [((po_summable T).mul_right _).tsum_sub (po_bounded T hT (B l) (bv l)),
    tsum_mul_right,po_sum,one_mul]

end
end Hide801
