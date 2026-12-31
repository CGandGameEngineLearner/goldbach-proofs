import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroFee32
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Increment31

noncomputable section
namespace FlipHarm.Conductor.ZeroSquare
open Finset MeasureTheory
open FlipHarm.Walsh FlipHarm.Walsh.ClipSteps
open Conjectures.Bsd.SeedTests.Window hiding weight

variable {M n : ℕ} {R : ℕ → ℝ} {c : ℝ → ℕ → ℂ} {B : ℝ → ℝ}

structure Band (M : ℕ) (c : ℝ → ℕ → ℂ) (B : ℝ → ℝ) : Prop where
  cont : ∀ j < M, Continuous (fun t => c t j)
  pos : ∀ t, 0 < B t
  bound : ∀ t j, j < M → ‖c t j‖ ≤ B t
  int : Integrable (fun t => weight t * B t ^ 2)

def signal (M : ℕ) (R : ℕ → ℝ) (c : ℝ → ℕ → ℂ)
    (A : Finset (Fin n)) (w : Space n) (t : ℝ) :=
  weight t * ‖response M R (c t) A w‖^2

private def amp (A : Finset (Fin n)) (r : ℝ) :=
  ∑ x : Cube n, |chi A x| * |r|

private lemma factor_bound (A : Finset (Fin n)) (r : ℝ) (w : Space n) :
    |FlipHarm.Walsh.factor (clip r) A w| ≤ amp A r := by
  unfold FlipHarm.Walsh.factor amp
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (clip_le_left r _) (abs_nonneg _)

private def scale (M : ℕ) (R : ℕ → ℝ) (A : Finset (Fin n)) :=
  ∑ j ∈ range M, (amp A (R (j+1)) + amp A (R j))

lemma signal_cont (h : Band M c B) (R : ℕ → ℝ) (A : Finset (Fin n)) :
    Continuous (fun p : Space n × ℝ => signal M R c A p.1 p.2) := by
  have hw : Continuous weight := by
    unfold weight
    exact continuous_const.add ((continuous_const.add continuous_id.abs).log
      fun x => ne_of_gt (by change 0 < 2 + |x|;positivity))
  unfold signal
  apply Continuous.mul (hw.comp continuous_snd)
  apply Continuous.pow
  apply Continuous.norm
  unfold response
  apply continuous_finsetSum
  intro j hj
  refine ((h.cont j (mem_range.mp hj)).comp continuous_snd).mul ?_
  unfold FlipHarm.Walsh.factor eval clip
  fun_prop

private lemma signal_bound (h : Band M c B) (R : ℕ → ℝ)
    (A : Finset (Fin n)) (w : Space n) (t : ℝ) :
    ‖signal M R c A w t‖ ≤ scale M R A ^ 2 * (weight t * B t ^ 2) := by
  have hw := (show (0:ℝ) ≤ 1 by norm_num).trans (weight_one t)
  have he : ‖response M R (c t) A w‖ ≤ B t * scale M R A := by
    unfold response scale
    rw [mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j hj
    rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (h.bound t j (mem_range.mp hj))
      ((abs_sub _ _).trans (add_le_add (factor_bound A _ w) (factor_bound A _ w)))
      (abs_nonneg _) (h.pos t).le
  unfold signal
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) hw).trans_eq
    (by ring)

theorem signal_prod (h : Band M c B) (R : ℕ → ℝ) (A : Finset (Fin n)) :
    Integrable (Function.uncurry (signal M R c A)) ((gaussian n).prod volume) := by
  have hc : Integrable (fun _ : Space n => scale M R A ^ 2) (gaussian n) :=
    integrable_const _
  exact (hc.mul_prod h.int).mono' (signal_cont h R A).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => signal_bound h R A p.1 p.2)

lemma signal_at (h : Band M c B) (R : ℕ → ℝ) (A : Finset (Fin n)) (w : Space n) :
    Integrable (signal M R c A w) :=
  (h.int.const_mul _).mono' ((signal_cont h R A).comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => signal_bound h R A w t)

theorem signal_mean (h : Band M c B) (R : ℕ → ℝ) (A : Finset (Fin n)) :
    Integrable (fun w => ∫ t, signal M R c A w t) (gaussian n) :=
  (signal_prod h R A).integral_prod_left

def mean (M : ℕ) (R : ℕ → ℝ) (c : ℝ → ℕ → ℂ) (A : Finset (Fin n)) :=
  (∫ w, ∫ t, signal M R c A w t ∂volume ∂gaussian n) / (Fintype.card (Cube n):ℝ)^2

theorem response_fee (h : Band M c B) (hr : Monotone R) (h₀ : 0 ≤ R 0) (hn : 0 < n) :
    (∑ A : Finset (Fin n), (A.card:ℝ) * mean M R c A) ≤
      2 * ∫ t, weight t * B t ^ 2 := by
  let D := (Fintype.card (Cube n):ℝ)^2
  let q (A : Finset (Fin n)) (t : ℝ) :=
    (A.card:ℝ) * ((∫ w, signal M R c A w t ∂gaussian n) / D)
  have iq (A : Finset (Fin n)) : Integrable (q A) :=
    ((signal_prod h R A).integral_prod_right.div_const D).const_mul _
  have eq (A : Finset (Fin n)) : (A.card:ℝ) * mean M R c A = ∫ t, q A t := by
    unfold q mean D
    rw [integral_const_mul,integral_div,integral_integral_swap (signal_prod h R A)]
  simp_rw [eq]
  rw [← integral_finsetSum _ (fun A _ => iq A), ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ (fun A _ => iq A)) (h.int.const_mul _)
  intro t
  have p := response_cost M R (c t) (h.pos t) hr h₀ (h.bound t) hn
  have hw := (show (0:ℝ) ≤ 1 by norm_num).trans (weight_one t)
  apply le_trans _ ((mul_le_mul_of_nonneg_left p hw).trans_eq (by ring :
    weight t * (B t ^ 2 * 2) = 2 * (weight t * B t ^ 2)))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun A _ => by
    unfold q signal D
    rw [integral_const_mul]
    ring)

end FlipHarm.Conductor.ZeroSquare
end
