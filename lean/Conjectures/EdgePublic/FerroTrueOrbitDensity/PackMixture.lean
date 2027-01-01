import Conjectures.EdgePublic.FerroTrueOrbitDensity.PackEnergy

noncomputable section
namespace FTOD.Pack
open Matrix NormedSpace Finset
open scoped Classical Matrix.Norms.L2Operator

structure Draw (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nn : ∀ i, 0 ≤ w i
  prob : ∑ i, w i = 1

variable {Ω n : Type*} [Fintype Ω] [Fintype n] [DecidableEq n]

structure Budget (μ : Draw Ω) (D : Ω → Mat n) (Q : Mat n) (ρ u : ℝ) : Prop where
  unif : ∀ i, ‖D i‖ ≤ 1
  loss : (∑ i, μ.w i * ‖D i‖^2) ≤ ρ
  mean : ‖(∑ i, μ.w i • D i) - Q‖ ≤ ρ
  small : ‖Q‖ ≤ u

def rate (ρ u : ℝ) := 8 * (15*ρ+48*u^2)

omit [DecidableEq n] in
theorem deriv_sub (X Y D E : Mat n) :
    deriv X Y (D-E) = deriv X Y D - deriv X Y E := by
  simp only [deriv,ev,Matrix.mul_sub,Matrix.sub_mul,trace_sub]
  ring

omit [DecidableEq n] in
theorem deriv_sum (μ : Draw Ω) (X Y : Mat n) (D : Ω → Mat n) :
    deriv X Y (∑ i, μ.w i • D i) = ∑ i, μ.w i * deriv X Y (D i) := by
  simp only [deriv,ev,Matrix.mul_smul,Matrix.smul_mul,
    trace_sum,trace_smul,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem average_error (μ : Draw Ω) (D : Ω → Mat n) (Q X Y : Mat n)
    {ρ u : ℝ} (h : Budget μ D Q ρ u) :
    |(∑ i, μ.w i * pair (1+D i) X Y) - energy X * energy Y - deriv X Y Q| ≤
      15*ρ * (energy X * energy Y) := by
  have hn := mul_nonneg (energy_nn X) (energy_nn Y)
  have he :
      |∑ i, μ.w i * (pair (1+D i) X Y - energy X * energy Y - deriv X Y (D i))| ≤
      11*ρ * (energy X * energy Y) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, μ.w i * (11 * ‖D i‖^2 * (energy X * energy Y)) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul,abs_of_nonneg (μ.nn i)]
        exact mul_le_mul_of_nonneg_left (pair_expansion X Y (D i) (h.unif i)) (μ.nn i)
      _ = 11 * (∑ i, μ.w i * ‖D i‖^2) * (energy X * energy Y) := by
        simp only [Finset.mul_sum,Finset.sum_mul]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.loss (by norm_num)) hn
  have hb := (deriv_le X Y ((∑ i, μ.w i • D i) - Q)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.mean (by norm_num)) hn)
  rw [deriv_sub,deriv_sum] at hb
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,μ.prob,one_mul] at he
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp he).1,(abs_le.mp hb).1],
    by linarith only [(abs_le.mp he).2,(abs_le.mp hb).2]⟩

theorem exp_increment (Q : Mat n) {u : ℝ} (hu : u ≤ 1/12) (hq : ‖Q‖ ≤ u) :
    ‖exp Q - 1 - Q‖ ≤ u^2 ∧ ‖exp Q - 1‖ ≤ 2*u := by
  have h := (exp_second Q (by linarith)).trans (pow_le_pow_left₀ (norm_nonneg _) hq 2)
  have hh := norm_add_le (exp Q - 1 - Q) Q
  rw [sub_add_cancel] at hh
  exact ⟨h,by nlinarith [norm_nonneg Q]⟩

theorem ideal_error (X Y Q : Mat n) {u : ℝ}
    (hu : u ≤ 1/12) (hq : ‖Q‖ ≤ u) :
    |pair (exp Q) X Y - energy X * energy Y - deriv X Y Q| ≤
      48*u^2 * (energy X * energy Y) := by
  obtain ⟨he,hi⟩ := exp_increment Q hu hq
  have hn := mul_nonneg (energy_nn X) (energy_nn Y)
  have hb := (deriv_le X Y (exp Q - 1 - Q)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hn)
  rw [deriv_sub] at hb
  have hh := (pair_expansion X Y (exp Q - 1) (by linarith)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hi 2) (by norm_num)) hn)
  rw [add_sub_cancel] at hh
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hh).1,(abs_le.mp hb).1],
    by linarith only [(abs_le.mp hh).2,(abs_le.mp hb).2]⟩

theorem energy_floor (X Q : Mat n) {u : ℝ} (hu : u ≤ 1/12) (hq : ‖Q‖ ≤ u) :
    energy X ≤ 2 * energy (exp Q * X) := by
  have hi := (exp_increment Q hu hq).2
  have hh := (energy_variation X (exp Q - 1) (by linarith)).trans
    (mul_le_mul_of_nonneg_right (show 3 * ‖exp Q - 1‖ ≤ 1/2 by linarith) (energy_nn _))
  rw [add_sub_cancel] at hh
  linarith only [(abs_le.mp hh).1]

theorem pair_error (μ : Draw Ω) (D : Ω → Mat n) (Q X Y : Mat n)
    {ρ u : ℝ} (h : Budget μ D Q ρ u) (hu : u ≤ 1/12) :
    |(∑ i, μ.w i * pair (1+D i) X Y) - pair (exp Q) X Y| ≤
      rate ρ u / 2 * pair (exp Q) X Y := by
  have h1 := average_error μ D Q X Y h
  have h2 := ideal_error X Y Q hu h.small
  have hf := mul_le_mul (energy_floor X Q hu h.small) (energy_floor Y Q hu h.small)
    (energy_nn Y) (mul_nonneg (by norm_num) (energy_nn _))
  have hr := (norm_nonneg _).trans h.mean
  have hh := mul_le_mul_of_nonneg_left hf (show 0 ≤ 15*ρ+48*u^2 by positivity)
  change (15*ρ+48*u^2)*(energy X*energy Y) ≤ _ at hh
  rw [show 2 * energy (exp Q*X) * (2 * energy (exp Q*Y)) = 4*pair (exp Q) X Y by
    unfold pair; ring] at hh
  unfold rate
  exact abs_le.mpr ⟨by linarith only [hh,(abs_le.mp h1).1,(abs_le.mp h2).2],
    by linarith only [hh,(abs_le.mp h1).2,(abs_le.mp h2).1]⟩

lemma relative_exp {x y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : |x-y| ≤ r/2*y) :
    Real.exp (-r)*y ≤ x ∧ x ≤ Real.exp r*y := by
  have ht : Real.exp (-r) ≤ 1-r/2 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp r)
      (show 0 ≤ 1-r/2 by linarith)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ht hy,(abs_le.mp he).1]
  · have hu : 1+r/2 ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    linarith only [mul_le_mul_of_nonneg_right hu hy,(abs_le.mp he).2]

theorem shared_draw (μ : Draw Ω) (D : Ω → Mat n) (Q X Y : Mat n)
    {ρ u : ℝ} (h : Budget μ D Q ρ u) (hu : u ≤ 1/12) (hr : rate ρ u ≤ 1) :
    Real.exp (-rate ρ u) * pair (exp Q) X Y ≤ (∑ i, μ.w i * pair (1+D i) X Y) ∧
    (∑ i, μ.w i * pair (1+D i) X Y) ≤ Real.exp (rate ρ u) * pair (exp Q) X Y := by
  have hn := (norm_nonneg _).trans h.mean
  exact relative_exp (pair_nn _ _ _) (by unfold rate; positivity) hr
    (pair_error μ D Q X Y h hu)

end FTOD.Pack
