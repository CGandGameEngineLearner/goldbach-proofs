import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Kernel
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Green

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Real
open Finset

variable {n : ℕ} {a L : ℝ}

def mass (a : ℝ) := (1-exp (-2*a))/(2*a)
def field (a : ℝ) (x : Fin n → Y) (I : Finset (Fin n)) (w : Y) :=
  ∑ i ∈ I, g a (dot w (x i))
def row (a : ℝ) (x : Fin n → Y) (i : Fin n) := field (a/4) x univ (x i)
def kept (a L : ℝ) (x : Fin n → Y) := univ.filter fun i => row a x i ≤ L
def lost (a L : ℝ) (x : Fin n → Y) := univ.filter fun i => L < row a x i

lemma split_card (a L : ℝ) (x : Fin n → Y) :
    (kept a L x).card + (lost a L x).card = n := by
  simp only [kept,lost, ← not_le,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

lemma mass_nonneg (ha : 0 < a) : 0 ≤ mass a :=
  div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) (by positivity)

lemma mass_le (ha : 0 < a) : mass a ≤ 1/(2*a) :=
  div_le_div_of_nonneg_right (by linarith [exp_pos (-2*a)]) (by positivity)

lemma field_cont (a : ℝ) (x : Fin n → Y) (I : Finset (Fin n)) :
    Continuous (field a x I) := by
  unfold field
  exact continuous_finsetSum _ fun i _ => (g_cont a).comp (by unfold dot; fun_prop)

lemma field_nonneg (a : ℝ) (x : Fin n → Y) (I : Finset (Fin n)) (w : Y) :
    0 ≤ field a x I w := sum_nonneg fun _ _ => (g_pos _ _).le

lemma field_le (a : ℝ) (x : Fin n → Y) (I : Finset (Fin n)) (w : Y) :
    field a x I w ≤ field a x univ w :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (g_pos _ _).le

lemma field_mass (ha : 0 < a) (x : Fin n → Y) (I : Finset (Fin n)) :
    (∫ w, field a x I w ∂μ) = I.card * mass a := by
  unfold field
  simp_rw [dot_comm _ (x _)]
  have h (i : Fin n) : Integrable (fun w => g a (dot (x i) w)) μ :=
    ci ((g_cont a).comp (dot_cont (x i)))
  rw [integral_finsetSum I fun i _ => h i]
  simp only [g_mass ha, sum_const, nsmul_eq_mul,mass]

lemma kept_bound (ha : 0 < a) (hL : 0 < L) (x : Fin n → Y) (w : Y) :
    field a x (kept a L x) w ≤ L := by
  by_cases h : (kept a L x).Nonempty
  · obtain ⟨i,hi,hmin⟩ := exists_min_image _ (fun i => dist w (x i)) h
    refine le_trans ?_ (mem_filter.mp hi).2
    apply le_trans _ (field_le (a/4) x (kept a L x) (x i))
    apply sum_le_sum
    intro j hj
    have hdist : dist (x i) (x j) ≤ 2 * dist w (x j) := by
      linarith [dist_triangle_left (x i) (x j) w, hmin j hj, dist_comm (x i) w, dist_comm (x j) w]
    rw [g,g,exp_le_exp,dot_dist,dot_dist]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hdist 2) ha.le]
  rw [Finset.not_nonempty_iff_eq_empty.mp h]
  simpa [field] using hL.le

private lemma compare_gauss (ha : 0 < a) (u w z : Y) :
    g (a/4) (dot w u) * g (a/4) (dot u z) ≤ g (a/8) (dot w z) := by
  rw [g,g,g,← exp_add,exp_le_exp,dot_dist,dot_dist,dot_dist]
  have h : dist w z ^ 2 ≤ 2*(dist w u ^ 2 + dist u z ^ 2) := by
    nlinarith [sq_nonneg (dist w u - dist u z),
      pow_le_pow_left₀ dist_nonneg (dist_triangle w u z) 2]
  linarith only [mul_le_mul_of_nonneg_left h ha.le]

lemma lost_point (ha : 0 < a) (x : Fin n → Y) (w : Y) (L : ℝ) :
    let R := field (3*a/8) x (lost a L x) w
    let S := field (a/8) x univ w
    R ≤ S ∧ L * R ≤ S ^ 2 := by
  dsimp only
  constructor
  · refine le_trans ?_ (field_le (a/8) x (lost a L x) w)
    apply sum_le_sum
    intro i _
    rw [g,g,exp_le_exp]
    linarith [mul_nonneg ha.le (sub_nonneg.mpr (dot_range w (x i)).2)]
  rw [sq]
  apply le_trans _ (mul_le_mul_of_nonneg_left (field_le (a/8) x (lost a L x) w)
    (field_nonneg _ _ _ _))
  unfold field
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have h₁ := (mem_filter.mp hi).2.le
  have h₂ : g (a/4) (dot w (x i)) * row a x i ≤ field (a/8) x univ w := by
    unfold row field
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ => compare_gauss ha _ _ _
  have e : g (3*a/8) (dot w (x i)) =
      g (a/4) (dot w (x i)) * g (a/8) (dot w (x i)) := by
    rw [g,g,g,← exp_add]
    congr 1
    ring
  rw [e,← mul_assoc,mul_comm L]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h₁ (g_pos _ _).le).trans h₂) (g_pos _ _).le

lemma lost_scalar {R S T : ℝ} (hL : 0 < L) (h : R ≤ S) (h' : L*R ≤ S^2)
    (hs : 0 ≤ S) : R ≤ T^2/L + 2*|S-T| := by
  have hd := le_abs_self (S-T)
  rcases le_total S L with h₁|h₁
  · rw [← sub_le_iff_le_add,le_div_iff₀ hL]
    nlinarith only [h',mul_le_mul_of_nonneg_left hd hs,
      mul_le_mul_of_nonneg_right h₁ (abs_nonneg (S-T)),sq_nonneg (S-T)]
  rw [← sub_le_iff_le_add,le_div_iff₀ hL]
  nlinarith only [mul_le_mul_of_nonneg_left h hL.le, mul_le_mul_of_nonneg_left hd hL.le,
    mul_le_mul_of_nonneg_left h₁ hL.le, sq_nonneg (T-L)]

lemma kept_scalar {R S T : ℝ} (h : R ≤ S) (hr : 0 ≤ R) (hb : R ≤ L) :
    R^2 ≤ T^2 + 2*L*|S-T| := by
  nlinarith only [sq_nonneg (R-T),mul_le_mul_of_nonneg_left
    (le_trans (sub_le_sub_right h T) (le_abs_self (S-T))) hr,
    mul_le_mul_of_nonneg_right hb (abs_nonneg (S-T))]

end GLim.Heat
end
