import Mathlib
import Conjectures.TriangleLogSaving.Br01.Z17Tone
import Conjectures.TriangleLogSaving.Br01.Z12Grid

section PartSpan
noncomputable section
namespace Osc
open MeasureTheory Real Filter

def fade (x : ℝ) := (1+x^2)⁻¹
def slow (x : ℝ) := (1+|x|)⁻¹
def ladder (R a : ℝ) := (R⁻¹+|a|)⁻¹
def lg (R : ℝ) := 1+Real.log (1+R)

lemma fade_pos (x : ℝ) : 0 < fade x := by unfold fade;positivity
lemma slow_pos (x : ℝ) : 0 < slow x := by unfold slow;positivity
lemma fade_le (x : ℝ) : fade x ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
lemma slow_le (x : ℝ) : slow x ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg x])
lemma fade_ct : Continuous fade := by unfold fade;fun_prop (disch := intros; positivity)
lemma slow_ct : Continuous slow := by unfold slow;fun_prop (disch := intros; positivity)

variable {R x y : ℝ}
lemma ladder_ct (h : 0 < R) : Continuous (ladder R) := by
  unfold ladder;fun_prop (disch := intros; positivity)
lemma ladder_pos (hr : 0 < R) (a : ℝ) : 0 < ladder R a := by unfold ladder;positivity
lemma ladder_le (hr : 0 < R) (a : ℝ) : ladder R a ≤ R := by
  unfold ladder
  rw [inv_le_iff_one_le_mul₀ (by positivity),mul_add,mul_inv_cancel₀ hr.ne']
  exact le_add_of_nonneg_right (by positivity)
lemma lg_one (hr : 0 ≤ R) : 1 ≤ lg R := le_add_of_nonneg_right
    (log_nonneg (by linarith))

lemma fade_width (h : x ≤ y) (a b : ℝ) :
    ((∫ t in Set.Icc x y, fade (a*t+b)) ≤ y-x) ∧
    (|a| * (∫ t in Set.Icc x y, fade (a*t+b)) ≤ 4) := by
  have hi : IntegrableOn (fun t => fade (a*t+b)) (Set.Icc x y) :=
    (fade_ct.comp (by fun_prop)).integrableOn_Icc
  constructor
  · refine (setIntegral_mono_on hi (integrable_const (1:ℝ)) measurableSet_Icc (fun _ _ => fade_le _)).trans_eq ?_
    simp [Real.volume_real_Icc_of_le h]
  have hn : 0 ≤ (∫ t in Set.Icc x y, fade (a*t+b)) :=
    integral_nonneg (fun _ => (fade_pos _).le)
  rw [← abs_of_nonneg hn,← abs_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
    ← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_add]
  unfold fade
  rw [integral_inv_one_add_sq]
  rw [abs_le]
  have ha := arctan_lt_pi_div_two (a*y+b)
  have hb := neg_pi_div_two_lt_arctan (a*y+b)
  have hc := arctan_lt_pi_div_two (a*x+b)
  have hd := neg_pi_div_two_lt_arctan (a*x+b)
  constructor <;> linarith [pi_lt_four]

lemma fade_time (hr : 0 < R) (a b : ℝ) :
    (∫ t in Set.Icc 0 R, fade (a*t+b)) ≤ 5 * ladder R a := by
  obtain ⟨h,h'⟩ := fade_width hr.le a b
  rw [sub_zero] at h
  rw [ladder,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_add]
  have hx := mul_le_mul_of_nonneg_right h (inv_pos.mpr hr).le
  rw [mul_inv_cancel₀ hr.ne'] at hx
  linarith

lemma fade_space (j a b : ℝ) :
    (∫ t in Set.Icc (j-4) (j+4), fade (a*t+b)) ≤ 12 * slow a := by
  obtain ⟨h,h'⟩ := fade_width (show j-4 ≤ j+4 by linarith) a b
  rw [slow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_add]
  linarith
end Osc
end
end PartSpan

section PartSArea
noncomputable section
namespace Osc
open MeasureTheory Filter Complex

lemma strip_shape (j : ℝ) {l : ℝ} (hl : 2 ≤ l) :
    tile j 4 ∩ band l = measurableEquivRealProd ⁻¹'
      (Set.Icc (j-4) (j+4) ×ˢ Set.Icc (-2/l) (2/l)) := by
  have hp : 0 < l := by linarith
  ext1 z
  change (|z.re-j| ≤ 4 ∧ |z.im| ≤ 4) ∧ |l*z.im| ≤ 2 ↔
    (j-4 ≤ z.re ∧ z.re ≤ j+4) ∧ (-2/l ≤ z.im ∧ z.im ≤ 2/l)
  simp only [abs_le,div_le_iff₀ hp,le_div_iff₀ hp]
  constructor
  · intro h
    refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  intro h
  have he : -4 ≤ z.im ∧ z.im ≤ 4 := by
    constructor <;> apply (mul_le_mul_iff_right₀ hp).mp <;> linarith
  exact ⟨⟨⟨by linarith,by linarith⟩,he⟩,⟨by linarith,by linarith⟩⟩

lemma strip_fade (j : ℝ) {l : ℝ} (hl : 2 ≤ l) (a b c : ℝ) :
    (∫ z in tile j 4 ∩ band l, fade (a*z.re+(b*z.im+c))) ≤ 48/l * slow a := by
  let f (u : ℝ × ℝ) := fade (a*u.1+(b*u.2+c))
  let J := Set.Icc (j-4) (j+4)
  let Y := Set.Icc (-2/l) (2/l)
  have hi : Integrable f ((volume.restrict J).prod (volume.restrict Y)) := by
    rw [Measure.prod_restrict]
    exact (fade_ct.comp (by fun_prop)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [strip_shape j hl]
  have he := volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    measurableEquivRealProd.measurableEmbedding f (J ×ˢ Y)
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ hi] at he
  apply he.trans_le
  apply (integral_mono hi.integral_prod_right (integrable_const (12*slow a))
    (fun t => fade_space j a (b*t+c))).trans_eq
  have hp : 0 < l := by linarith
  dsimp only [Y]
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le
    (div_le_div_of_nonneg_right (by norm_num : (-2:ℝ) ≤ 2) hp.le)]
  ring
end Osc
end
end PartSArea

section PartLadder
noncomputable section
namespace Osc
open MeasureTheory Real Filter
variable {R : ℝ}

lemma slow_time_point (hr : 0 < R) (a : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 R) :
    slow (a*t) ≤ (1+ladder R a) * (1+t)⁻¹ := by
  obtain ⟨hp,hb⟩ := ht
  rw [slow,abs_mul,abs_of_nonneg hp,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity),mul_add,mul_one]
  apply add_le_add (le_add_of_nonneg_right (by positivity))
  rw [ladder,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_add,mul_comm t]
  linarith [mul_le_mul_of_nonneg_left hb (inv_pos.mpr hr).le,inv_mul_cancel₀ hr.ne']

lemma log_span {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ t : ℝ in 0..b, (a+t)⁻¹) = log ((a+b)/a) := by
  rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => t⁻¹),add_zero,
    integral_inv_of_pos ha (by positivity)]

lemma slow_time (hr : 0 < R) (a : ℝ) :
    (∫ t in Set.Icc 0 R, slow (a*t)) ≤ (1+ladder R a) * lg R := by
  have hi : IntegrableOn (fun t : ℝ => (1+t)⁻¹) (Set.Icc 0 R) :=
    ((continuousOn_const.add continuousOn_id).inv₀ (fun t ht => by change (1:ℝ)+t ≠ 0;linarith [ht.1])).integrableOn_compact isCompact_Icc
  have hj : IntegrableOn (fun t => slow (a*t)) (Set.Icc 0 R) :=
    (slow_ct.comp (by fun_prop)).integrableOn_Icc
  apply (setIntegral_mono_on hj (hi.const_mul _) measurableSet_Icc (fun _ ht => slow_time_point hr a ht)).trans
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr.le,
    log_span zero_lt_one hr.le,div_one]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (by have := ladder_pos hr a;positivity)

lemma ladder_half (hr : 0 < R) : (∫ t in (0:ℝ)..1, ladder R t) = log (1+R) := by
  have he : ∀ t ∈ Set.uIcc (0:ℝ) 1, ladder R t = (R⁻¹+t)⁻¹ := by
    rw [Set.uIcc_of_le zero_le_one];intro t ht;rw [ladder,abs_of_nonneg ht.1]
  rw [intervalIntegral.integral_congr he,log_span (inv_pos.mpr hr) zero_le_one,div_inv_eq_mul, add_mul,inv_mul_cancel₀ hr.ne',one_mul]

lemma ladder_span (hr : 0 < R) :
    (∫ a in Set.Icc (-1:ℝ) 1, ladder R a) = 2*log (1+R) := by
  have he := intervalIntegral.integral_comp_neg (ladder R) (a := 0) (b := 1)
  simp only [neg_zero,show ∀ t, ladder R (-t) = ladder R t from fun t => by simp [ladder]] at he
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals ((ladder_ct hr).intervalIntegrable (-1) 0)
      ((ladder_ct hr).intervalIntegrable 0 1),← he,ladder_half hr,two_mul]
end Osc
end
end PartLadder

section PartGWeight
noncomputable section
namespace Osc
open Real ProbabilityTheory MeasureTheory Filter
variable {R : ℝ}

lemma gau_density (x : ℝ) : gaussianPDFReal 0 2 x ≤ 1 := by
  rw [gaussianPDFReal]
  apply (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans
  apply inv_le_one_of_one_le₀
  apply Real.le_sqrt_of_sq_le
  push_cast
  linarith [pi_gt_three]

def bar (R : ℝ) := (Set.Icc (-1:ℝ) 1).indicator (ladder R)

lemma bar_gau (hr : 0 < R) :
    (∫ t, bar R t ∂gau) ≤ 2 * lg R := by
  let g := bar R
  have hn (t) : 0 ≤ g t := Set.indicator_nonneg (fun a _ => (ladder_pos hr a).le) t
  have hi : Integrable g := ((ladder_ct hr).integrableOn_Icc (a := -1) (b := 1)).integrable_indicator
    measurableSet_Icc
  rw [gau,integral_gaussianReal_eq_integral_smul (by norm_num)]
  have he : (∫ t, g t) = 2*log (1+R) := by
    unfold g bar
    rw [integral_indicator measurableSet_Icc,ladder_span hr]
  apply (integral_mono_of_nonneg _ hi _).trans (he.trans_le (by unfold lg;linarith))
  · exact Eventually.of_forall fun t => mul_nonneg (gaussianPDFReal_nonneg _ _ t) (hn t)
  exact Eventually.of_forall fun t => mul_le_of_le_one_left (hn t) (gau_density _)

lemma bar_int (hr : 0 < R) : Integrable (bar R) gau := by
  apply Integrable.indicator _ measurableSet_Icc
  apply Integrable.of_bound (ladder_ct hr).aestronglyMeasurable R
  exact Eventually.of_forall fun a => by
    rw [Real.norm_eq_abs,abs_of_pos (ladder_pos hr a)];exact ladder_le hr a

def growth (n : ℕ) (u : ℝ × ℝ) := (1+‖u‖)^n
def growth1 (n : ℕ) (t : ℝ) := (2+|t|)^n

lemma growth_ct (n : ℕ) : Continuous (growth n) := by unfold growth;fun_prop
lemma growth_one (n : ℕ) (u : ℝ × ℝ) : 1 ≤ growth n u :=
  one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
lemma growth_pos (n : ℕ) (u : ℝ × ℝ) : 0 < growth n u :=
  zero_lt_one.trans_le (growth_one n u)

lemma norm_mom {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] (B : ℝ) (hB : 0 ≤ B)
    (p : ℕ) (hi : Integrable (fun x => ‖x‖^p) μ) :
    Integrable (fun x => (B+‖x‖)^p) μ := by
  by_cases hp : p = 0
  · simp [hp]
  have hh : MemLp id p μ := by
    apply (integrable_norm_rpow_iff (f := id) (by fun_prop) (by exact_mod_cast hp) (by simp)).mp
    simpa using hi
  have hm : MemLp (fun x => B+‖x‖) p μ := (memLp_const B).add hh.norm
  simpa only [Real.norm_eq_abs,abs_of_nonneg (add_nonneg hB (norm_nonneg _))] using
    hm.integrable_norm_pow hp

lemma growth_int (n : ℕ) : Integrable (growth n) gau2 :=
  norm_mom 1 zero_le_one n (gau2_mom n)
lemma growth1_int (n : ℕ) : Integrable (growth1 n) gau :=
  norm_mom 2 (by norm_num) n (gau_mom n)
end Osc
end
end PartGWeight

section PartLogCost
noncomputable section
namespace Osc
open MeasureTheory Filter
variable {R : ℝ}

def bill (n : ℕ) := 1+2*(∫ u, growth n u ∂gau2)+2*(∫ t, growth1 n t ∂gau)
def pay (n : ℕ) (R : ℝ) (u : ℝ × ℝ) := growth n u * (1+ladder R u.1)

lemma growth_nn (n : ℕ) : 0 ≤ ∫ u, growth n u ∂gau2 :=
  integral_nonneg (fun _ => (growth_pos _ _).le)
lemma growth1_nn (n : ℕ) : 0 ≤ ∫ t, growth1 n t ∂gau :=
  integral_nonneg (fun _ => by unfold growth1;positivity)
lemma bill_le (n : ℕ) : (∫ u, growth n u ∂gau2) ≤ bill n ∧ 1 ≤ bill n := by
  unfold bill;constructor <;> linarith [growth_nn n,growth1_nn n]

lemma pay_pos (n : ℕ) (hr : 0 < R) (u : ℝ × ℝ) : 0 < pay n R u :=
  mul_pos (growth_pos _ _) (add_pos zero_lt_one (ladder_pos hr _))

lemma pay_le (n : ℕ) (hr : 0 < R) (u : ℝ × ℝ) :
    pay n R u ≤ 2*growth n u + bar R u.1 * growth1 n u.2 := by
  by_cases ha : u.1 ∈ Set.Icc (-1:ℝ) 1
  · have hx : ‖u‖ ≤ 1+|u.2| := max_le ((abs_le.mpr ha).trans (by simp)) (by simp)
    have he : growth n u ≤ growth1 n u.2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [pay,bar,Set.indicator_of_mem ha,mul_add,mul_one,mul_comm (growth n u)]
    exact add_le_add (by linarith [growth_pos n u]) (mul_le_mul_of_nonneg_left he (ladder_pos hr _).le)
  have hp : 1 < |u.1| := not_le.mp (fun h => ha (abs_le.mp h))
  have hl : ladder R u.1 ≤ 1 := inv_le_one_of_one_le₀
    (hp.le.trans (le_add_of_nonneg_left (by positivity)))
  rw [pay,bar,Set.indicator_of_notMem ha,zero_mul,add_zero,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith) (growth_pos n u).le

lemma pay_int (n : ℕ) (hr : 0 < R) : Integrable (pay n R) gau2 := by
  have hi := ((growth_int n).const_mul 2).add ((bar_int hr).mul_prod (growth1_int n))
  exact hi.mono' ((growth_ct n).mul (continuous_const.add
    ((ladder_ct hr).comp continuous_fst))).aestronglyMeasurable
    (Eventually.of_forall fun u => by
      change ‖pay n R u‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_pos (pay_pos n hr u)]
      exact pay_le n hr u)

lemma pay_bill (n : ℕ) (hr : 0 < R) : (∫ u, pay n R u ∂gau2) ≤ bill n * lg R := by
  apply (integral_mono (pay_int n hr)
    (((growth_int n).const_mul 2).add ((bar_int hr).mul_prod (growth1_int n))) (pay_le n hr)).trans
  rw [integral_add' ((growth_int n).const_mul 2) ((bar_int hr).mul_prod (growth1_int n)),
    integral_const_mul,gau2,integral_prod_mul (bar R) (growth1 n)]
  change 2*(∫ a, growth n a ∂gau2) + _ ≤ _
  unfold bill
  nlinarith [bar_gau hr,lg_one hr.le,growth_nn n,growth1_nn n,
    mul_le_mul_of_nonneg_right (bar_gau hr) (growth1_nn n)]
end Osc
end
end PartLogCost
