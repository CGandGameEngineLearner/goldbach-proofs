import Conjectures.TriangleLogSaving.Br01.Z17Tone
import Conjectures.TriangleLogSaving.Br01.Z18Span
import Conjectures.TriangleLogSaving.Br01.Z08Wave

section PartRayTime
noncomputable section
namespace Osc
open MeasureTheory Filter
variable {j R B : ℝ} {g : Ray → ℝ}

lemma ray_time (hi : Integrable g (rays j R)) {H : ℝ × ℝ → ℝ} (hh : Integrable H gau2)
    (hb : ∀ u, (∫ t in Set.Icc 0 R, ∫ z in tile j 4, g (z,t,u)) ≤ H u) :
    (∫ p, g p ∂rays j R) ≤ ∫ u, H u ∂gau2 := by
  unfold rays at hi ⊢
  rw [integral_prod_symm _ hi]
  have hj := hi.integral_prod_right
  rw [integral_prod_symm _ hj]
  exact integral_mono hj.integral_prod_right hh hb

def horiz (p : Ray) := p.2.2.1 * p.2.1
def vert (p : Ray) := p.2.2.2 * p.2.1

lemma ray_slow (n : ℕ) (hr : 0 < R) (hB : 0 ≤ B)
    (hg : ∀ p, 0 ≤ g p) (hi : Integrable g (rays j R))
    (he : ∀ u t, t ∈ Set.Icc 0 R → (∫ z in tile j 4, g (z,t,u)) ≤
      B * growth n u * slow (u.1*t)) :
    (∫ p, g p ∂rays j R) ≤ B * bill n * (lg R)^2 := by
  have hl := zero_lt_one.trans_le (lg_one hr.le)
  refine (ray_time hi (((pay_int n hr).const_mul B).mul_const (lg R)) ?_).trans ?_
  swap
  · rw [integral_mul_const,integral_const_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pay_bill n hr) hB)
      hl.le).trans_eq (by ring)
  intro u
  have hh : IntegrableOn (fun t => slow (u.1*t)) (Set.Icc 0 R) :=
    (slow_ct.comp (by fun_prop)).integrableOn_Icc
  apply (integral_mono_of_nonneg (Eventually.of_forall fun t => integral_nonneg
    (fun z => hg (z,t,u))) (hh.const_mul _)
    ((ae_restrict_mem measurableSet_Icc).mono (he u))).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (slow_time hr u.1)
    (mul_nonneg hB (growth_pos _ _).le)).trans_eq (by unfold pay;ring)

lemma ray_fade (n : ℕ) (hr : 0 < R) (hB : 0 ≤ B) (a : ℝ)
    (hg : ∀ p, 0 ≤ g p) (hi : Integrable g (rays j R))
    (he : ∀ u t, t ∈ Set.Icc 0 R → (∫ z in tile j 4, g (z,t,u)) ≤
      B * growth n u * fade (u.1*t+a)) :
    (∫ p, g p ∂rays j R) ≤ 5 * B * bill n * lg R := by
  refine (ray_time hi ((pay_int n hr).const_mul (5*B)) ?_).trans ?_
  swap
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (pay_bill n hr) (by positivity : 0 ≤ 5*B)).trans_eq (by ring)
  intro u
  have hh : IntegrableOn (fun t => fade (u.1*t+a)) (Set.Icc 0 R) :=
    (fade_ct.comp (by fun_prop)).integrableOn_Icc
  apply (integral_mono_of_nonneg (Eventually.of_forall fun t => integral_nonneg
    (fun z => hg (z,t,u))) (hh.const_mul _)
    ((ae_restrict_mem measurableSet_Icc).mono (he u))).trans
  rw [integral_const_mul]
  have hv := growth_pos n u
  have hw := mul_le_mul_of_nonneg_left (fade_time hr u.1 a)
    (mul_nonneg hB hv.le)
  unfold pay
  linarith [mul_nonneg hB hv.le]
end Osc
end
end PartRayTime

section PartEnvelope
noncomputable section
namespace Osc
open MeasureTheory Filter

def strip (l : ℝ) (z : ℂ) := (band l).indicator (fun _ => l) z
def basic (l : ℝ) (n : ℕ) (p : Ray) := strip l p.1 * growth n p.2.2
def alone (l : ℝ) (n : ℕ) (p : Ray) := basic l n p * slow (horiz p)
def travel (j : ℝ) (p : Ray) := horiz p * (p.1.re-j) + vert p * p.1.im
def joint (l : ℝ) (n : ℕ) (j : ℝ) (p q : Ray) :=
  basic l n p * basic l n q * (slow (horiz p) / slow (horiz q)) *
    fade (horiz q - horiz p) * fade (travel j q - travel j p)

variable {l R : ℝ}

lemma strip_on {z : ℂ} (h : z ∈ band l) : strip l z = l :=
  Set.indicator_of_mem h _
lemma strip_off {z : ℂ} (h : z ∉ band l) : strip l z = 0 :=
  Set.indicator_of_notMem h _
lemma strip_meas (l : ℝ) : Measurable (strip l) :=
  measurable_const.indicator (band_closed _).measurableSet

lemma space_cost (j : ℝ) (hl : 2 ≤ l) (a b c : ℝ) :
    (∫ z in tile j 4, strip l z * fade (a*z.re+(b*z.im+c))) ≤ 48 * slow a := by
  have he : (fun z : ℂ => strip l z * fade (a*z.re+(b*z.im+c))) =
      (band l).indicator (fun z => l*fade (a*z.re+(b*z.im+c))) := by
    ext1 z
    by_cases hz : z ∈ band l
    · rw [strip_on hz,Set.indicator_of_mem hz]
    rw [strip_off hz,zero_mul,Set.indicator_of_notMem hz]
  rw [he,setIntegral_indicator (band_closed _).measurableSet,integral_const_mul]
  have hp : 0 < l := by linarith
  exact (mul_le_mul_of_nonneg_left (strip_fade j hl a b c) hp.le).trans_eq (by field_simp)

lemma strip_cost (j : ℝ) (hl : 2 ≤ l) :
    (∫ z in tile j 4, strip l z) ≤ 48 := by
  simpa [fade,slow] using space_cost j hl 0 0 0

lemma strip_bound (hl : 0 ≤ l) (z : ℂ) : 0 ≤ strip l z ∧ strip l z ≤ l := by
  by_cases hz : z ∈ band l
  · rw [strip_on hz];exact ⟨hl,le_rfl⟩
  rw [strip_off hz];exact ⟨le_rfl,hl⟩

lemma basic_nn (hl : 0 ≤ l) (n : ℕ) (p : Ray) : 0 ≤ basic l n p :=
  mul_nonneg (strip_bound hl p.1).1 (growth_pos _ _).le
lemma alone_nn (hl : 0 ≤ l) (n : ℕ) (p : Ray) : 0 ≤ alone l n p :=
  mul_nonneg (basic_nn hl n p) (slow_pos _).le

lemma basic_int (hl : 0 ≤ l) (j R : ℝ) (n : ℕ) : Integrable (basic l n) (rays j R) := by
  have hi : Integrable (fun p : Ray => growth n p.2.2) (rays j R) :=
    ((growth_int n).comp_snd (volume.restrict (Set.Icc 0 R))).comp_snd (volume.restrict (tile j 4))
  refine (hi.const_mul l).mono' (((strip_meas l).comp measurable_fst).mul
    ((growth_ct n).measurable.comp (measurable_snd.comp measurable_snd))).aestronglyMeasurable ?_
  exact Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs,abs_of_nonneg (basic_nn hl _ p)]
    exact mul_le_mul_of_nonneg_right (strip_bound hl _).2 (growth_pos _ _).le

lemma alone_int (hl : 0 ≤ l) (j R : ℝ) (n : ℕ) : Integrable (alone l n) (rays j R) := by
  have hi := basic_int hl j R n
  refine hi.mono' (hi.aestronglyMeasurable.mul ((slow_ct.comp
    (show Continuous horiz by unfold horiz;fun_prop)).aestronglyMeasurable)) ?_
  exact Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs,abs_of_nonneg (alone_nn hl _ p)]
    exact mul_le_of_le_one_right (basic_nn hl _ p) (slow_le _)
end Osc
end
end PartEnvelope

section PartAlone
noncomputable section
namespace Osc
open MeasureTheory Filter
variable {l R : ℝ}

lemma basic_cost (hl : 2 ≤ l) (hr : 0 < R) (n : ℕ) (j : ℝ) :
    (∫ p, basic l n p ∂rays j R) ≤ 48 * R * bill n := by
  have h := zero_le_two.trans hl
  apply (ray_time (basic_int h j R n) ((growth_int n).const_mul (48*R)) ?_).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (bill_le n).1 (by positivity)
  intro u
  change (∫ _t in Set.Icc 0 R, ∫ z in tile j 4, strip l z * growth n u) ≤ _
  rw [integral_mul_const,setIntegral_const,Real.volume_real_Icc_of_le hr.le,sub_zero,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (strip_cost _ hl) (growth_pos _ _).le) hr.le).trans_eq (by ring)

lemma alone_cost (hl : 2 ≤ l) (hr : 0 < R) (n : ℕ) (j : ℝ) :
    (∫ p, alone l n p ∂rays j R) ≤ 48 * bill n * (lg R)^2 := by
  have h := zero_le_two.trans hl
  apply ray_slow n hr (by norm_num) (alone_nn h n) (alone_int h j R n)
  intro u t _
  change (∫ z in tile j 4, strip l z * growth n u * slow (u.1*t)) ≤ _
  rw [integral_mul_const,integral_mul_const]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (strip_cost _ hl) (growth_pos _ _).le) (slow_pos _).le
end Osc
end
end PartAlone

section PartJoints
noncomputable section
namespace Osc
open MeasureTheory Filter

lemma ratio_le (a b : ℝ) :
    slow a / slow b * fade (b-a) ≤ 2 := by
  rw [slow,slow,fade,div_inv_eq_mul,inv_mul_eq_div,← div_eq_mul_inv,
    div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  have ht : |b| ≤ |b-a|+|a| := by simpa using abs_add_le (b-a) a
  nlinarith [abs_nonneg a,mul_nonneg (abs_nonneg a) (sq_nonneg (b-a)),
    sq_nonneg (|b-a|-1),sq_abs (b-a)]

variable {l : ℝ}

lemma joint_bounds (hl : 0 ≤ l) (n : ℕ) (j : ℝ) (p q : Ray) :
    0 ≤ joint l n j p q ∧ joint l n j p q ≤ 2 * (basic l n p * basic l n q) := by
  have hn := mul_nonneg (basic_nn hl n p) (basic_nn hl n q)
  have hm := mul_nonneg (div_nonneg (slow_pos (horiz p)).le (slow_pos (horiz q)).le)
    (fade_pos (horiz q-horiz p)).le
  rw [joint,mul_assoc (basic l n p * _),mul_assoc (basic l n p * _)]
  refine ⟨mul_nonneg hn (mul_nonneg hm (fade_pos _).le),?_⟩
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right hm (fade_le _)).trans (ratio_le _ _)) hn

lemma joint_meas (l : ℝ) (n : ℕ) (j : ℝ) :
    Measurable (Function.uncurry (joint l n j)) := by
  have hb : Measurable (basic l n) :=
    ((strip_meas l).comp measurable_fst).mul ((growth_ct n).measurable.comp
      (measurable_snd.comp measurable_snd))
  have hc : Continuous (fun p : Ray × Ray => slow (horiz p.1)/slow (horiz p.2)) :=
    (slow_ct.comp (by unfold horiz;fun_prop)).div
      (slow_ct.comp (by unfold horiz;fun_prop)) (fun _ => (slow_pos _).ne')
  have hd : Continuous (fun p : Ray × Ray => fade (horiz p.2-horiz p.1)) :=
    fade_ct.comp (by unfold horiz;fun_prop)
  have he : Continuous (fun p : Ray × Ray => fade (travel j p.2-travel j p.1)) :=
    fade_ct.comp (by unfold travel horiz vert;fun_prop)
  exact ((((hb.comp measurable_fst).mul (hb.comp measurable_snd)).mul hc.measurable).mul
    hd.measurable).mul he.measurable

lemma joint_int (hl : 0 ≤ l) (n : ℕ) (j k R : ℝ) :
    Integrable (Function.uncurry (joint l n j)) ((rays j R).prod (rays k R)) := by
  refine (((basic_int hl j R n).mul_prod (basic_int hl k R n)).const_mul 2).mono'
    (joint_meas l n j).aestronglyMeasurable ?_
  exact Eventually.of_forall fun p => by
    rcases joint_bounds hl n j p.1 p.2 with ⟨hh,he⟩
    rw [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg hh];exact he

lemma joint_sec (hl : 0 ≤ l) (n : ℕ) (j k R : ℝ) (p : Ray) :
    Integrable (joint l n j p) (rays k R) := by
  refine (((basic_int hl k R n).const_mul (basic l n p)).const_mul 2).mono'
    ((joint_meas l n j).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun q => by
    rcases joint_bounds hl n j p q with ⟨hh,he⟩
    rw [Real.norm_eq_abs,abs_of_nonneg hh];exact he
end Osc
end
end PartJoints

section PartRayPair
noncomputable section
namespace Osc
open MeasureTheory Filter
variable {l R : ℝ}

lemma joint_space (hl : 2 ≤ l) (n : ℕ) (j k : ℝ) (p : Ray) (t : ℝ) (u : ℝ × ℝ) :
    (∫ z in tile k 4, joint l n j p (z,t,u)) ≤
      48 * alone l n p * growth n u * fade (u.1*t + -horiz p) := by
  let a := u.1*t
  let b := u.2*t
  let c := -a*j-travel j p
  let q := basic l n p * growth n u * (slow (horiz p)/slow a) * fade (a-horiz p)
  have he : (fun z : ℂ => joint l n j p (z,t,u)) =
      fun z => q * (strip l z * fade (a*z.re+(b*z.im+c))) := by
    have ht (z : ℂ) : travel j (z,t,u) - travel j p = a*z.re + (b*z.im+c) := by
      change a*(z.re-j)+b*z.im-travel j p = _
      unfold c;ring
    ext1 z
    rw [joint,ht]
    change basic l n p * (strip l z * growth n u) * (slow (horiz p)/slow a)
      * fade (a-horiz p) * _ = _
    unfold q;ring
  have hp : 0 ≤ q := mul_nonneg (mul_nonneg
    (mul_nonneg (basic_nn (zero_le_two.trans hl) _ _) (growth_pos _ _).le)
    (div_nonneg (slow_pos _).le (slow_pos _).le)) (fade_pos _).le
  rw [he,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (space_cost k hl a b c) hp).trans_eq
  have hh := slow_pos a
  unfold q alone
  rw [show u.1*t + -horiz p = a - horiz p by rfl]
  field_simp

lemma joint_side (hl : 2 ≤ l) (hr : 0 < R) (n : ℕ) (j k : ℝ) (p : Ray) :
    (∫ q, joint l n j p q ∂rays k R) ≤ 240 * bill n * lg R * alone l n p := by
  have hp := zero_le_two.trans hl
  exact (ray_fade n hr (mul_nonneg (by norm_num) (alone_nn hp n p)) (-horiz p)
    (fun q => (joint_bounds hp n j p q).1) (joint_sec hp n j k R p)
    (fun u t _ => joint_space hl n j k p t u)).trans_eq (by ring)

lemma joint_cost (hl : 2 ≤ l) (hr : 0 < R) (n : ℕ) (j k : ℝ) :
    (∫ pq, joint l n j pq.1 pq.2 ∂(rays j R).prod (rays k R)) ≤
      11520 * (bill n)^2 * (lg R)^3 := by
  have h := zero_le_two.trans hl
  have hi := joint_int h n j k R
  rw [integral_prod (fun pq : Ray × Ray => joint l n j pq.1 pq.2) hi]
  apply (integral_mono hi.integral_prod_left
    ((alone_int h j R n).const_mul _) (joint_side hl hr n j k)).trans
  rw [integral_const_mul]
  have hp := zero_lt_one.trans_le (bill_le n).2
  have hq := zero_lt_one.trans_le (lg_one hr.le)
  exact (mul_le_mul_of_nonneg_left (alone_cost hl hr n j)
    (by positivity : 0 ≤ 240 * bill n * lg R)).trans_eq (by ring)
end Osc
end
end PartRayPair

section PartOrthWave
noncomputable section
namespace Osc
open Complex MeasureTheory Filter
open scoped ComplexConjugate

lemma turn_full (t : ℝ) : turn (t+1) = turn t := by
  rw [show t+1=t+1/2+1/2 by ring,turn_half,turn_half,neg_neg]

lemma turn_quarter (t : ℝ) : turn (t+1/4) = turn t*I := by
  rw [turn,turn,show 2*Real.pi*(t+1/4)=2*Real.pi*t+Real.pi/2 by ring,
    ofReal_add,add_mul,Complex.exp_add]
  congr 1
  rw [ofReal_div,ofReal_ofNat,Complex.exp_pi_div_two_mul_I]

lemma turn_unit (t : ℝ) : turn t * conj (turn t) = 1 := by
  rw [mul_conj,normSq_eq_norm_sq,turn_one];norm_num

lemma turn_sq :
    (∫ t, turn t ^ 2 ∂unitLaw) = 0 := by
  have hp : Function.Periodic (fun t => turn t^2) 1 :=
    fun t => by dsimp;rw [turn_full]
  have he := rotate_int hp (1/4)
  simp only [turn_quarter,mul_pow,I_sq,mul_neg_one,integral_neg] at he
  exact neg_eq_self.mp he

lemma wave_cross (a b c d : ℂ) :
    (∫ t, oscillate a b t * oscillate c d t ∂unitLaw) = a*d+b*c := by
  have he : (fun t => oscillate a b t * oscillate c d t) =
      fun t => a*c*turn t^2 + b*d*conj (turn t^2) + (a*d+b*c) := by
    ext1 t
    unfold oscillate
    rw [map_pow]
    linear_combination (a*d+b*c)*turn_unit t
  have hi : Integrable (fun t => a*c*turn t^2 + b*d*conj (turn t^2)) unitLaw :=
    unit_int (by unfold turn;fun_prop)
  rw [he,integral_add hi (integrable_const _),
    integral_add (unit_int (by unfold turn;fun_prop)) (unit_int (by unfold turn;fun_prop)),
    integral_const_mul,integral_const_mul,integral_conj,turn_sq]
  simp

lemma wave_real (u : ℂ) (t : ℝ) :
    ((u*turn t).re:ℂ) = oscillate (u/2) (conj u/2) t := by
  have he := add_conj (u*turn t)
  rw [map_mul,ofReal_mul,ofReal_ofNat] at he
  unfold oscillate
  linear_combination -he/2

lemma wave_conj (a b : ℂ) (t : ℝ) :
    conj (oscillate a b t) = oscillate (conj b) (conj a) t := by
  simp [oscillate,add_comm]
end Osc
end
end PartOrthWave
