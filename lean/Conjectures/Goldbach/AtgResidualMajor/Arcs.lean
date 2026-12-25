import Conjectures.Goldbach.AtgResidualMajor.Series
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory AtgWheel RestoreArc MovingArc
open BinaryRamanujanEuler

def mainCoeff (q : ℕ) := (ArithmeticFunction.moebius q:ℂ) / (q.totient:ℂ)

variable {q a d : ℕ}

theorem coeff_norm (hq : 1 ≤ q) : ‖mainCoeff q‖ ≤ 1 := by
  rw [mainCoeff,norm_div,Complex.norm_intCast,Complex.norm_natCast]
  apply (div_le_one (FifthAP.phi_pos hq)).mpr
  exact le_trans (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q)) :
    |(ArithmeticFunction.moebius q:ℝ)| ≤ 1) (FifthAP.phi_ge hq)

theorem coeff_rc (hq : 1 ≤ q) (ha : a.Coprime q) : mainCoeff q = (rc q a:ℂ) := by
  rw [mainCoeff,rc,Complex.ofReal_div,Complex.ofReal_natCast,← ram_eq hq,
    ← class_split_aux_ramanujan q a hq ha]
  simp_rw [mul_comm (a:ℝ)]

theorem rc_extend (h : Squarefree (d*q)) (a : ℕ) : rc (d*q) (d*a) = rc q a := by
  have hc := Nat.coprime_of_squarefree_mul h
  rw [rc_prod h,rc_prod h.of_mul_right,Nat.primeFactors_mul h.of_mul_left.ne_zero h.of_mul_right.ne_zero,
    prod_union hc.disjoint_primeFactors,prod_eq_one (s := d.primeFactors),one_mul]
  · refine prod_congr rfl fun p hp => ?_
    have hpd := hc.symm.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    simp only [cf,hpd.dvd_mul_left]
  · intro p hp
    rw [cf,ite_eq_left (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) a)]

theorem sf30 : Squarefree 30 :=
  (Nat.squarefree_mul_iff (m := 2) (n := 15)).mpr ⟨by decide,Nat.prime_two.squarefree,sf15⟩

theorem model_mean (hq : 1 ≤ q) (ha : a.Coprime q) (hd : q ∣ 30) :
    (∑ x ∈ range 30, (model x:ℂ) * abelE (x*((a:ℝ)/q))) = 30 * mainCoeff q := by
  let j := 30/q
  have hj : j*q = 30 := Nat.div_mul_cancel hd
  have hs : Squarefree (j*q) := by rw [hj]; exact sf30
  have hc := rc_extend hs a
  rw [hj] at hc
  have he : (∑ x ∈ range 30, (model x:ℂ) * abelE (x*((a:ℝ)/q))) =
      ((15:ℂ)/4) * (c 30 (j*a):ℂ) := by
    rw [← ram_eq (by decide : 0 < 30),sum_filter,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [model]
    split
    · have h0 : 0 < (q:ℝ) := by exact_mod_cast hq
      have hr : (j:ℝ)*q=30 := by exact_mod_cast hj
      have hx : (x:ℝ)*(a/q) = ↑(j*a:ℕ)*x/↑(30:ℕ) := by
        push_cast
        field_simp
        nlinarith only [congrArg (fun t => (x:ℝ)*a*t) hr]
      rw [hx]; push_cast; rfl
    · simp
  rw [he,coeff_rc hq ha,← hc,rc,show Nat.totient 30=8 by decide]
  push_cast
  ring

def deviation (q a k : ℕ) := (model k:ℂ) * abelE (k*((a:ℝ)/q)) - mainCoeff q

theorem dev_norm (hq : 1 ≤ q) (a k : ℕ) : ‖deviation q a k‖ ≤ 5 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,phase_unit,mul_one,Complex.norm_real,Real.norm_eq_abs]
  linarith only [model_abs k,coeff_norm hq]

theorem dev_period (hq : 1 ≤ q) (hd : q ∣ 30) (a k : ℕ) :
    deviation q a (30+k) = deviation q a k := by
  have hp : model (30+k) = model k := by
    simp only [model,Nat.add_comm 30,Nat.coprime_add_self_left]
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hr : (↑(30/q:ℕ):ℝ)*q=30 := by exact_mod_cast Nat.div_mul_cancel hd
  have hx : (↑(30+k:ℕ):ℝ)*(a/q) = (k:ℝ)*(a/q)+↑(30/q*a:ℕ) := by
    push_cast
    field_simp
    nlinarith only [congrArg (fun t => (a:ℝ)*t) hr]
  rw [deviation,deviation,hp,hx,class_split_aux_abelE_int_shift]

theorem dev_sum (hq : 1 ≤ q) (ha : a.Coprime q) (hd : q ∣ 30) :
    ∑ x ∈ range 30, deviation q a x = 0 := by
  unfold deviation
  rw [sum_sub_distrib,model_mean hq ha hd,sum_const,card_range,nsmul_eq_mul]
  norm_num

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory AtgWheel RestoreArc MovingArc

variable {q a n : ℕ}

theorem dev_range (hq : 1 ≤ q) (ha : a.Coprime q) (hd : q ∣ 30) (m : ℕ) :
    ‖∑ x ∈ range m, deviation q a x‖ ≤ 150 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 30
    · refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => dev_norm hq a x)).trans ?_)
      rw [sum_const,card_range,nsmul_eq_mul]
      exact_mod_cast (show m*5 ≤ 150 by omega)
    · have h1 := ih (m-30) (by omega)
      conv_lhs => rw [show m = 30 + (m-30) by omega,sum_range_add,dev_sum hq ha hd,zero_add]
      simpa only [dev_period hq hd] using h1

theorem dev_partial (hq : 1 ≤ q) (ha : a.Coprime q) (hd : q ∣ 30) (m : ℕ) :
    ‖∑ x ∈ Icc 1 m, deviation q a x‖ ≤ 155 := by
  have hh := dev_range hq ha hd (m+1)
  rw [show range (m+1)=insert 0 (Icc 1 m) by ext; simp; omega,sum_insert (by simp)] at hh
  have he := norm_sub_le (deviation q a 0 + ∑ x ∈ Icc 1 m, deviation q a x) (deviation q a 0)
  rw [add_sub_cancel_left] at he
  linarith only [he,hh,dev_norm hq a 0]

theorem phase_step (m : ℕ) (β : ℝ) :
    ‖abelE (↑(m+1:ℕ)*β) - abelE (m*β)‖ ≤ 8*|β| := by
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,phase_add,
    show abelE (m*β)*abelE β-abelE (m*β) = abelE (m*β)*(abelE β-1) by ring,
    norm_mul,phase_unit,one_mul,abelE,mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg _)

theorem dev_abel (hq : 1 ≤ q) (ha : a.Coprime q) (hd : q ∣ 30) (m : ℕ) (β : ℝ) :
    ‖∑ k ∈ Icc 1 m, deviation q a k * abelE (k*β)‖ ≤ 155 + m*(155*(8*|β|)) := by
  rw [abel_class_aux_summation (deviation q a) (fun k => abelE (k*β))]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,phase_unit,mul_one]; exact dev_partial hq ha hd _
  · refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 155*(8*|β|)) (fun j _ => ?_)).trans ?_)
    · rw [norm_mul]
      exact mul_le_mul (dev_partial hq ha hd _) (phase_step _ _) (norm_nonneg _) (by norm_num)
    · rw [sum_const,card_range,nsmul_eq_mul]

def modelSum (m : ℕ) (t : ℝ) := ∑ k ∈ Icc 1 m, (model k:ℂ)*abelE (k*t)

theorem model_ends (h : Size n) (t : ℝ) :
    ‖modelSum (n-1) t - wave n model t‖ ≤ 16 := by
  have hs : W n ⊆ Icc 1 (n-1) := by
    intro x hx
    rw [W,mem_Icc] at hx; rw [mem_Icc]; omega
  have hc : ((Icc 1 (n-1) \ W n).card:ℝ) ≤ 4 := by
    rw [card_sdiff_of_subset hs,W,Nat.card_Icc,Nat.card_Icc]
    exact_mod_cast (by have := h.big; omega : n-1+1-1-(n-3+1-3) ≤ 4)
  unfold modelSum wave
  simp_rw [phase_eq]
  unfold W at hs hc
  rw [← sum_sdiff_eq_sub hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (4:ℝ)) (fun k _ => ?_)).trans ?_)
  · rw [norm_mul,phase_unit,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact model_abs k
  · rw [sum_const,nsmul_eq_mul]
    linarith only [hc]

theorem model_near (h : Size n) (hq : 1 ≤ q) (ha : a.Coprime q) (hd : q ∣ 30)
    (β : ℝ) (hb : (n:ℝ)*|β| ≤ L n^2) :
    ‖wave n model ((a:ℝ)/q+β) - mainCoeff q * abelK (n-1) β‖ ≤ 1500*L n^2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (modelSum (n-1) ((a:ℝ)/q+β)) _).trans ?_
  rw [norm_sub_rev _ (modelSum _ _)]
  have he : modelSum (n-1) ((a:ℝ)/q+β) - mainCoeff q * abelK (n-1) β =
      ∑ k ∈ Icc 1 (n-1), deviation q a k * abelE (k*β) := by
    rw [modelSum,abelK,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [deviation,mul_add,phase_add]
    ring
  rw [he]
  refine (add_le_add (model_ends h _) (dev_abel hq ha hd _ _)).trans ?_
  have h1 : 1 ≤ L n^2 := one_le_pow₀ (by linarith only [h.more])
  have h2 : (↑(n-1:ℕ):ℝ)*|β| ≤ L n^2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (abs_nonneg _)).trans hb
  linarith only [h1,h2]

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory AtgWheel RestoreArc MovingArc
open OAI.Problem337.RealPhase

def shift (q a : ℕ) (t : ℝ) := t-(a:ℝ)/q

variable {q a n r b : ℕ} {t : ℝ}

theorem small_rad (h : Size n) : rad n ≤ 1/100 := by
  rw [rad,div_le_iff₀ h.posR]
  linarith only [h.lt_pow (show 2 ≤ 40 by decide)]

theorem small_gap (h : Size n) (hq : q ≤ Q n) : (q:ℝ)*rad n ≤ 1/100 := by
  have hh := (Nat.cast_le.mpr hq).trans (qle n)
  refine (mul_le_mul_of_nonneg_right hh (rad_nonneg n)).trans ?_
  rw [rad,← mul_div_assoc,div_le_iff₀ h.posR]
  linarith only [h.lt_pow (show 4 ≤ 40 by decide)]

theorem shift_eq (hq : 1 ≤ q) (a : ℕ) (t : ℝ) :
    (q:ℝ)*|shift q a t| = |q*t-(a:ℝ)| := by
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [shift,← abs_of_pos hq0,← abs_mul,abs_of_pos hq0,mul_sub,mul_div_cancel₀ _ hq0.ne']

theorem shift_le (h : Size n) (hq : 1 ≤ q) (ht : |q*t-(a:ℝ)| ≤ rad n) :
    (n:ℝ)*|shift q a t| ≤ L n^2 := by
  rw [← shift_eq hq,rad,le_div_iff₀ h.posR] at ht
  have hv : (1:ℝ) ≤ q := by exact_mod_cast hq
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _) hv) h.posR.le) ht

theorem real_gap {x y : ℕ} (h : x ≠ y) : 1 ≤ |(x:ℝ)-y| := by
  rcases lt_or_gt_of_ne h with h|h
  · have hh : (x:ℝ)+1 ≤ y := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [neg_le_abs ((x:ℝ)-y)]
  · have hh : (y:ℝ)+1 ≤ x := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [le_abs_self ((x:ℝ)-y)]

theorem separated (h : Size n) (_hq : 1 ≤ q) (ha : a.Coprime q) (hd : ¬q ∣ 30)
    (ht : |q*t-(a:ℝ)| ≤ rad n) (ht0 : 0 ≤ t) :
    1/2 ≤ (q:ℝ)*integerDistance (30*t) := by
  let z := round (30*t)
  have hr : |30*t-(z:ℝ)| ≤ 1/2 := abs_sub_round _
  have hz : 0 ≤ (z:ℤ) := by
    have ha' : (-1:ℝ) < z := by linarith [(abs_le.mp hr).2]
    have : (-1:ℤ) < z := by exact_mod_cast ha'
    omega
  have hne : q*z.toNat ≠ 30*a := by
    intro he
    exact hd (ha.symm.dvd_mul_right.mp (he ▸ dvd_mul_right q z.toNat))
  have hi := real_gap hne
  have hz' : (z.toNat:ℝ) = (z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,hz',
    show (q:ℝ)*z-30*a = 30*(q*t-a)-q*(30*t-z) by ring] at hi
  have hv := hi.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<30),Nat.abs_cast] at hv
  change _ ≤ (q:ℝ)*|30*t-z|
  linarith only [hv,ht,small_rad h]

theorem model_off (h : Size n) (hq : 1 ≤ q) (ha : a.Coprime q) (hd : ¬q ∣ 30)
    (ht : |q*t-(a:ℝ)| ≤ rad n) (ht0 : 0 ≤ t) : ‖wave n model t‖ ≤ 480*q := by
  have hper (k : ℕ) : model (30+k) = model k := by
    simp only [model,Nat.add_comm 30,Nat.coprime_add_self_left]
  have hh := periodic 3 (n-3) 30 (by have := h.big; omega) model model_abs hper t
  norm_num only [Nat.cast_ofNat] at hh
  unfold wave
  simp_rw [phase_eq]
  have se := separated h hq ha hd ht ht0
  have hu := mul_le_mul_of_nonneg_left se
    (norm_nonneg (∑ k ∈ Icc 3 (n-3), (model k:ℂ)*abelE (k*t)))
  linarith only [hu,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg q)]

theorem unique_center (h : Size n) (hq : q ∈ Icc 1 (Q n)) (hr : r ∈ Icc 1 (Q n))
    (ha : a.Coprime q) (hb : b.Coprime r)
    (ht : |q*t-(a:ℝ)| ≤ rad n) (ht' : |r*t-(b:ℝ)| ≤ rad n) :
    q = r ∧ a = b := by
  have he : r*a = q*b := by
    by_contra hne
    have hi := real_gap hne
    rw [Nat.cast_mul,Nat.cast_mul,
      show (r:ℝ)*a-q*b = q*(r*t-b)-r*(q*t-a) by ring] at hi
    have hv := hi.trans (abs_sub _ _)
    rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast] at hv
    have h1 := (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg q)).trans (small_gap h (mem_Icc.mp hq).2)
    have h2 := (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r)).trans (small_gap h (mem_Icc.mp hr).2)
    linarith only [hv,h1,h2]
  have hd1 : q ∣ r := ha.symm.dvd_mul_right.mp (by rw [he]; exact dvd_mul_right _ _)
  have hd2 : r ∣ q := hb.symm.dvd_mul_right.mp (by rw [← he]; exact dvd_mul_right _ _)
  obtain rfl := Nat.dvd_antisymm hd1 hd2
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (mem_Icc.mp hq).1 he⟩

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory AtgWheel RestoreArc MovingArc
open Conjectures.Goldbach
variable {q a n : ℕ} {t β : ℝ}

def allowance (n : ℕ) := (n:ℝ)/L n^12

theorem spare (h : Size n) : 2000*L n^2 ≤ allowance n := by
  rw [allowance,le_div_iff₀ (pow_pos h.lpos _)]
  have hh := mul_le_mul_of_nonneg_right h.more (pow_nonneg h.lpos.le 14)
  linarith only [hh,h.lt_pow (show 15 ≤ 40 by decide)]

theorem prime_error (h : Size n) (hq : 1 ≤ q) (hql : (q:ℝ) ≤ L n^2)
    (hβ : (n:ℝ)*|β| ≤ L n^2) :
    Real.log q + (q.totient:ℝ) * ((n:ℝ) / L n^100) * (1 + 2*π*n*|β|) ≤ 2*allowance n := by
  have hl := h.lpos
  have hn := h.posR
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hφ := (Nat.cast_le.mpr (Nat.totient_le q)).trans hql
  have hlog : Real.log q ≤ L n := Real.log_le_log hq0 (hql.trans h.log_sq)
  have hshift : 1 + 2*π*n*|β| ≤ 9 * L n^2 := by
    have hv := mul_le_mul Real.pi_lt_four.le hβ (mul_nonneg hn.le (abs_nonneg _)) (by norm_num)
    linarith only [hv,show 1 ≤ L n^2 from one_le_pow₀ (by linarith only [h.more])]
  have h1 : L n ≤ allowance n := by nlinarith only [h.more,spare h]
  refine (add_le_add hlog (mul_le_mul
    (mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ (n:ℝ)/L n^100))
      hshift (by positivity) (by positivity))).trans ?_
  have h9 : 9 ≤ L n^84 := by
    have := le_self_pow₀ (show 1 ≤ L n by linarith only [h.more]) (show 84 ≠ 0 by decide)
    linarith only [this,h.more]
  have h2 : L n^2 * ((n:ℝ)/L n^100) * (9*L n^2) ≤ allowance n := by
    unfold allowance
    field_simp
    exact h9
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem kernel_remove (h : Size n) (hq : 1 ≤ q) (β : ℝ) :
    ‖mainCoeff q * abelK n β - mainCoeff q * abelK (n-1) β‖ ≤ 1 := by
  have he : abelK n β = abelK (n-1) β + abelE (n*β) := by
    have hh := sum_Icc_succ_top (f := fun k : ℕ => abelE (k*β)) (a := 1) (b := n-1) (by omega)
    rw [Nat.sub_add_cancel h.pos] at hh
    exact hh
  rw [← mul_sub,he,add_sub_cancel_left,norm_mul,phase_unit,mul_one]
  exact coeff_norm hq

theorem prime_approx (h : Size n) (hap : WideAp n) (hq : 1 ≤ q) (ha : a.Coprime q)
    (hql : (q:ℝ) ≤ L n^2) (hb : (n:ℝ)*|β| ≤ L n^2) :
    ‖wave n pr ((a:ℝ)/q+β) - mainCoeff q * abelK (n-1) β‖ ≤ 3*allowance n := by
  have h40 := hql.trans (pow_le_pow_right₀ (by linarith only [h.more]) (by decide : 2 ≤ 40))
  have hh := MajorArcAbelApproximation n q a β ((n:ℝ)/L n^100)
    hq ha (by positivity) (hap q hq h40)
  change ‖primeSum n ((a:ℝ)/q+β) - mainCoeff q * abelK n β‖ ≤
    Real.log q + (q.totient:ℝ) * ((n:ℝ)/L n^100) * (1 + 2*π*n*|β|) at hh
  have he := remove_ends h.toReady ((a:ℝ)/q+β)
  rw [norm_sub_rev] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (primeSum n ((a:ℝ)/q+β)) _).trans
    ((add_le_add he (norm_sub_le_norm_sub_add_norm_sub _ (mainCoeff q * abelK n β) _)).trans ?_)
  have ht := hh.trans (prime_error h hq hql hb)
  nlinarith only [ht,kernel_remove h hq β,h.more,spare h]

def leading (n q : ℕ) (β : ℝ) : ℂ :=
  if Squarefree q ∧ ¬q ∣ 30 then mainCoeff q * abelK (n-1) β else 0

theorem leading_eq (n q : ℕ) (β : ℝ) (hd : ¬q ∣ 30) :
    leading n q β = mainCoeff q * abelK (n-1) β := by
  by_cases h : Squarefree q
  · exact ite_eq_left ⟨h,hd⟩
  · simp [leading,h,mainCoeff,ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

theorem wave_approx (h : Size n) (hap : WideAp n) (hq : q ∈ Icc 1 (Q n)) (ha : a.Coprime q)
    (ht : |q*t-(a:ℝ)| ≤ rad n) (ht0 : 0 ≤ t) :
    ‖wave n err t - leading n q (shift q a t)‖ ≤ 4*allowance n := by
  obtain ⟨hq1,hqQ⟩ := mem_Icc.mp hq
  have hql := (Nat.cast_le.mpr hqQ).trans (qle n)
  have hb := shift_le h hq1 ht
  have hw : wave n err t = wave n pr t - wave n model t := by
    unfold wave err
    simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  have he : (a:ℝ)/q + shift q a t = t := by unfold shift; ring
  have hp := prime_approx h hap hq1 ha hql hb
  rw [he] at hp
  rw [hw]
  by_cases hd : q ∣ 30
  · have hm := model_near h hq1 ha hd _ hb
    rw [he] at hm
    rw [leading,ite_eq_right (by tauto),sub_zero]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mainCoeff q * abelK (n-1) (shift q a t)) _).trans ?_
    rw [norm_sub_rev _ (wave n model t)]
    linarith only [hp,hm,spare h,sq_nonneg (L n)]
  · rw [leading_eq _ _ _ hd,sub_right_comm]
    refine (norm_sub_le _ _).trans ?_
    linarith only [hp,model_off h hq1 ha hd ht ht0,hql,spare h,sq_nonneg (L n)]

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory AtgWheel RestoreArc MovingArc
open scoped ComplexConjugate
variable {n q a : ℕ} {t : ℝ}

def density (n : ℕ) (β : ℝ) := ‖abelK (n-1) β‖^2
def contribution (n q a : ℕ) (β : ℝ) :=
  angle n q a / (q.totient:ℝ)^2 * density n β
def charge (n q a : ℕ) (β : ℝ) :=
  if Squarefree q ∧ ¬q ∣ 30 then contribution n q a β else 0
def phaseN (n : ℕ) (t : ℝ) := abelE (-(n*t))
def expense (n : ℕ) := 28*allowance n*n

theorem phaseN_eq (n : ℕ) (t : ℝ) :
    Complex.exp (-2*Real.pi*Complex.I*n*t) = phaseN n t := by
  unfold phaseN abelE
  congr 1
  push_cast
  ring

theorem conj_phase (t : ℝ) : conj (abelE t) = abelE (-t) := by
  rw [abelE,abelE,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem kernel_mirror (n : ℕ) (β : ℝ) :
    abelK (n-1) β * phaseN n β = conj (abelK (n-1) β) := by
  rw [abelK,sum_mul,map_sum]
  have hd : ∀ k ∈ Icc 1 (n-1), n-k ∈ Icc 1 (n-1) := by
    intro k hk; rw [mem_Icc] at hk ⊢; omega
  refine sum_bij' (fun k _ => n-k) (fun k _ => n-k) hd hd ?_ ?_ ?_
  · intro k hk; rw [mem_Icc] at hk; omega
  · intro k hk; rw [mem_Icc] at hk; omega
  · intro k hk
    have hk' : k ≤ n := (mem_Icc.mp hk).2.trans (Nat.sub_le _ _)
    rw [phaseN,← phase_add,conj_phase,Nat.cast_sub hk']
    congr 1
    ring

theorem kernel_exact (n : ℕ) (β : ℝ) :
    abelK (n-1) β * abelK (n-1) β * phaseN n β = (density n β:ℂ) := by
  rw [mul_assoc,kernel_mirror,Complex.mul_conj,Complex.normSq_eq_norm_sq,density]

theorem coeff_sq (hs : Squarefree q) :
    mainCoeff q * mainCoeff q = Complex.ofReal (1/(q.totient:ℝ)^2) := by
  rw [← sq,mainCoeff,div_pow,← Int.cast_pow,ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs]
  push_cast
  rfl

theorem phase_break (n q a : ℕ) (t : ℝ) :
    phaseN n t = phaseN n (shift q a t) * phaseN n ((a:ℝ)/q) := by
  unfold phaseN shift
  rw [← phase_add]
  congr 1
  ring

theorem phase_re (n q a : ℕ) : (phaseN n ((a:ℝ)/q)).re = angle n q a := by
  rw [phaseN,abelE,Complex.exp_ofReal_mul_I_re,angle,mul_neg,Real.cos_neg]
  congr 1
  ring

theorem charge_eq (n q a : ℕ) (t : ℝ) :
    (leading n q (shift q a t) * leading n q (shift q a t) * phaseN n t).re =
      charge n q a (shift q a t) := by
  unfold leading charge
  split
  · rename_i hs
    rw [phase_break n q a t,show ∀ x y u v : ℂ, x*y*(x*y)*(u*v) = x*x*(y*y*u)*v by
      intros; ring,coeff_sq hs.1,kernel_exact,← Complex.ofReal_mul,Complex.re_ofReal_mul,
      phase_re,contribution]
    ring
  · simp

theorem wave_err_bound (n : ℕ) (t : ℝ) : ‖wave n err t‖ ≤ 6*n := by
  unfold wave
  simp_rw [phase_eq]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,phase_unit,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact err_total n

theorem leading_bound (hq : 1 ≤ q) (n : ℕ) (β : ℝ) : ‖leading n q β‖ ≤ n := by
  unfold leading
  split
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (coeff_norm hq)).trans
      ((k_size _ _).trans (Nat.cast_le.mpr (Nat.sub_le _ _)))
  · simp

theorem point_approx (h : Size n) (hap : WideAp n) (hq : q ∈ Icc 1 (Q n)) (ha : a.Coprime q)
    (ht : |q*t-(a:ℝ)| ≤ rad n) (ht0 : 0 ≤ t) :
    |J n err err t - charge n q a (shift q a t)| ≤ expense n := by
  let x := wave n err t
  let y := leading n q (shift q a t)
  have hh : ‖x-y‖ ≤ 4*allowance n := wave_approx h hap hq ha ht ht0
  have hu : ‖x+y‖ ≤ 7*n :=
    (norm_add_le _ _).trans ((add_le_add (wave_err_bound n t)
      (leading_bound (mem_Icc.mp hq).1 n (shift q a t))).trans_eq (by ring))
  rw [J,phaseN_eq,← charge_eq,← Complex.sub_re,← sub_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  change ‖(x*x-y*y)*phaseN n t‖ ≤ _
  rw [show x*x-y*y=(x-y)*(x+y) by ring,norm_mul,phaseN,phase_unit,mul_one,norm_mul]
  exact (mul_le_mul hh hu (norm_nonneg _) ((norm_nonneg _).trans hh)).trans_eq (by unfold expense; ring)

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory AtgWheel RestoreArc MovingArc
variable {n q a : ℕ} {t β : ℝ}

def stripe (n q : ℕ) := {β : ℝ | (q:ℝ)*|β| ≤ rad n}

theorem stripe_meas (n q : ℕ) : MeasurableSet (stripe n q) :=
  measurableSet_le (f := fun β : ℝ => (q:ℝ)*|β|) (by fun_prop) measurable_const

theorem mem_stripe (hq : 1 ≤ q) : shift q a t ∈ stripe n q ↔ |q*t-(a:ℝ)| ≤ rad n := by
  change (q:ℝ)*|shift q a t| ≤ _ ↔ _
  rw [shift_eq hq]

theorem tight_reduction (ht : t ∈ major n) :
    ∃ q ∈ Icc 1 (Q n), ∃ a ∈ range (q+1), a.Coprime q ∧ |q*t-(a:ℝ)| ≤ rad n := by
  obtain ⟨q,hq,a,ha,hb⟩ := ht
  obtain ⟨hq1,hqQ⟩ := mem_Icc.mp hq
  have hg := Nat.gcd_pos_of_pos_right a hq1
  let d := a.gcd q
  have hd : (1:ℝ) ≤ d := by exact_mod_cast hg
  have hqd := Nat.div_gcd_pos_of_pos_right a hq1
  refine ⟨q/d,mem_Icc.mpr ⟨hqd,(Nat.div_le_self _ _).trans hqQ⟩,a/d,
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp (mem_range.mp ha)))),
    Nat.coprime_div_gcd_div_gcd hg,?_⟩
  have had : (↑(a / d):ℝ)*d = a := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a q)
  have hqdr : (↑(q / d):ℝ)*d = q := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right a q)
  refine (le_mul_of_one_le_right (abs_nonneg _) hd).trans ?_
  rw [← Nat.abs_cast d,← abs_mul,sub_mul,mul_right_comm _ t,hqdr,had]
  exact hb

theorem center_unit (h : Size n) (ha : a.Coprime q) (ht : |q*t-(a:ℝ)| ≤ rad n)
    (hu : t ≤ 1/4) (hd : ¬q ∣ 30) : a ∈ units q := by
  have h1 : 1 ≤ a := by
    by_contra! hh
    have : a = 0 := by omega
    subst a
    simp only [Nat.coprime_zero_left] at ha
    simp [ha] at hd
  have h2 : 4*a < q+1 := by
    have hh : 4*(a:ℝ) < q+1 := by
      linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg q),(abs_le.mp ht).1,small_rad h]
    exact_mod_cast hh
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,by omega⟩,ha⟩

theorem stripe_subset (hq : 1 ≤ q) : stripe n q ⊆ Set.Icc (-rad n) (rad n) := by
  intro β hβ
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  exact abs_le.mp ((le_mul_of_one_le_left (abs_nonneg β) h1).trans hβ)

theorem unit_lt (hs : Squarefree q) (ha : a ∈ units q) : 4*a < q := by
  have hh := (mem_Icc.mp (mem_filter.mp ha).1).2
  by_contra! he
  have hd : 2*2 ∣ q := ⟨a,by omega⟩
  exact (Nat.prime_iff.mp Nat.prime_two).not_isUnit (hs 2 hd)

theorem stripe_inside (h : Size n) (hq : q ∈ activeSet (Q n)) (ha : a ∈ units q) :
    stripe n q ⊆ Set.Icc (r₀ n-(a:ℝ)/q) (1/4-(a:ℝ)/q) := by
  obtain ⟨⟨hq1,hqQ⟩,hs,_⟩ := mem_active.mp hq
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq1
  have hqn : (q:ℝ) ≤ n := (Nat.cast_le.mpr hqQ).trans ((qle n).trans h.log_sq)
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast (mem_Icc.mp (mem_filter.mp ha).1).1
  have h2 : 4*(a:ℝ)+1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt (unit_lt hs ha)
  have h3 : (q:ℝ)*r₀ n ≤ 1/6 := by
    rw [r₀,← mul_div_assoc,div_le_iff₀ (by have := h.posR; positivity)]
    linarith only [hqn]
  intro β hβ
  have hb : (q:ℝ)*|β| ≤ 1/100 := le_trans hβ (small_rad h)
  rw [← Nat.abs_cast q,← abs_mul,abs_le] at hb
  constructor
  · apply le_of_mul_le_mul_left _ hq0
    rw [mul_sub,mul_div_cancel₀ _ hq0.ne']
    linarith only [h1,hb.1,h3]
  · apply le_of_mul_le_mul_left _ hq0
    rw [mul_sub,mul_div_cancel₀ _ hq0.ne']
    linarith only [h2,hb.2]

end Residual
end

noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory AtgWheel RestoreArc MovingArc

def patch (n q a : ℕ) := (stripe n q).indicator (contribution n q a)
def tilted (n q a : ℕ) (t : ℝ) := patch n q a (shift q a t)
def combine (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ → ℝ) (t : ℝ) :=
  ∑ q ∈ activeSet (Q n), ∑ a ∈ units q, f n q a t
def lossBudget (n : ℕ) := (major n).indicator (fun _ => expense n)

variable {n q a r b : ℕ} {t : ℝ}

theorem origin_le (h : Size n) : r₀ n ≤ 1/4 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.pos
  unfold r₀
  rw [div_le_iff₀ (by positivity : (0:ℝ)<6*n)]
  linarith

theorem active_range (hr : r ∈ activeSet (Q n)) : r ∈ Icc 1 (Q n) := (mem_filter.mp hr).1

theorem tilt_zero (h : Size n) (hq : q ∈ Icc 1 (Q n)) (ha : a.Coprime q)
    (ht : |q*t-(a:ℝ)| ≤ rad n) (hr : r ∈ activeSet (Q n)) (hb : b ∈ units r)
    (hne : ¬(q = r ∧ a = b)) : tilted n r b t = 0 := by
  refine Set.indicator_of_notMem (s := stripe n r) ?_ _
  intro hβ
  have hr' := active_range hr
  exact hne (unique_center h hq hr' ha (mem_filter.mp hb).2 ht
    ((mem_stripe (mem_Icc.mp hr').1).mp hβ))

theorem tilt_value (h : Size n) (hq : q ∈ Icc 1 (Q n)) (ha : a.Coprime q)
    (ht : |q*t-(a:ℝ)| ≤ rad n) (hu : t ≤ 1/4) :
    combine n tilted t = charge n q a (shift q a t) := by
  rw [combine,charge]
  split
  · rename_i hp
    have hq' : q ∈ activeSet (Q n) := mem_filter.mpr ⟨hq,hp⟩
    have ha' := center_unit h ha ht hu hp.2
    rw [sum_eq_single_of_mem q hq']
    · rw [sum_eq_single_of_mem a ha']
      · exact Set.indicator_of_mem ((mem_stripe (mem_Icc.mp hq).1).mpr ht) _
      · exact fun b hb hne => tilt_zero h hq ha ht hq' hb (fun hi => hne hi.2.symm)
    · exact fun r hr hne => sum_eq_zero fun b hb =>
        tilt_zero h hq ha ht hr hb (fun hi => hne hi.1.symm)
  · rename_i hp
    exact sum_eq_zero fun r hr => sum_eq_zero fun b hb =>
      tilt_zero h hq ha ht hr hb (fun hi => hp (hi.1.symm ▸ (mem_filter.mp hr).2))

theorem tilt_off (ht : t ∉ major n) : combine n tilted t = 0 := by
  refine sum_eq_zero fun q hq => sum_eq_zero fun a ha => Set.indicator_of_notMem (s := stripe n q) ?_ _
  intro hh
  have ha' := (mem_Icc.mp (mem_filter.mp ha).1).2
  exact ht ⟨q,active_range hq,a,mem_range.mpr (by omega),
    (mem_stripe (mem_Icc.mp (active_range hq)).1).mp hh⟩

theorem major_low (h : Size n) (hap : WideAp n) (ht : t ∈ Set.Icc (r₀ n) (1/4)) :
    combine n tilted t - lossBudget n t ≤ (major n).indicator (J n err err) t := by
  rw [lossBudget]
  by_cases hi : t ∈ major n
  · rw [Set.indicator_of_mem hi,Set.indicator_of_mem hi]
    obtain ⟨q,hq,a,_,ha,he⟩ := tight_reduction hi
    have ht0 : 0 ≤ t := le_trans (by unfold r₀; positivity) ht.1
    have hh := (abs_le.mp (point_approx h hap hq ha he ht0)).1
    rw [tilt_value h hq ha he ht.2]
    linarith only [hh]
  · rw [Set.indicator_of_notMem hi,Set.indicator_of_notMem hi,tilt_off hi,sub_zero]

theorem patch_ii (n q a : ℕ) (x y : ℝ) : IntervalIntegrable (patch n q a) volume x y := by
  refine ind_ii (Continuous.intervalIntegrable ?_ _ _) (stripe_meas n q)
  unfold contribution density abelK abelE
  fun_prop

theorem tilted_ii (n q a : ℕ) (x y : ℝ) : IntervalIntegrable (tilted n q a) volume x y := by
  have hh := (patch_ii n q a (x-a/(q:ℝ)) (y-a/(q:ℝ))).comp_sub_right ((a:ℝ)/q)
  rw [sub_add_cancel,sub_add_cancel] at hh
  exact hh

theorem sum_interval {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} {x y : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume x y) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume x y := by
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum s h

theorem combine_ii (n : ℕ) {f : ℕ → ℕ → ℕ → ℝ → ℝ}
    (h : ∀ n q a x y, IntervalIntegrable (f n q a) volume x y) (x y : ℝ) :
    IntervalIntegrable (combine n f) volume x y :=
  sum_interval _ (f := fun q t => ∑ a ∈ units q, f n q a t)
    fun q _ => sum_interval _ (fun a _ => h n q a x y)

theorem combine_int (n : ℕ) {f : ℕ → ℕ → ℕ → ℝ → ℝ}
    (h : ∀ n q a x y, IntervalIntegrable (f n q a) volume x y) (x y : ℝ) :
    (∫ t in x..y, combine n f t) =
      ∑ q ∈ activeSet (Q n), ∑ a ∈ units q, ∫ t in x..y, f n q a t := by
  unfold combine
  rw [intervalIntegral.integral_finsetSum (f := fun q t => ∑ a ∈ units q, f n q a t)
    (fun q _ => sum_interval _ (fun a _ => h n q a x y))]
  exact sum_congr rfl fun q _ => intervalIntegral.integral_finsetSum (fun a _ => h n q a x y)

theorem combine_eq (h : Size n) :
    (∫ t in r₀ n..(1/4:ℝ), combine n tilted t) =
    (∫ β in -rad n..rad n, combine n patch β) := by
  rw [combine_int n tilted_ii,combine_int n patch_ii]
  refine sum_congr rfl fun q hq => sum_congr rfl fun a ha => ?_
  unfold tilted shift
  rw [intervalIntegral.integral_comp_sub_right (patch n q a) ((a:ℝ)/q),
    intervalIntegral.integral_of_le (sub_le_sub (origin_le h) le_rfl),
    intervalIntegral.integral_of_le (neg_le_self (rad_nonneg _)),← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc,patch,setIntegral_indicator (stripe_meas _ _),
    setIntegral_indicator (stripe_meas _ _),Set.inter_eq_self_of_subset_right (stripe_inside h hq ha),
    Set.inter_eq_self_of_subset_right (stripe_subset (mem_active.mp hq).1.1)]

end Residual
end
