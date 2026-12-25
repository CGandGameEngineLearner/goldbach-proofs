import Conjectures.Goldbach.AtgShortSignedDivisors.Moment
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open scoped ArithmeticFunction.vonMangoldt
variable {n B x d e q t : ℕ} {w : ℝ}

def Q (B n : ℕ) := cut n * V B n
def width (B n e : ℕ) := if e ≤ V B n then cut n else V B n
def cell (B n q e : ℕ) : ℝ :=
  if e ≤ cut n ∧ q/e ≤ width B n e then Λ e * mu (q/e) else 0
def lead (n q : ℕ) := if q ≤ cut n then mu q else 0
def b (B n : ℕ) (w : ℝ) (q : ℕ) :=
  lead n q * (w-l q) - ∑ e ∈ q.divisors, cell B n q e
def v (n x : ℕ) := ∑ d ∈ x.divisors.filter (· ≤ cut n),
  mu d * (l (x/d) - ∑ e ∈ (x/d).divisors.filter (· ≤ cut n), Λ e)
def short (B n x : ℕ) := divSum (Icc 1 (Q B n)) (b B n (l x)) x

theorem Q_cut (h : Ready B n) : cut n ≤ Q B n := Nat.le_mul_of_pos_right _ h.V_one
theorem Q_pos (h : Ready B n) : 1 ≤ Q B n := h.cut_one.trans (Q_cut h)
theorem Q_up (B n : ℕ) : (Q B n:ℝ) * L n^B ≤ X n^500 := by
  rw [Q,Nat.cast_mul,mul_assoc,show 500=250+250 by decide,pow_add]
  exact mul_le_mul (cut_up _) ((V_up B n).trans (cut_up n))
    (mul_nonneg (by positivity) (pow_nonneg (L_pos _).le _))
    (pow_nonneg (by unfold X; positivity) _)

theorem Q_x (B n : ℕ) : (Q B n:ℝ) ≤ X n^500 :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (L_one _))).trans (Q_up B n)
theorem Q_n (h : Size n) (B : ℕ) : Q B n ≤ n := by
  exact_mod_cast (Q_x B n).trans (h.xpow (by decide))
theorem Q_sqrt (h : Size n) (B : ℕ) : (Q B n:ℝ) * L n^B ≤ Real.sqrt n := by
  refine (Q_up B n).trans ?_
  rw [Real.le_sqrt (pow_nonneg h.xp.le _) (Nat.cast_nonneg _),← pow_mul]
  exact (X_pow n).le

theorem width_low (B n e : ℕ) : V B n ≤ width B n e := by
  unfold width; split <;> first | exact V_le _ _ | exact le_rfl
theorem width_up (B n e : ℕ) : width B n e ≤ cut n := by
  unfold width; split <;> first | exact V_le _ _ | exact le_rfl

theorem width_Q (he : e ∈ Icc 1 (cut n)) (B : ℕ) : width B n e ≤ Q B n / e := by
  rw [Nat.le_div_iff_mul_le (mem_Icc.mp he).1,Q,width]
  split
  · exact Nat.mul_le_mul_left _ (by assumption)
  · rw [mul_comm]; exact Nat.mul_le_mul_right _ (mem_Icc.mp he).2

theorem Icc_trunc (h : d ≤ x) : (Icc 1 x).filter (· ≤ d) = Icc 1 d := by
  ext k; simp only [mem_filter,mem_Icc]; omega

theorem cell_row (B n e : ℕ) (f : ℕ → ℝ) (he : e ∈ Icc 1 (Q B n)) :
    (∑ d ∈ Icc 1 (Q B n/e), cell B n (e*d) e * f (e*d)) =
      if e ≤ cut n then ∑ d ∈ Icc 1 (width B n e), Λ e * mu d * f (e*d) else 0 := by
  have he1 := (mem_Icc.mp he).1
  by_cases hu : e ≤ cut n
  · rw [ite_eq_left hu,← Icc_trunc (width_Q (mem_Icc.mpr ⟨he1,hu⟩) B),sum_filter]
    simp only [cell,Nat.mul_div_cancel_left _ he1,hu,true_and,ite_mul,zero_mul]
  · simp [cell,hu]

theorem fold_box (h : Ready B n) (w : ℝ) (f : ℕ → ℝ) :
    (∑ q ∈ Icc 1 (Q B n), b B n w q * f q) =
      (∑ d ∈ Icc 1 (cut n), mu d * (w-l d) * f d) -
      ∑ e ∈ Icc 1 (cut n), ∑ d ∈ Icc 1 (width B n e), Λ e * mu d * f (e*d) := by
  simp only [b,sub_mul,sum_sub_distrib,sum_mul]
  congr 1
  · simp only [lead,ite_mul,zero_mul]
    rw [← sum_filter,Icc_trunc (Q_cut h)]
  · rw [div_sum]
    rw [show _ = ∑ e ∈ Icc 1 (Q B n), if e ≤ cut n then
          ∑ d ∈ Icc 1 (width B n e), Λ e * mu d * f (e*d) else 0 from
        sum_congr rfl (fun e he => cell_row B n e f he)]
    rw [← sum_filter,Icc_trunc (Q_cut h)]

theorem b_affine (B n q : ℕ) (w : ℝ) :
    b B n w q = b B n 0 q + lead n q * w := by unfold b; ring

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open scoped ArithmeticFunction.vonMangoldt
variable {n B x d e q t : ℕ}

def block (x e m : ℕ) := ∑ d ∈ Icc 1 m, if e*d ∣ x then Λ e * mu d else 0

theorem divisor_set (hx : 1 ≤ x) (n : ℕ) :
    x.divisors.filter (· ≤ n) = (Icc 1 n).filter (· ∣ x) := by
  ext d
  simp only [mem_filter,mem_Icc,Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hx,h.2⟩,h.1.1⟩,
    fun h => ⟨⟨h.2,Nat.ne_of_gt hx⟩,h.1.2⟩⟩

theorem l_div (hx : 1 ≤ x) (hd : d ∣ x) : l (x/d) = l x - l d := by
  have hp := Nat.pos_of_dvd_of_pos hd hx
  simp only [l,Nat.cast_div hd (by positivity : (d:ℝ) ≠ 0),Real.log_div
    (by positivity : (x:ℝ) ≠ 0) (by positivity : (d:ℝ) ≠ 0)]

theorem v_open (hx : 1 ≤ x) (n : ℕ) :
    v n x = (∑ d ∈ Icc 1 (cut n), if d ∣ x then mu d * (l x - l d) else 0) -
      ∑ e ∈ Icc 1 (cut n), block x e (cut n) := by
  rw [v,divisor_set hx,sum_filter]
  unfold block
  rw [sum_comm (s := Icc 1 (cut n)) (t := Icc 1 (cut n)),← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  by_cases h : d ∣ x
  · rw [ite_eq_left h,ite_eq_left h,l_div hx h,mul_sub,divisor_set
      (Nat.div_pos (Nat.le_of_dvd hx h) (mem_Icc.mp hd).1),sum_filter,mul_sum]
    congr 1
    refine sum_congr rfl fun e _ => ?_
    simp only [Nat.dvd_div_iff_mul_dvd h,mul_comm d e,ite_mul,zero_mul,mul_comm (mu d)]
  · rw [ite_eq_right h,ite_eq_right h,zero_sub,eq_neg_iff_add_eq_zero,zero_add]
    exact sum_eq_zero fun e _ => ite_eq_right fun h1 => h ((dvd_mul_left d e).trans h1)

theorem short_open (h : Ready B n) (x : ℕ) :
    short B n x = (∑ d ∈ Icc 1 (cut n), if d ∣ x then mu d * (l x - l d) else 0) -
      ∑ e ∈ Icc 1 (cut n), block x e (width B n e) := by
  have hh := fold_box h (l x) (fun q => if q ∣ x then 1 else 0)
  simpa only [short,divSum,block,mul_ite,mul_one,mul_zero] using hh

theorem block_sub (B n x e : ℕ) (he : e ≤ cut n) :
    block x e (cut n) - block x e (width B n e) =
      if e ∈ zone B n then
        (if e ∣ x then Λ e * divSum (zone B n) mu (x/e) else 0) else 0
      := by
    by_cases hv : e ≤ V B n
    · have hn : e ∉ zone B n := fun h => (mem_Ioc.mp h).1.not_ge hv
      rw [width,ite_eq_left hv,sub_self,ite_eq_right hn]
    have h1 : e ∈ zone B n := mem_Ioc.mpr ⟨lt_of_not_ge hv,he⟩
    rw [width,ite_eq_right hv,ite_eq_left h1,block,block,← sum_sdiff_eq_sub
      (Icc_subset_Icc le_rfl (V_le B n))]
    have hz : Icc 1 (cut n) \ Icc 1 (V B n) = zone B n := by
      ext d; simp [zone]; omega
    rw [hz]
    by_cases hx : e ∣ x
    · rw [ite_eq_left hx,divSum,mul_sum]
      exact sum_congr rfl fun d _ => by simp only [Nat.dvd_div_iff_mul_dvd hx,mul_ite,mul_zero]
    · rw [ite_eq_right hx]
      exact sum_eq_zero fun d _ => ite_eq_right fun hh => hx ((dvd_mul_right e d).trans hh)


theorem v_eq (h : Ready B n) (hx : 1 ≤ x) : v n x = short B n x - corner B n x := by
  rw [v_open hx,short_open h,sub_sub,corner]
  congr 1
  rw [← sub_eq_iff_eq_add',← sum_sub_distrib]
  have eq : (Icc 1 (cut n)).filter (· ∈ zone B n) = zone B n := by
    ext d
    exact mem_filter.trans ⟨And.right,fun h => ⟨zone_sub _ _ h,h⟩⟩
  conv_rhs => arg 1; rw [← eq]
  rw [sum_filter]
  exact sum_congr rfl fun e he => block_sub B n x e (mem_Icc.mp he).2

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open scoped ArithmeticFunction.vonMangoldt
variable {n B x d e q t z : ℕ} {w : ℝ}

theorem τ_nn (d : ℕ) : 0 ≤ τ d := Nat.cast_nonneg _
theorem Size.τX (h : Size n) (hd : 1 ≤ d) (hdn : d ≤ n) : τ d ≤ X n :=
  (le_self_pow₀ (τ_one hd) (by decide : 100 ≠ 0)).trans (h.divisor d hd hdn)

theorem l_nn (x : ℕ) : 0 ≤ l x := log_natCast_nonneg _
theorem l_le (hx : 1 ≤ x) (hxn : x ≤ n) : l x ≤ L n :=
  (Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hxn)).trans
    (le_add_of_nonneg_left zero_le_one)
theorem l_abs (hx : 1 ≤ x) (hxn : x ≤ n) : |l x| ≤ L n := by
  rw [abs_of_nonneg (l_nn x)]; exact l_le hx hxn
theorem Λ_le (hx : 1 ≤ x) (hxn : x ≤ n) : Λ x ≤ L n :=
  ArithmeticFunction.vonMangoldt_le_log.trans (l_le hx hxn)

theorem harm_le_L (z : ℕ) : harm (Icc 1 z) ≤ L z := by
  rw [harm_eq]; exact harmonic_le_one_add_log _
theorem harm_Icc (hz : 1 ≤ z) (hzn : z ≤ n) : harm (Icc 1 z) ≤ L n :=
  (harm_le_L z).trans (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hz)
    (Nat.cast_le.mpr hzn)) _)

theorem harm_mult (hz : 1 ≤ z) (hzn : z ≤ n) (t : ℕ) :
    harm ((Icc 1 z).filter (t ∣ ·)) ≤ L n / t := by
  have hd : down (Icc 1 z) := by
    intro k hk
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    exact ⟨hk1,fun e he => mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos he hk1,
      (Nat.le_of_dvd hk1 he).trans hk2⟩⟩
  rw [div_eq_inv_mul]
  exact (harm_mul hd t).trans (mul_le_mul_of_nonneg_left (harm_Icc hz hzn) (by positivity))

theorem Λ_harm (hz : 1 ≤ z) (hzn : z ≤ n) :
    ∑ e ∈ Icc 1 z, Λ e / e ≤ L n^2 := by
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harm_Icc hz hzn) (L_pos n).le)
  rw [harm,mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (Λ_le (mem_Icc.mp he).1
    ((mem_Icc.mp he).2.trans hzn)) (by positivity)

theorem phi_pos (ht : 1 ≤ t) : 0 < (t.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr ht)
theorem phi_inv (ht : 1 ≤ t) : 1/(t.totient:ℝ) ≤ τ t / t := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr ht),one_div,inv_mul_eq_div]
  exact MVTail.ratio_le_card ht
theorem r_le (ht : 1 ≤ t) : |ACorr.r t| ≤ τ t / t := by
  change |mu t / (t.totient:ℝ)| ≤ _
  rw [abs_div,abs_of_nonneg (phi_pos ht).le]
  exact (div_le_div_of_nonneg_right (mu_le _) (phi_pos ht).le).trans (phi_inv ht)

theorem lead_le (n q : ℕ) : |lead n q| ≤ 1 := by
  unfold lead
  split
  · exact mu_le q
  · norm_num

theorem cell_le (B : ℕ) (he : e ∈ q.divisors) (hq : q ≤ n) :
    |cell B n q e| ≤ L n := by
  unfold cell
  split
  · rw [abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (mu_le _)).trans (Λ_le (Nat.pos_of_mem_divisors he) ((Nat.divisor_le he).trans hq))
  · rw [abs_zero]; exact (L_pos n).le

theorem b_le (B : ℕ) (hw : |w| ≤ L n) (hq : 1 ≤ q) (hqn : q ≤ n) :
    |b B n w q| ≤ 3*L n*τ q := by
  unfold b
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have ht : |lead n q| * |w-l q| ≤ L n+L n :=
    (mul_le_of_le_one_left (abs_nonneg _) (lead_le n q)).trans
      ((abs_sub _ _).trans (add_le_add hw (l_abs hq hqn)))
  have hc := (abs_sum_le_sum_abs (cell B n q) q.divisors).trans
    (sum_le_card_nsmul _ _ (L n) (fun _ he => cell_le B he hqn))
  rw [nsmul_eq_mul] at hc
  change _ ≤ τ q * L n at hc
  linarith only [ht,hc,mul_le_mul_of_nonneg_left (τ_one hq) (L_pos n).le]

theorem b_X (h : Size n) (B : ℕ) (hw : |w| ≤ L n) (hq : 1 ≤ q) (hqn : q ≤ n) :
    |b B n w q| ≤ X n^2 := by
  have hl : 3*L n ≤ X n :=
    (mul_le_mul_of_nonneg_right (by linarith only [h.large] : 3 ≤ L n) (L_pos n).le).trans
      ((sq (L n)).symm.le.trans (h.lpow (by decide)))
  exact (b_le B hw hq hqn).trans
    ((mul_le_mul hl (h.τX hq hqn) (τ_nn _) h.xp.le).trans_eq (sq _).symm)

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open scoped ArithmeticFunction.vonMangoldt
variable {n B x d e q t z : ℕ} {w : ℝ}

def strip (t e : ℕ) := t/(t.gcd e)
def Vt (B n : ℕ) (w : ℝ) (t : ℕ) := loc (Icc 1 (Q B n)) (b B n w) t
def mean (B n : ℕ) (w : ℝ) :=
  ∑ q ∈ (Icc 1 (Q B n)).filter (fun q => q.Coprime n), b B n w q / (q.totient:ℝ)
def Lcell (B n t e : ℕ) :=
  Λ e / e * loc (Icc 1 (width B n e)) mu (strip t e)

theorem strip_pos (ht : 1 ≤ t) (e : ℕ) : 1 ≤ strip t e :=
  Nat.div_pos (Nat.le_of_dvd ht (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left e ht)

theorem strip_dvd (ht : 1 ≤ t) (e d : ℕ) :
    t ∣ e*d ↔ strip t e ∣ d := by
  have hg := Nat.gcd_pos_of_pos_left e ht
  have hh := Nat.coprime_div_gcd_div_gcd hg
  rw [strip,← hh.dvd_mul_left (n:=d)]
  have eq : t.gcd e * (e/(t.gcd e)*d) = e*d := by
    rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact ⟨fun h => Nat.dvd_of_mul_dvd_mul_left hg (by
      rw [eq,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]; exact h),fun h => by
    have hh := Nat.mul_dvd_mul_left (t.gcd e) h
    rwa [eq,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hh⟩

theorem Vt_log (z t : ℕ) (w : ℝ) :
    (∑ d ∈ Icc 1 z, mu d * (w-l d) * (if t ∣ d then 1/(d:ℝ) else 0)) =
    (w-l z)*loc (Icc 1 z) mu t + Vmult.R z t id := by
  rw [loc,Vmult.R,mul_sum,← sum_add_distrib,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : t ∣ d
  · simp only [hd,ite_true,id_eq,Vmult.M,mu,l]
    ring
  · simp [hd]

theorem Vt_cell (ht : 1 ≤ t) (B n e : ℕ) :
    (∑ d ∈ Icc 1 (width B n e), Λ e * mu d *
      (if t ∣ e*d then 1/((e*d:ℕ):ℝ) else 0)) = Lcell B n t e := by
  rw [Lcell,loc,mul_sum,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : strip t e ∣ d
  · rw [ite_eq_left ((strip_dvd ht e d).mpr hd),ite_eq_left hd,Nat.cast_mul]
    ring
  · rw [ite_eq_right (mt (strip_dvd ht e d).mp hd),ite_eq_right hd,mul_zero]

theorem Vt_formula (h : Ready B n) (ht : 1 ≤ t) (w : ℝ) :
    Vt B n w t = (w-l (cut n))*loc (Icc 1 (cut n)) mu t + Vmult.R (cut n) t id -
      ∑ e ∈ Icc 1 (cut n), Lcell B n t e := by
  have hh := fold_box h w (fun q => if t ∣ q then 1/(q:ℝ) else 0)
  rw [Vt_log] at hh
  simp_rw [Vt_cell ht] at hh
  rw [← hh,Vt,loc,sum_filter]
  exact sum_congr rfl fun q _ => by simp [mul_ite,div_eq_mul_inv]

theorem mean_formula (n B : ℕ) (w : ℝ) :
    mean B n w = ∑ t ∈ Icc 1 (Q B n), ACorr.c n t * ACorr.r t * Vt B n w t := by
  have h1 := (ACorr.dense n 1 (Q B n) (b B n w) (fun _ => 0)
    (by decide) (Nat.coprime_one_left _)).1
  have he : (Icc 1 (Q B n)).filter (fun t => t.Coprime 1) = Icc 1 (Q B n) :=
    filter_eq_self.mpr fun _ _ => Nat.coprime_one_right _
  simpa only [mean,Vt,loc,one_mul,he,Nat.totient_one,Nat.cast_one,div_one]
    using h1

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open scoped ArithmeticFunction.vonMangoldt
variable {n B x d e q t z : ℕ} {w : ℝ}

theorem deep_le (h : Ready B n) (hx : (t:ℝ) ≤ X n^10) (hz : V B n ≤ z) :
    (t:ℝ)*X n^100 ≤ z := by
  refine (mul_le_mul_of_nonneg_right hx (pow_nonneg h.xp.le _)).trans ?_
  rw [← pow_add]
  exact (pow_le_pow_right₀ h.x1 (by decide : 10+100 ≤ 247)).trans
    (h.V_low.trans (Nat.cast_le.mpr hz))

theorem deep_t (h : Ready B n) (hx : (t:ℝ) ≤ X n^10) : t ≤ V B n :=
  Nat.cast_le.mp (hx.trans ((pow_le_pow_right₀ h.x1 (by decide : 10 ≤ 247)).trans h.V_low))

theorem deep_err (h : Ready B n) (ht : 1 ≤ t) (hx : (t:ℝ) ≤ X n^10) (hz : V B n ≤ z) :
    scaleErr n z t ≤ 1/X n^40 := by
  have hl := L_pos n
  have hp := h.xp
  have hu := h.τX ht (Nat.cast_le.mp (hx.trans (h.xpow (by decide))))
  have hv : L n * τ t^2 / t ≤ X n^3 := by
    refine (div_le_self (by positivity) (Nat.one_le_cast.mpr ht)).trans ?_
    rw [show 3 = 2+1 by decide,pow_succ (X n) 2]
    exact (mul_le_mul h.xL (pow_le_pow_left₀ (τ_nn _) hu 2)
      (sq_nonneg _) hp.le).trans_eq (mul_comm _ _)
  unfold scaleErr
  have hw := wt_le (h.V_one.trans hz) h.x1 (deep_le h hx hz)
  refine (mul_le_mul hv hw (by unfold Vmult.wt; positivity) (by positivity)).trans ?_
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_add]
  exact pow_le_pow_right₀ h.x1 (by decide)

theorem approx_deep (h : Ready B n) (ha : Approx n) (ht : 1 ≤ t)
    (hx : (t:ℝ) ≤ X n^10) (hz : V B n ≤ z) :
    |loc (Icc 1 z) mu t| ≤ 1/X n^40 ∧ |Vmult.R z t id - ACorr.r t| ≤ 1/X n^40 := by
  obtain ⟨h1,h2⟩ := ha z t ht ((deep_t h hx).trans hz)
  exact ⟨h1.trans (deep_err h ht hx hz),h2.trans (deep_err h ht hx hz)⟩

theorem Lcell_deep (h : Ready B n) (ha : Approx n) (ht : 1 ≤ t)
    (hx : (t:ℝ) ≤ X n^10) :
    |∑ e ∈ Icc 1 (cut n), Lcell B n t e| ≤ L n^2 * (1/X n^40) := by
  have hp := h.xp
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Λ_harm h.cut_one h.cut_n) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun e _ => ?_
  have hx' : (strip t e:ℝ) ≤ X n^10 := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hx
  have hn := div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n:=e)) (Nat.cast_nonneg e)
  rw [Lcell,abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (approx_deep h ha (strip_pos ht e) hx' (width_low B n e)).1 hn

theorem approx_algebra {a b c d e δ R : ℝ} (ha : |a| ≤ 2*R) (hb : |b| ≤ δ)
    (hc : |c-e| ≤ δ) (hd : |d| ≤ R^2*δ) :
    |a*b+c-d-e| ≤ (2*R+1+R^2)*δ := by
  rw [show a*b+c-d-e = a*b+(c-e)-d by ring]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add (show |a*b| ≤ 2*R*δ from ?_) hc)) hd).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem Vt_small (h : Ready B n) (ha : Approx n) (ht : 1 ≤ t)
    (hx : (t:ℝ) ≤ X n^10) (hw : |w| ≤ L n) :
    |Vt B n w t - ACorr.r t| ≤ 1/X n^6 := by
  have hp := h.xp
  have hl := L_pos n
  have hu : |w-l (cut n)| ≤ 2*L n :=
    (abs_sub _ _).trans ((add_le_add hw (l_abs h.cut_one h.cut_n)).trans_eq (two_mul _).symm)
  obtain ⟨h1,h2⟩ := approx_deep h ha ht hx (V_le B n)
  rw [Vt_formula h ht]
  refine (approx_algebra hu h1 h2 (Lcell_deep h ha ht hx)).trans ?_
  have h3 : 2*L n+1+L n^2 ≤ X n := by
    refine le_trans ?_ (h.lpow (by decide : 3 ≤ 1000))
    have hh := h.large
    nlinarith only [hh, mul_le_mul_of_nonneg_left hh hl.le,mul_le_mul_of_nonneg_left hh (sq_nonneg (L n))]
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (h.xstep h3 6).trans (pow_le_pow_right₀ h.x1 (by decide))

theorem Vt_crude (h : Ready B n) (t : ℕ) (hw : |w| ≤ L n) :
    |Vt B n w t| ≤ X n^3 / t := by
  have hp := h.xp
  have hh := Q_n h.toSize B
  unfold Vt loc
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ X n^2 * harm ((Icc 1 (Q B n)).filter (t ∣ ·)) := by
      rw [harm,mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp hq).1
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q),← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (b_X h.toSize B hw ha (hb.trans hh)) (by positivity)
    _ ≤ X n^2 * (L n / t) := mul_le_mul_of_nonneg_left (harm_mult (Q_pos h) hh t) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_div_assoc,show 3=2+1 by decide,pow_succ]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.xL (sq_nonneg _)) (by positivity)

theorem Vt_est (h : Ready B n) (ha : Approx n) (ht : 1 ≤ t) (htn : t ≤ n)
    (hw : |w| ≤ L n) : |Vt B n w t - ACorr.r t| ≤ 1/X n^6 := by
  rcases le_total (t:ℝ) (X n^10) with hx|hx
  · exact Vt_small h ha ht hx hw
  have hp := h.xp
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  refine (abs_sub _ _).trans ((add_le_add (Vt_crude h t hw) (r_le ht)).trans ?_)
  rw [← add_div,div_le_div_iff₀ ht' (by positivity),one_mul]
  have h1 := (h.τX ht htn).trans (le_self_pow₀ h.x1 (by decide : 3 ≠ 0))
  have h2 : X n^3 + τ t ≤ X n^4 := by
    exact (add_le_add le_rfl h1).trans ((two_mul _).symm.le.trans
      (h.xstep (by linarith only [h.xbig] : 2 ≤ X n) 3))
  refine (mul_le_mul_of_nonneg_right h2 (pow_nonneg hp.le _)).trans ?_
  rw [← pow_add]
  exact hx

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open ArithmeticFunction
variable {n B x d e q t z : ℕ} {w : ℝ}

theorem gcd_set (hn : 1 ≤ n) (t : ℕ) :
    (t.gcd n).divisors = n.divisors.filter (· ∣ t) := by
  ext d
  have hg := Nat.gcd_pos_of_pos_right t hn
  simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hg.ne',show n ≠ 0 by omega,and_comm]

theorem c_divisors (hn : 1 ≤ n) (t : ℕ) :
    |ACorr.c n t| ≤ ∑ d ∈ n.divisors.filter (· ∣ t), (d:ℝ) := by
  rw [ACorr.c,gcd_set hn]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  exact mul_le_of_le_one_right (by positivity) (mu_le _)

theorem c_harm (hn : 1 ≤ n) (hz : 1 ≤ z) (hzn : z ≤ n) :
    ∑ t ∈ Icc 1 z, |ACorr.c n t| / t ≤ τ n * L n := by
  calc
    _ ≤ ∑ t ∈ Icc 1 z, (∑ d ∈ n.divisors.filter (· ∣ t), (d:ℝ)) / t :=
      sum_le_sum fun t _ => div_le_div_of_nonneg_right (c_divisors hn t) (by positivity)
    _ = ∑ d ∈ n.divisors, (d:ℝ)*harm ((Icc 1 z).filter (d ∣ ·)) := by
      simp_rw [sum_div,sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      simp [harm,sum_filter,mul_sum,ite_div,mul_ite,div_eq_mul_inv]
    _ ≤ ∑ _d ∈ n.divisors, L n := by
      refine sum_le_sum fun d hd => ?_
      have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
      exact (mul_le_mul_of_nonneg_left (harm_mult hz hzn d) hp.le).trans_eq (by field_simp)
    _ = _ := by rw [sum_const,nsmul_eq_mul,τ]

theorem c_equal (ht : 1 ≤ t) (n : ℕ) : ACorr.c n t = BinaryRamanujanEuler.c t n := by
  rw [ACorr.c,BinaryRamanujanEuler.c,Nat.gcd_comm,gcd_set ht]

theorem cr_eq (ht : 1 ≤ t) (n : ℕ) :
    ACorr.c n t * ACorr.r t * ACorr.r t = BinaryRamanujanEuler.a n t := by
  rw [c_equal ht,BinaryRamanujanEuler.a,ACorr.r]
  by_cases h : Squarefree t
  · have hu : (moebius t:ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree h
    rw [ite_eq_left h,mul_assoc,← sq,div_pow,hu]
    ring
  · rw [ite_eq_right h,moebius_eq_zero_of_not_squarefree h]
    simp

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
variable {n B x d e q t z : ℕ} {w : ℝ}

def series (B n : ℕ) := ∑ q ∈ Icc 1 (Q B n), BinaryRamanujanEuler.a n q
def Sigma (n : ℕ) := MVTail.singular (n/2)

theorem term_err (h : Ready B n) (ha : Approx n) (hw : |w| ≤ L n)
    (ht : t ∈ Icc 1 (Q B n)) :
    |ACorr.c n t * ACorr.r t * Vt B n w t - BinaryRamanujanEuler.a n t| ≤
      |ACorr.c n t| / t * (1/X n^5) := by
  obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
  have htn := ht2.trans (Q_n h.toSize B)
  have hp := h.xp
  rw [← cr_eq ht1,← mul_sub,abs_mul,abs_mul]
  have hr := (r_le ht1).trans (div_le_div_of_nonneg_right (h.τX ht1 htn) (Nat.cast_nonneg _))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hr (abs_nonneg _)) (Vt_est h ha ht1 htn hw)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show 6 = 5+1 by decide,pow_succ (X n) 5]
  field_simp

theorem series_approx (h : Ready B n) (ha : Approx n) (hw : |w| ≤ L n) :
    |mean B n w - series B n| ≤ 1/X n^3 := by
  have hp := h.xp
  rw [mean_formula,series,← sum_sub_distrib]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => term_err h ha hw ht)).trans ?_
  rw [← sum_mul]
  have hh := (c_harm h.pos (Q_pos h) (Q_n h.toSize B)).trans
    (mul_le_mul (h.τX h.pos le_rfl) h.xL (L_pos n).le hp.le)
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1/X n^5)).trans_eq ?_
  field_simp

theorem series_spec (h : Size n) (hn : Even n) :
    HasSum (fun k => BinaryRamanujanEuler.a n (k+1)) (Sigma n) := by
  have hh := MVTail.series_spec (show 0 < n/2 by have := h.big; omega)
  rw [Nat.mul_div_cancel' hn.two_dvd] at hh
  exact hh

def Tail (n : ℕ) := ∀ q : ℕ, X n^10 ≤ (q:ℝ) → Even n →
  |(∑ t ∈ Icc 1 q, BinaryRamanujanEuler.a n t) - Sigma n| ≤ 1/X n^3

theorem tail_ev : ∀ᶠ n : ℕ in atTop, Tail n := by
  obtain ⟨K,hK,hh⟩ := MVTail.weighted_mean (1/1000) (by norm_num)
  filter_upwards [sizes,X_top.eventually_ge_atTop (4*K)] with n h hk q hq hn
  have hp := h.xp
  have hq' : 0 < (q:ℝ) := (pow_pos hp 10).trans_le hq
  refine (MVTail.partial_error _ (K*X n) _ (by positivity)
    (fun T => hh n T h.pos) (series_spec h hn) q (Nat.cast_pos.mp hq')).trans ?_
  rw [div_le_div_iff₀ hq' (by positivity),one_mul,← mul_assoc, mul_assoc (4*K),← pow_succ']
  exact (h.xstep hk 4).trans ((pow_le_pow_right₀ h.x1 (by decide)).trans hq)

theorem mean_close (h : Ready B n) (ha : Approx n) (ht : Tail n) (hn : Even n)
    (hw : |w| ≤ L n) : |mean B n w - Sigma n| ≤ 1/X n^2 := by
  have hp := h.xp
  have hq := (pow_le_pow_right₀ h.x1 (by decide : 10 ≤ 249)).trans
    (h.cut_low.trans (Nat.cast_le.mpr (Q_cut h)))
  refine (abs_sub_le _ (series B n) _).trans ((add_le_add
    (series_approx h ha hw) (ht (Q B n) hq hn)).trans ?_)
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact h.xstep (by linarith only [h.xbig] : 1+1 ≤ X n) 2

end ShortSigned
end

noncomputable section
namespace ShortSigned
open Finset Filter Real AtgDiag
open BinaryRamanujanEuler
variable {n B p : ℕ}

def localFactor (n : ℕ) :=
  ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2)

theorem base_range (p : ℕ) : 0 ≤ base p ∧ base p ≤ 1 := by
  unfold base
  split
  · rename_i h
    have hp : 2 < (p:ℝ) := by exact_mod_cast h.2
    have hx : 1 ≤ ((p:ℝ)-1)^2 := one_le_pow₀ (by linarith)
    exact ⟨sub_nonneg.mpr (div_le_self zero_le_one hx), sub_le_self _ (by positivity)⟩
  · norm_num

theorem base_bound : (∏' p, base p) ≤ 45/64 := by
  apply le_of_tendsto MVTail.base_converges.hasProd.tendsto_prod_nat
  filter_upwards [eventually_ge_atTop 6] with k hk
  have hs : ({3,5} : Finset ℕ) ⊆ range k := by
    intro i hi
    simp at hi
    rw [mem_range]
    omega
  rw [← prod_sdiff hs]
  have h1 : (∏ p ∈ ({3,5} : Finset ℕ), base p) = 45/64 := by
    norm_num [base,Nat.prime_three,show Nat.Prime 5 by decide]
  rw [h1]
  apply mul_le_of_le_one_left (by norm_num)
  exact (prod_le_prod₀ (fun i _ => (base_range i).1)
    (fun i _ => (base_range i).2)).trans_eq (by simp)

theorem local_one (n : ℕ) : 1 ≤ localFactor n := by
  apply one_le_prod₀
  intro p hp
  have ht : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem sigma_bounds (h : Size n) (hn : Even n) :
    0 ≤ Sigma n ∧ Sigma n ≤ 45/32 * localFactor n := by
  have he := MVTail.prime_factors_two (n/2) (by have := h.big; omega)
  rw [Nat.mul_div_cancel' hn.two_dvd] at he
  rw [Sigma,MVTail.singular,← he]
  have ht := zero_le_one.trans (local_one n)
  refine ⟨mul_nonneg (mul_nonneg zero_le_two (tprod_nonneg (fun p => (base_range p).1))) ht,?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [base_bound]) ht

end ShortSigned
end
