import Conjectures.Collatz.InverseSublinearBias.Window
import Conjectures.Collatz.InverseSublinearBias.Moments

noncomputable section
open Finset
namespace SubBias

def windowToll (r w : ℕ) := toll r + (r:ℝ)^2 * (toll r * 2^w)
def denom (r i : ℕ) : ℝ := 3^(r+2+i)
def Rebate (r s w : ℕ) (v : ℝ) (cut : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ cut i) ∧ ∀ i < r-1, ∀ b : ℤ,
    ‖amp 1 w (2^s*((v+b)/denom r i))‖ ≤ w - cut i

variable {r s w t h n : ℕ} {x v p : ℝ} {cut : ℕ → ℝ} {z : ℤ}

lemma windowToll_ge (r w : ℕ) : toll r ≤ windowToll r w :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg (toll_nonneg _) (by positivity)))

lemma windowToll_nonneg (r w : ℕ) : 0 ≤ windowToll r w :=
  (toll_nonneg r).trans (windowToll_ge ..)

lemma denom_pos (r i : ℕ) : 0 < denom r i := by unfold denom; positivity

lemma window_of_rebate (hv : v = z-2*x) (hb : Rebate r s w v cut) (b : ℕ → ℕ) :
    Window (3^r) (r-1) s w (fun a => freq r x a (b a)) cut := by
  refine ⟨hb.1,?_⟩
  intro i hi a _
  have he : 3^(r-1-i-1)*(2^s*freq r x a (b a)) =
      2^s*((v+↑(-(z+2*a+2*3^r*b a):ℤ))/denom r i) := by
    rw [hv,← mul_div_assoc]
    apply (eq_div_iff (denom_pos ..).ne').mpr
    have g : 3^(r-1-i-1)*denom r i = (3:ℝ)^(2*r) := by
      rw [denom,← pow_add,show r-1-i-1+(r+2+i)=2*r by omega]
    push_cast
    linear_combination
      (2:ℝ)^s * freq r x a (b a) * g + (2:ℝ)^s * freq_formula r x a (b a)
  rw [he]
  exact hb.2 i hi _

lemma bonus_zero (hw : 0 < w) (h : s+w+t+1 < r) (cut : ℕ → ℝ) :
    bonus (r-1) s t cut = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : i ≤ s
  · rw [Nat.choose_eq_zero_of_lt (by omega : t < r-1-i-1),Nat.cast_zero,mul_zero,zero_mul]
  rw [Nat.choose_eq_zero_of_lt (by omega : s < i),Nat.cast_zero,zero_mul,zero_mul]

lemma row_one (r h : ℕ) (x : ℝ) : row r h (fun _ => 1) x =
    ∑ a ∈ range (3^r), cap r h (root r x a) := by simp [row]

lemma rebate_row (hr : 29 ≤ r) (hw : 0 < w) (hv : v = z-2*x)
    (hb : Rebate r s w v cut) (t : ℕ) :
    row r (s+w+t+1) (fun _ => 1) x + bonus (r-1) s t cut ≤
      ways r (s+w+t+1) + windowToll r w * minor r (s+w+t+1) := by
  rw [row_one]
  by_cases h : s+w+t+1 < r
  · rw [bonus_zero hw h,add_zero]
    exact (cap_sum (by omega) ..).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (windowToll_ge ..) (minor_nonneg ..)))
  obtain ⟨b,e⟩ := cap_reps r (s+w+t) x
  simp_rw [e]
  refine (window_sum (by positivity) (band_pos r) (by omega : 28 ≤ r-1)
    (freq_sep (by omega) x b) (window_of_rebate hv hb b) t).trans ?_
  rw [ways,ite_eq_right (by omega),Nat.add_sub_cancel]
  apply add_le_add le_rfl
  have err : pairCost (3^r) (band r) (r-1) (s+w+t) =
      toll r * minor r (s+w+t+1) := by
    rw [pairCost,toll,minor,ite_eq_right h,Nat.sub_add_cancel (by omega : 1 ≤ r),
        Nat.cast_succ,show r-1-6=r-7 by omega]
  rw [err,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,sub_add_cancel,windowToll,add_mul]
  refine le_add_of_nonneg_of_le (mul_nonneg (toll_nonneg _) (minor_nonneg ..)) ?_
  exact le_of_eq (by ring)

def refund (r s w h : ℕ) (cut : ℕ → ℝ) : ℝ :=
  if s+w+1 ≤ h then bonus (r-1) s (h-(s+w+1)) cut else 0

lemma row_refund (hr : 29 ≤ r) (hw : 0 < w) (hv : v = z-2*x)
    (hb : Rebate r s w v cut) (h : ℕ) :
    row r h (fun _ => 1) x + refund r s w h cut ≤ ways r h + windowToll r w * minor r h := by
  unfold refund
  split
  next hh =>
    have u := rebate_row hr hw hv hb (h-(s+w+1))
    rw [show s+w+(h-(s+w+1))+1=h by omega] at u
    exact u
  · rw [row_one,add_zero]
    exact (cap_sum (by omega) ..).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (windowToll_ge ..) (minor_nonneg ..)))

lemma u1_pay (hr : 29 ≤ r) (hw : 0 < w) (hv : v = z-2*x) (hb : Rebate r s w v cut)
    (hp : 0 ≤ p) (hq : p ≤ 1) (n : ℕ) :
    U p r n 1 x + (∑ h ∈ range (n+1), wt p r h * refund r s w h cut) ≤
      1 + windowToll r w * (price r * p^6) := by
  refine le_trans ?_ (add_le_add (prob_le hp hq (by omega : 0 < r) n)
    (mul_le_mul_of_nonneg_left (dust_sum hp hq (by omega) n) (windowToll_nonneg ..)))
  rw [U,U,kernel,← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro h _
  rw [← mul_add,prob,dust,mul_left_comm (windowToll r w),← mul_add]
  exact mul_le_mul_of_nonneg_left (row_refund hr hw hv hb h) (wt_nonneg hp hq ..)

def winning (p : ℝ) (r s : ℕ) (cut : ℕ → ℝ) :=
  ∑ i ∈ range (r-1), bp p s i * cut i

lemma refund_one (p : ℝ) (hw : 0 < w) {i : ℕ} (hi : i < r-1) (s t : ℕ) (c : ℝ) :
    wt p r (s+w+t+1) * ((s.choose i:ℝ)*t.choose (r-1-i-1)*c) =
      (p*(1-p)^(w-1))*(bp p s i*c)*(p*bp p t (r-1-i-1)) := by
  by_cases hs : i ≤ s
  · by_cases ht : r-1-i-1 ≤ t
    · have e : s+w+t+1-r = (w-1)+(s-i)+(t-(r-1-i-1)) := by omega
      have g : r = 1+i+(1+(r-1-i-1)) := by omega
      rw [wt,e,pow_add,pow_add]
      conv_lhs => lhs; lhs; rw [g,pow_add,pow_add,pow_add,pow_one]
      unfold bp; ring
    rw [bp_lt _ (by omega : t < r-1-i-1),Nat.choose_eq_zero_of_lt (by omega : t < r-1-i-1)]
    simp
  rw [bp_lt _ (by omega : s < i),Nat.choose_eq_zero_of_lt (by omega : s < i)]
  simp

lemma refund_paid (hp : 0 < p) (hq : p ≤ 1) (hw : 0 < w) (hc : ∀ i, 0 ≤ cut i)
    (hN : 1/100 ≤ 1-rest p n r) (s : ℕ) :
    p*(1-p)^(w-1)*winning p r s cut*(1/100) ≤
      ∑ h ∈ range (s+w+1+(n+1)), wt p r h * refund r s w h cut := by
  rw [sum_range_add]
  have e : (∑ h ∈ range (s+w+1), wt p r h * refund r s w h cut) = 0 := by
    apply sum_eq_zero
    intro h hh
    rw [refund,ite_eq_right (not_le.mpr (mem_range.mp hh)),mul_zero]
  rw [e,zero_add,winning,mul_sum,sum_mul]
  have he (t : ℕ) : refund r s w (s+w+1+t) cut = bonus (r-1) s t cut := by
    rw [refund,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  simp_rw [he,bonus,mul_sum]
  rw [sum_comm (s:=range (n+1))]
  apply sum_le_sum
  intro i hi
  have hu := mem_range.mp hi
  have ht : 0 ≤ p*(1-p)^(w-1)*(bp p s i * cut i) :=
    mul_nonneg (mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hq) _))
      (mul_nonneg (bp_nonneg hp.le hq ..) (hc _))
  have hv := hN.trans (sub_le_sub_left
    ((rest_anti hp.le hq (Nat.le_succ n) _).trans
      (rest_mono hp.le hq n (by omega : r-1-i-1+1 ≤ r))) 1)
  rw [← prob_sum p (by omega : 0 < r-1-i-1+1),sum_range_succ',prob_zero,add_zero] at hv
  refine le_trans (mul_le_mul_of_nonneg_left hv ht) ?_
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  rw [prob_succ,show s+w+1+j=s+w+j+1 by omega,refund_one p hw hu]

lemma u1_mono (hp : 0 ≤ p) (hq : p ≤ 1) {m : ℕ} (hm : m ≤ n) (r : ℕ) (x : ℝ) :
    U p r m 1 x ≤ U p r n 1 x := by
  simp only [U,kernel]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ =>
    mul_nonneg (wt_nonneg hp hq ..) (row_nonneg _ _ (fun _ => zero_le_one) _))

lemma u1_total (hr : 29 ≤ r) (hw : 0 < w) (hv : v = z-2*x) (hb : Rebate r s w v cut)
    (hp : 0 < p) (hq : p ≤ 1/2) (hw' : p*w ≤ 1/2) (n : ℕ) :
    U p r n 1 x + (p/200)*winning p r s cut ≤ 1 + windowToll r w * (price r * p^6) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (((r:ℝ)+128)/p)
  have hq' : p ≤ 1 := by linarith
  have hm : (r:ℝ)+128 ≤ (j+n:ℕ)*p := by
    rw [Nat.cast_add]
    linarith [(div_lt_iff₀ hp).mp hj,mul_nonneg (Nat.cast_nonneg n) hp.le]
  have ht : 1/100 ≤ 1-rest p (j+n) r := rest_upper hp.le hq' le_rfl
    (by unfold varB; nlinarith [Nat.cast_nonneg (α:=ℝ) r,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (j+n)) hp.le]) (by linarith)
  have hd : 1/2 ≤ (1-p)^(w-1) := by
    have h := one_add_mul_le_pow (show -2 ≤ -p by linarith) (w-1)
    rw [← sub_eq_add_neg,Nat.cast_sub hw,Nat.cast_one] at h
    linarith
  refine le_trans ?_ (u1_pay hr hw hv hb hp.le hq' (s+w+1+(j+n)))
  rw [Nat.add_assoc (s+w+1) (j+n) 1]
  apply add_le_add (u1_mono hp.le hq' (by omega) _ _)
  refine le_trans ?_ (refund_paid hp hq' hw hb.1 ht s)
  rw [mul_right_comm _ _ (1/100:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => mul_nonneg
    (bp_nonneg hp.le hq' ..) (hb.1 _))
  nlinarith

end SubBias
