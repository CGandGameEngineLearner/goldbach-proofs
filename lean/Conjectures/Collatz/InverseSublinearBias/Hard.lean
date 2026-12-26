import Conjectures.Collatz.InverseSublinearBias.Cutoff
import Conjectures.Collatz.InverseSublinearBias.Binomial

noncomputable section
open Finset
namespace SubBias

def wt (p : ℝ) (j h : ℕ) : ℝ := p^j*(1-p)^(h-j)

lemma wt_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (j h : ℕ) :
    0 ≤ wt p j h := by
  have := sub_nonneg.mpr hq
  unfold wt
  positivity

def mass (p : ℝ) (j n z : ℕ) : ℝ :=
  ∑ h ∈ range (n+1), wt p j h * |d j h z|

def expenses (p : ℝ) (r n k z : ℕ) : ℝ :=
  ∑ j ∈ Ico (r+1) (k+1), (4*(j:ℝ)+2)*mass p j n z

def Bound (r : ℕ) (C p : ℝ) : Prop :=
  ∀ n k z : ℕ, 0 < z → expenses p r n k z ≤ C*p^2

def Target : Prop := ∃ M : ℕ, ∃ C : ℝ, 1 ≤ M ∧ 0 < C ∧
    ∀ n k z : ℕ, 2 ≤ k → M*k ≤ n → z % 3 ≠ 0 →
      |((2*3^(k-1)*FourthLift.size (fun _ => True) k n z:ℕ):ℝ) / (n.choose k:ℝ)
        - 1 - gamma z * (k / (n:ℝ))| ≤ C * (k / (n:ℝ))^2

variable {n k j h r : ℕ} {p C : ℝ}

lemma choose_compare (hp : 0 < p) (hq : p < 1) (he : n*p = (k:ℝ)) (hj : j ≤ k)
    (hl : j ≤ h) (hu : h ≤ n) :
    ((n-h).choose (k-j):ℝ) ≤ (4*(j:ℝ)+2)*n.choose k * wt p j h := by
  by_cases e : k-j ≤ n-h
  · have g := bp_compare hp hq he hj (n-h)
    have hq' := sub_pos.mpr hq
    apply le_of_mul_le_mul_right _ (show 0 < wt p (k-j) (n-h) by unfold wt; positivity)
    have w : wt p j h * wt p (k-j) (n-h) = wt p k n := by
      unfold wt
      rw [mul_mul_mul_comm,← pow_add,← pow_add,Nat.add_sub_of_le hj,
        show h-j+(n-h-(k-j))=n-k by omega]
    rw [mul_assoc ((4*(j:ℝ)+2)*n.choose k),w]
    unfold bp at g
    unfold wt
    simpa only [mul_assoc] using g
  · rw [Nat.choose_eq_zero_of_lt (show n-h < k-j by omega),Nat.cast_zero]
    exact mul_nonneg (by positivity) (wt_nonneg hp.le hq.le ..)

lemma charge_compare (hp : 0 < p) (hq : p < 1) (he : n*p = (k:ℝ)) (hj : j ≤ k)
    (z : ℕ) : charge j k n z ≤ (4*(j:ℝ)+2)*mass p j n z*n.choose k := by
  rw [mul_right_comm, mass, mul_sum]
  unfold charge
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=Ico 1 (n+1))
    (fun h hh => mem_range.mpr (mem_Ico.mp hh).2)
    (fun i _ _ => mul_nonneg (by positivity)
      (mul_nonneg (wt_nonneg hp.le hq.le _ _) (abs_nonneg _))))
  apply sum_le_sum
  intro i hi
  by_cases hl : i<j
  · rw [d_small hl,abs_zero,mul_zero,mul_zero,mul_zero]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (choose_compare hp hq he hj (by omega)
    (show i ≤ n by have := mem_Ico.mp hi; omega)) (abs_nonneg _)

lemma tail_compare (hp : 0 < p) (hq : p < 1) (he : n*p = (k:ℝ))
    (hb : Bound r C p) (z : ℕ) (hz : 0 < z) : tail r k n z ≤ C*p^2*n.choose k := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb n k z hz) (by positivity))
  rw [expenses, sum_mul]
  exact sum_le_sum (s:=Ico (r+1) (k+1)) fun j hj =>
    charge_compare hp hq he (by have := mem_Ico.mp hj; omega) z

theorem hard (hr : 2 ≤ r) (hC : 0 ≤ C)
    (hb : ∃ a : ℝ, 0 < a ∧ ∀ p : ℝ, 0 < p → p < a → Bound r C p) : Target := by
  obtain ⟨a,ha,hh⟩ := hb
  obtain ⟨M,hM⟩ := exists_nat_gt (max (1:ℝ) (1/a))
  obtain ⟨hm,hm'⟩ := max_lt_iff.mp hM
  have h1 : 1 < M := by exact_mod_cast hm
  have hbase := baseConst_pos r
  refine ⟨M,baseConst r+C,by omega,by positivity,?_⟩
  intro n k z hk hn hz
  have hkn : k < n := lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < k)) hn
  have hn0 : 0 < n := by omega
  have hnf : (0:ℝ) < n := by positivity
  have hk0 : 0 < k := by omega
  have hkf : (0:ℝ) < k := by positivity
  let p := (k:ℝ)/n
  have hp : 0 < p := by unfold p; positivity
  have hq : p < 1 := (div_lt_one hnf).mpr (by exact_mod_cast hkn)
  have hpa : p < a := by
    have hx := (div_lt_iff₀ ha).mp hm'
    have hy : (M:ℝ)*k ≤ n := by exact_mod_cast hn
    apply (div_lt_iff₀ hnf).mpr
    linarith only [mul_lt_mul_of_pos_right hx hkf, mul_le_mul_of_nonneg_left hy ha.le]
  have he : n*p = (k:ℝ) := by unfold p; field_simp
  have h := tail_compare hp hq he (hh p hp hpa) z (by omega)
  have g := cutoff hr n k z hk hz
  have u := MX.decrease hn0 hkn.le hk
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  have t : |err k n z| ≤ (baseConst r+C)*p^2*n.choose k := by
    refine g.trans ((add_le_add (mul_le_mul_of_nonneg_left u hbase.le) h).trans_eq ?_)
    unfold p
    ring
  have eq : ((n-1).choose (k-1):ℝ) = p*(n.choose k:ℝ) := by
    have e := Nat.add_one_mul_choose_eq (n-1) (k-1)
    rw [Nat.sub_add_cancel hn0,Nat.sub_add_cancel hk0] at e
    apply mul_left_cancel₀ hnf.ne'
    rw [← mul_assoc,he,mul_comm (k:ℝ)]
    exact_mod_cast e
  unfold err at t
  rw [b_eq (by omega),eq] at t
  have g' := (div_le_iff₀ hc).mpr t
  have hrw : ∀ y : ℝ, |y| / (n.choose k:ℝ) = |y / n.choose k| := fun y => by
    rw [abs_div,abs_of_pos hc]
  rw [hrw,sub_div,sub_div,div_self hc.ne',← mul_assoc, mul_div_cancel_right₀ _ hc.ne'] at g'
  exact g'

end SubBias
