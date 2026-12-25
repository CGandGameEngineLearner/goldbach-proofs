import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.SharpProjection

-- TableChoose

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}

lemma factorial_four (hm : 3 ≤ m) :
    4 * (m:ℝ)^m ≤ exp m * m.factorial := by
  induction m,hm using Nat.le_induction with
  | base =>
    norm_num [Nat.factorial]
    rw [show (3:ℝ) = ↑(3:ℕ)*1 by norm_num,exp_nat_mul]
    have := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3
    linarith
  | succ i hi ih =>
    have hi' : 0 < (i:ℝ) := by positivity
    have he : ((i:ℝ)+1)^i ≤ exp 1 * (i:ℝ)^i := by
      have h := pow_le_pow_left₀ (by positivity) (add_one_le_exp (1/(i:ℝ))) i
      rw [← exp_nat_mul,mul_one_div_cancel hi'.ne',show 1/(i:ℝ)+1 = (i+1)/(i:ℝ) by field_simp; ring,
        div_pow,div_le_iff₀ (by positivity)] at h
      exact h
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,exp_add]
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ 4*((i:ℝ)+1) by positivity),
      mul_le_mul_of_nonneg_right ih (show 0 ≤ exp 1*((i:ℝ)+1) by positivity)]

lemma choose_estimate (hs : s = m+1) (hm : 3 ≤ m)
    (hk : 20*(s:ℝ)^2 ≤ k) :
    ((k+m).choose m:ℝ) ≤ 3/4 * (exp 1 * k / s)^m := by
  have hp : 0 < (m:ℝ) := by positivity
  have hs' : (s:ℝ) = m+1 := by simp [hs]
  have hs0 : 0 < (s:ℝ) := by rw [hs']; positivity
  have hk0 : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk
  have hh : (k+(m:ℝ))*s ≤ (exp ((21/20)/(m:ℝ)) * k)*m := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp ((21/20)/(m:ℝ)))
      (show 0 ≤ (k:ℝ)*m by positivity)
    rw [add_mul,← mul_assoc,mul_right_comm,div_mul_cancel₀ _ hp.ne'] at h
    rw [hs'] at hk ⊢
    linarith
  have he : (exp ((21/20)/(m:ℝ)))^m ≤ 3 := by
    rw [← exp_nat_mul,mul_div_cancel₀ _ hp.ne',show (21/20:ℝ) = 1+1/20 by norm_num,exp_add]
    exact (mul_le_mul exp_one_lt_d9.le
      (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num))
      (exp_pos _).le (by norm_num)).trans (by norm_num)
  have h1 := Nat.descFactorial_le_pow (k+m) m
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 := Nat.cast_le (α := ℝ) |>.mpr h1
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add] at h2
  have h3 := pow_le_pow_left₀ (by positivity) hh m
  rw [mul_pow,mul_pow,mul_pow] at h3
  have h4 := mul_le_mul_of_nonneg_right (factorial_four hm)
    (show 0 ≤ ((k+m).choose m:ℝ) * (s:ℝ)^m by positivity)
  rw [div_pow,mul_pow,← exp_nat_mul,mul_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*(m:ℝ)^m by positivity)
  linarith only [h4,mul_le_mul_of_nonneg_right h2 (show 0 ≤ exp m * (s:ℝ)^m by positivity),
    mul_le_mul_of_nonneg_left h3 (exp_pos m).le,
    mul_le_mul_of_nonneg_right he (show 0 ≤ exp m * (k:ℝ)^m * (m:ℝ)^m by positivity)]

end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TablePrecision

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}

lemma quadratic_power (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    1 + n*y + (n:ℝ)*((n:ℝ)-1)*y^2/2 ≤ (1+y)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1+y),Nat.cast_succ]
    have hn : 0 ≤ (n:ℝ)*((n:ℝ)-1) := by
      cases n with
      | zero => simp
      | succ n => rw [Nat.cast_succ]; simp; positivity
    linarith only [mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+y),
      mul_nonneg hn (show 0 ≤ y^3 by positivity)]

lemma trade {u z : ℝ} (hm : 3 ≤ m) (hu : 0 ≤ u) (hz : 0 ≤ z) :
    2*(u+z) ≤ exp z * (1+u/m)^m := by
  have hp : 0 < (m:ℝ) := by positivity
  have hh : 1+u+u^2/4 ≤ (1+u/m)^m := by
    refine le_trans ?_ (quadratic_power _ (by positivity))
    field_simp
    linarith only [mul_nonneg (show 0 ≤ (m:ℝ)-2 by have : (3:ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm; linarith) (sq_nonneg u)]
  refine le_trans ?_ (mul_le_mul (quadratic_le_exp_of_nonneg hz) hh (by positivity) (exp_pos _).le)
  linarith only [sq_nonneg (u+z-2),mul_nonneg hu hz,sq_nonneg z,mul_nonneg (sq_nonneg z) hu,
    mul_nonneg (sq_nonneg u) hz,mul_nonneg (sq_nonneg z) (sq_nonneg u)]

structure Precision (q m a : ℕ) (x : ℝ) : Prop where
  positive : 1 ≤ a
  value : x = a*log q
  low : (m:ℝ) ≤ x
  high : x ≤ m+log q
  price : 2 * log q * (q:ℝ)^a ≤ q * exp m * (x/m)^m

lemma precision (hq : 1 < q) (hm : 3 ≤ m) : ∃ a x, Precision q m a x := by
  have h : 0 < log q := log_pos (by exact_mod_cast hq)
  have hq' : 0 < (q:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  let a := ⌈(m:ℝ)/log q⌉₊
  let x := a * log (q:ℝ)
  have h1 : (m:ℝ) ≤ x := (div_le_iff₀ h).mp (Nat.le_ceil _)
  have h2 : x ≤ m+log q := by
    have ht := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/log q)).le h.le
    rw [add_mul,div_mul_cancel₀ _ h.ne'] at ht
    unfold x a
    linarith
  refine ⟨a,x,Nat.ceil_pos.mpr (by positivity),rfl,h1,h2,?_⟩
  have ht := trade hm (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  rw [show x-m+(m+log q-x) = log q by ring,
    show 1+(x-m)/m = x/m by field_simp; ring] at ht
  have ht' := mul_le_mul_of_nonneg_right ht (show 0 ≤ (q:ℝ)^a by positivity)
  have he : exp (m+log q-x) * (q:ℝ)^a = q * exp m := by
    rw [← exp_log (pow_pos hq' a),log_pow,← exp_add,sub_add_cancel,exp_add,exp_log hq',mul_comm]
  rw [mul_right_comm (exp _) _ ((q:ℝ)^a),he] at ht'
  exact ht'

end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableSize

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}

def denom (s d : ℕ) (x : ℝ) :=
  (s:ℝ)*(22+6*log s+5*log d) + 6*x
def ratio (s d q : ℕ) :=
  36000 * s * log (2*(s:ℝ)*d) * (d:ℝ)^2 *
    (84 * exp 1 ^ 2 * d)^(s-1) * q / log q
def width (s d : ℕ) (k x τ : ℝ) := k*x*τ/(84*s*(↑(s-1:ℕ):ℝ)*d)

lemma denom_le (hs : 4 ≤ s) (hd : 0 < d) (hx : 3 ≤ x) :
    denom s d x ≤ 6*s*log (2*(s:ℝ)*d)*x := by
  have hs' : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hp : (0:ℝ) < s := by positivity
  have hl : 1.38 ≤ log s := by
    have hh := log_le_log (by norm_num : (0:ℝ)<2*2) (by linarith : (2:ℝ)*2 ≤ s)
    rw [log_mul (by norm_num) (by norm_num)] at hh
    linarith [log_two_gt_d9]
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) hp.ne',denom]
  have hd' := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
  have h1 : 22+6*log s+5*log d + 4.5 ≤ 18*(log 2+log s+log d) := by
    linarith [log_two_gt_d9]
  have h2 : 6 ≤ (s:ℝ)*1.5 := by linarith
  linarith only [mul_le_mul_of_nonneg_left h1 hp.le,mul_le_mul_of_nonneg_right h2
    (show 0 ≤ x by linarith), mul_le_mul_of_nonneg_right hx
      (show 0 ≤ 6*s*(log 2+log s+log d)-s*1.5 by
        have h : 0 ≤ 6*(log 2+log s+log d)-1.5 := by linarith [log_two_gt_d9]
        linarith only [mul_nonneg hp.le h])]

lemma raw_count (hs : 4 ≤ s) (hd : 0 < d) (hq : 1 < q) (hτ : 1 ≤ τ)
    (h : Precision q (s-1) a x) (hk : 20*(s:ℝ)^2 ≤ k) :
    ((k+(s-1)).choose (s-1):ℝ) * (q:ℝ)^a * τ ≤
    3/8 * (84 * exp 1 ^ 2 * d)^(s-1) * q / log q *
      (width s d k x τ)^(s-1) := by
  have hm : 3 ≤ s-1 := by omega
  have hm' : 0 < (↑(s-1:ℕ):ℝ) := by positivity
  have hx := hm'.trans_le h.low
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  have ht : τ ≤ τ^(s-1) := le_self_pow₀ hτ (by omega)
  have h0 := mul_le_mul (choose_estimate (by omega : s = s-1+1) hm hk)
    ((le_div_iff₀ (by positivity : 0 < 2*log q)).mpr
      ((mul_comm _ _).le.trans h.price)) (by positivity) (by positivity)
  refine (mul_le_mul h0 ht (by linarith) (by positivity)).trans_eq ?_
  rw [show exp (↑(s-1:ℕ):ℝ) = exp 1^(s-1) by rw [← exp_nat_mul,mul_one]]
  unfold width
  simp only [div_pow,mul_pow,← pow_mul]
  field_simp
  ring

end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableCount

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}

lemma count_scale (hs : 4 ≤ s) (hd : 0 < d) (hq : 1 < q) (hτ : 1 ≤ τ)
    (h : Precision q (s-1) a x) (hk : 20*(s:ℝ)^2 ≤ k) :
    45 * 340 * d^2 * denom s d x *
      (((k+(s-1)).choose (s-1):ℝ) * (q:ℝ)^a * τ) ≤
    ratio s d q * x * (width s d k x τ)^(s-1) := by
  have hm : 3 ≤ s-1 := by omega
  have hm' : (3:ℝ) ≤ (↑(s-1:ℕ):ℝ) := by exact_mod_cast hm
  have hx := hm'.trans h.low
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  have hu := zero_lt_one.trans_le hτ
  have hp : 0 < x := by linarith
  have hl : 0 ≤ log (2*(s:ℝ)*d) := log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr (by omega)))
    (Nat.one_le_cast.mpr hd))
  have hw : 0 ≤ width s d k x τ := by unfold width; positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (denom_le hs hd hx)
    (by positivity : (0:ℝ) ≤ 45*340*d^2)) (raw_count hs hd hq hτ h hk)
    (by positivity) (by positivity)).trans ?_
  rw [ratio]
  field_simp
  ring_nf at hl ⊢
  all_goals first | gcongr <;> norm_num | positivity

lemma count_finish (hs : 4 ≤ s) (hd : 0 < d) (hq : 1 < q) (hτ : 1 ≤ τ)
    (h : Precision q (s-1) a x) (hk : 20*(s:ℝ)^2 ≤ k)
    (hv : 0 < V) (ht : 0 < T) (hR : 0 < denom s d x)
    (hsize : ratio s d q * V < k) (hA : A*x ≤ 340*d*T*τ)
    (hD : k*T ≤ (D+1:ℝ)*denom s d x)
    (hJ : width s d k x τ ^ (s-1) ≤ J * (q:ℝ)^a * V) (hJ' : 0 < J) :
    45 * d * (↑(A * (k+(s-1)).choose (s-1):ℕ):ℝ) < (↑(J*(D+1):ℕ):ℝ) := by
  have hm : 3 ≤ s-1 := by omega
  have hx := lt_of_lt_of_le (show (0:ℝ) < (↑(s-1:ℕ):ℝ) by positivity) h.low
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  have hl : 0 ≤ log (2*(s:ℝ)*d) := log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr (by omega)))
    (Nat.one_le_cast.mpr hd))
  have hr : 0 ≤ ratio s d q := by unfold ratio; positivity
  have h1 := count_scale hs hd hq hτ h hk
  let f : ℝ := (k+(s-1)).choose (s-1)
  have hf : 0 ≤ f := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_right hA
    (show 0 ≤ 45 * d * f * denom s d x * (q:ℝ)^a by positivity)
  have h3 := mul_lt_mul_of_pos_right hsize (show 0 < x * J * (q:ℝ)^a * T by positivity)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ x * denom s d x * (q:ℝ)^a)
  unfold f at h2
  linarith only [h2,h3,mul_le_mul_of_nonneg_right h1 ht.le,
    mul_le_mul_of_nonneg_right hJ (show 0 ≤ ratio s d q * x * T by positivity),
    mul_le_mul_of_nonneg_right hD (show 0 ≤ x * J * (q:ℝ)^a by positivity)]

end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableData

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}

open UnitFiniteProductEstimate
structure Data (s d q : ℕ) (V B δ T : ℝ) (a : ℕ) (x : ℝ) : Prop where
  size : 4 ≤ s
  degree : 0 < d
  residue : 1 < q
  vol : 0 < V
  floor : 1 ≤ UnitFiniteProductEstimate.N s d * P s d V
  bound : 1 ≤ B
  delta : 0 < δ
  small : δ ≤ 1/2
  main : log (M s d q * P s d V / δ) ≤ T
  scale : δ*B/UnitFiniteProductEstimate.J s d = T*(2^(s-1)*P s d V)
  precision : Precision q (s-1) a x

lemma data (h : Core v s u t B δ p r)
    (hr : Raised s (Module.finrank ℚ K) (normQ v) (vol s u) B δ) :
    ∃ T a x, Data s (Module.finrank ℚ K) (normQ v) (vol s u) B δ T a x := by
  let d := Module.finrank ℚ K
  let W := vol s u
  have hs := h.size
  have hd : 0 < d := Module.finrank_pos
  have hv : 0 < W := prod_pos fun i _ ↦ ht_pos h.nonzero h.indep _
  have hp : 0 < P s d W := by unfold P; positivity
  have hq := normQ_gt v
  obtain ⟨a,x,ha⟩ := precision hq (by omega : 3 ≤ s-1)
  refine ⟨δ*B/UnitFiniteProductEstimate.J s d/(2^(s-1)*P s d W),a,x,hs,hd,hq,hv,
    (prod_control (s := s) h.nonzero h.indep).1,h.large,h.pos,h.small,?_,?_,ha⟩
  · rw [le_div_iff₀ (by positivity),mul_comm,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_max_right _ _) hp.le) (by positivity)).trans hr
  exact (div_mul_cancel₀ _ (by positivity : (2:ℝ)^(s-1)*P s d W ≠ 0)).symm

namespace Data
variable (h : Data s d q V B δ T a x)
include h
lemma ds : (4:ℝ) ≤ s := by exact_mod_cast h.size
lemma dd : (1:ℝ) ≤ d := by exact_mod_cast h.degree
lemma dm : (3:ℝ) ≤ (↑(s-1:ℕ):ℝ) := by have := h.size; exact_mod_cast (show 3 ≤ s-1 by omega)
lemma dq : 0.69 ≤ log q := log_two_gt_d9.le.trans' (by norm_num) |>.trans
  (log_le_log (by norm_num) (by exact_mod_cast h.residue))
lemma dx : 3 ≤ x := h.dm.trans h.precision.low
lemma qx : log q ≤ x := h.precision.value.symm ▸ le_mul_of_one_le_left
  (log_natCast_nonneg q) (Nat.one_le_cast.mpr h.precision.positive)
lemma dslog : 1.38 ≤ log s := by
  have h1 := log_le_log (by norm_num : (0:ℝ)<2*2) (by linarith [h.ds] : (2:ℝ)*2 ≤ s)
  rw [log_mul (by norm_num) (by norm_num)] at h1
  linarith [log_two_gt_d9]
lemma dL : 2 ≤ log (2*(s:ℝ)*d) := by
  have := h.size
  have := h.degree
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity)]
  linarith [log_two_gt_d9,h.dslog,log_nonneg h.dd]

lemma logB (ht : 0 < T) :
    log B ≤ T + (↑(s-1:ℕ):ℝ)*log 2 + log T := by
  have hs := h.size
  have hd := h.degree
  have hq := h.residue
  have hδ := h.delta
  have hv := h.vol
  have hp : 0 < P s d V := by unfold P; positivity
  have hm := M_pos s hd hq
  have hj := J_pos s hd
  have hb := zero_lt_one.trans_le h.bound
  have he : B ≤ (M s d q * P s d V / δ) * 2^(s-1) * T := by
    apply le_of_mul_le_mul_left _ hδ
    have hh := mul_le_mul_of_nonneg_right (J_le_M (by omega : 2 ≤ s) hd hq)
      (show 0 ≤ T * (2^(s-1)*P s d V) by positivity)
    have h1 := (div_eq_iff hj.ne').mp h.scale
    rw [h1]
    refine (mul_comm _ _).le.trans (hh.trans_eq ?_)
    field_simp
  have hh := log_le_log hb he
  rw [log_mul (by positivity) ht.ne',log_mul (by positivity) (by positivity),log_pow] at hh
  linarith only [hh,h.main]
end Data

end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableLog

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}
namespace Data
variable (h : Data s d q V B δ T a x)
include h

lemma lower :
    6*(s:ℝ)^2 + 6*s + 5 + (s+2:ℝ)*log d + (s+1:ℝ)*log q +
      log (UnitFiniteProductEstimate.N s d * P s d V) ≤ T := by
  have hs := h.size
  have hd := h.degree
  have hq := h.residue
  have hδ := h.delta
  have hv := h.vol
  have hp : 0 < P s d V := by unfold P; positivity
  have hm := M_pos s hd hq
  have hl : 1/2 ≤ log (2*(d:ℝ)) := log2d hd
  have hl' : 0 < log (2*(d:ℝ)) := by linarith
  have he := log_nonneg (show 1 ≤ 2*log (2*(d:ℝ)) by linarith)
  rw [log_mul (by norm_num) hl'.ne'] at he
  refine le_trans ?_ h.main
  rw [log_div (by positivity) hδ.ne',log_mul hm.ne' hp.ne',log_mul (N_pos s hd).ne' hp.ne',
    M,UnitFiniteProductEstimate.N,log_pow,log_mul (by norm_num) (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) hl'.ne',
    log_mul (by positivity) (by positivity),log_pow,log_mul (by norm_num) (by positivity),log_exp,
    Nat.cast_sub (by omega : 1 ≤ s)]
  push_cast
  have hh : log (64:ℝ) ≤ 5 := by
    rw [show (64:ℝ)=2^6 by norm_num,log_pow]; push_cast; linarith [log_two_lt_d9]
  linarith only [he,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg s (α := ℝ)),
    log_nonpos hδ.le (by linarith [h.small]),log_nonneg (by norm_num : (1:ℝ) ≤ 64)]

lemma basic : 6*(s:ℝ)^2 + 6*s + 5 + (s+2:ℝ)*log d + (s+1:ℝ)*log q ≤ T :=
  (le_add_of_nonneg_right (log_nonneg h.floor)).trans h.lower
lemma tmin : 125 ≤ T := by
  have hd := log_nonneg h.dd
  have hs := h.ds
  have hq := log_natCast_nonneg q
  nlinarith only [h.basic,hs,mul_nonneg (by positivity : (0:ℝ) ≤ s+2) hd,
    mul_nonneg (by positivity : (0:ℝ) ≤ s+1) hq]
lemma tp : 0 < T := by linarith [h.tmin]

lemma xT : x ≤ T := by
  have hs := h.size
  have hh := h.precision.high
  rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one] at hh
  linarith only [h.basic,hh,sq_nonneg (s:ℝ),Nat.cast_nonneg s (α := ℝ),
    mul_nonneg (by positivity : (0:ℝ) ≤ s+2) (log_nonneg h.dd),
    mul_nonneg (Nat.cast_nonneg s (α := ℝ)) (log_natCast_nonneg q)]

lemma dR : 22*s + 6*x ≤ denom s d x := by
  unfold denom
  linarith only [mul_nonneg (Nat.cast_nonneg s (α := ℝ)) (log_natCast_nonneg d),
    mul_nonneg (Nat.cast_nonneg s (α := ℝ)) (log_natCast_nonneg s)]
lemma rpos : 0 < denom s d x := by linarith [h.dR,h.dx,Nat.cast_nonneg s (α := ℝ)]
lemma logT : log T ≤ T/20 := by
  have h1 := log_le_sub_one_of_pos (by have := h.tp; positivity : 0 < T/100)
  rw [log_div h.tp.ne' (by norm_num)] at h1
  have h2 := log_le_log (by norm_num : (0:ℝ) < 100) (by norm_num : (100:ℝ) ≤ 2^7)
  rw [log_pow] at h2
  push_cast at h2
  linarith [h.tmin,log_two_lt_d9]

end Data
end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableMass

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}
namespace Data
variable (h : Data s d q V B δ T a x)
include h

lemma rate : 1 ≤ ratio s d q := by
  have hd := h.degree
  have hq := h.residue
  have h1 : 1 ≤ 84 * exp 1 ^ 2 * d := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith [exp_ge_two]))) h.dd
  have he : 1 ≤ 36000 * s * log (2*(s:ℝ)*d) * (d:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith [h.ds]))
      (by linarith [h.dL])) (one_le_pow₀ h.dd)
  rw [ratio,le_div_iff₀ (by linarith [h.dq] : 0 < log q),one_mul]
  exact ((log_le_sub_one_of_pos (by positivity : 0 < (q:ℝ))).trans (by linarith : (q:ℝ)-1 ≤ q)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le he (one_le_pow₀ h1)))

lemma growth : 1000*s*denom s d x ≤ ratio s d q * V := by
  have hs := h.size
  have hd := h.degree
  have hq := h.residue
  have hv := h.vol
  have hL : 0 < log (2*(s:ℝ)*d) := by linarith [h.dL]
  have hl : 0 < log q := by linarith [h.dq]
  have h1 : (8:ℝ)^(s-1) ≤ (84*exp 1^2*d)^(s-1)*V := by
    have hh := h.floor
    rw [UnitFiniteProductEstimate.N,P,mul_div_assoc',mul_pow] at hh
    have hu : 1 ≤ (64*(d:ℝ))^(s-1)*V := by
      rw [← pow_mul,show 2*(s-1) = (s-1)+(s-1) by omega,pow_add] at hh
      rw [mul_pow]
      field_simp at hh
      exact hh
    refine (le_mul_of_one_le_right (by positivity) hu).trans ?_
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith [exp_one_gt_d9]) (Nat.cast_nonneg d (α := ℝ)) : 8 * (64*(d:ℝ)) ≤ 84*exp 1^2*d) _) hv.le
  have h2 : (s:ℝ)^2 ≤ (8:ℝ)^(s-1) := by
    have he : (s:ℝ) ≤ (2:ℝ)^(s-1) := by
      exact_mod_cast (show s ≤ 2^(s-1) by have := Nat.lt_pow_self (by decide : 1 < 2) (n := s-1); omega)
    exact (pow_le_pow_left₀ (by positivity) he 2).trans (by
      rw [← pow_mul,Nat.mul_comm,pow_mul]; gcongr; norm_num)
  have h3 : (s:ℝ)*x*log q ≤ 6*(s:ℝ)^2*q := by
    have hh := h.precision.high
    rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one] at hh
    have ht := quadratic_le_exp_of_nonneg hl.le
    rw [exp_log (by positivity)] at ht
    have h4 : x*log q ≤ 6*(s:ℝ)*q := by
      linarith only [mul_le_mul_of_nonneg_right hh hl.le,ht,
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : 0 < (q:ℝ))) (Nat.cast_nonneg s (α := ℝ)),
        mul_le_mul_of_nonneg_right h.ds (Nat.cast_nonneg q (α := ℝ)),
        hl,Nat.cast_nonneg s (α := ℝ),Nat.cast_nonneg q (α := ℝ)]
    linarith only [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg s (α := ℝ))]
  have h4 := h2.trans (h1.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n := 2) h.dd)))
  rw [ratio,div_mul_eq_mul_div,le_div_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right (denom_le hs hd h.dx)
      (show 0 ≤ 1000*s*log q by positivity),
    mul_le_mul_of_nonneg_right h3 (show 0 ≤ 6000*s*log (2*(s:ℝ)*d) by positivity),
    mul_le_mul_of_nonneg_right h4 (show 0 ≤ 36000*s*log (2*(s:ℝ)*d)*q by positivity)]

end Data
end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableRate

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}
namespace Data
variable (h : Data s d q V B δ T a x)
include h

lemma log_rate :
    log (2*ratio s d q) ≤ 14+2*log s+(s+2:ℝ)*log d + 7*(s:ℝ) + log q := by
  have hs := h.size
  have hd := h.degree
  have hq := h.residue
  have hL : 0 < log (2*(s:ℝ)*d) := by linarith [h.dL]
  have hl : 0 < log q := by linarith [h.dq]
  have hh : log (36000:ℝ) ≤ 12 := by
    have ht := log_le_log (by norm_num : (0:ℝ) < 36000) (by norm_num : (36000:ℝ) ≤ 2^16)
    rw [log_pow] at ht
    push_cast at ht
    linarith [log_two_lt_d9]
  have ha : log (84:ℝ) ≤ 5 := by
    have ht := log_le_log (by norm_num : (0:ℝ) < 84) (by norm_num : (84:ℝ) ≤ 2^7)
    rw [log_pow] at ht
    push_cast at ht
    linarith [log_two_lt_d9]
  have h1 := log_nonneg (show 1 ≤ 2*log q by linarith [h.dq])
  rw [log_mul (by norm_num) hl.ne'] at h1
  have h2 := log_le_sub_one_of_pos hL
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity)] at h2
  rw [ratio,log_mul (by norm_num) (by positivity),log_div (by positivity) hl.ne',
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) hL.ne',
    log_mul (by norm_num) (by positivity),log_mul (by positivity : (84:ℝ) * exp 1^2 ≠ 0) (by positivity),
    log_mul (by norm_num : (84:ℝ) ≠ 0) (by positivity),log_pow,log_exp,Nat.cast_sub (by omega : 1 ≤ s)]
  push_cast
  rw [log_mul (by positivity : (2:ℝ)*s ≠ 0) (by positivity), log_mul (by norm_num) (by positivity)]
  linarith only [h1,h2,hh,log_two_lt_d9,
    mul_le_mul_of_nonneg_left ha (show 0 ≤ (s:ℝ)-1 by linarith [h.ds])]

lemma log_k (hk : 0 < k) (hk' : (k:ℝ) ≤ 2*ratio s d q * V) :
    log k + log q + 3 ≤ T := by
  have hs := h.size
  have hd := h.degree
  have hq := h.residue
  have hv := h.vol
  have hr := zero_lt_one.trans_le h.rate
  have hh := log_le_log (Nat.cast_pos.mpr hk) hk'
  rw [log_mul (by positivity) hv.ne'] at hh
  have he : log V ≤ log (UnitFiniteProductEstimate.N s d * P s d V) := by
    apply log_le_log hv
    rw [UnitFiniteProductEstimate.N,P,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm V]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by nlinarith [h.dd]) _) hv.le
  linarith only [hh,he,h.lower,h.log_rate,log_le_sub_one_of_pos (show (0:ℝ) < s by positivity),
    mul_nonneg (show 0 ≤ (s:ℝ)-1 by linarith [h.ds]) (log_natCast_nonneg q),
    show 6*(s:ℝ)^2 ≥ 3*s+10 by nlinarith [h.ds]]

lemma coeff_log (hk : 0 < k) (hk' : (k:ℝ) ≤ 2*ratio s d q * V) :
    log (2*B*(2*k*q)) ≤ 2.1*T := by
  have hq := h.residue
  have hb := zero_lt_one.trans_le h.bound
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) hb.ne',
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity)]
  have h1 := h.logB h.tp
  rw [Nat.cast_sub (by have := h.size; omega : 1 ≤ s),Nat.cast_one] at h1
  have h2 : 14*s ≤ T := by
    linarith only [h.basic,show (14:ℝ)*s ≤ 6*(s:ℝ)^2 by nlinarith [h.ds],
      Nat.cast_nonneg s (α := ℝ), mul_nonneg (by positivity : (0:ℝ) ≤ s+2) (log_nonneg h.dd),
      mul_nonneg (by positivity : (0:ℝ) ≤ s+1) (log_natCast_nonneg q)]
  linarith only [h1,h2,h.logT,h.log_k hk hk',
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (by positivity : (0:ℝ) ≤ s),log_two_lt_d9]

end Data
end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- TableLevels

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {d q S A a X Y : ℕ} {x ρ V T R τ w : ℝ}

def sideFactor (s : ℕ) (x : ℝ) := 64*(x/↑(s-1:ℕ))
def levels (s d q : ℕ) (x : ℝ) :=
  (4*s+3:ℝ)*log s + (2*s+1:ℝ)*log d + 13*s + 3*log q + x + 19
def targetWidth (s d q : ℕ) (x : ℝ) :=
  ((s:ℝ)^s)^2 * mass s d * sideFactor s x ^ s * (2*ratio s d q)

namespace Data
variable (h : Data s d q V B δ T a x)
include h
lemma side : 64 ≤ sideFactor s x := by
  have hm : 0 < (↑(s-1:ℕ):ℝ) := by linarith [h.dm]
  exact le_mul_of_one_le_right (by norm_num) ((one_le_div hm).mpr h.precision.low)

lemma side_log : s*log (sideFactor s x) ≤ 5*s + 2*log q := by
  have hs := h.size
  have hm : 0 < (↑(s-1:ℕ):ℝ) := by linarith [h.dm]
  have hx : 0 < x := by linarith [h.dx]
  have he := log_le_sub_one_of_pos (div_pos hx hm)
  rw [sideFactor,log_mul (by norm_num) (by positivity),show (64:ℝ)=2^6 by norm_num,log_pow]
  push_cast
  have ht : (s:ℝ)*(x/↑(s-1:ℕ)-1) ≤ 2*log q := by
    rw [mul_sub,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ hm]
    have h1 : (s:ℝ) ≤ 2*↑(s-1:ℕ) := by rw [Nat.cast_sub (by omega : 1 ≤ s)]; push_cast; linarith [h.ds]
    linarith only [mul_le_mul_of_nonneg_right h1 (log_natCast_nonneg q),
      mul_le_mul_of_nonneg_left h.precision.high (Nat.cast_nonneg s (α := ℝ))]
  linarith only [ht,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg s (α := ℝ)),
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg s (α := ℝ)),Nat.cast_nonneg s (α := ℝ)]

lemma room : levels s d q x + 18 + 2*s + log d + x ≤ denom s d x := by
  rw [levels,denom]
  have h1 := mul_le_mul_of_nonneg_left h.dslog
    (show 0 ≤ 2*(s:ℝ)-3 by linarith [h.ds])
  linarith only [h1,h.ds,h.dx,h.qx,mul_nonneg
    (show 0 ≤ 3*(s:ℝ)-2 by linarith [h.ds]) (log_nonneg h.dd)]

lemma initial : levels s d q x ≤ 2.5*T := by
  have hs := h.size
  have hh := h.precision.high
  rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one] at hh
  rw [levels]
  linarith only [h.basic,hh,mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by positivity : 0 < (s:ℝ))) (by positivity : (0:ℝ) ≤ 4*s+3),
    mul_nonneg (by positivity : (0:ℝ) ≤ 0.5*s+4) (log_nonneg h.dd),
    mul_nonneg (show 0 ≤ 2.5*(s:ℝ)-1.5 by linarith [h.ds]) (log_natCast_nonneg q),
    sq_nonneg (s:ℝ),h.ds]

lemma target_ge : 1 ≤ targetWidth s d q x := by
  have hd : 1 ≤ 2*(d:ℝ) := by linarith [h.dd]
  have hs : (1:ℝ) ≤ s := by linarith [h.ds]
  have he : 1 ≤ sideFactor s x := by linarith [h.side]
  have hr : 1 ≤ 2*ratio s d q := by linarith [h.rate]
  unfold targetWidth mass unitFactor
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ hs))
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd))
        (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hs hs)))) (one_le_pow₀ he)) hr
    

lemma level_log :
    log (2*s*targetWidth s d q x*x) + log (radix p) ≤ levels s d q x := by
  have hs := h.size
  have hd := h.degree
  have hx : 0 < x := by linarith [h.dx]
  have hg : 0 < sideFactor s x := by linarith [h.side]
  have hr := zero_lt_one.trans_le h.rate
  have hl : log (radix p) ≤ 2 :=
    (log_le_sub_one_of_pos (by have := (prime p).pos; positivity)).trans (by linarith [three p])
  rw [levels,targetWidth,mass,unitFactor,log_mul (by positivity) hx.ne',
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity : 2*ratio s d q ≠ 0)]
  simp only [log_mul (show (2:ℝ) ≠ 0 by norm_num) hr.ne']
  repeat' first | rw [log_mul (by positivity) (by positivity)] | rw [log_pow]
  rw [Nat.cast_sub (by omega : 1 ≤ s)]
  push_cast
  have ht := h.log_rate
  rw [log_mul (by norm_num) hr.ne'] at ht
  linarith only [h.side_log,ht,hl,log_le_sub_one_of_pos hx,
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg s (α := ℝ)),log_two_lt_d9,
    Nat.cast_nonneg s (α := ℝ)]
end Data

end Path
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
