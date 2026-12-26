import Mathlib

section PartBase
noncomputable section
namespace Osc

structure Base where
  x : ℝ
  large : 2 ≤ x

namespace Base
variable (b : Base) (i j k : ℤ)
def w (i : ℤ) := b.x^i
lemma one : 1 ≤ b.x := by linarith [b.large]
lemma pos : 0 < b.x := zero_lt_one.trans_le b.one
lemma p (i : ℤ) : 0 < b.w i := zpow_pos b.pos i
lemma nn (i : ℤ) : 0 ≤ b.w i := (b.p i).le
lemma w0 : b.w 0 = 1 := zpow_zero _
lemma w1 : b.w 1 = b.x := zpow_one _
lemma w2 : 2 ≤ b.w 1 := b.w1.symm ▸ b.large
lemma le {i j : ℤ} (h : i ≤ j) : b.w i ≤ b.w j := zpow_le_zpow_right₀ b.one h
lemma ge {i : ℤ} (h : 0 ≤ i) : 1 ≤ b.w i := one_le_zpow₀ b.one h
lemma small {i : ℤ} (h : i ≤ 0) : b.w i ≤ 1 := (b.le h).trans_eq b.w0
lemma prod : b.w i*b.w j = b.w (i+j) := (zpow_add₀ b.pos.ne' _ _).symm
lemma inv : (b.w i)⁻¹ = b.w (-i) := (zpow_neg b.x i).symm
lemma div : b.w i / b.w j = b.w (i-j) := by rw [div_eq_mul_inv,b.inv,b.prod,sub_eq_add_neg]
lemma pow (n : ℕ) : b.w i ^ n = b.w (i*n) := by
  unfold w; rw [zpow_mul, zpow_natCast]
lemma sqrt (i : ℤ) : Real.sqrt (b.w (i*2)) = b.w i := by
  rw [show b.w (i*2) = b.w i ^ 2 by simpa using (b.pow i 2).symm,
    Real.sqrt_sq (b.nn i)]
lemma ratio {x : ℝ} {i j : ℤ} (h : x ≤ b.w (i+j)) : x/b.w i ≤ b.w j := by
  rw [div_le_iff₀ (b.p i),mul_comm,b.prod]
  exact h
lemma add {i j k : ℤ} (hi : i+1 ≤ k) (hj : j+1 ≤ k) : b.w i + b.w j ≤ b.w k := by
  have h := add_le_add (b.le (show i ≤ k-1 by omega)) (b.le (show j ≤ k-1 by omega))
  rw [← two_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_right b.w2 (b.nn _)).trans_eq
    (by rw [b.prod,add_sub_cancel]))

lemma mul_le {u v : ℝ} {i j k : ℤ} (hu : u ≤ b.w i) (hv : v ≤ b.w j)
    (hv₀ : 0 ≤ v) (he : i+j ≤ k) : u*v ≤ b.w k :=
  (mul_le_mul hu hv hv₀ (b.nn _)).trans ((b.prod i j).trans_le (b.le he))
lemma add_le {u v : ℝ} {i j k : ℤ} (hu : u ≤ b.w i) (hv : v ≤ b.w j)
    (hi : i+1 ≤ k) (hj : j+1 ≤ k) : u+v ≤ b.w k :=
  (add_le_add hu hv).trans (b.add hi hj)

lemma lift_mul {T : Type} [NormedRing T] {u v : T} {i j k : ℤ}
    (hu : ‖u‖ ≤ b.w i) (hv : ‖v‖ ≤ b.w j) (he : i+j ≤ k) : ‖u*v‖ ≤ b.w k :=
  (norm_mul_le _ _).trans (b.mul_le hu hv (norm_nonneg _) he)
lemma lift_add {T : Type} [NormedAddCommGroup T] {u v : T} {i j k : ℤ}
    (hu : ‖u‖ ≤ b.w i) (hv : ‖v‖ ≤ b.w j) (hi : i+1 ≤ k) (hj : j+1 ≤ k) :
    ‖u+v‖ ≤ b.w k := (norm_add_le _ _).trans (b.add_le hu hv hi hj)
lemma lift_sub {T : Type} [NormedAddCommGroup T] {u v : T} {i j k : ℤ}
    (hu : ‖u‖ ≤ b.w i) (hv : ‖v‖ ≤ b.w j) (hi : i+1 ≤ k) (hj : j+1 ≤ k) :
    ‖u-v‖ ≤ b.w k := (norm_sub_le _ _).trans (b.add_le hu hv hi hj)
end Base
end Osc
end
end PartBase

section PartFactor
noncomputable section
namespace Osc

structure Scale where
  b : Base
  y : ℝ
  ge : 1 ≤ y

namespace Scale
variable (s : Scale) (i j k : ℤ) (m n p : ℕ)
def w (i : ℤ) (n : ℕ) := s.b.w i * s.y^n
lemma y_pos : 0 < s.y := zero_lt_one.trans_le s.ge
lemma pos : 0 < s.w i n := mul_pos (s.b.p _) (pow_pos s.y_pos _)
lemma nn : 0 ≤ s.w i n := (s.pos _ _).le
lemma w0 : s.w i 0 = s.b.w i := by rw [w,pow_zero,mul_one]
lemma w1 : s.w 0 1 = s.y := by rw [w,s.b.w0,pow_one,one_mul]
lemma one : s.w 0 0 = 1 := by rw [s.w0,s.b.w0]
lemma cost {i j : ℤ} (h : i ≤ j) (n : ℕ) : s.b.w i ≤ s.w j n :=
  (s.b.le h).trans (le_mul_of_one_le_right (s.b.nn _) (one_le_pow₀ s.ge))
lemma le {i j : ℤ} {m n : ℕ} (h : i ≤ j) (hn : m ≤ n) : s.w i m ≤ s.w j n :=
  mul_le_mul (s.b.le h) (pow_le_pow_right₀ s.ge hn) (pow_nonneg s.y_pos.le _) (s.b.nn _)
lemma prod : s.w i m * s.w j n = s.w (i+j) (m+n) := by
  rw [w,w,w,← s.b.prod,pow_add];ring
lemma left : s.b.w i * s.w j n = s.w (i+j) n := by rw [w,w,← s.b.prod,mul_assoc]
lemma right : s.w i n * s.b.w j = s.w (i+j) n := by rw [mul_comm,s.left,add_comm]
lemma pow (r : ℕ) : (s.w i n)^r = s.w (i*r) (n*r) := by
  rw [w,w,mul_pow,s.b.pow,pow_mul]
lemma add {i j k : ℤ} {m n p : ℕ} (hi : i+1 ≤ k) (hj : j+1 ≤ k)
    (hm : m ≤ p) (hn : n ≤ p) : s.w i m + s.w j n ≤ s.w k p := by
  apply (add_le_add (s.le le_rfl hm) (s.le le_rfl hn)).trans
  rw [w,w,w,← add_mul]; exact mul_le_mul_of_nonneg_right (s.b.add hi hj) (pow_nonneg s.y_pos.le _)

variable {i j k : ℤ} {m n p : ℕ}

lemma plus {a c : ℝ} (ha : a ≤ s.w i m) (hc : c ≤ s.w j n)
    (hi : i+1 ≤ k) (hj : j+1 ≤ k) (hm : m ≤ p) (hn : n ≤ p) : a+c ≤ s.w k p :=
  (add_le_add ha hc).trans (s.add hi hj hm hn)

lemma times {a c : ℝ} (ha : a ≤ s.w i m) (hc : c ≤ s.w j n)
    (hn : 0 ≤ c) : a*c ≤ s.w (i+j) (m+n) :=
  (mul_le_mul ha hc hn (s.nn _ _)).trans_eq (s.prod _ _ _ _)

lemma lift_mul {T : Type} [NormedRing T] {a c : T} (ha : ‖a‖ ≤ s.w i m)
    (hc : ‖c‖ ≤ s.w j n) : ‖a*c‖ ≤ s.w (i+j) (m+n) :=
  (norm_mul_le _ _).trans (s.times ha hc (norm_nonneg _))

lemma lift_add {T : Type} [NormedAddCommGroup T] {a c : T} (ha : ‖a‖ ≤ s.w i m)
    (hc : ‖c‖ ≤ s.w j n) (hi : i+1 ≤ k) (hj : j+1 ≤ k) (hm : m ≤ p) (hn : n ≤ p) :
    ‖a+c‖ ≤ s.w k p :=
  (norm_add_le _ _).trans (s.plus ha hc hi hj hm hn)

lemma lift_sub {T : Type} [NormedAddCommGroup T] {a c : T} (ha : ‖a‖ ≤ s.w i m)
    (hc : ‖c‖ ≤ s.w j n) (hi : i+1 ≤ k) (hj : j+1 ≤ k) (hm : m ≤ p) (hn : n ≤ p) :
    ‖a-c‖ ≤ s.w k p :=
  (norm_sub_le _ _).trans (s.plus ha hc hi hj hm hn)
end Scale
end Osc
end
end PartFactor
