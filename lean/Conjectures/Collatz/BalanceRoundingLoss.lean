import Conjectures.Collatz.ImageCriticalPotential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

open Finset
noncomputable section
namespace DropLoss

def p := Real.log 2 / Real.log 3
def r := Real.binEntropy p / Real.log 2

lemma log2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma log3p : 0 < Real.log 3 := Real.log_pos (by norm_num)
lemma pp : 0 < p := div_pos log2p log3p
lemma p1 : p < 1 := (div_lt_one log3p).mpr (Real.log_lt_log (by norm_num) (by norm_num))

lemma p_lb : 429 < 680 * p := by
  have exactint : (3:ℕ)^429 < 2^680 := by decide +kernel
  have logs (a b : ℕ) (e : (3:ℕ)^a < 2^b) :
      a * Real.log 3 < b * Real.log 2 := by
    have cmp : (3:ℝ)^a < 2^b := by exact_mod_cast e
    have w := Real.log_lt_log (by positivity) cmp
    rwa [Real.log_pow,Real.log_pow] at w
  have z := logs 429 680 exactint
  push_cast at z
  rw [p,← mul_div_assoc,lt_div_iff₀ log3p]
  exact z

lemma entropy_upper {x y : ℝ} (h : 0 < x) (e : 0 < y) :
    x * Real.log x⁻¹ ≤ x * Real.log y⁻¹ + (y-x) := by
  have z := Real.log_le_sub_one_of_pos (div_pos e h)
  rw [Real.log_div e.ne' h.ne'] at z
  have u := mul_le_mul_of_nonneg_left z h.le
  rw [mul_sub x (y/x),mul_div_cancel₀ _ h.ne'] at u
  rw [Real.log_inv,Real.log_inv]
  linarith only [u]

lemma tangent : Real.binEntropy p ≤ Real.log 27 - Real.log 10 -
      p * (Real.log 17 - Real.log 10) := by
  have a := entropy_upper pp (by norm_num : (0:ℝ) < 17/27)
  have b := entropy_upper (sub_pos.mpr p1) (by norm_num : (0:ℝ) < 10/27)
  rw [Real.log_inv (17/27), Real.log_div (by norm_num) (by norm_num)] at a
  rw [Real.log_inv (10/27), Real.log_div (by norm_num) (by norm_num)] at b
  unfold Real.binEntropy
  linarith only [a,b]

lemma numeric :
    680 * Real.log 27 < 646 * Real.log 2 + 429 * Real.log 17 + 251 * Real.log 10 := by
  have u : (27:ℕ)^680 < 2^646 * 17^429 * 10^251 := by decide +kernel
  have logs (a b c d : ℕ) (e : (27:ℕ)^a < 2^b * 17^c * 10^d) :
      a * Real.log 27 < b * Real.log 2 + c * Real.log 17 + d * Real.log 10 := by
    have v : (27:ℝ)^a < 2^b * 17^c * 10^d := by exact_mod_cast e
    have z := Real.log_lt_log (by positivity) v
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at z
  have t := logs 680 646 429 251 u
  push_cast at t
  exact t

theorem strict : r < 19/20 := by
  have a : Real.log 10 < Real.log 17 := Real.log_lt_log (by norm_num) (by norm_num)
  have b := mul_lt_mul_of_pos_right p_lb (sub_pos.mpr a)
  rw [r,div_lt_iff₀ log2p]
  linarith only [tangent,numeric,b]

end DropLoss
end

open Finset
noncomputable section
namespace DropLoss

def T (x : ℕ) := if x % 2 = 0 then x/2 else (3*x+1)/2
def X (x i : ℕ) := T^[i] x
def atn (i x : ℕ) := Nat.rec (motive:=fun _ => ℕ) x (fun _ y => T y) i
def q (x : ℝ) := x^r * (1 + Real.log x)
def α : ℝ := (19/20-r)/2
def β : ℝ := 1/20+α
def K : ℝ := 1+1/α

lemma apos : 0 < α := half_pos (sub_pos.mpr strict)
lemma bpos : 0 < β := by unfold β; linarith only [apos]
lemma kpos : 0 < K := by unfold K;have := apos;positivity
lemma rep (i x : ℕ) : atn i x = X x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show X x (i+1) = T (X x i) from Function.iterate_succ_apply' T i x]
    exact congrArg T ih

lemma potential : ∃ C : ℝ, 0 < C ∧ ∀ x n : ℕ, Set.InjOn (X x) (Set.Iic n) →
    (∀ i ≤ n, 1 ≤ X x i) → (∑ i ∈ range (n+1), 1 / q (X x i)) ≤ C := by
  have e : ∃ C : ℝ, 0 < C ∧ ∀ x z L : ℕ, Set.InjOn (fun i => atn i x) (Set.Iio L) →
      (∑ i ∈ range L, let y : ℝ := 1 + |(atn i x:ℝ)-z|;
       1 / (y^r * (1+Real.log y)^(1:ℝ))) ≤ C :=
    Conjectures.Collatz.ImageCriticalPotential 1 (by norm_num)
  obtain ⟨C,hC,v⟩ := e
  refine ⟨C,hC,fun x n s h => ?_⟩
  have f : Set.InjOn (fun i => atn i x) (Set.Iio (n+1)) := by
    intro i hi j hj z
    change atn i x = atn j x at z
    rw [rep,rep] at z
    exact s (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj) z
  apply le_trans _ (v x 1 (n+1) f)
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  have a : (1:ℝ) ≤ X x i := by exact_mod_cast h i (Nat.le_of_lt_succ (mem_range.mp hi))
  dsimp
  rw [rep,Nat.cast_one,abs_of_nonneg (sub_nonneg.mpr a),add_sub_cancel,Real.rpow_one]
  rfl

lemma point {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (le : y ≤ x) :
    y^β * (1/x) ≤ K*(1/q x) := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have pq : 0 < q x := mul_pos (Real.rpow_pos_of_pos hp _)
    (by linarith only [Real.log_nonneg hx])
  have l : 1+Real.log x ≤ K*x^α := by
    have a := Real.one_le_rpow hx apos.le
    have b := Real.log_le_rpow_div hp.le apos
    rw [K,add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith only [a,b]
  have z : β+r+α = 1 := by unfold β α;ring
  rw [← mul_div_assoc,mul_one,← mul_div_assoc,mul_one,div_le_div_iff₀ hp pq]
  calc
    _ ≤ x^β * (x^r * (K*x^α)) := mul_le_mul
      (Real.rpow_le_rpow hy le bpos.le)
      (mul_le_mul_of_nonneg_left l (by positivity)) pq.le (by positivity)
    _ = K*(x^β*x^r*x^α) := by ring
    _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp,z,Real.rpow_one]

lemma budget : ∃ H₀ : ℕ, ∀ H x n : ℕ, H₀ ≤ H → Set.InjOn (X x) (Set.Iic n) →
    (∀ i ≤ n, H ≤ X x i) → (H:ℝ)^(1/20:ℝ) * (∑ i ∈ range (n+1), 1 / (X x i:ℝ)) ≤ 1 := by
  obtain ⟨C,hC,h⟩ := potential
  have kp := kpos
  obtain ⟨N,hN⟩ := exists_nat_gt ((K*C)^(1/α))
  refine ⟨N+1,fun H x n hH s v => ?_⟩
  have one : ∀ i ≤ n, 1 ≤ X x i := fun i hi => le_trans (by omega : 1 ≤ H) (v i hi)
  have b := mul_le_mul_of_nonneg_left (h x n s one) kp.le
  have h1 : (H:ℝ)^β * (∑ i ∈ range (n+1), 1/(X x i:ℝ)) ≤ K*C := by
    apply le_trans _ b
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i hi => point ?_ (Nat.cast_nonneg H) ?_
    · exact_mod_cast one i (Nat.le_of_lt_succ (mem_range.mp hi))
    · exact_mod_cast v i (Nat.le_of_lt_succ (mem_range.mp hi))
  have a : (K*C)^(1/α) ≤ (H:ℝ) := hN.le.trans (Nat.cast_le.mpr (by omega))
  have l := Real.rpow_le_rpow (by positivity) a apos.le
  rw [← Real.rpow_mul (by positivity : 0 ≤ K*C),one_div,inv_mul_cancel₀ apos.ne',Real.rpow_one] at l
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [β,Real.rpow_add hh,mul_comm _ ((H:ℝ)^α),mul_assoc] at h1
  exact le_of_mul_le_mul_left (by rw [mul_one];exact h1.trans l)
    (Real.rpow_pos_of_pos hh α)

end DropLoss
end

open Finset
noncomputable section
namespace DropLoss

def c (z : ℕ) := if z % 2 = 0 then 1 else 3
def Y (x n : ℕ) := Nat.rec (motive:=fun _ => ℕ) x (fun i u => c (X x i)*u/2) n

lemma step (x i : ℕ) : X x (i+1) = T (X x i) := Function.iterate_succ_apply' T i x
lemma stepY (x i : ℕ) : Y x (i+1) = c (X x i) * Y x i / 2 := rfl

lemma step_price (y : ℕ) : c y * y ≤ 2*T y ∧ 2*T y ≤ c y * y + 1 := by
  unfold c T
  split <;> omega

lemma le_Y (x i : ℕ) : Y x i ≤ X x i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have a := Nat.mul_le_mul_left (c (X x i)) ih
    rw [stepY,step]
    have b := step_price (X x i)
    omega

lemma pos {x : ℕ} (h : 0 < x) (i : ℕ) : 0 < X x i := by
  induction i with
  | zero => exact h
  | succ i ih => rw [step];unfold T;split <;> omega

lemma cross (x i : ℕ) : X x (i+1)*Y x i ≤ X x i * Y x (i+1) + X x i := by
  have e : 2*X x (i+1) ≤ c (X x i)*X x i + 1 := by rw [step];exact (step_price _).2
  have v : c (X x i)*Y x i ≤ 2*Y x (i+1)+1 := by rw [stepY];omega
  have u := Nat.mul_le_mul_right (Y x i) e
  have t := Nat.mul_le_mul_right (X x i) v
  linarith only [u,t,le_Y x i]

def loss (x i : ℕ) : ℝ := ((X x i:ℝ)-Y x i)/(X x i:ℝ)
lemma increment {x : ℕ} (hx : 0 < x) (i : ℕ) :
    loss x (i+1) ≤ loss x i + 1/(X x (i+1):ℝ) := by
  have a : (0:ℝ) < X x i := Nat.cast_pos.mpr (pos hx i)
  have b : (0:ℝ) < X x (i+1) := Nat.cast_pos.mpr (pos hx (i+1))
  have v : (X x (i+1):ℝ)*Y x i ≤ (X x i:ℝ)*Y x (i+1)+X x i := by exact_mod_cast cross x i
  unfold loss
  field_simp
  linarith only [v]

lemma accumulate {x : ℕ} (hx : 0 < x) (n : ℕ) :
    loss x n ≤ ∑ i ∈ range (n+1), 1/(X x i:ℝ) := by
  induction n with
  | zero =>
    rw [loss,show Y x 0 = X x 0 by rfl,sub_self,zero_div]
    exact sum_nonneg fun _ _ => by positivity
  | succ n ih =>
    rw [sum_range_succ]
    exact (increment hx n).trans (add_le_add_left ih _)

theorem result :
    ∃ H₀ : ℕ, ∀ H x n : ℕ, H₀ ≤ H → 0 < x → Set.InjOn (X x) (Set.Iic n) →
      (∀ i ≤ n, H ≤ X x i) → Y x n ≤ X x n ∧ H*(X x n-Y x n)^20 ≤ (X x n)^20 := by
  obtain ⟨N,hN⟩ := budget
  refine ⟨N,fun H x n h hx s z => ⟨le_Y _ _,?_⟩⟩
  have w := (mul_le_mul_of_nonneg_left (accumulate hx n)
    (by positivity : 0 ≤ (H:ℝ)^(1/20:ℝ))).trans (hN H x n h s z)
  have e : (0:ℝ) < X x n := Nat.cast_pos.mpr (pos hx n)
  have f : (H:ℝ)^(1/20:ℝ) * ((X x n - Y x n:ℕ):ℝ) ≤ (X x n:ℝ) := by
    rw [loss,← mul_div_assoc,div_le_iff₀ e,one_mul] at w
    rwa [Nat.cast_sub (le_Y _ _)]
  have r := pow_le_pow_left₀ (by positivity) f 20
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg H),show (1/20:ℝ)*(20:ℕ)=1 by norm_num,
    Real.rpow_one] at r
  exact_mod_cast r

end DropLoss
end

theorem Conjectures.Collatz.BalanceRoundingLoss : (by
  classical
  exact (let T : ℕ → ℕ := fun z => if z % 2 = 0 then z / 2 else (3*z+1)/2;
    let c : ℕ → ℕ := fun z => if z % 2 = 0 then 1 else 3;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let Y : ℕ → ℕ → ℕ := fun x n => Nat.rec (motive := fun _ => ℕ) x (fun i u => c (X x i) * u / 2) n;
    ∃ H₀ : ℕ, ∀ H x n : ℕ, H₀ ≤ H → 0 < x →
      Set.InjOn (X x) (Set.Iic n) → (∀ i : ℕ, i ≤ n → H ≤ X x i) →
      Y x n ≤ X x n ∧ H * (X x n - Y x n)^20 ≤ (X x n)^20)) := by
  classical
  intro T c X Y
  exact DropLoss.result
