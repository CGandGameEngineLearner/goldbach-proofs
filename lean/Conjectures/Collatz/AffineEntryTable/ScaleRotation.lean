import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section
namespace EntryTable

def α := Real.log 3 / Real.log 2

lemma log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma alpha_box : 1 ≤ α ∧ α ≤ 2 := by
  unfold α
  constructor
  · rw [le_div_iff₀ log_two,one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  · rw [div_le_iff₀ log_two]
    have e := Real.log_le_log (by norm_num : (0:ℝ) < 3)
      (show (3:ℝ) ≤ 2^2 by norm_num)
    simpa only [Real.log_pow,Nat.cast_ofNat] using e

def Sep (c : ℝ) := ∀ q : ℕ, 0 < q → ∀ p : ℤ,
  c ≤ |(q:ℝ)*α-p| * q^2 * Real.sqrt q

lemma dirichlet {n : ℕ} (hn : 0 < n) :
    ∃ p q : ℕ, 0 < q ∧ q ≤ n ∧ p ≤ 3*q ∧ |(p:ℝ)-q*α| ≤ 1/(n:ℝ) := by
  obtain ⟨j,k,hk,kn,e⟩ := Real.exists_int_int_abs_mul_sub_le α hn
  have a : |(k:ℝ)*α-j| ≤ 1/(n:ℝ) := e.trans
    (one_div_le_one_div_of_le (by positivity) (by linarith))
  have b := (abs_le.mp (a.trans (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) (by exact_mod_cast hn) |>.trans (by norm_num : (1:ℝ)/1 ≤ 1))))
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
  have k0 : 0 ≤ (k:ℝ) := by linarith only [k1]
  have j0 : 0 ≤ (j:ℝ) := by
    linarith only [k1,b.2,mul_le_mul_of_nonneg_left alpha_box.1 k0]
  have j1 : (j:ℝ) ≤ 3*k := by
    linarith only [k1,b.1,mul_le_mul_of_nonneg_left alpha_box.2 k0]
  have lj : 0 ≤ j := by exact_mod_cast j0
  have uj : j ≤ 3*k := by exact_mod_cast j1
  refine ⟨j.toNat,k.toNat,by omega,by omega,by omega,?_⟩
  have uj' : (j.toNat:ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg lj
  have uk' : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk.le
  rw [uj',uk',abs_sub_comm]
  exact a

lemma initial {m i j : ℕ} {θ : ℝ} (hi : i < m) (hj : j < m)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (e : ℝ) :
    ∃ r s : ℕ, r % m = i ∧ s % m = j ∧ r+s ≤ 6*m ∧
      |θ + r - s*α| ≤ 6*m ∧ (θ + r - s*α)*e ≤ 0 := by
  have mp : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have ip : (i:ℝ) < m := by exact_mod_cast hi
  have jp : (j:ℝ) < m := by exact_mod_cast hj
  have u := mul_le_mul_of_nonneg_left alpha_box.2 (Nat.cast_nonneg (α := ℝ) j)
  have v := mul_le_mul_of_nonneg_left alpha_box.1 (Nat.cast_nonneg (α := ℝ) j)
  have w := mul_le_mul_of_nonneg_left alpha_box.1 (Nat.cast_nonneg (α := ℝ) m)
  have z := mul_le_mul_of_nonneg_left alpha_box.2 (Nat.cast_nonneg (α := ℝ) m)
  have ii := Nat.cast_nonneg (α := ℝ) i
  have jj := Nat.cast_nonneg (α := ℝ) j
  rcases le_total e 0 with he|he
  · refine ⟨i+3*m,j,?_,Nat.mod_eq_of_lt hj,by omega,?_,?_⟩
    · rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
    · push_cast;rw [abs_le];constructor <;> linarith
    · exact mul_nonpos_of_nonneg_of_nonpos (by push_cast;linarith) he
  · refine ⟨i,j+2*m,Nat.mod_eq_of_lt hi,?_,by omega,?_,?_⟩
    · rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
    · push_cast;rw [abs_le];constructor <;> linarith
    · exact mul_nonpos_of_nonpos_of_nonneg (by push_cast;linarith) he

lemma tune {x y : ℝ} (e : x*y ≤ 0) (p : 0 < |y|) :
    ∃ k : ℕ, k*|y| ≤ |x| ∧ |x+k*y| ≤ |y| := by
  let k := ⌊|x|/|y|⌋₊
  have u : k*|y| ≤ |x| := (le_div_iff₀ p).mp
    (Nat.floor_le (div_nonneg (abs_nonneg _) p.le))
  have v : |x| < ((k:ℝ)+1)*|y| := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  refine ⟨k,u,?_⟩
  rw [abs_le]
  rcases lt_or_gt_of_ne (abs_pos.mp p) with hy|hy
  · have hx : 0 ≤ x := by
      by_contra! hx
      exact e.not_gt (mul_pos_of_neg_of_neg hx hy)
    rw [abs_of_neg hy,abs_of_nonneg hx] at u v
    rw [abs_of_neg hy]
    constructor <;> linarith
  · have hx : x ≤ 0 := by
      by_contra! hx
      exact e.not_gt (mul_pos hx hy)
    rw [abs_of_pos hy,abs_of_nonpos hx] at u v
    rw [abs_of_pos hy]
    constructor <;> linarith

lemma boost {c e : ℝ} {q k n : ℕ} (hc : 0 < c) (hn : q ≤ n)
    (a : c ≤ |e| * q^2 * Real.sqrt q) (b : k*|e| ≤ 6) :
    (k:ℝ) ≤ (6/c)*n^2*Real.sqrt n := by
  have kg : 0 ≤ (k:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hc
  calc
    _ ≤ k*(|e| * q^2 * Real.sqrt q) := mul_le_mul_of_nonneg_left a kg
    _ = (k*|e|)*q^2*Real.sqrt q := by ring
    _ ≤ 6*(n:ℝ)^2*Real.sqrt n := by gcongr
    _ = _ := by field_simp

def Rotate (B : ℝ) := ∀ (m n i j : ℕ) (θ : ℝ), i < m → j < m → 0 < n →
    0 ≤ θ → θ ≤ 1 → ∃ a b : ℕ, a % m = i ∧ b % m = j ∧
      |θ + a - b*α| ≤ (m:ℝ)/n ∧ (a:ℝ)+b ≤ B*m*n^3*Real.sqrt n

lemma rotation (sep : ∃ c : ℝ, 0 < c ∧ Sep c) :
    ∃ B : ℝ, 0 < B ∧ Rotate B := by
  obtain ⟨c,hc,lower⟩ := sep
  refine ⟨6+4*(6/c),by positivity,fun m n i j θ hi hj hn h0 h1 => ?_⟩
  obtain ⟨p,q,hq,hqn,hpq,e⟩ := dirichlet hn
  let d := (p:ℝ)-q*α
  have mp : 0 < m := by omega
  have mr : 0 < (m:ℝ) := by positivity
  have lo : c ≤ |d| * q^2*Real.sqrt q := by
    have l := lower q hq p
    rw [Int.cast_natCast,abs_sub_comm] at l
    exact l
  have dp : 0 < |d| := by
    by_contra! v
    have g := le_antisymm v (abs_nonneg d)
    rw [g,zero_mul,zero_mul] at lo
    exact hc.not_ge lo
  obtain ⟨r,s,ri,sj,rs,x,u⟩ := initial hi hj h0 h1 ((m:ℝ)*d)
  obtain ⟨k,ka,kb⟩ := tune u (by rw [abs_mul,abs_of_pos mr];positivity)
  rw [abs_mul,abs_of_pos mr] at ka kb
  have bound : k*|d| ≤ 6 := by
    apply le_of_mul_le_mul_right _ mr
    rw [show (k:ℝ)*|d| * m = k*(m*|d|) by ring]
    exact ka.trans x
  have hb := boost hc hqn lo bound
  refine ⟨r+(k*p)*m,s+(k*q)*m,?_,?_,?_,?_⟩
  · rw [Nat.add_mul_mod_self_right,ri]
  · rw [Nat.add_mul_mod_self_right,sj]
  · push_cast
    rw [show θ + (r+k*(p:ℝ)*m) - (s+k*(q:ℝ)*m)*α =
       (θ+r-s*α)+k*(m*d) by unfold d;ring]
    exact kb.trans ((mul_le_mul_of_nonneg_left e mr.le).trans_eq (by ring))
  · push_cast
    have ab : (r:ℝ)+s ≤ 6*m := by exact_mod_cast rs
    have pq : (p:ℝ)+q ≤ 4*n := by exact_mod_cast (show p+q ≤ 4*n by omega)
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have sn : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr n1
    have n3 := one_le_pow₀ n1 (n := 3)
    calc
      _ = (r:ℝ)+s+(k:ℝ)*(p+(q:ℝ))*m := by ring
      _ ≤ 6*m+((6/c)*n^2*Real.sqrt n)*(4*n)*m := by gcongr
      _ ≤ 6*m*((n:ℝ)^3*Real.sqrt n)+((6/c)*n^2*Real.sqrt n)*(4*n)*m := by
        exact add_le_add_left (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le n3 sn)) _
      _ = _ := by ring

end EntryTable
end
