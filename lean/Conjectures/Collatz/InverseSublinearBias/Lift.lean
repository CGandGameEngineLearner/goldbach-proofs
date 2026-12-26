import Conjectures.Collatz.InverseSublinearBias.Flow
import Conjectures.Collatz.InverseSublinearBias.Slots

noncomputable section
open Finset
namespace SubBias

def root (k : ℕ) (x : ℝ) (a : ℕ) := (x+a)/3^k

def combWave (k h : ℕ) (x : ℝ) (M : ℕ → ℂ) (z : ℕ) : ℂ :=
  ∑ a ∈ range (3^k), M a * coeff k h (root k x a) * wave (2^h*root k x a) z

def mask (a : ℕ) : ℂ := if a % 3 = 0 then 0 else 1

lemma mask_mod (k i j : ℕ) (hk : 0 < k) : mask (i*3^k+j) = mask j := by
  have e : 3 ∣ i*3^k := dvd_mul_of_dvd_right (dvd_pow_self _ hk.ne') _
  rw [mask, Nat.add_mod, Nat.mod_eq_zero_of_dvd e, zero_add, Nat.mod_mod,mask]

lemma comb_zero (k z : ℕ) (x : ℝ) (M : ℕ → ℂ) : combWave k 0 x M z = 0 := by
  simp [combWave,coeff]

lemma comb_short {k : ℕ} (hk : 0 < k) (z : ℕ) (x : ℝ) (M : ℕ → ℂ) :
    combWave (k+1) 1 x M z = 0 := by
  simp only [combWave,coeff_short hk,mul_zero,zero_mul,sum_const_zero]

lemma lift_jump {k : ℕ} (h z : ℕ) (x : ℝ) (M : ℕ → ℂ)
    (hp : ∀ i j, M (i*3^k+j) = M j) :
    (∑ a ∈ range (3^(k+1)), M a * coeff k h (3*root (k+1) x a) *
      ep (root (k+1) x a * 2^h * (2*z-1:ℝ))) =
        jump (combWave k h x M) z := by
  rw [pow_succ',sum_flat,sum_comm]
  unfold jump combWave
  rw [show (if 2*z % 3 = 1 then 3 * ∑ a ∈ range (3^k), M a * coeff k h (root k x a) *
      wave (2^h*root k x a) ((2*z-1)/3) else 0) =
      ∑ a ∈ range (3^k), if 2*z % 3 = 1 then 3 * (M a * coeff k h (root k x a) *
      wave (2^h*root k x a) ((2*z-1)/3)) else 0 by split <;> simp_all only [mul_sum,sum_const_zero]]
  apply sum_congr rfl
  intro a _
  have et (i : ℕ) : root (k+1) x (i*3^k+a) = (root k x a+i)/3 := by
    unfold root
    push_cast
    rw [pow_succ]
    field_simp
    ring
  simp_rw [hp,et,show ∀ i : ℕ, 3 * ((root k x a+i)/3) = root k x a+i by intro;ring,
    coeff_mod]
  rw [← mul_sum,ep_thirds]
  split
  · unfold wave
    rw [mul_comm ((2:ℝ)^h) (root k x a)]
    ring
  · rw [mul_zero]

lemma comb_next {k h : ℕ} (hk : 0 < k) (hh : 0 < h) (z : ℕ) (x : ℝ) (M : ℕ → ℂ)
    (hp : ∀ i j, M (i*3^k+j) = M j) :
    combWave (k+1) (h+1) x M z =
      combWave (k+1) h x M (2*z) + jump (combWave k h x M) z := by
  rw [← lift_jump h z x M hp,combWave,combWave,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e (y : ℝ) : wave (2^(h+1)*y) z = wave (2^h*y) (2*z) := by
    unfold wave; push_cast; congr 1; ring
  rw [coeff_next hk hh, mul_add,add_mul,e]
  congr 1
  rw [← mul_assoc, mul_assoc (M i * coeff k h _),wave,←ep_add]
  push_cast
  congr 2
  ring


lemma comb_one (z : ℕ) (x : ℝ) :
    combWave 1 1 x (fun _ => 1) z = jump (wave x) z := by
  have e (a : ℕ) : (1:ℂ) * coeff 1 (0+1) (root 1 x a) *
      wave (2^(0+1)*root 1 x a) z = ep (((x+a)/3)*2^0*(2*z-1:ℝ)) := by
    rw [coeff_one,one_mul,wave,← ep_add,root,pow_one]
    congr 1
    ring
  rw [combWave,pow_one]
  simp_rw [e]
  rw [ep_thirds,pow_zero,mul_one]
  rfl

lemma comb_shift (n z : ℕ) (M : ℕ → ℂ) (x : ℝ) :
    combWave 1 (n+2) x M z = combWave 1 (n+1) x M (2*z) := by
  apply sum_congr rfl
  intro i _
  rw [coeff_one,coeff_one,wave,wave]
  push_cast
  congr 2
  ring

lemma comb_mask (z : ℕ) :
    combWave 1 1 0 mask z = (if 2*z % 3 = 1 then 3 else 0) - 1 := by
  have t : combWave 1 1 0 mask z + 1 = combWave 1 1 0 (fun _ => 1) z := by
    simp only [combWave,pow_one,show (3:ℕ)=Nat.succ (Nat.succ (Nat.succ 0)) by rfl,
      sum_range_succ,sum_range_zero]
    norm_num [root,coeff,amplitude,digits,mask,wave,ep_zero]
    ring
  rw [eq_sub_iff_add_eq.mpr t,comb_one]
  simp only [jump,wave,zero_mul,ep_zero,mul_one]

theorem flow_wave {k : ℕ} (hk : 0 < k) (n z : ℕ) (x : ℝ) :
    flow k n (wave x) z = combWave k n x (fun _ => 1) z := by
  induction n generalizing k z with
  | zero => rw [flow_small hk,comb_zero]
  | succ n ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    cases k with
    | zero =>
      cases n with
      | zero => rw [flow,flow,zero_add,comb_one]; simp only [show flow 0 0 (wave x) =
          wave x by funext t; simp [flow]]
      | succ n =>
        rw [flow,comb_shift,ih (by decide)]
        simp only [jump,flow,Nat.succ_ne_zero,ite_false,mul_zero,ite_self,add_zero]
    | succ k =>
      cases n with
      | zero => rw [flow_small (by omega),comb_short (by omega)]
      | succ n =>
        rw [flow,comb_next (by omega) (by omega) _ _ _ (fun i j => rfl),ih (by omega)]
        have e : flow (k+1) (n+1) (wave x) =
            combWave (k+1) (n+1) x (fun _ => 1) := funext (ih (by omega))
        rw [e]

theorem delta_wave {k z : ℕ} (hk : 0 < k) (hz : 0 < z) (n : ℕ) :
    delta k n z = combWave k n 0 mask z := by
  induction n generalizing k z with
  | zero => rw [delta_small hk,comb_zero]
  | succ n ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    cases k with
    | zero =>
      cases n with
      | zero =>
        rw [comb_mask,delta,d,ite_eq_right (by decide : (1:ℕ) ≠ 0),Nat.sub_self,
          B_bit,B_small (by decide : 0 < 1),B_small (by decide : 0 < 1),B_zero _ z hz]
        unfold jump
        split
        next h => rw [B_zero _ _ (by omega)]; norm_num
        · norm_num
      | succ n =>
        rw [comb_shift,← ih (by decide) (by omega : 0 < 2*z)]
        unfold delta d
        simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,Nat.sub_self,
          B_zero _ _ hz,B_zero _ _ (show 0 < 2*z by omega)]
        rw [B_bit _ _ z,B_bit _ n z]
        unfold jump
        split
        next h => rw [B_zero _ _ (by omega),B_zero _ _ (by omega)]; ring_nf
        · ring_nf
    | succ k =>
      cases n with
      | zero => rw [delta_small (by omega),comb_short (by omega)]
      | succ n =>
        rw [delta_next,comb_next (by omega) (by omega) _ _ _ (fun i j => mask_mod _ _ _ (by omega)),
          ih (by omega) (by omega : 0 < 2*z)]
        unfold jump
        split
        next h => rw [ih (by omega) (by omega : 0 < (2*z-1)/3)]
        · rfl

end SubBias
