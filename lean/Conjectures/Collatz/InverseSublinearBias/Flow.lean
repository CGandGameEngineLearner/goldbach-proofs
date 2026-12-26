import Conjectures.Collatz.InverseSublinearBias.Cutoff
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Finset
namespace SubBias

def jump {R : Type} [Zero R] [OfNat R 3] [Mul R] (f : ℕ → R) (z : ℕ) : R :=
  if 2*z % 3 = 1 then 3 * f ((2*z-1)/3) else 0

/-- 精确长度的逆奇步算子。最内层的一段必须以逆奇步结束。 -/
def flow : ℕ → ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, h, f, z => if h = 0 then f z else 0
  | _+1, 0, _, _ => 0
  | k+1, h+1, f, z =>
    flow (k+1) h f (2*z) + jump (flow k h f) z
termination_by _ h _ _ => h

lemma jump_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℂ) (z : ℕ) :
    jump (fun u => ∑ i ∈ s, f i u) z = ∑ i ∈ s, jump (f i) z := by
  unfold jump
  split <;> simp_all only [mul_sum,sum_const_zero]

lemma flow_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℂ) (k h z : ℕ) :
    flow k h (fun u => ∑ i ∈ s, f i u) z = ∑ i ∈ s, flow k h (f i) z := by
  induction h generalizing k z with
  | zero => cases k <;> simp [flow]
  | succ h ih =>
    cases k with
    | zero => simp [flow]
    | succ k =>
      simp only [flow, ih, sum_add_distrib]
      have e : flow k h (fun u => ∑ i ∈ s, f i u) = fun u => ∑ i ∈ s, flow k h (f i) u :=
        funext fun u => ih k u
      rw [e,jump_sum]

lemma flow_mul (k h z : ℕ) (a : ℂ) (f : ℕ → ℂ) :
    flow k h (fun u => a * f u) z = a * flow k h f z := by
  induction h generalizing k z with
  | zero => cases k <;> simp [flow]
  | succ h ih =>
    cases k with
    | zero => simp [flow]
    | succ k =>
      rw [flow,flow,ih,mul_add]
      unfold jump
      split
      · rw [ih,mul_left_comm]
      · rw [mul_zero]

lemma flow_small {l h : ℕ} (hl : h < l) (f : ℕ → ℂ) (z : ℕ) : flow l h f z = 0 := by
  induction h generalizing l z with
  | zero => cases l with
    | zero => omega
    | succ l => rw [flow]
  | succ h ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [flow,ih (by omega)]
      unfold jump
      split
      · rw [ih (by omega),mul_zero,add_zero]
      · rw [add_zero]

def delta (k h z : ℕ) : ℂ := d k h z

lemma B_bit (k n z : ℕ) :
    B (k+1) (n+1) z = B (k+1) n (2*z) + jump (B k n) z := by
  unfold B
  rw [FourthLift.split_size,Nat.cast_add,mul_add,add_comm]
  apply congrArg (fun a => 3^(k+1) * (FourthLift.size (fun _ => True) (k+1) n (2*z):ℝ) + a)
  unfold jump
  by_cases h : 2*z % 3 = 1
  · rw [ite_eq_left h]
    by_cases v : k = 0 ∨ 2*z % 9 ≠ 1
    · rw [ite_eq_left (show FourthLift.ok k z 1 from
        ⟨by decide,by simpa only [pow_one] using h,by simpa only [pow_one] using v⟩)]
      rw [pow_succ',mul_assoc,FourthLift.D,pow_one]
    · rw [ite_eq_right (show ¬FourthLift.ok k z 1 by
        intro ht; exact v (by simpa only [pow_one] using ht.2.2)),Nat.cast_zero,mul_zero]
      dsimp only
      rw [show (3:ℝ)^k * (FourthLift.size (fun _ => True) k n ((2*z-1)/3):ℝ) = 0 from
        B_bad (by omega) (by omega),mul_zero]
  · rw [ite_eq_right h,ite_eq_right (show ¬FourthLift.ok k z 1 by
        intro ht; exact h (by simpa only [pow_one] using ht.2.1)),Nat.cast_zero,mul_zero]

lemma delta_next (k n z : ℕ) :
    delta (k+2) (n+1) z = delta (k+2) n (2*z) + jump (delta (k+1) n) z := by
  cases n with
  | zero =>
    simp [jump,delta,d,show k+2-1=k+1 by omega,B_small (show 1 < k+2 by omega),
      B_small (show 0 < k+2 by omega),B_small (show 0 < k+1 by omega)]
  | succ n =>
    simp only [delta,d,Nat.add_sub_cancel,Nat.succ_ne_zero,ite_false]
    rw [show k+2-1=k+1 by omega,B_bit (k+1) (n+1),B_bit (k+1) n z,B_bit k n z]
    unfold jump delta d
    simp only [Nat.succ_ne_zero, ite_false,Nat.add_sub_cancel]
    split <;> push_cast <;> ring

lemma delta_small {k h : ℕ} (hl : h < k) (z : ℕ) : delta k h z = 0 := by
  rw [delta,d_small hl,Complex.ofReal_zero]

lemma flow_repr (G : ℕ → ℕ → ℕ → ℂ)
    (h0 : ∀ k z, G (k+1) 0 z = 0)
    (hs : ∀ k n z, G (k+1) (n+1) z = G (k+1) n (2*z) + jump (G k n) z)
    (k n z : ℕ) :
    G k n z = ∑ i ∈ range (n+1), flow k (n-i) (G 0 i) z := by
  induction n generalizing k z with
  | zero =>
    cases k with
    | zero => simp [flow]
    | succ k => simp [h0,flow]
  | succ n ih =>
    cases k with
    | zero =>
      rw [sum_range_succ,Nat.sub_self,flow,ite_eq_left rfl]
      have v : (∑ i ∈ range (n+1), flow 0 (n+1-i) (G 0 i) z) = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [flow,ite_eq_right (by have := mem_range.mp hi; omega)]
      rw [v,zero_add]
    | succ k =>
      rw [hs, sum_range_succ,Nat.sub_self,flow,add_zero,ih (k+1)]
      have e : G k n = fun u => ∑ i ∈ range (n+1), flow k (n-i) (G 0 i) u :=
        funext (ih k)
      rw [e,jump_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show n+1-i=n-i+1 by omega,flow]

lemma flow_comp (l k n z : ℕ) (f : ℕ → ℂ) :
    flow (l+k) n f z = ∑ i ∈ range (n+1), flow l (n-i) (flow k i f) z := by
  have v := flow_repr (fun j m => flow (j+k) m f)
    (by intro j u; rw [Nat.succ_add, flow])
    (by intro j m u; rw [Nat.succ_add, flow]) l n z
  simpa only [zero_add] using v

lemma delta_comp {r : ℕ} (hr : 0 < r) (l n z : ℕ) :
    delta (l+r) n z = ∑ i ∈ range (n+1), flow l (n-i) (delta r i) z := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have v := flow_repr (fun j => delta (j+(r+1)))
    (by intro j u; exact delta_small (by omega) u)
    (by intro j m u; rw [show j+1+(r+1)=j+r+2 by omega,show j+(r+1)=j+r+1 by omega]
        exact delta_next _ _ _) l n z
  simpa only [zero_add] using v

end SubBias
