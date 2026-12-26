import Conjectures.Collatz.InverseSublinearBias.Initial

noncomputable section
open Finset
namespace SubBias

def charge (j k n z : ℕ) : ℝ :=
  ∑ h ∈ Ico 1 (n+1), ((n-h).choose (k-j):ℝ) * |d j h z|

def tail (r k n z : ℕ) : ℝ :=
  ∑ j ∈ Ico (r+1) (k+1), charge j k n z

lemma charge_nonneg (j k n z : ℕ) : 0 ≤ charge j k n z := by
  unfold charge
  exact sum_nonneg (fun _ _ => by positivity)

lemma tail_nonneg (r k n z : ℕ) : 0 ≤ tail r k n z :=
  sum_nonneg (fun _ _ => charge_nonneg ..)

lemma charge_next {j k : ℕ} (hj : j ≤ k) (n z : ℕ) :
    charge j (k+1) (n+1) z = charge j (k+1) n z + charge j k n z := by
  unfold charge
  rw [sum_Ico_succ_top (by omega : 1 ≤ n+1), Nat.sub_self, show k+1-j=k-j+1 by omega,
    Nat.choose_zero_succ,Nat.cast_zero,zero_mul,add_zero,← sum_add_distrib]
  apply sum_congr rfl
  intro h hh
  have e := mem_Ico.mp hh
  rw [show n+1-h=n-h+1 by omega, Nat.choose_succ_succ',Nat.cast_add,add_mul,add_comm]

lemma tail_next {r k : ℕ} (hr : r ≤ k) (n z : ℕ) :
    tail r (k+1) (n+1) z = tail r (k+1) n z + tail r k n z + |d (k+1) (n+1) z| := by
  have e : charge (k+1) (k+1) (n+1) z =
      charge (k+1) (k+1) n z + |d (k+1) (n+1) z| := by
    unfold charge
    rw [sum_Ico_succ_top (by omega : 1 ≤ n+1), Nat.sub_self (k+1),
      Nat.choose_zero_right,Nat.cast_one,one_mul]
    simp only [Nat.choose_zero_right]
  have f : (∑ j ∈ Ico (r+1) (k+1), charge j (k+1) (n+1) z) =
      (∑ j ∈ Ico (r+1) (k+1), charge j (k+1) n z) + tail r k n z := by
    unfold tail
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun j hj => charge_next (by have := mem_Ico.mp hj; omega) n z)
  unfold tail at *
  rw [sum_Ico_succ_top (by omega : r+1 ≤ k+1),sum_Ico_succ_top (by omega : r+1 ≤ k+1),e,f]
  ring

lemma err_next {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (z : ℕ) :
    err (k+1) (n+1) z = err (k+1) n z + err k n z + 2/3 * d (k+1) (n+1) z := by
  unfold err d
  rw [ite_eq_right (by omega : n+1 ≠ 0),Nat.add_sub_cancel,Nat.add_sub_cancel,
    Nat.choose_succ_succ',Nat.cast_add,
    Nat.choose_eq_choose_pred_add (show 0 < n by omega) (show 0 < k by omega),Nat.cast_add]
  ring

lemma d_small {j h : ℕ} (hl : h < j) (z : ℕ) : d j h z = 0 := by
  unfold d
  split
  · rfl
  · rw [B_small hl,B_small (show h-1<j by omega),B_small (show h-1<j-1 by omega)]
    ring

lemma cutoff {r : ℕ} (hr : 2 ≤ r) (n k z : ℕ) (hk : 2 ≤ k) (hz : z % 3 ≠ 0) :
    |err k n z| ≤ baseConst r * ((n-2).choose (k-2):ℝ) + tail r k n z := by
  induction n generalizing k with
  | zero =>
    have hp := baseConst_pos r
    have et : err k 0 z = 0 := by
      unfold err
      rw [B_small (by omega),Nat.choose_eq_zero_of_lt (show 0 < k by omega),
        Nat.choose_eq_zero_of_lt (show 0-1 < k-1 by omega)]
      simp
    rw [et,abs_zero]
    exact add_nonneg (by positivity) (tail_nonneg ..)
  | succ n ih =>
    by_cases hd : n+1 < k
    · have hp := baseConst_pos r
      have et : err k (n+1) z = 0 := by
        unfold err
        rw [B_small hd,Nat.choose_eq_zero_of_lt hd,
          Nat.choose_eq_zero_of_lt (show n+1-1 < k-1 by omega)]
        simp
      rw [et,abs_zero]
      exact add_nonneg (by positivity) (tail_nonneg ..)
    by_cases hl : k ≤ r
    · exact (initial hl hk (by omega) hz).trans (le_add_of_nonneg_right (tail_nonneg ..))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    have he := ih (k+1) hk
    have hf := ih k (by omega)
    rw [tail_next (by omega),err_next (by omega) (by omega),
      show n+1-2=n-2+1 by omega,show k+1-2=k-2+1 by omega,Nat.choose_succ_succ',Nat.cast_add]
    rw [show k+1-2=k-2+1 by omega] at he
    have g := abs_nonneg (d (k+1) (n+1) z)
    have u := abs_le.mp (le_refl |d (k+1) (n+1) z|)
    rw [abs_le] at he hf ⊢
    constructor <;> linarith only [he,hf,g,u]

end SubBias
