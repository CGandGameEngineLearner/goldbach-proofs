import Conjectures.Collatz.DriftSparsePeak.Separation

noncomputable section
open Finset CollatzDriftPairs DWB
namespace DSP

theorem d_nonneg (h : ℕ) : 0 ≤ D h := norm_nonneg _

theorem d_sub {a b : ℕ} (hle : a ≤ b) : D (b-a) ≤ D a + D b := by
  have hc := norm_sub_le (atom 3 ^ a - 1) (atom 3 ^ b - 1)
  rw [sub_sub_sub_cancel_right,norm_sub_rev _ (1:ℂ),norm_sub_rev _ (1:ℂ)] at hc
  have h : ‖atom 3 ^ a - atom 3 ^ b‖ = D (b-a) := by
    calc
      _ = ‖atom 3 ^ a * (1 - atom 3 ^ (b-a))‖ := by
        rw [mul_sub,mul_one,← pow_add,Nat.add_sub_of_le hle]
      _ = _ := by rw [norm_mul,norm_pow,atom_norm,one_pow,one_mul]; rfl
  rw [h] at hc
  exact hc

theorem resonant_gap {a b n : ℕ} (hn : 0 < n) (hab : a < b)
    (ha : (n:ℝ) * D a ^ 100 ≤ 1) (hb : (n:ℝ) * D b ^ 100 ≤ 1) :
    Real.log (n : ℝ) ≤ 600 * ((b : ℝ) - a) := by
  let d := b-a
  let w := max (D a) (D b)
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have hw : 0 ≤ w := (d_nonneg a).trans (le_max_left _ _)
  have hw1 : (n:ℝ) * w ^ 100 ≤ 1 := by
    rcases max_choice (D a) (D b) with h|h
    · simpa only [w,h] using ha
    · simpa only [w,h] using hb
  have hw2 : 1 ≤ (2 * (3 : ℝ)^d) * w := by
    apply (d_lower hd).trans
    rw [mul_comm 2,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (d_sub hab.le).trans
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hbound : (n : ℝ) ≤ (2 * (3 : ℝ)^d) ^ 100 := calc
    _ ≤ (n : ℝ) * ((2 * (3 : ℝ)^d) * w) ^ 100 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw2)
    _ = (2 * (3 : ℝ)^d) ^ 100 * ((n : ℝ) * w ^ 100) := by rw [mul_pow,mul_left_comm]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hw1
  have hl := Real.log_le_log (by positivity) hbound
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have he : (b : ℝ) - a = d := (Nat.cast_sub hab.le).symm
  rw [he]
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,hd', Real.log_two_lt_d9, mul_le_mul_of_nonneg_left Real.log_three_lt_d9.le (Nat.cast_nonneg (α:=ℝ) d)]

private theorem span (L : ℝ) (A : Finset ℕ) (h0 : ∀ a ∈ A, L ≤ 600 * (a:ℝ))
    (hs : ∀ a ∈ A, ∀ b ∈ A, a < b → L ≤ 600 * ((b:ℝ) - a))
    (B : ℝ) (hB : 0 ≤ B) (hA : ∀ a ∈ A, 600 * (a:ℝ) ≤ B) :
    (A.card : ℝ) * L ≤ B := by
  induction A using Finset.induction_on_max generalizing B with
  | empty => simpa using hB
  | insert a s ha ih =>
    have h0' := h0 a (mem_insert_self _ _)
    have hA' := hA a (mem_insert_self _ _)
    have hi := ih (fun x hx => h0 x (mem_insert_of_mem hx))
      (fun x hx y hy => hs x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      (600 * (a:ℝ) - L) (by linarith) (by
        intro x hx
        linarith [hs x (mem_insert_of_mem hx) a (mem_insert_self _ _) (ha _ hx)])
    have hn : a ∉ s := fun hh => (ha a hh).false
    rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    linarith

theorem resonant_card {n : ℕ} (hn : 0 < n) :
    ((R n).card : ℝ) * Real.log n ≤ 1200 * n := by
  apply span
  · intro a ha
    have ha' := mem_filter.mp ha
    have h := resonant_gap (a:=0) hn (mem_Icc.mp ha'.1).1 (by simp [D]) ha'.2
    simpa using h
  · exact fun _ ha _ hb hab => resonant_gap hn hab (mem_filter.mp ha).2 (mem_filter.mp hb).2
  · positivity
  · intro a ha
    have h : (a:ℝ) ≤ 2 * n := by exact_mod_cast (mem_Icc.mp (mem_filter.mp ha).1).2
    linarith

end DSP
end
