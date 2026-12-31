import Conjectures.TriangleLogSaving.Db08.Growth
import Conjectures.TriangleLogSaving.Db08.Mert
import Conjectures.TriangleLogSaving.Db08.Ratios
import Conjectures.TriangleLogSaving.Db08.Sieve
import Conjectures.TriangleLogSaving.Db08.Loc

open Finset
namespace DBEnd

private theorem cross {x y r b : ℝ} {n : ℕ} (hx : 1 ≤ x) (_hy : 0 ≤ y)
    (h : x ≤ 1536 * y) (hb : 0 ≤ b) (hr : r*y^n ≤ b) : r*x^n ≤ 1536^n*b := by
  have hx0 : 0 ≤ x := by linarith
  rcases le_total r 0 with hn|hn
  · exact (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)).trans (by positivity)
  calc
    _ ≤ r*(1536*y)^n := by gcongr
    _ = 1536^n*(r*y^n) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

private theorem total {s : Finset ℕ} (f : ℕ → ℕ)
    {x m b : ℝ} (hx : 1 ≤ x) (hb : 0 ≤ b)
    (hs : (s.card:ℝ)*x ≤ 3073*m) (hf : ∀ i ∈ s, (f i:ℝ)*x^2 ≤ b) :
    (↑(∑ i ∈ s, f i):ℝ) * x^3 ≤ 3073*m*b := by
  push_cast
  have h0 : 0 ≤ x := by linarith
  calc
    _ = (∑ i ∈ s,(f i:ℝ)*x^2)*x := by rw [← sum_mul]; ring
    _ ≤ (∑ _i ∈ s, b)*x := mul_le_mul_of_nonneg_right (sum_le_sum hf) h0
    _ = (s.card:ℝ)*x*b := by simp [mul_right_comm]
    _ ≤ _ := by gcongr

theorem full (A : ℕ) : ∃ k₀ : ℕ, ∀ K : ℕ, k₀ ≤ K → ∀ N D : ℕ,
    1024 ≤ N → Even N → 8^K ≤ N → (N:ℝ) ≤ (↑(8^K : ℕ):ℝ)*(1+1 / L K^A) →
    2*D < N/2 → 2^(K-1)*(N/2) ≤ D^2 →
    ((tailD N D).card:ℝ) ≤ (9*3073*(4*1536^2+1))*sigma N*(↑(8^K : ℕ):ℝ)/L K^(2*A+3) ∧
    (0 < (tailD N D).card → ∃ p : ℕ, p.Prime ∧ 2^K < p ∧ 2^K*p^2 < N) := by
  obtain ⟨k, ht⟩ := growth A
  refine ⟨k, fun K hk N D hn he hy hu hd hd' => ?_⟩
  obtain ⟨hk0,hl,hw,hb,hm,herr⟩ := ht K hk
  obtain ⟨hpos,hcnt⟩ := locate (by omega) hy hl hu he hd hd'
  refine ⟨?_,hpos⟩
  obtain ⟨hu1,hu2⟩ := mert _ hw
  obtain ⟨hleft,hright⟩ := counts (A := A) hk0 hy he hu1
  have hw0 := Real.log_natCast_nonneg (W K)
  have hs := sig N
  have hu0 : (1:ℝ) ≤ base K := by exact_mod_cast (show 1 ≤ base K from Nat.one_le_pow K 2 (by decide))
  have hs0 : 0 ≤ sigma N := by linarith
  have hl0 : 0 < L K := by linarith
  have ha : ((leftP K A).card:ℝ) * L K ≤ 3073 * width K A := by
    have hg := cross (n := 1) hl hw0 hb zero_le_one (by simpa only [pow_one] using hu2 :
      (∏ p ∈ small (W K), (1 - 1 / (p:ℝ))) * Real.log (W K)^1 ≤ 1)
    rw [pow_one,pow_one] at hg
    have ht0 : err (W K)*L K ≤ width K A := by
      have h0 : 0 ≤ err (W K) := sq_nonneg _
      exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide : 2 ≠ 0)) h0).trans herr
    apply (mul_le_mul_of_nonneg_right hleft hl0.le).trans
    rw [add_mul,mul_assoc]
    linarith only [ht0,mul_le_mul_of_nonneg_left hg (show 0 ≤ (width K A:ℝ) by positivity)]
  let b : ℝ := (4*1536^2+1)*width K A*base K*sigma N
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hf (i) (hi : i ∈ leftP K A) :
      ((rightP N K A (base K+i)).card:ℝ)*L K^2 ≤ b := by
    have hg := cross hl hw0 hb (by positivity) (correction (by omega) he hw hu2)
    have hm0 : (width K A:ℝ) ≤ (width K A:ℝ)*base K*sigma N :=
      (le_mul_of_one_le_right (by positivity) hu0).trans (le_mul_of_one_le_right (by positivity) hs)
    apply (mul_le_mul_of_nonneg_right (hright i hi) (sq_nonneg _)).trans
    rw [add_mul,mul_assoc (2 * _ * _)]
    unfold b
    linarith only [herr.trans hm0,mul_le_mul_of_nonneg_left hg
      (show 0 ≤ (width K A:ℝ)*base K by positivity)]
  have hp := total (fun i => (rightP N K A (base K+i)).card) hl hb0 ha hf
  have hj := (mul_le_mul_of_nonneg_right (show ((tailD N D).card:ℝ) ≤
    ↑(∑ i ∈ leftP K A, (rightP N K A (base K+i)).card) by exact_mod_cast hcnt)
    (show 0 ≤ L K^3 by positivity)).trans hp
  have h8 : (↑(8^K : ℕ):ℝ) = (base K:ℝ)^3 := by
    unfold base
    push_cast
    rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul, ← pow_mul,Nat.mul_comm]
  rw [le_div_iff₀ (by positivity),pow_add,mul_comm (L K^(2*A)),← mul_assoc,h8]
  apply (mul_le_mul_of_nonneg_right hj (show 0 ≤ L K^(2*A) by positivity)).trans
  unfold b
  rw [mul_comm 2 A,pow_mul]
  convert mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2)
    (show 0 ≤ 3073*(4*1536^2+1)*(base K:ℝ)*sigma N by positivity) using 1 <;> ring
end DBEnd
