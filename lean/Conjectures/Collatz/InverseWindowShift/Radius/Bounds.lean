import Conjectures.Collatz.InverseWindowShift.Radius.Aggregate

namespace IRAD
open Finset Branch26 IEB

variable {n m k y H L l j : ℕ}

theorem radius_lower (hk : 0 < k) (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ l) (hlo : 3^k < y) (hhi : y < 2*3^k) (hy : y % 3 ≠ 0)
    (hun : l ≤ n) (hh : 2^l ≤ 2^m * H) :
    (l.choose k:ℝ) - (q k:ℝ)*((hits n m k y H).card:ℝ) ≤
      61*((k:ℝ)/l)*(l.choose k:ℝ) := by
  have hs := lower_cover hun hh hlo hhi
  have hq := Nat.mul_le_mul_left (q k) hs
  have hx : (↑(q k * F k l (2^(n-l)*y)):ℝ) ≤
      ↑(q k * ((hits n m k y H).card + ∑ r ∈ Icc 1 k, (dense k l (2^(n-l)*y) r).card)) :=
    by exact_mod_cast hq
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,mul_add] at hx
  have he := (abs_le.mp (ordinary hk hl hc hn (zunit (n-l) hy))).1
  linarith only [he,hx,total_price hk hl hc hn (2^(n-l)*y)]

theorem radius_upper (hk : 0 < k) (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ l) (hlo : 3^k < y) (hhi : y < 2*3^k) (hy : y % 3 ≠ 0)
    (hj : l ≤ j) (hu : j ≤ l+1) (hjn : j ≤ n) (hh : n = j ∨ 2^m * H ≤ 2^j) :
    (q k:ℝ)*((hits n m k y H).card:ℝ) - (l.choose k:ℝ) ≤
      28*((k:ℝ)/l)*(l.choose k:ℝ) := by
  have hs := upper_cover hjn hh hlo hhi
  have hx : (q k:ℝ)*((hits n m k y H).card:ℝ) ≤ (q k:ℝ)*(F k j (2^(n-j)*y):ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity)
  have he := (abs_le.mp (ordinary hk hl hc (hn.trans hj) (zunit (n-j) hy))).2
  have hk' : k ≤ l := (Nat.le_mul_of_pos_left _ (by positivity)).trans hn
  linarith only [he,hx,choose_delta hk hk' hj hu,choose_step hk hl hn hj hu]

theorem radius (hk : 0 < k) (hH : 0 < H) (hm : m ≤ n)
    (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2)) (hn : 3^(L+4)*k ≤ m)
    (hlo : 3^k < y) (hhi : y < 2*3^k) (hy : y % 3 ≠ 0) :
    let l := min n (m+Nat.log 2 H)
    |((q k * (hits n m k y H).card:ℕ):ℝ)/(l.choose k:ℝ) - 1| ≤ 120*(k:ℝ)/l := by
  let l := min n (m+Nat.log 2 H)
  let j := min n (l+1)
  have hlm : m ≤ l := le_min hm (Nat.le_add_right _ _)
  have hln : l ≤ n := min_le_left _ _
  have hj : l ≤ j := le_min hln (by omega)
  have hu : j ≤ l+1 := min_le_right _ _
  have hjn : j ≤ n := min_le_left _ _
  have h1 : 2^l ≤ 2^m * H := calc
    _ ≤ 2^(m+Nat.log 2 H) := Nat.pow_le_pow_right (by decide) (min_le_right _ _)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hH.ne')
  have h2 : n = j ∨ 2^m * H ≤ 2^j := by
    by_cases he : n = j
    · exact Or.inl he
    have ht : j = m+(Nat.log 2 H+1) := by simp only [j,l] at he ⊢; omega
    rw [ht,pow_add]
    exact Or.inr (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide) H).le)
  have hleft := radius_lower hk hl hc (hn.trans hlm) hlo hhi hy hln h1
  have hright := radius_upper hk hl hc (hn.trans hlm) hlo hhi hy hj hu hjn h2
  have hkl : k ≤ l := (Nat.le_mul_of_pos_left _ (by positivity)).trans (hn.trans hlm)
  have hp : 0 < (l.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkl
  have he : 0 ≤ ((k:ℝ)/l)*(l.choose k:ℝ) := by positivity
  change |((q k * (hits n m k y H).card:ℕ):ℝ)/(l.choose k:ℝ) - 1| ≤ 120*(k:ℝ)/l
  rw [Nat.cast_mul,← div_self hp.ne',← sub_div,abs_div,abs_of_pos hp,
    div_le_iff₀ hp,mul_div_assoc,abs_le]
  constructor <;> linarith only [hleft,hright,he]

end IRAD
