import Mathlib

namespace OSCount
open Finset

lemma arith {q n e d x : ℕ} (hq : 1 < q)
    (h : (q : ℤ) * (x + (q : ℤ)^d) - (q : ℤ)^(2*n+e-d) =
      (q : ℤ) * (q : ℤ)^n - (q : ℤ)^(n+e)) :
    d ≤ n ∧ (d = n → x = 0) ∧
    (d < n → x = (∑ i ∈ range (n-d), q^i) * (q^(n-d-1+e)+1) * (q^(d+1)-q^d)) := by
  have hq' : 1 < (q : ℤ) := by exact_mod_cast hq
  have hpos : (0 : ℤ) < q := by omega
  refine ⟨?_,?_,?_⟩
  · by_contra! hlt
    have h1 := pow_lt_pow_right₀ hq' hlt
    have h2 := pow_le_pow_right₀ hq'.le (show 2*n+e-d ≤ n+e by omega)
    have h3 := mul_lt_mul_of_pos_left h1 hpos
    have h4 : (0 : ℤ) ≤ q * (x : ℤ) := by positivity
    linarith
  · rintro rfl
    rw [show 2*d+e-d = d+e by omega] at h
    have ht : (q : ℤ) * x = 0 := by linarith
    exact_mod_cast (mul_eq_zero.mp ht).resolve_left hpos.ne'
  · intro hlt
    have h1 := pow_le_pow_right₀ hq.le (Nat.le_succ d)
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h1,Nat.cast_add,Nat.cast_one,
      Nat.cast_sum]
    simp only [Nat.cast_pow]
    have hh : (q : ℤ)^(d+1) - (q : ℤ)^d = (q : ℤ)^d * ((q : ℤ)-1) := by
      rw [pow_succ]; ring
    rw [hh]
    have hpow : (q : ℤ)^n = (q : ℤ)^d * (q : ℤ)^(n-d) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    have hx : (q : ℤ)^(2*n+e-d) =
        q * (q : ℤ)^d * (q : ℤ)^(n-d) * (q : ℤ)^(n-d-1+e) := by
      rw [← pow_succ',← pow_add,← pow_add]
      congr 1
      omega
    have hy : (q : ℤ)^(n+e) = q * (q : ℤ)^d * (q : ℤ)^(n-d-1+e) := by
      rw [← pow_succ',← pow_add]
      congr 1
      omega
    rw [hx,hy,hpow] at h
    apply mul_left_cancel₀ hpos.ne'
    linear_combination h - (q : ℤ) * (q : ℤ)^d * ((q : ℤ)^(n-d-1+e)+1) *
      geom_sum_mul (q : ℤ) (n-d)

end OSCount
