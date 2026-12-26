import Conjectures.Collatz.ImageLagCensus.Base

namespace CollatzCensus

/- The tree grows by a factor two at each step and its inputs grow by at
most a factor 22. A scale factor 32 leaves a factor two after taking sixth
powers, enough to absorb any fixed period and initial input. -/
theorem choose_scale (y p : ℕ) (hy : 0 < y) :
    ∃ M : ℕ, ∀ N ≥ M, ∃ k : ℕ, 6*k+4 ≤ N ∧ 12*(22^k*y) ≤ N ∧
      N * p^6 < (2^k)^6 := by
  let c := 12*y
  have hc : 0 < c := by unfold c; omega
  let K := 32*c*p^6
  refine ⟨32^K*c, ?_⟩
  intro N hN
  let k := Nat.log 32 (N/c)
  have hK : 32^K ≤ N/c := (Nat.le_div_iff_mul_le hc).mpr hN
  have hpos : 0 < N/c := lt_of_lt_of_le (by positivity) hK
  have hlo : 32^k*c ≤ N := (Nat.le_div_iff_mul_le hc).mp
    (Nat.pow_log_le_self 32 hpos.ne')
  have hhi : N < 32^(k+1)*c := (Nat.div_lt_iff_lt_mul hc).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 32) (N/c))
  have hKk : K ≤ k := by
    by_contra! hm
    have hh := Nat.pow_le_pow_right (by decide : 0 < 32) (show k+1 ≤ K from hm)
    exact (not_lt_of_ge (Nat.mul_le_mul_right c hh |>.trans hN)) hhi
  refine ⟨k, ?_, ?_, ?_⟩
  · have hkm : k < 32^k := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left (by decide : 2 ≤ 32) k)
    have hl := Nat.mul_le_mul_left (32^k) (show 12 ≤ c by unfold c; omega)
    omega
  · calc
      _ = 22^k*c := by unfold c; ring
      _ ≤ 32^k*c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ ≤ N := hlo
  · have hm : K < 2^k := lt_of_le_of_lt hKk Nat.lt_two_pow_self
    calc
      N*p^6 ≤ 32^(k+1)*c*p^6 := Nat.mul_le_mul_right _ hhi.le
      _ = 32^k*K := by rw [pow_succ]; unfold K; ring
      _ < 32^k*2^k := Nat.mul_lt_mul_of_pos_left hm (by positivity)
      _ = (2^k)^6 := by rw [← mul_pow, ← pow_mul, Nat.mul_comm k, pow_mul]; rfl

theorem sixth_bound {N p k e : ℕ} (hp : 0 < p) (hN : 0 < N)
    (hg : N * p^6 < (2^k)^6)
    (h : 2^k * ((N-1)/p+1) ≤ e) : N^7 < e^6 := by
  let m := (N-1)/p+1
  have hmp : N ≤ m*p := by
    have hm : N-1 < m*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    omega
  have hpos : 0 < m := Nat.succ_pos _
  calc
    N^7 = N * N^6 := by ring
    _ ≤ N * (m*p)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmp _)
    _ = N * p^6 * m^6 := by ring
    _ < (2^k)^6 * m^6 := Nat.mul_lt_mul_of_pos_right hg (by positivity)
    _ = (2^k*m)^6 := (mul_pow _ _ _).symm
    _ ≤ e^6 := Nat.pow_le_pow_left h _

end CollatzCensus
