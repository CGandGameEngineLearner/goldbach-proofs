import Mathlib

theorem Conjectures.CenterManuscripts.MazurAllowedOrders : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], (∀ P : E.toAffine.Point, (addOrderOf P).Prime → addOrderOf P ≤ 7) → (∀ P : E.toAffine.Point, addOrderOf P ∉ ([14, 15, 16, 20, 21, 24, 27] : List ℕ)) → (∀ P : E.toAffine.Point, addOrderOf P ∉ ([18, 25, 35, 49] : List ℕ)) → (∀ P : E.toAffine.Point, 0 < addOrderOf P → (addOrderOf P ≤ 10 ∨ addOrderOf P = 12))) := by
  classical
  intro E _ hp ha hb P hP
  let n := addOrderOf P
  have realize (d : ℕ) (h : d ∣ n) : ∃ Q : E.toAffine.Point, addOrderOf Q = d := by
    obtain ⟨k,hk⟩ := h
    have pos : 0 < d * k := hk ▸ (show 0 < n from hP)
    have nk : 0 < k := Nat.pos_of_mul_pos_left pos
    refine ⟨k • P, ?_⟩
    have he : addOrderOf P = d*k := hk
    rw [addOrderOf_nsmul_of_dvd nk.ne' (by rw [he]; exact dvd_mul_left _ _), he,
      Nat.mul_div_cancel _ nk]
  let bad := [14,15,16,20,21,24,27,18,25,35,49]
  have step : ∀ p ∈ Finset.range 8, p.Prime → ∀ k ∈ Finset.range 13, k ≤ 10 ∨ k = 12 →
      p*k ≤ 10 ∨ p*k = 12 ∨ ∃ b ∈ bad, b ∣ p*k := by
    unfold bad
    decide +kernel
  suffices ∀ d : ℕ, d ∣ n → d ≤ 10 ∨ d = 12 from this n dvd_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    by_cases small : d ≤ 10
    · exact .inl small
    obtain ⟨p,pr,hp'⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    obtain ⟨Q,hQ⟩ := realize p (hp'.trans hd)
    have ps := hp Q (hQ.symm ▸ pr)
    rw [hQ] at ps
    have low := ih _ (Nat.div_lt_self (show 0 < d by omega) pr.one_lt)
      ((Nat.div_dvd_of_dvd hp').trans hd)
    have chk := step p (Finset.mem_range.mpr (by omega)) pr (d/p)
      (Finset.mem_range.mpr (by omega)) low
    rw [Nat.mul_div_cancel' hp'] at chk
    rcases chk with t|t|⟨b,hb',hbd⟩
    · exact .inl t
    · exact .inr t
    obtain ⟨R,hr⟩ := realize b (hbd.trans hd)
    have a := ha R
    have c := hb R
    rw [hr] at a c
    simp [bad] at a c hb'
    tauto
