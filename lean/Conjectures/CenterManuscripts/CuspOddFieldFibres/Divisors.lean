import Mathlib

/-! Divisors of products of powers of irreducibles in a principal ideal domain. -/

namespace COF

theorem split_one {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {P : R}
    (hP : Irreducible P) (y : R) (N : ℕ) :
    ∀ x : R, x ∣ P ^ N * y → ∃ i ≤ N, ∃ x', x = P ^ i * x' ∧ x' ∣ y := by
  induction N with
  | zero => intro x h; exact ⟨0, le_rfl, x, by simp, by simpa using h⟩
  | succ N ih =>
    intro x h
    by_cases hd : P ∣ x
    · obtain ⟨x1, rfl⟩ := hd
      have h1 : x1 ∣ P ^ N * y := by
        rw [pow_succ', mul_assoc] at h
        exact (mul_dvd_mul_iff_left hP.ne_zero).mp h
      obtain ⟨i, hi, x', hx', hy⟩ := ih x1 h1
      exact ⟨i + 1, by omega, x', by rw [hx', pow_succ', mul_assoc], hy⟩
    · have hc : IsCoprime P x := (hP.coprime_iff_not_dvd).mpr hd
      have hc2 : IsCoprime x (P ^ (N + 1)) := hc.symm.pow_right
      exact ⟨0, by omega, x, by simp, hc2.dvd_of_dvd_mul_left h⟩

theorem split_prod {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {ι : Type*}
    [DecidableEq ι] (P : ι → R) (N : ℕ) (s : Finset ι) (hP : ∀ j ∈ s, Irreducible (P j)) :
    ∀ x : R, x ∣ ∏ j ∈ s, P j ^ N → ∃ u : R, IsUnit u ∧ ∃ b : ι → ℕ,
      x = u * ∏ j ∈ s, P j ^ b j := by
  induction s using Finset.induction_on with
  | empty =>
    intro x h
    rw [Finset.prod_empty] at h
    exact ⟨x, isUnit_of_dvd_one h, fun _ => 0, by simp⟩
  | insert a s ha ih =>
    intro x h
    rw [Finset.prod_insert ha] at h
    obtain ⟨i, -, x', hx', hy⟩ :=
      split_one (hP a (Finset.mem_insert_self a s)) _ N x h
    obtain ⟨u, hu, b, hb⟩ := ih (fun j hj => hP j (Finset.mem_insert_of_mem hj)) x' hy
    refine ⟨u, hu, Function.update b a i, ?_⟩
    rw [Finset.prod_insert ha, Function.update_self]
    have : ∏ j ∈ s, P j ^ Function.update b a i j = ∏ j ∈ s, P j ^ b j := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (by rintro rfl; exact ha hj)]
    rw [this, hx', hb]
    ring

end COF
