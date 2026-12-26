import Mathlib

theorem Conjectures.GeneralizedRamanujan.CentralPeriodZero : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] (I : Type) (χ : I → V →+ ℤ) (s : V →+ V) (P : AddSubgroup V) (d b ξ : V), ξ ∈ P → d+b=s d+ξ → (∀ i, ∃ n : ℕ, 0 < n ∧ ∀ x, χ i ((s^[n]) x)=χ i x) → (∀ i k, χ i ((s^[k]) b)=0) → s ξ=ξ → (∀ x ∈ P, (∀ i, χ i x=0) → x=0) → ξ=0) := by
  classical
  intro V _ I χ s P d b ξ hξP hdb hper hb hξ hsep
  have hiter_add : ∀ k x y, (s^[k]) (x + y) = (s^[k]) x + (s^[k]) y := by
    intro k
    induction k with
    | zero => intro x y; rfl
    | succ k ih =>
      intro x y
      simp only [Function.iterate_succ_apply']
      rw [ih x y, map_add]
  have hiter_ξ : ∀ k, (s^[k]) ξ = ξ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih, hξ]
  refine hsep ξ hξP fun i => ?_
  have hstep : ∀ k, χ i ((s^[k]) d) = χ i d - (k : ℤ) * χ i ξ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (s^[k]) (d + b) = (s^[k]) (s d + ξ) := congrArg (s^[k]) hdb
      rw [hiter_add, hiter_add, hiter_ξ, ← Function.iterate_succ_apply] at h1
      have h2 := congrArg (χ i) h1
      rw [map_add, map_add, hb i k, add_zero] at h2
      push_cast
      linarith
  obtain ⟨n, hn, hper_n⟩ := hper i
  have h0 : (n : ℤ) * χ i ξ = 0 := by
    have h1 := hstep n
    have h2 := hper_n d
    linarith
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
