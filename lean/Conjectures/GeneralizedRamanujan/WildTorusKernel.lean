import Mathlib

theorem Conjectures.GeneralizedRamanujan.WildTorusKernel : (by
  classical
  exact ∀ (G : Type) [Group G] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (I : Type) (χ : G →* (I → Kˣ)), (∀ g : G, ∃ n : ℕ, g^(p^n)=1) → χ=1) := by
  classical
  intro G _ p _ K _ _ I χ h
  ext g i
  have hg := h g
  obtain ⟨n, hn⟩ := hg
  have hpow : χ g ^ p ^ n = 1 := by
    rw [← map_pow, hn, map_one]
  have hval : ((χ g i : Kˣ) : K) ^ p ^ n = 1 := by
    have hc := congrArg (fun u : I → Kˣ => ((u i : Kˣ) : K)) hpow
    simpa using hc
  have hzero : (((χ g i : Kˣ) : K) - 1) ^ p ^ n = 0 := by
    rw [sub_pow_char_pow, hval, one_pow, sub_self]
  have hsub : ((χ g i : Kˣ) : K) = 1 := by
    have h1 := (pow_eq_zero_iff').mp hzero
    exact sub_eq_zero.mp h1.1
  simpa using hsub
