import Mathlib

theorem Conjectures.Bsd.DeltaMinProductPowerApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat; (Δmin ≠ ⊥ ∧ (∀ J : Ideal (NumberField.RingOfIntegers K), Ideal.absNorm (Δmin * J) = Ideal.absNorm Δmin * Ideal.absNorm J ∧ Δmin * J ≤ Δmin ∧ Δmin * J ≤ J ∧ Δmin ∣ Δmin * J ∧ J ∣ Δmin * J ∧ (J ≠ ⊥ → Δmin * J ≠ ⊥ ∧ Ideal.absNorm Δmin ≤ Ideal.absNorm (Δmin * J) ∧ (Ideal.absNorm (Δmin * J) = Ideal.absNorm Δmin ↔ J = ⊤) ∧ (Δmin * J = Δmin ↔ J = ⊤))) ∧ ∀ n : ℕ, Ideal.absNorm (Δmin ^ n) = (Ideal.absNorm Δmin) ^ n ∧ Δmin ^ n ≠ ⊥ ∧ (1 ≤ n → Δmin ^ n ≤ Δmin) ∧ Δmin ^ (n + 1) ≤ Δmin ^ n ∧ (Δmin ≠ ⊤ → Δmin ^ (n + 1) < Δmin ^ n) ∧ (1 ≤ n → (Δmin ^ n = ⊤ ↔ Δmin = ⊤))) := by
  intro K _ _ _ E _ _ Δmin
  have key : ∀ (f : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → Ideal (NumberField.RingOfIntegers K)), (∀ v, f v ≠ 0) → finprod f ≠ 0 := by
    intro f hf
    by_cases h : (Function.mulSupport f).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset f (s := h.toFinset) (by simp)]
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => hf v)
    · rw [finprod_of_infinite_mulSupport h]
      exact one_ne_zero
  have hne : Δmin ≠ 0 := key _ (fun v => pow_ne_zero _ (by simpa using v.ne_bot))
  have hbot : Δmin ≠ ⊥ := by simpa using hne
  have hpos : 0 < Ideal.absNorm Δmin :=
    Nat.pos_of_ne_zero (fun h => hne (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
  have hge2 : Δmin ≠ ⊤ → 2 ≤ Ideal.absNorm Δmin := by
    intro htop
    have h1 : Ideal.absNorm Δmin ≠ 1 := fun h => htop (Ideal.absNorm_eq_one_iff.mp h)
    omega
  refine ⟨hbot, fun J => ?_, fun n => ?_⟩
  · have hnormJ : Ideal.absNorm (Δmin * J) = Ideal.absNorm Δmin * Ideal.absNorm J :=
      map_mul Ideal.absNorm Δmin J
    refine ⟨hnormJ, Ideal.mul_le_left, Ideal.mul_le_right, ⟨J, rfl⟩,
      ⟨Δmin, mul_comm Δmin J⟩, fun hJ => ?_⟩
    have hJne : J ≠ 0 := by simpa using hJ
    have hJpos : 0 < Ideal.absNorm J :=
      Nat.pos_of_ne_zero (fun h => hJne (by simpa using Ideal.absNorm_eq_zero_iff.mp h))
    have hprodne : Δmin * J ≠ ⊥ := by
      have h := mul_ne_zero hne hJne
      simpa using h
    have hle : Ideal.absNorm Δmin ≤ Ideal.absNorm (Δmin * J) := by
      rw [hnormJ]
      have h := Nat.mul_le_mul_left (Ideal.absNorm Δmin) hJpos
      simpa using h
    have heqiff : Ideal.absNorm (Δmin * J) = Ideal.absNorm Δmin ↔ J = ⊤ := by
      constructor
      · intro h
        rw [hnormJ] at h
        have h1 : Ideal.absNorm Δmin * Ideal.absNorm J = Ideal.absNorm Δmin * 1 := by simpa using h
        have h2 : Ideal.absNorm J = 1 := Nat.mul_left_cancel hpos h1
        exact Ideal.absNorm_eq_one_iff.mp h2
      · intro h
        rw [hnormJ, h, Ideal.absNorm_top, mul_one]
    have hmuliff : Δmin * J = Δmin ↔ J = ⊤ := by
      constructor
      · intro h
        exact heqiff.mp (by rw [h])
      · intro h
        simp [h]
    exact ⟨hprodne, hle, heqiff, hmuliff⟩
  · have hnormn : Ideal.absNorm (Δmin ^ n) = (Ideal.absNorm Δmin) ^ n :=
      map_pow Ideal.absNorm Δmin n
    have hnen : Δmin ^ n ≠ ⊥ := by
      have h := pow_ne_zero n hne
      simpa using h
    have hle_self : 1 ≤ n → Δmin ^ n ≤ Δmin := by
      intro hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ']
      exact Ideal.mul_le_left
    have hle_succ : Δmin ^ (n + 1) ≤ Δmin ^ n := by
      rw [pow_succ']
      exact Ideal.mul_le_right
    have hstrict : Δmin ≠ ⊤ → Δmin ^ (n + 1) < Δmin ^ n := by
      intro htop
      have h2 : 2 ≤ Ideal.absNorm Δmin := hge2 htop
      have hne_eq : Δmin ^ (n + 1) ≠ Δmin ^ n := by
        intro he
        have h := congrArg Ideal.absNorm he
        rw [map_pow, map_pow, pow_succ] at h
        have h1 : (Ideal.absNorm Δmin) ^ n * Ideal.absNorm Δmin = (Ideal.absNorm Δmin) ^ n * 1 := by simpa using h
        have h2' : Ideal.absNorm Δmin = 1 :=
          Nat.mul_left_cancel (pow_pos hpos n) h1
        omega
      exact lt_of_le_of_ne hle_succ hne_eq
    have htopiff : 1 ≤ n → (Δmin ^ n = ⊤ ↔ Δmin = ⊤) := by
      intro hn
      constructor
      · intro h
        by_contra htop
        have h2 : 2 ≤ Ideal.absNorm Δmin := hge2 htop
        have hnorm := congrArg Ideal.absNorm h
        rw [map_pow, Ideal.absNorm_top] at hnorm
        have hle : Ideal.absNorm Δmin ≤ (Ideal.absNorm Δmin) ^ n := by
          have h := pow_le_pow_right₀ (by omega : 1 ≤ Ideal.absNorm Δmin) hn
          simpa using h
        omega
      · intro h
        rw [h, ← Ideal.one_eq_top]
        exact one_pow n
    exact ⟨hnormn, hnen, hle_self, hle_succ, hstrict, htopiff⟩
