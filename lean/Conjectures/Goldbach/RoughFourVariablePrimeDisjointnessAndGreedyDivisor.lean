import Mathlib

theorem Conjectures.Goldbach.RoughFourVariablePrimeDisjointnessAndGreedyDivisor : (by
  classical
  exact
    (∀ (n₁ n₂ n₃ n₄ p : ℕ),
      n₁ + n₂ = n₃ + n₄ →
      Nat.Prime p →
      p ∣ n₄ →
      ¬ (p ∣ Nat.gcd n₁ (Nat.gcd n₂ n₃)) →
      ((¬ (p ∣ n₁) ∧ ¬ (p ∣ n₂) ∧ ¬ (p ∣ n₃) ∧
          Nat.Coprime (n₁ + n₂) p ∧ (n₁ + n₂) % p = n₃ % p) ∨
       (p ∣ n₁ ∧ ¬ (p ∣ n₂) ∧ ¬ (p ∣ n₃) ∧
          Nat.Coprime n₂ p ∧ n₂ % p = n₃ % p) ∨
       (¬ (p ∣ n₁) ∧ p ∣ n₂ ∧ ¬ (p ∣ n₃) ∧
          Nat.Coprime n₁ p ∧ n₁ % p = n₃ % p) ∨
       (¬ (p ∣ n₁) ∧ ¬ (p ∣ n₂) ∧ p ∣ n₃ ∧
          Nat.Coprime n₁ p ∧ (n₁ + n₂) % p = 0))) ∧
    (∀ (S P : Finset ℕ) (Q : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (m ℓ : ℕ),
      (∀ p ∈ P, Nat.Prime p) →
      (∀ t ∈ Q,
        t.1.1 ∈ S ∧ t.1.2 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧
        t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧
        m ≤ (P.filter (fun p => p ∣ t.2.2 ∧ ¬ (p ∣ t.1.1) ∧ ¬ (p ∣ t.1.2) ∧ ¬ (p ∣ t.2.1))).card) →
      Nat.choose m ℓ * Q.card ≤
        ∑ B ∈ P.powersetCard ℓ,
          let q := ∏ p ∈ B, p
          (((S ×ˢ S) ×ˢ S).filter (fun u =>
            Nat.Coprime u.1.1 q ∧ Nat.Coprime u.1.2 q ∧ Nat.Coprime u.2 q ∧
            Nat.Coprime (u.1.1 + u.1.2) q ∧ (u.1.1 + u.1.2) % q = u.2 % q)).card) ∧
    (∀ (A : Finset ℕ) (y T : ℕ),
      1 ≤ y → 1 ≤ T →
      (∀ p ∈ A, Nat.Prime p ∧ p ≤ y) →
      T ≤ ∏ p ∈ A, p →
      ∃ B ⊆ A,
        Squarefree (∏ p ∈ B, p) ∧
        ∏ p ∈ B, p ≤ T ∧
        T ≤ (∏ p ∈ B, p) * y)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro n₁ n₂ n₃ n₄ p heq hp hd4 hngcd
    have hmod_eq : (n₁ + n₂) % p = n₃ % p := by
      have hd4m : n₄ % p = 0 := Nat.mod_eq_zero_of_dvd hd4
      rw [heq, Nat.add_mod, hd4m, add_zero, Nat.mod_mod]
    by_cases h1 : p ∣ n₁ <;> by_cases h2 : p ∣ n₂ <;> by_cases h3 : p ∣ n₃
    · exfalso; exact hngcd (Nat.dvd_gcd h1 (Nat.dvd_gcd h2 h3))
    · exfalso
      have h12 : p ∣ n₁ + n₂ := dvd_add h1 h2
      rw [heq] at h12
      exact h3 ((Nat.dvd_add_left hd4).mp h12)
    · exfalso
      have h13 : p ∣ n₃ + n₄ := dvd_add h3 hd4
      rw [← heq] at h13
      exact h2 ((Nat.dvd_add_right h1).mp h13)
    · right; left
      refine ⟨h1, h2, h3, (hp.coprime_iff_not_dvd.mpr h2).symm, ?_⟩
      have h1m : n₁ % p = 0 := Nat.mod_eq_zero_of_dvd h1
      have := hmod_eq
      rw [Nat.add_mod, h1m, zero_add, Nat.mod_mod] at this
      exact this
    · exfalso
      have h34 : p ∣ n₃ + n₄ := dvd_add h3 hd4
      rw [← heq] at h34
      exact h1 ((Nat.dvd_add_left h2).mp h34)
    · right; right; left
      refine ⟨h1, h2, h3, (hp.coprime_iff_not_dvd.mpr h1).symm, ?_⟩
      have h2m : n₂ % p = 0 := Nat.mod_eq_zero_of_dvd h2
      have := hmod_eq
      rw [Nat.add_mod, h2m, add_zero, Nat.mod_mod] at this
      exact this
    · right; right; right
      refine ⟨h1, h2, h3, (hp.coprime_iff_not_dvd.mpr h1).symm, ?_⟩
      rw [hmod_eq, Nat.mod_eq_zero_of_dvd h3]
    · left
      have hnd12 : ¬ p ∣ n₁ + n₂ := by
        intro h12
        rw [heq] at h12
        exact h3 ((Nat.dvd_add_left hd4).mp h12)
      exact ⟨h1, h2, h3, (hp.coprime_iff_not_dvd.mpr hnd12).symm, hmod_eq⟩
  · intro S P Q m ℓ hP hQ
    let F : ((ℕ × ℕ) × (ℕ × ℕ)) → Finset ℕ :=
      fun t => P.filter (fun p => p ∣ t.2.2 ∧ ¬ (p ∣ t.1.1) ∧ ¬ (p ∣ t.1.2) ∧ ¬ (p ∣ t.2.1))
    have hstep1 : Nat.choose m ℓ * Q.card ≤ ∑ t ∈ Q, ((F t).powersetCard ℓ).card := by
      calc Nat.choose m ℓ * Q.card
          = ∑ _t ∈ Q, Nat.choose m ℓ := by simp [mul_comm]
        _ ≤ ∑ t ∈ Q, Nat.choose (F t).card ℓ := by
            apply Finset.sum_le_sum
            intro t ht
            exact Nat.choose_le_choose ℓ (hQ t ht).2.2.2.2.2
        _ = ∑ t ∈ Q, ((F t).powersetCard ℓ).card := by
            simp [Finset.card_powersetCard]
    have hstep2 :
        ∑ t ∈ Q, ((F t).powersetCard ℓ).card =
        ∑ B ∈ P.powersetCard ℓ, (Q.filter (fun t => B ⊆ F t)).card := by
      have hL :
          ∑ t ∈ Q, ((F t).powersetCard ℓ).card =
          ∑ t ∈ Q, ∑ B ∈ P.powersetCard ℓ, if B ⊆ F t then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        rw [← Finset.card_filter]
        congr 1
        ext B
        simp only [Finset.mem_powersetCard, Finset.mem_filter]
        constructor
        · intro ⟨hsub, hcard⟩
          exact ⟨⟨hsub.trans (Finset.filter_subset _ P), hcard⟩, hsub⟩
        · intro ⟨⟨_, hcard⟩, hsub⟩
          exact ⟨hsub, hcard⟩
      rw [hL, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro B _
      rw [Finset.card_filter]
    calc Nat.choose m ℓ * Q.card
        ≤ ∑ t ∈ Q, ((F t).powersetCard ℓ).card := hstep1
      _ = ∑ B ∈ P.powersetCard ℓ, (Q.filter (fun t => B ⊆ F t)).card := hstep2
      _ ≤ ∑ B ∈ P.powersetCard ℓ,
            let q := ∏ p ∈ B, p
            (((S ×ˢ S) ×ˢ S).filter (fun u =>
              Nat.Coprime u.1.1 q ∧ Nat.Coprime u.1.2 q ∧ Nat.Coprime u.2 q ∧
              Nat.Coprime (u.1.1 + u.1.2) q ∧ (u.1.1 + u.1.2) % q = u.2 % q)).card := by
          apply Finset.sum_le_sum
          intro B hB
          have hBP : B ⊆ P := (Finset.mem_powersetCard.mp hB).1
          let q := ∏ p ∈ B, p
          apply Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1))
          · intro t ht
            simp only [Finset.mem_coe, Finset.mem_filter] at ht
            rcases ht with ⟨htQ, hsub⟩
            rcases hQ t htQ with ⟨h1S, h2S, h3S, _, heq, _⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
            refine ⟨⟨⟨h1S, h2S⟩, h3S⟩, ?_, ?_, ?_, ?_, ?_⟩
            · exact Nat.Coprime.prod_right fun p hpB =>
                ((hP p (hBP hpB)).coprime_iff_not_dvd.mpr
                  (Finset.mem_filter.mp (hsub hpB)).2.2.1).symm
            · exact Nat.Coprime.prod_right fun p hpB =>
                ((hP p (hBP hpB)).coprime_iff_not_dvd.mpr
                  (Finset.mem_filter.mp (hsub hpB)).2.2.2.1).symm
            · exact Nat.Coprime.prod_right fun p hpB =>
                ((hP p (hBP hpB)).coprime_iff_not_dvd.mpr
                  (Finset.mem_filter.mp (hsub hpB)).2.2.2.2).symm
            · exact Nat.Coprime.prod_right fun p hpB => by
                have hf := (Finset.mem_filter.mp (hsub hpB)).2
                have hnd : ¬ p ∣ t.1.1 + t.1.2 := by
                  intro hd
                  rw [heq] at hd
                  exact hf.2.2.2 ((Nat.dvd_add_left hf.1).mp hd)
                exact ((hP p (hBP hpB)).coprime_iff_not_dvd.mpr hnd).symm
            · have hq_dvd : q ∣ t.2.2 := by
                have haux : ∀ C : Finset ℕ, (∀ p ∈ C, Nat.Prime p) → (∀ p ∈ C, p ∣ t.2.2) →
                    (∏ p ∈ C, p) ∣ t.2.2 := by
                  intro C
                  induction C using Finset.induction_on with
                  | empty => intro _ _; simp
                  | @insert p s hps ih =>
                    intro hCp hCd
                    rw [Finset.prod_insert hps]
                    have hp : Nat.Prime p := hCp p (Finset.mem_insert_self p s)
                    have hs : ∀ r ∈ s, Nat.Prime r := fun r hr => hCp r (Finset.mem_insert_of_mem hr)
                    have hcop : Nat.Coprime p (∏ r ∈ s, r) :=
                      Nat.Coprime.prod_right fun r hr =>
                        (Nat.coprime_primes hp (hs r hr)).mpr (fun h => hps (h ▸ hr))
                    exact hcop.mul_dvd_of_dvd_of_dvd (hCd p (Finset.mem_insert_self p s))
                      (ih hs (fun r hr => hCd r (Finset.mem_insert_of_mem hr)))
                exact haux B (fun p hp => hP p (hBP hp))
                  (fun p hpB => (Finset.mem_filter.mp (hsub hpB)).2.1)
              have hq0 : t.2.2 % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
              rw [heq, Nat.add_mod, hq0, add_zero, Nat.mod_mod]
          · intro t₁ ht₁ t₂ ht₂ heq_img
            dsimp only at heq_img
            simp only [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
            have h1 : t₁.1 = t₂.1 := (Prod.mk.inj heq_img).1
            have h2 : t₁.2.1 = t₂.2.1 := (Prod.mk.inj heq_img).2
            have hsum₁ := (hQ t₁ ht₁.1).2.2.2.2.1
            have hsum₂ := (hQ t₂ ht₂.1).2.2.2.2.1
            have h11 : t₁.1.1 = t₂.1.1 := congrArg Prod.fst h1
            have h12 : t₁.1.2 = t₂.1.2 := congrArg Prod.snd h1
            have h22 : t₁.2.2 = t₂.2.2 := by omega
            exact Prod.ext h1 (Prod.ext h2 h22)
  · intro A y T hy hT hA hprod
    have hsqf : ∀ B : Finset ℕ, (∀ p ∈ B, Nat.Prime p) → Squarefree (∏ p ∈ B, p) := by
      intro B
      induction B using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hps ih =>
        intro hB
        rw [Finset.prod_insert hps]
        have hp : Nat.Prime p := hB p (Finset.mem_insert_self p s)
        have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hB q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
        exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs⟩
    let C : Finset (Finset ℕ) := A.powerset.filter (fun B => ∏ p ∈ B, p ≤ T)
    have hCne : C.Nonempty := ⟨∅, by simp [C, hT]⟩
    obtain ⟨B, hBC, hmax⟩ := Finset.exists_max_image C (fun B => ∏ p ∈ B, p) hCne
    have hBA : B ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hBC).1
    have hBle : ∏ p ∈ B, p ≤ T := (Finset.mem_filter.mp hBC).2
    refine ⟨B, hBA, hsqf B (fun p hp => (hA p (hBA hp)).1), hBle, ?_⟩
    by_cases hEq : B = A
    · rw [hEq]
      calc T ≤ ∏ p ∈ A, p := hprod
        _ = (∏ p ∈ A, p) * 1 := (mul_one _).symm
        _ ≤ (∏ p ∈ A, p) * y := Nat.mul_le_mul_left _ hy
    · have hssub : B ⊂ A := ssubset_iff_subset_ne.mpr ⟨hBA, hEq⟩
      obtain ⟨p, hpA, hpB⟩ := Finset.exists_of_ssubset hssub
      have hp_prime : Nat.Prime p := (hA p hpA).1
      have hp_le_y : p ≤ y := (hA p hpA).2
      have hBpos : 0 < ∏ q ∈ B, q :=
        Finset.prod_pos fun q hq => (hA q (hBA hq)).1.pos
      have hnotC : insert p B ∉ C := by
        intro hmem
        have hle := hmax (insert p B) hmem
        rw [Finset.prod_insert hpB] at hle
        nlinarith [hp_prime.two_le]
      have hgt : T < ∏ q ∈ insert p B, q := by
        by_contra h
        apply hnotC
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Nat.le_of_not_lt h⟩
        exact Finset.insert_subset hpA hBA
      rw [Finset.prod_insert hpB] at hgt
      calc T ≤ p * ∏ q ∈ B, q := le_of_lt hgt
        _ = (∏ q ∈ B, q) * p := mul_comm _ _
        _ ≤ (∏ q ∈ B, q) * y := Nat.mul_le_mul_left _ hp_le_y
