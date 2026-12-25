import Mathlib

theorem Conjectures.Goldbach.RoughSmallGroupRemovalAndSquarefreeDefect : (by
  classical
  exact
    (∀ (P : Finset ℕ) (q : ℝ) (w : ℕ),
      (∀ p ∈ P, Nat.Prime p) → 1 ≤ w → (∀ p ∈ P, ¬ (p ^ 2 ∣ w)) →
      let V : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
      let ωP : ℕ → ℕ := fun n => (P.filter (fun p => p ∣ n)).card
      let Wg : ℕ → ℝ := fun n => if ωP n = 0 then 0 else q ^ (ωP n - 1) * (ωP n : ℝ) / V
      V ≠ 0 → Wg w = (1 / V) * ∑ p ∈ P.filter (fun p => p ∣ w), q ^ (ωP (w / p))) ∧
    (∀ (P : Finset ℕ) (R M : ℕ), (∀ p ∈ P, Nat.Prime p) →
      (((Finset.Icc 1 R).filter (fun w => ∃ p ∈ P, p ^ 2 ∣ w)).card : ℝ) ≤
        (R : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ∧
      (2 ≤ M → (∀ p ∈ P, M ≤ p) →
        (((Finset.Icc 1 R).filter (fun w => ∃ p ∈ P, p ^ 2 ∣ w)).card : ℝ) ≤
          (R : ℝ) / ((M : ℝ) - 1))) ∧
    (∀ (Pact Pinert Pslot : Finset ℕ) (p n : ℕ),
      (∀ q ∈ Pact, Nat.Prime q) → (∀ q ∈ Pinert, Nat.Prime q) → (∀ q ∈ Pslot, Nat.Prime q) →
      Disjoint Pact Pinert → Disjoint Pact Pslot → p ∈ Pact →
      (Pinert.filter (fun q => q ∣ p * n)).card = (Pinert.filter (fun q => q ∣ n)).card ∧
      (Pslot.filter (fun q => q ∣ p * n)).card = (Pslot.filter (fun q => q ∣ n)).card) ∧
    (∀ (Pact : Finset ℕ) (n nStar : ℕ),
      (∀ q ∈ Pact, Nat.Prime q) → 1 ≤ n →
      let P : ℕ := ∏ q ∈ Pact, q
      P ∣ n → nStar ∣ n → (∀ q ∈ Pact, ¬ q ∣ nStar) →
      nStar ∣ (n / P) ∧ ∀ C : ℕ, (nStar.divisors.card) ^ C ≤ ((n / P).divisors.card) ^ C)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P q w hP _ hsq V ω W _
    have step (p : ℕ) (hp : p ∈ P.filter (fun p => p ∣ w)) : ω (w / p) = ω w - 1 := by
      obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hp
      have he : P.filter (fun r => r ∣ w / p) = (P.filter (fun r => r ∣ w)).erase p := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hr, hdiv⟩
          refine ⟨?_, hr, dvd_trans hdiv (Nat.div_dvd_of_dvd hd)⟩
          rintro rfl
          exact hsq r hr (by simpa [sq] using (Nat.dvd_div_iff_mul_dvd hd).mp hdiv)
        · rintro ⟨hne, hr, hrw⟩
          have hcop := (Nat.coprime_primes (hP r hr) (hP p hmem)).mpr hne
          exact ⟨hr, Nat.dvd_div_of_mul_dvd_right (hcop.mul_dvd_of_dvd_of_dvd hrw hd)⟩
      exact (congrArg Finset.card he).trans (Finset.card_erase_of_mem hp)
    have hs : (∑ p ∈ P.filter (fun p => p ∣ w), q ^ ω (w / p)) =
        (ω w : ℝ) * q ^ (ω w - 1) := by
      calc
        _ = ∑ _p ∈ P.filter (fun p => p ∣ w), q ^ (ω w - 1) :=
          Finset.sum_congr rfl (fun p hp => by rw [step p hp])
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hs]
    dsimp only [W]
    split_ifs with hw
    · simp [hw]
    · ring
  · intro P R M hP
    let bad := (Finset.Icc 1 R).filter (fun w => ∃ p ∈ P, p ^ 2 ∣ w)
    let B := fun p : ℕ => (Finset.Ioc 0 R).filter (fun w => p ^ 2 ∣ w)
    have hsub : bad ⊆ P.biUnion B := by
      intro w hw
      obtain ⟨hw', p, hp, hd⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr (Finset.mem_Icc.mp hw'), hd⟩⟩
    have hbound : (bad.card : ℝ) ≤ (R : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
      have hc : bad.card ≤ ∑ p ∈ P, (B p).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc
        _ ≤ ((∑ p ∈ P, (B p).card : ℕ) : ℝ) := by exact_mod_cast hc
        _ ≤ _ := by
          rw [Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          dsimp only [B]
          rw [Nat.Ioc_filter_dvd_card_eq_div, ← mul_div_assoc, mul_one]
          have hpos := (hP p hp).pos
          apply (le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) ^ 2)).mpr
          exact_mod_cast Nat.div_mul_le_self R (p ^ 2)
    refine ⟨hbound, fun hM hmin => ?_⟩
    have tail (S : Finset ℕ) (m : ℕ) (hm : 2 ≤ m) (h : ∀ p ∈ S, m ≤ p) :
        (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / ((m : ℝ) - 1) := by
      induction S using Finset.induction_on_min generalizing m with
      | empty =>
        have : 1 < (m : ℝ) := by exact_mod_cast hm
        rw [Finset.sum_empty]
        exact div_nonneg zero_le_one (sub_nonneg.mpr this.le)
      | insert a S ha ih =>
        have hma := h a (Finset.mem_insert_self _ _)
        have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
        have hma' : (m : ℝ) ≤ a := by exact_mod_cast hma
        have ha' : (1 : ℝ) < a := by linarith
        have ha0 : (0 : ℝ) < a := by linarith
        have hrec := ih (a + 1) (by omega) (fun x hx => ha x hx)
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hrec
        rw [Finset.sum_insert (fun hx => (lt_irrefl a) (ha a hx))]
        calc
          _ ≤ 1 / (a : ℝ) ^ 2 + 1 / (a : ℝ) := by gcongr
          _ ≤ 1 / ((a : ℝ) - 1) := by
            have : 0 < (a : ℝ) - 1 := by linarith
            field_simp
            nlinarith
          _ ≤ _ := one_div_le_one_div_of_le (by linarith) (by linarith)
    exact hbound.trans (by simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left (tail P M hM hmin) (Nat.cast_nonneg (α := ℝ) R))
  · intro A B C p n hA hB hC hAB hAC hp
    have aux (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r) (hd : Disjoint A S) :
        S.filter (fun r => r ∣ p * n) = S.filter (fun r => r ∣ n) := by
      refine Finset.filter_congr fun r hr => ?_
      have hne : r ≠ p := by
        rintro rfl
        exact Finset.disjoint_left.mp hd hp hr
      rw [(hS r hr).dvd_mul, Nat.prime_dvd_prime_iff_eq (hS r hr) (hA p hp),
        or_iff_right hne]
    rw [aux B hB hAB, aux C hC hAC]
    exact ⟨rfl, rfl⟩
  · intro A n s hA hn P hP hs hnot
    have hcop : Nat.Coprime s P :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        ((hA q hq).coprime_iff_not_dvd.mpr (hnot q hq)).symm
    have hd : s ∣ n / P := Nat.dvd_div_of_mul_dvd_right (hcop.mul_dvd_of_dvd_of_dvd hs hP)
    have hne : n / P ≠ 0 := by
      intro h
      have he := Nat.mul_div_cancel' hP
      rw [h, mul_zero] at he
      omega
    exact ⟨hd, fun C => Nat.pow_le_pow_left
      (Finset.card_le_card (Nat.divisors_subset_of_dvd hne hd)) C⟩
