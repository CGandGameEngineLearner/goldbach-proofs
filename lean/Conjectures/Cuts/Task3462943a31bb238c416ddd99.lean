import Mathlib

private def localResidue {p : ℕ} (n h k : ZMod p) : Prop :=
  ∃ a : ZMod p, a * (a + h) * (n - a) * (n - a + k) ≠ 0

private theorem residue_iff (p : ℕ) (n h k : ℤ) :
    (∃ a : ℤ, ¬(p : ℤ) ∣ a*(a+h)*(n-a)*(n-a+k)) ↔
      localResidue (p := p) n h k := by
  unfold localResidue
  rw [ZMod.exists]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_add, Int.cast_sub]

private theorem at_two (n h k : ℤ) :
    localResidue (p := 2) n h k ↔ Even n ∧ Even h ∧ Even k := by
  have calc₂ : ∀ n h k : ZMod 2, localResidue n h k ↔ n=0 ∧ h=0 ∧ k=0 := by
    unfold localResidue
    decide
  rw [calc₂]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd, Nat.cast_ofNat]

private theorem at_three (n h k : ℤ) :
    localResidue (p := 3) n h k ↔
      ((3 ∣ h ∧ 3 ∣ k) ∨ (3 ∣ h ∧ ¬3 ∣ k ∧ ¬3 ∣ (n-k)) ∨
        (¬3 ∣ h ∧ 3 ∣ k ∧ ¬3 ∣ (n-h)) ∨ (¬3 ∣ h ∧ ¬3 ∣ k ∧ 3 ∣ (n-h-k))) := by
  have calc₃ : ∀ n h k : ZMod 3, localResidue n h k ↔
      ((h=0 ∧ k=0) ∨ (h=0 ∧ k≠0 ∧ n-k≠0) ∨
        (h≠0 ∧ k=0 ∧ n-h≠0) ∨ (h≠0 ∧ k≠0 ∧ n-h-k=0)) := by
    unfold localResidue
    decide
  rw [calc₃]
  simp only [ne_eq, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]

private theorem at_large (p : ℕ) [Fact p.Prime] (hp : 4 < p) (n h k : ZMod p) :
    localResidue n h k := by
  classical
  let bad : Finset (ZMod p) := {0,-h,n,n+k}
  have hcard : bad.card ≤ 4 := Finset.card_le_four
  have miss : ∃ a, a ∉ bad := by
    by_contra! hall
    have hu : bad = Finset.univ := Finset.eq_univ_of_forall hall
    rw [hu,Finset.card_univ,ZMod.card] at hcard
    omega
  obtain ⟨a, ha⟩ := miss
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  refine ⟨a, mul_ne_zero (mul_ne_zero (mul_ne_zero ha.1 ?_) ?_) ?_⟩
  · intro he
    exact ha.2.1 (eq_neg_of_add_eq_zero_left he)
  · intro he
    exact ha.2.2.1 (sub_eq_zero.mp he).symm
  · intro he
    apply ha.2.2.2
    linear_combination -he

theorem Conjectures.Cuts.Task3462943a31bb238c416ddd99 (n h k : ℤ) :
    (∀ p : ℕ, p.Prime → ∃ a : ℤ, ¬(p:ℤ) ∣ a*(a+h)*(n-a)*(n-a+k)) ↔
    Even n ∧ Even h ∧ Even k ∧ ((3 ∣ h ∧ 3 ∣ k) ∨ (3 ∣ h ∧ ¬3 ∣ k ∧ ¬3 ∣ (n-k)) ∨
      (¬3 ∣ h ∧ 3 ∣ k ∧ ¬3 ∣ (n-h)) ∨ (¬3 ∣ h ∧ ¬3 ∣ k ∧ 3 ∣ (n-h-k))) := by
  simp_rw [residue_iff]
  constructor
  · intro hAll
    obtain ⟨hn, hh, hk⟩ := (at_two n h k).mp (hAll 2 Nat.prime_two)
    exact ⟨hn,hh,hk,(at_three n h k).mp (hAll 3 Nat.prime_three)⟩
  · rintro ⟨hn,hh,hk,hm⟩ p hprime
    by_cases hbig : 4 < p
    · have : Fact p.Prime := ⟨hprime⟩
      exact at_large p hbig _ _ _
    · have hsmall : p = 2 ∨ p = 3 := by interval_cases p <;> norm_num at *
      rcases hsmall with rfl | rfl
      · exact (at_two n h k).mpr ⟨hn,hh,hk⟩
      · exact (at_three n h k).mpr hm
