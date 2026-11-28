import Mathlib
import Conjectures.Goldbach.FiniteWeightedSieveRemoveUnit
import Conjectures.Goldbach.FiniteWeightedSieveFactorCap

private lemma eq_second_of_rep {n p r v : ℕ}
    (hp : Nat.Prime p) (hr : Nat.Prime r) (hv : Nat.Prime v)
    (hnr : ¬r ∣ n) (heq : n = p + r * v) (hpn : p ∣ n) :
    p = v ∧ n = p * (1 + r) := by
  have hmul : p ∣ r * v := (Nat.dvd_add_right (dvd_refl p)).mp (heq ▸ hpn)
  have hpv : p = v := by
    rcases hp.dvd_mul.mp hmul with hpr | hpv
    · rcases (Nat.dvd_prime hr).mp hpr with hp1 | rfl
      · exact absurd hp1 hp.ne_one
      · exact absurd hpn hnr
    · rcases (Nat.dvd_prime hv).mp hpv with hp1 | rfl
      · exact absurd hp1 hp.ne_one
      · rfl
  refine ⟨hpv, ?_⟩
  subst hpv
  rw [heq]
  ring

theorem Conjectures.Cuts.Taskb688ff562472faed7f30960a : (∀ (x1 x2 x3 x4 x5 x6 x7 : ℕ), Nat.Prime x2 → Nat.Prime x3 → Nat.Prime x4 → x3 < x4 → ¬x3 ∣ x1 → x1 = x2 + x3 * x4 → x2 ∣ x1 → Nat.Prime x5 → Nat.Prime x6 → Nat.Prime x7 → x6 < x7 → ¬x6 ∣ x1 → x1 = x5 + x6 * x7 → x5 ∣ x1 → x2 = x5) := by
  intro n p1 r1 v1 hp1 hr1 hv1 hrv1 hnr1 heq1 hp1n hp2 hr2 hv2 hrv2 hnr2 heq2 hp2n
  obtain ⟨rfl, hn1⟩ := eq_second_of_rep hp1 hr1 hv1 hnr1 heq1 hp1n
  obtain ⟨rfl, hn2⟩ := eq_second_of_rep hp2 hr2 hv2 hnr2 heq2 hp2n
  by_contra hne
  have h12 : p1 ∣ p2 * (1 + r2) := hn2 ▸ hp1n
  have hle12 : p1 ≤ p2 := by
    rcases hp1.dvd_mul.mp h12 with h | h
    · rcases (Nat.dvd_prime hp2).mp h with h1 | heq
      · exact absurd h1 hp1.ne_one
      · exact absurd heq hne
    · have hle := Nat.le_of_dvd (by omega) h
      omega
  have h21 : p2 ∣ p1 * (1 + r1) := hn1 ▸ hp2n
  have hle21 : p2 ≤ p1 := by
    rcases hp2.dvd_mul.mp h21 with h | h
    · rcases (Nat.dvd_prime hp1).mp h with h1 | heq
      · exact absurd h1 hp2.ne_one
      · exact absurd heq.symm hne
    · have hle := Nat.le_of_dvd (by omega) h
      omega
  omega
