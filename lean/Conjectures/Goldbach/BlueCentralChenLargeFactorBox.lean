import Mathlib

theorem Conjectures.Goldbach.BlueCentralChenLargeFactorBox : (∀ N p : ℕ, N ≤ 4 * p → 4 * p ≤ 3 * N →
  Nat.Prime (N - p).minFac →
  Nat.Prime ((N - p) / (N - p).minFac) →
  N < (N - p).minFac ^ 4 →
  N - p = (N - p).minFac * ((N - p) / (N - p).minFac) ∧
    (N - p).minFac ≤ (N - p) / (N - p).minFac ∧
    (N - p).minFac ^ 2 ≤ N - p ∧
    N ≤ 4 * (N - p) ∧ 4 * (N - p) ≤ 3 * N ∧
    4 * ((N - p) / (N - p).minFac) < 3 * (N - p).minFac ^ 3) := by
  intro N p h1 h2 hq hr hN
  set m := N - p with hmdef
  set q := m.minFac with hqdef
  set r := m / q with hrdef
  have hq2 : 2 ≤ q := hq.two_le
  have hr2 : 2 ≤ r := hr.two_le
  have hdvd : q ∣ m := Nat.minFac_dvd _
  have hdecomp : m = q * r := (Nat.mul_div_cancel' hdvd).symm
  have hrdvd : r ∣ m := ⟨q, by rw [hdecomp]; ring⟩
  have hqr : q ≤ r := Nat.minFac_le_of_dvd hr2 hrdvd
  have hq2le : q ^ 2 ≤ m := by
    calc q ^ 2 = q * q := pow_two _
      _ ≤ q * r := Nat.mul_le_mul_left _ hqr
      _ = m := hdecomp.symm
  have hm : 4 ≤ m := by
    rw [hdecomp]
    calc (4 : ℕ) = 2 * 2 := rfl
      _ ≤ q * r := Nat.mul_le_mul hq2 hr2
  have hw1 : N ≤ 4 * m := by omega
  have hw2 : 4 * m ≤ 3 * N := by omega
  have hbox : 4 * r < 3 * q ^ 3 := by
    have key : q * (4 * r) < q * (3 * q ^ 3) := by
      have e1 : q * (4 * r) = 4 * m := by rw [hdecomp]; ring
      have e2 : q * (3 * q ^ 3) = 3 * q ^ 4 := by ring
      omega
    exact (Nat.mul_lt_mul_left (by omega : 0 < q)).mp key
  exact ⟨hdecomp, hqr, hq2le, hw1, hw2, hbox⟩
