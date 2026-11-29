import Mathlib

private theorem primeSummandIsMaximal {n p r v : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hv : v.Prime) (hrv : r < v)
    (hrn : ¬ r ∣ n) (hn : n = p + r * v) (hpn : p ∣ n)
    {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) : q ≤ p := by
  have hpProduct : p ∣ r * v := by
    simpa [hn] using Nat.dvd_sub hpn (dvd_refl p)
  have hpv : p = v := by
    rcases hp.dvd_mul.mp hpProduct with hpr | hpv
    · have heq := (Nat.dvd_prime_two_le hr hp.two_le).mp hpr
      exact (hrn (heq ▸ hpn)).elim
    · exact (Nat.dvd_prime_two_le hv hp.two_le).mp hpv
  have hfactor : n = p * (r + 1) := by
    rw [hn, ← hpv, Nat.mul_succ, Nat.mul_comm p r, Nat.add_comm p]
  rw [hfactor] at hqn
  rcases hq.dvd_mul.mp hqn with hqp | hqr
  · exact Nat.le_of_dvd hp.pos hqp
  · have hqle := Nat.le_of_dvd (Nat.succ_pos r) hqr
    omega

theorem Conjectures.Cuts.Taskb688ff562472faed7f30960a : (∀ (x1 x2 x3 x4 x5 x6 x7 : ℕ), Nat.Prime x2 → Nat.Prime x3 → Nat.Prime x4 → x3 < x4 → ¬x3 ∣ x1 → x1 = x2 + x3 * x4 → x2 ∣ x1 → Nat.Prime x5 → Nat.Prime x6 → Nat.Prime x7 → x6 < x7 → ¬x6 ∣ x1 → x1 = x5 + x6 * x7 → x5 ∣ x1 → x2 = x5) := by
  intro n p r v q s w hp hr hv hrv hrn hn hpn hq hs hw hsw hsn hn' hqn
  exact le_antisymm
    (primeSummandIsMaximal hq hs hw hsw hsn hn' hqn hp hpn)
    (primeSummandIsMaximal hp hr hv hrv hrn hn hpn hq hqn)
