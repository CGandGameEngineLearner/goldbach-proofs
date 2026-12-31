import Mathlib

theorem Conjectures.Goldbach.FareyBuchstabRoughCoordinateSplit : (∀ n z : ℕ, 4 ≤ n →
  (Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter
      (fun u => Nat.Coprime u n ∧ z < (u * (n - u)).minFac) =
    (Finset.Icc ((n + 2) / 3) ((2 * n) / 3)).filter
      (fun u => Nat.Coprime u n ∧ z < u.minFac ∧ z < (n - u).minFac)) := by
  intro n z hn
  apply Finset.filter_congr
  intro u hu
  simp only [Finset.mem_Icc] at hu
  have hu1 : 1 < u := by omega
  have hv1 : 1 < n - u := by omega
  constructor
  · rintro ⟨hc, hz⟩
    refine ⟨hc, ?_, ?_⟩
    · have h2 : 2 ≤ u.minFac := (Nat.minFac_prime (by omega)).two_le
      have hdvd : u.minFac ∣ u * (n - u) :=
        Dvd.dvd.mul_right (Nat.minFac_dvd u) (n - u)
      have hle := Nat.minFac_le_of_dvd h2 hdvd
      omega
    · have h2 : 2 ≤ (n - u).minFac := (Nat.minFac_prime (by omega)).two_le
      have hdvd : (n - u).minFac ∣ u * (n - u) :=
        Dvd.dvd.mul_left (Nat.minFac_dvd (n - u)) u
      have hle := Nat.minFac_le_of_dvd h2 hdvd
      omega
  · rintro ⟨hc, h1, h2⟩
    refine ⟨hc, ?_⟩
    by_contra hle
    push_neg at hle
    have hprod : 1 < u * (n - u) := by
      calc 1 < 2 * 2 := by norm_num
        _ ≤ u * (n - u) := Nat.mul_le_mul hu1 hv1
    have hp : Nat.Prime (u * (n - u)).minFac :=
      Nat.minFac_prime (by omega)
    have hdvd : (u * (n - u)).minFac ∣ u * (n - u) :=
      Nat.minFac_dvd (u * (n - u))
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
    · have hle2 := Nat.minFac_le_of_dvd hp.two_le h
      omega
    · have hle2 := Nat.minFac_le_of_dvd hp.two_le h
      omega
