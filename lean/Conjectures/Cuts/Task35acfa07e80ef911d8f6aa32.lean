import Mathlib
import Conjectures.JoshiAbc.HeightBridge

theorem Conjectures.Cuts.Task35acfa07e80ef911d8f6aa32 : (∀ (x1 x2 : ℕ), (0 : ℕ) < x1 → x1 < x2 → x1.Coprime x2 → Odd (x2 - x1) → x2 ≠ (2 : ℕ) * x1 → (x1 ^ (2 : ℕ)).Coprime (x2 ^ (2 : ℕ) - x1 ^ (2 : ℕ)) ∧ (x1 ^ (2 : ℕ) * (x2 ^ (2 : ℕ) - x1 ^ (2 : ℕ)) * x2 ^ (2 : ℕ)).primeFactors.prod id = x1.primeFactors.prod id * x2.primeFactors.prod id * (x2 - x1).primeFactors.prod id * (x2 + x1).primeFactors.prod id) := by
  intro u v hu huv hcop hodd hne
  have huvle : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left huv.le 2
  have hvu_pos : 0 < v - u := by omega
  have hvup_pos : 0 < v + u := by omega
  have hMfac : v ^ 2 - u ^ 2 = (v - u) * (v + u) := by
    obtain ⟨k, rfl⟩ : ∃ k, v = u + k := ⟨v - u, by omega⟩
    rw [show u + k - u = k from by omega]
    have h : (u + k) ^ 2 = u ^ 2 + k * (u + k + u) := by ring
    omega
  have hMpos : 0 < v ^ 2 - u ^ 2 := by
    rw [hMfac]
    exact mul_pos hvu_pos hvup_pos
  have hMu : u ^ 2 + (v ^ 2 - u ^ 2) = v ^ 2 := Nat.add_sub_cancel' huvle
  have hc_uv2 : Nat.Coprime (u ^ 2) (v ^ 2) := (hcop.pow_left 2).pow_right 2
  have h1 : Nat.Coprime (u ^ 2) (v ^ 2 - u ^ 2) := by
    have h : Nat.Coprime (u ^ 2) (u ^ 2 + (v ^ 2 - u ^ 2)) := by
      rw [hMu]
      exact hc_uv2
    exact Nat.coprime_self_add_right.mp h
  have h2 : Nat.Coprime v (v ^ 2 - u ^ 2) := by
    have h : Nat.Coprime (v ^ 2) (v ^ 2 - u ^ 2) :=
      (Nat.coprime_self_sub_right huvle).mpr hc_uv2.symm
    exact (Nat.coprime_pow_left_iff (by norm_num) v _).mp h
  have h3 : Nat.Coprime (v - u) (v + u) := by
    have e : v + u = 2 * u + (v - u) := by omega
    have h2u : Nat.gcd (v - u) (v + u) ∣ 2 * u := by
      rw [e, Nat.gcd_add_self_right]
      exact Nat.gcd_dvd_right _ _
    have h2v : Nat.gcd (v - u) (v + u) ∣ 2 * v := by
      have e2 : 2 * v = (v - u) + (v + u) := by omega
      rw [e2]
      exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hg2 : Nat.gcd (2 * u) (2 * v) = 2 := by
      rw [Nat.gcd_mul_left, show Nat.gcd u v = 1 from hcop, mul_one]
    have hdvd2 : Nat.gcd (v - u) (v + u) ∣ 2 := hg2 ▸ Nat.dvd_gcd h2u h2v
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h | h
    · exact h
    · exfalso
      obtain ⟨m, hm⟩ := hodd
      have h2dvd : (2 : ℕ) ∣ v - u := h ▸ Nat.gcd_dvd_left _ _
      omega
  have huM : Nat.Coprime u (v ^ 2 - u ^ 2) := (Nat.coprime_pow_left_iff (by norm_num) u _).mp h1
  have hu1 : Nat.Coprime u (v - u) :=
    Nat.Coprime.of_dvd_right (by rw [hMfac]; exact dvd_mul_right _ _) huM
  have hu2 : Nat.Coprime u (v + u) := by
    rw [Nat.add_comm]
    exact Nat.coprime_self_add_right.mpr hcop
  have hv1 : Nat.Coprime v (v - u) :=
    Nat.Coprime.of_dvd_right (by rw [hMfac]; exact dvd_mul_right _ _) h2
  have hv2 : Nat.Coprime v (v + u) := Nat.coprime_self_add_right.mpr hcop.symm
  have d12 : Disjoint u.primeFactors v.primeFactors := hcop.disjoint_primeFactors
  have d13 : Disjoint u.primeFactors (v - u).primeFactors := hu1.disjoint_primeFactors
  have d14 : Disjoint u.primeFactors (v + u).primeFactors := hu2.disjoint_primeFactors
  have d23 : Disjoint v.primeFactors (v - u).primeFactors := hv1.disjoint_primeFactors
  have d24 : Disjoint v.primeFactors (v + u).primeFactors := hv2.disjoint_primeFactors
  have d34 : Disjoint (v - u).primeFactors (v + u).primeFactors := h3.disjoint_primeFactors
  refine ⟨h1, ?_⟩
  have hne_u2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu.ne'
  have hne_M : v ^ 2 - u ^ 2 ≠ 0 := hMpos.ne'
  have hne_v2 : v ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have hsplit : (u ^ 2 * (v ^ 2 - u ^ 2) * v ^ 2).primeFactors
      = u.primeFactors ∪ v.primeFactors ∪ (v - u).primeFactors ∪ (v + u).primeFactors := by
    rw [Nat.primeFactors_mul (mul_ne_zero hne_u2 hne_M) hne_v2,
      Nat.primeFactors_mul hne_u2 hne_M,
      Nat.primeFactors_pow u (by norm_num : (2:ℕ) ≠ 0),
      Nat.primeFactors_pow v (by norm_num : (2:ℕ) ≠ 0),
      hMfac, Nat.primeFactors_mul hvu_pos.ne' hvup_pos.ne']
    ext x
    simp only [Finset.mem_union]
    tauto
  have hOuter : Disjoint (u.primeFactors ∪ v.primeFactors ∪ (v - u).primeFactors) (v + u).primeFactors :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d14, d24⟩, d34⟩
  have hMid : Disjoint (u.primeFactors ∪ v.primeFactors) (v - u).primeFactors :=
    Finset.disjoint_union_left.mpr ⟨d13, d23⟩
  rw [hsplit, Finset.prod_union hOuter, Finset.prod_union hMid, Finset.prod_union d12]