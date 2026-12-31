import Mathlib

namespace LC12

private theorem splitPair (N x p q : ℕ) (hN : 16 ≤ N) (hm : N % 3 = 1)
    (hx : 2*x < N) (hpr : (N-x).Prime) (hmin : N < x.minFac^3)
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ x) (hqd : q ∣ x)
    (hpD : p ≤ (N/2).sqrt) (hqD : q ≤ (N/2).sqrt) (hne : p ≠ q) :
    x = p*q ∧ ((p % 3 = 1 ∧ q % 3 ≠ 1) ∨ (p % 3 ≠ 1 ∧ q % 3 = 1)) := by
  have hp' := Nat.minFac_le_of_dvd hp.two_le hpd
  have hq' := Nat.minFac_le_of_dvd hq.two_le hqd
  have h4 : 4 ≤ x.minFac := by
    by_contra! hh
    have h3 : x.minFac ≤ 3 := by omega
    have h32 : x.minFac^3 ≤ 3^3 := Nat.pow_le_pow_left h3 _
    have h2 : 3 ≤ x.minFac := by
      by_contra! hl
      have h23 : x.minFac^3 ≤ 2^3 := Nat.pow_le_pow_left (by omega) _
      omega
    have hD : (N/2).sqrt < 4 := Nat.sqrt_lt.mpr (by omega)
    omega
  have he : x = p*q := by
    obtain ⟨r, hr⟩ := (Nat.coprime_primes hp hq).mpr hne |>.mul_dvd_of_dvd_of_dvd hpd hqd
    have hr0 : 0 < r := by
      by_contra! hr0
      have hx0 : x = 0 := by rw [hr, show r = 0 by omega, mul_zero]
      simp [hx0] at hp'
      rw [hx0] at hmin
      norm_num at hmin
      omega
    by_cases h : r = 1
    · simpa [h] using hr
    have hr' : x.minFac ≤ r := Nat.minFac_le_of_dvd (by omega) ⟨p*q, by rwa [mul_comm]⟩
    have hle : x.minFac^3 ≤ x := calc
      _ = x.minFac * x.minFac * x.minFac := by ring
      _ ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp' hq') hr'
      _ = x := hr.symm
    omega
  have hpn : p % 3 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime_two_le hp (show 2 ≤ 3 by decide)).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hqn : q % 3 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime_two_le hq (show 2 ≤ 3 by decide)).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hx1 : x % 3 ≠ 1 := by
    intro h
    have h3 : 3 ∣ N-x := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.dvd_prime_two_le hpr (show 2 ≤ 3 by decide)).mp h3
    omega
  rw [he, Nat.mul_mod] at hx1
  refine ⟨he, ?_⟩
  have h1 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have h2 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> simp [h1,h2] at hx1 ⊢

theorem pos : (open scoped Classical in
let V := fun (D x : ℕ) => (Finset.Icc 2 D).filter fun p => p.Prime ∧ p ∣ x
let obs := fun (D : ℕ) (R : Finset ℕ) => R.biUnion fun x => R.image fun y => V D x ∩ V D y
let R := fun N : ℕ => (Finset.Icc 1 N).filter fun x =>
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let D := fun N : ℕ => (N/2).sqrt
let B := fun N : ℕ => obs (D N) (R N)
let two := fun N : ℕ =>
  ∃ U W : Finset ℕ, U ⊆ Finset.Icc 2 (D N) ∧ W ⊆ Finset.Icc 2 (D N) ∧
    ∀ T ∈ B N, T ≠ ∅ → (T ∩ U).card = 1 ∨ (T ∩ W).card = 1
(∀ N : ℕ, 16 ≤ N → Even N → N % 3 = 1 → two N)) := by
  classical
  intro V obs R D B two N hN _ hm
  let U := Finset.Icc 2 (D N)
  let W := U.filter fun p => p % 3 = 1
  refine ⟨U,W,Finset.Subset.refl _, Finset.filter_subset _ _, ?_⟩
  intro T hT hn
  obtain ⟨x, hx, ht⟩ := Finset.mem_biUnion.mp hT
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp ht
  have hsub : T ⊆ V (D N) x := he ▸ Finset.inter_subset_left
  have hu : T ⊆ U := hsub.trans (Finset.filter_subset _ _)
  by_cases ht1 : T.card = 1
  · exact Or.inl (by rw [Finset.inter_eq_left.mpr hu, ht1])
  right
  have ht0 : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨_, _, hx', hpr, hmin, _⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hpp, hpd⟩ := Finset.mem_filter.mp (hsub hp)
  obtain ⟨_, hqp, hqd⟩ := Finset.mem_filter.mp (hsub hq)
  obtain ⟨hprod, hs⟩ := splitPair N x p q hN hm hx' hpr hmin hpp hqp hpd hqd
    (Finset.mem_Icc.mp (hu hp)).2 (Finset.mem_Icc.mp (hu hq)).2 hpq
  have ht2 : T = {p,q} := by
    apply Finset.Subset.antisymm
    · intro r hr
      obtain ⟨_, hrp, hrd⟩ := Finset.mem_filter.mp (hsub hr)
      rw [hprod] at hrd
      simpa only [Finset.mem_insert, Finset.mem_singleton, ← Nat.prime_dvd_prime_iff_eq hrp hpp,
        ← Nat.prime_dvd_prime_iff_eq hrp hqp] using hrp.dvd_mul.mp hrd
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl|rfl <;> assumption
  have hin : T ∩ W = T.filter (fun p => p % 3 = 1) := by
    ext i
    simp only [W, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hu h.1,h.2⟩⟩
  rw [hin,ht2]
  rcases hs with h|h <;> simp [Finset.filter_insert,Finset.filter_singleton,h.1,h.2]

end LC12
