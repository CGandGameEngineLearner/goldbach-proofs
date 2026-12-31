import Conjectures.TriangleLogSaving.Gp01.Window

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ConeM

private def pack (t : Σ _ : ℕ, Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ :=
  ⟨t.1*t.2.1 + t.2.2, t.1*t.2.1⟩

private def unpack (t : Σ _ : ℕ, ℕ) : Σ _ : ℕ, Σ _ : ℕ, ℕ :=
  ⟨t.2.minFac, t.2 / t.2.minFac, t.1-t.2⟩

private lemma firstFac {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≤ q) :
    (p*q).minFac = p := by
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
  have hm := Nat.minFac_prime (n := p*q) (by nlinarith [hp.two_le, hq.two_le])
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with hd | hd
  · exact hp.minFac_eq.ge.trans (Nat.minFac_le_of_dvd hm.two_le hd)
  · exact h.trans (hq.minFac_eq.ge.trans (Nat.minFac_le_of_dvd hm.two_le hd))

private lemma secondFac {y : ℕ} (hy : 2 ≤ y) (hn : ¬ y.Prime)
    (hlt : y < 2*y.minFac^2) : (y / y.minFac).Prime := by
  have hp := Nat.minFac_prime (n := y) (by omega)
  have hq := Nat.minFac_le_div (by omega : 0 < y) hn
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd y)
  by_contra h
  have hh := Nat.minFac_sq_le_self (by have := hp.two_le; omega : 0 < y / y.minFac) h
  have hm := Nat.minFac_prime (n := y / y.minFac) (by have := hp.two_le; omega)
  have hd : y / y.minFac ∣ y := ⟨y.minFac, by rw [mul_comm, he]⟩
  have hl := Nat.minFac_le_of_dvd hm.two_le ((Nat.minFac_dvd _).trans hd)
  have hs : y.minFac^2 ≤ y / y.minFac := (Nat.pow_le_pow_left hl 2).trans hh
  exact hlt.not_ge ((Nat.mul_le_mul hp.two_le hs).trans he.le)

theorem shells (a δ : ℝ) (ha : 0 < a) (hd : 0 < δ) (hs : δ < 1/8) :
    ∀ᶠ x : ℕ in atTop, (cone a (1-δ) (1/2) (1-δ) x).card ≤ (pairs a x).card ∧
       (pairs a x).card ≤ (cone a (1+δ) (1/2-δ) 1 x).card := by
  filter_upwards [window a δ ha hd hs] with x hw
  obtain ⟨hx, low, high⟩ := hw
  constructor
  · refine card_le_card_of_injOn pack ?_ (Set.LeftInvOn.injOn (f₁' := unpack) ?_)
    · rintro ⟨p, q, z⟩ h
      simp only [Finset.mem_coe, cone, minor, strip, mem_sigma,
        mem_filter, mem_Ioc, mem_Ico] at h
      obtain ⟨⟨hsl, hp⟩, ⟨⟨hpq, _⟩, hq⟩, ⟨hz, htop⟩, hzp⟩ := h
      obtain ⟨hp3, hb, hw⟩ := low p hsl
      have hy : p^2 ≤ p*q := by nlinarith
      have hy3 : 3 ≤ p*q := by nlinarith
      have ht : p*q+z ≤ 2*p*(p+len a (1-δ) x p) := by omega
      obtain ⟨hl, hu, hgap⟩ := hw (p*q+z) (by omega) ht
      have hev := ((hp.odd_of_ne_two (by omega)).mul
        (hq.odd_of_ne_two (by omega))).add_odd (hzp.odd_of_ne_two (by omega))
      simp only [Finset.mem_coe, pack, pairs, pop, mem_sigma, mem_filter, mem_Ico, mem_Icc,
        Nat.add_sub_cancel_left, firstFac hp hq hpq]
      exact ⟨⟨⟨hl, hu⟩, hev⟩, ⟨by omega, by omega⟩, by nlinarith, by omega, hzp,
        Nat.not_prime_mul hp.ne_one hq.ne_one, hgap⟩
    · rintro ⟨p, q, z⟩ h
      simp only [Finset.mem_coe, cone, minor, mem_sigma, mem_filter, mem_Ico] at h
      simp [pack, unpack, firstFac h.1.2 h.2.1.2 h.2.1.1.1, Nat.mul_div_cancel_left _ h.1.2.pos]
  · refine card_le_card_of_injOn unpack ?_ (Set.LeftInvOn.injOn (f₁' := pack) ?_)
    · rintro ⟨n, y⟩ h
      simp only [Finset.mem_coe, pairs, pop, mem_sigma, mem_filter, mem_Ico, mem_Icc] at h
      obtain ⟨⟨⟨hl, hu⟩, _⟩, ⟨hy, _⟩, h4, h2, hz, hn, hgap⟩ := h
      have hp := Nat.minFac_prime (n := y) (by omega)
      have hp2 := Nat.minFac_sq_le_self hy hn
      obtain ⟨hsl, hlt, htop⟩ := high y.minFac n hl hu (by omega) hgap
      have he := Nat.mul_div_cancel' (Nat.minFac_dvd y)
      have hq : y / y.minFac < y.minFac+len a (1+δ) x y.minFac := by
        apply lt_of_mul_lt_mul_left _ (Nat.zero_le y.minFac)
        rw [he]
        nlinarith
      simp only [Finset.mem_coe, unpack, cone, minor, strip, mem_sigma, mem_filter, mem_Ico,
        mem_Ioc, he]
      exact ⟨⟨hsl, hp⟩, ⟨⟨Nat.minFac_le_div hy hn, hq⟩, secondFac (by omega) hn (by omega)⟩,
        ⟨by omega, by omega⟩, hz⟩
    · rintro ⟨n, y⟩ h
      simp only [Finset.mem_coe, pairs, pop, mem_sigma, mem_filter, mem_Icc] at h
      simp [pack, unpack, Nat.mul_div_cancel' (Nat.minFac_dvd y), Nat.add_sub_of_le h.2.1.2]

end ConeM
