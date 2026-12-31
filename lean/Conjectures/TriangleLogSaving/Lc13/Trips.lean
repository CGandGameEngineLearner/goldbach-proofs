import Conjectures.TriangleLogSaving.Lc13.Cone

namespace LeafD
open Finset

private theorem witness {x p q r : ℕ} (hx : 10 ≤ x) (hp : p ∈ ap 1 2 3 x)
    (hq : q ∈ ap 2 7 8 x) (hr : r ∈ ap 2 25 26 (x^2)) :
    let N := p*q+r
    (x^2 ≤ N ∧ N ≤ 50*x^2 ∧ Even N ∧ N % 3 = 1) ∧
    p ∈ Icc 2 (D N) ∧ (∃ t ∈ R N, V (D N) t = {p}) := by
  simp only [ap, mem_filter, mem_Ioc] at hp hq hr
  obtain ⟨⟨pl,pu⟩,pp,pm⟩ := hp
  obtain ⟨⟨ql,qu⟩,qp,qm⟩ := hq
  obtain ⟨⟨rl,ru⟩,rp,rm⟩ := hr
  have xx : 100 ≤ x^2 := by nlinarith
  have lo : 14*x^2 ≤ p*q := by nlinarith only [Nat.mul_le_mul pl.le ql.le]
  have hi : p*q ≤ 24*x^2 := by nlinarith only [Nat.mul_le_mul pu qu]
  have pq : p < q := by omega
  have dp : p ≤ D (p*q+r) := by
    apply Nat.le_sqrt.mpr
    have : p*p ≤ 9*x^2 := by nlinarith only [Nat.mul_le_mul pu pu]
    omega
  have dq : D (p*q+r) < q := by
    apply Nat.sqrt_lt.mpr
    have : 49*x^2 ≤ q*q := by nlinarith only [Nat.mul_le_mul ql.le ql.le]
    omega
  have divs : ∀ z : ℕ, z.Prime → z ∣ p*q → z = p ∨ z = q := by
    intro z hz hd
    exact (hz.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq hz pp).mp
      (Nat.prime_dvd_prime_iff_eq hz qp).mp
  have fac : p ≤ (p*q).minFac := by
    rcases divs _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _) with h|h <;> omega
  have cub : p*q+r < (p*q).minFac^3 := by
    have h : (2*x)^3 ≤ (p*q).minFac^3 := Nat.pow_le_pow_left (by omega) _
    nlinarith only [h, hi, ru, Nat.mul_le_mul_right (x^2) hx, xx]
  have ns : (p*q).sqrt^2 ≠ p*q := by
    intro he
    have hd : q ∣ (p*q).sqrt^2 := he.symm ▸ dvd_mul_left q p
    have hs : 0 < (p*q).sqrt := by
      by_contra! h
      rw [show (p*q).sqrt = 0 by omega] at he
      norm_num at he
      omega
    have ht := Nat.le_of_dvd hs (qp.dvd_of_dvd_pow hd)
    nlinarith only [he, Nat.mul_le_mul ht ht, Nat.mul_lt_mul_of_pos_right pq qp.pos]
  have mem : p*q ∈ R (p*q+r) := by
    simp only [R, mem_filter, mem_Icc, Nat.add_sub_cancel_left]
    exact ⟨⟨by omega, by omega⟩, by omega, by omega, rp, cub, ns⟩
  have ip := mem_Icc.mpr ⟨pp.two_le,dp⟩
  have hv : V (D (p*q+r)) (p*q) = {p} := by
    ext z
    simp only [V, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hz,hz',hd⟩
      exact (divs _ hz' hd).resolve_right (by have := (mem_Icc.mp hz).2; omega)
    · rintro rfl
      exact ⟨ip,pp,dvd_mul_right _ _⟩
  refine ⟨⟨by omega, by omega, ?_, ?_⟩, ip, ⟨_,mem,hv⟩⟩
  · exact Odd.add_odd ((pp.odd_of_ne_two (by omega)).mul (qp.odd_of_ne_two (by omega)))
      (rp.odd_of_ne_two (by omega))
  · exact (pm.mul qm).add rm

theorem triples (x : ℕ) (hx : 10 ≤ x) :
    ∃ N : ℕ, x^2 ≤ N ∧ N ≤ 50*x^2 ∧ Even N ∧ N % 3 = 1 ∧
    ∃ J : Finset ℕ, J ⊆ Finset.Icc 2 (D N) ∧ (∀ p ∈ J, ∃ t ∈ R N, V (D N) t = {p}) ∧
      (ap 1 2 3 x).card * (ap 2 7 8 x).card * (ap 2 25 26 (x^2)).card ≤
        500 * x^3 * J.card := by
  classical
  have xx : 100 ≤ x^2 := by nlinarith
  let s := (ap 1 2 3 x ×ˢ ap 2 7 8 x) ×ˢ ap 2 25 26 (x^2)
  let f : (ℕ × ℕ) × ℕ → ℕ := fun a => a.1.1*a.1.2+a.2
  let t := (Icc 1 (50*x^2)).filter fun n => x^2 ≤ n ∧ n ≤ 50*x^2 ∧ Even n ∧ n % 3 = 1
  have ht : t.Nonempty := by
    refine ⟨6*x^2+4, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      by omega, by omega, Nat.even_iff.mpr (by omega), by omega⟩⟩
  have hm : ∀ a ∈ s, f a ∈ t ∧ a.1.1 ∈ Icc 2 (D (f a)) ∧ (∃ t ∈ R (f a), V (D (f a)) t = {a.1.1}) := by
    rintro ⟨⟨p,q⟩,r⟩ ha
    obtain ⟨hpq,hr⟩ := mem_product.mp ha
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    obtain ⟨h,h'⟩ := witness hx hp hq hr
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans (by omega : 1 ≤ x^2) h.1,h.2.1⟩,h⟩,h'⟩
  let fiber := fun n => s.filter fun a => f a = n
  obtain ⟨N,hN,hmax⟩ := exists_max_image t (fun n => (fiber n).card) ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_filter.mp hN).2
  let J := (Icc 2 (D N)).filter fun p => (∃ t ∈ R N, V (D N) t = {p})
  refine ⟨N,h₁,h₂,h₃,h₄,J,filter_subset _ _,fun _ h => (mem_filter.mp h).2,?_⟩
  have hb : (fiber N).card ≤ (J ×ˢ Ioc 0 (8*x)).card := by
    apply card_le_card_of_injOn (fun a => a.1)
    · intro a ha
      obtain ⟨hs,he⟩ := mem_filter.mp ha
      have hw := (hm a hs).2
      rw [he] at hw
      have hq := (mem_Ioc.mp (mem_filter.mp (mem_product.mp (mem_product.mp hs).1).2).1)
      exact mem_product.mpr ⟨mem_filter.mpr hw,mem_Ioc.mpr ⟨lt_trans (by omega : 0 < 7*x) hq.1,hq.2⟩⟩
    · rintro ⟨a,r⟩ ha ⟨b,u⟩ hb (e : a = b)
      subst b
      have he := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      exact Prod.ext rfl (Nat.add_left_cancel he)
  rw [card_product, Nat.card_Ioc, Nat.sub_zero] at hb
  have ht' : t.card ≤ 50*x^2 := by
    simpa using card_le_card (filter_subset (fun n => x^2 ≤ n ∧ n ≤ 50*x^2 ∧ Even n ∧ n % 3 = 1)
      (Icc 1 (50*x^2)))
  calc
    _ = s.card := by simp only [s, card_product]
    _ ≤ (fiber N).card * t.card :=
      card_le_mul_card_image_of_maps_to (f := f) (fun a ha => (hm a ha).1) _ hmax
    _ ≤ (J.card * (8*x)) * (50*x^2) := Nat.mul_le_mul hb ht'
    _ = 400 * x^3 * J.card := by ring
    _ ≤ _ := by gcongr; norm_num

end LeafD
