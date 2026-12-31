import Conjectures.TriangleLogSaving.Db08.Defs

open Finset
namespace DBEnd

theorem factors {N D : ℕ} (hD : 2*D < N/2) (hD' : N/2 ≤ D^2)
    {x : ℕ} (hx : x ∈ F N) (hc : ¬ x.Prime) :
    x.minFac.Prime ∧ x.minFac < x/x.minFac ∧ (x/x.minFac).Prime ∧
    x.minFac ≤ D ∧ x = x.minFac * (x/x.minFac) := by
  simp only [F, mem_filter, mem_Icc] at hx
  obtain ⟨⟨⟨⟨hx, _⟩, hlo, hu⟩, _, hcube⟩, hsq⟩ := hx
  have hdx : D < x := by omega
  have hp := Nat.minFac_prime (n := x) (by
    have hpos : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; simp at hD'; omega)
    exact (lt_of_le_of_lt hpos hdx).ne')
  have he := (Nat.mul_div_cancel' (Nat.minFac_dvd x)).symm
  have hl := Nat.minFac_le_div hx hc
  have hlt : x.minFac < x/x.minFac := hl.lt_of_ne (by
    intro h
    exact hsq ⟨x.minFac, by rw [← h] at he; rw [sq]; exact he.symm⟩)
  refine ⟨hp, hlt, ?_, ?_, he⟩
  · by_contra hn
    have hq := hp.two_le.trans hl
    have h1 := Nat.minFac_sq_le_self (show 0 < x/x.minFac by omega) hn
    have h2 := Nat.minFac_le_of_dvd (Nat.minFac_prime (show x/x.minFac ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd x)))
    have h3 : x.minFac^3 ≤ x := calc
      _ = x.minFac * x.minFac^2 := by ring
      _ ≤ x.minFac * (x/x.minFac) := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h2 2).trans h1)
      _ = x := he.symm
    omega
  · have hm := Nat.minFac_sq_le_self hx hc
    by_contra! hn
    have ht := Nat.pow_le_pow_left (show D + 1 ≤ x.minFac by omega) 2
    nlinarith [show x ≤ D^2 by omega]

private theorem rowCount {N D : ℕ} (hD : 2*D < N/2) (hD' : N/2 ≤ D^2)
    {x : ℕ} (hx : x ∈ F N) :
    ((small D).filter fun d => d ∣ x).card + 2 * (if x.Prime then 1 else 0) +
      (if x ∈ tailD N D then 1 else 0) = 2 := by
  by_cases hc : x.Prime
  · have hdx : D < x := by
      simp only [F, mem_filter, mem_Icc] at hx
      omega
    have hz : ((small D).filter fun d => d ∣ x) = ∅ := by
      ext d
      simp only [small, mem_filter, mem_Icc, notMem_empty, iff_false]
      rintro ⟨⟨⟨hd, hu⟩, _⟩, hv⟩
      rcases (Nat.dvd_prime hc).mp hv with rfl | rfl <;> omega
    simp [hz, tailD, hc]
  obtain ⟨hp, hlt, hq, hle, he⟩ := factors hD hD' hx hc
  have hd (d : ℕ) (h : d.Prime) : d ∣ x ↔ d = x.minFac ∨ d = x/x.minFac := by
    conv => lhs; rw [he]
    rw [h.dvd_mul, Nat.dvd_prime hp, Nat.dvd_prime hq]
    simp [h.ne_one]
  by_cases hb : D < x/x.minFac
  · have hz : ((small D).filter fun d => d ∣ x) = {x.minFac} := by
      ext d
      simp only [small, mem_filter, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, hu⟩, h⟩, hv⟩
        exact ((hd d h).mp hv).resolve_right (by omega)
      · rintro rfl
        exact ⟨⟨⟨hp.two_le, hle⟩, hp⟩, Nat.minFac_dvd x⟩
    simp [hz, tailD, hx, hc, hb]
  · have hz : ((small D).filter fun d => d ∣ x) = {x.minFac, x/x.minFac} := by
      ext d
      simp only [small, mem_filter, mem_Icc, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨_, h⟩, hv⟩
        exact (hd d h).mp hv
      · rintro (rfl | rfl)
        · exact ⟨⟨⟨hp.two_le, hle⟩, hp⟩, Nat.minFac_dvd x⟩
        · exact ⟨⟨⟨hq.two_le, le_of_not_gt hb⟩, hq⟩, Nat.div_dvd_of_dvd (Nat.minFac_dvd x)⟩
    simp [hz, tailD, hc, hb, hlt.ne]

private theorem sumCount {N D : ℕ} (hD : 2*D < N/2) (hD' : N/2 ≤ D^2)
    (S : Finset ℕ) (hs : S ⊆ F N) :
    (∑ d ∈ small D, (S.filter fun x => d ∣ x).card) + 2 * (S.filter Nat.Prime).card +
      (S.filter fun x => x ∈ tailD N D).card = 2 * S.card := by
  have e := sum_congr (s₁ := S) rfl (fun x hx => rowCount hD hD' (hs hx))
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, sum_boole] at e
  rw [mul_comm 2 S.card, ← e]
  simp only [Nat.cast_id, card_filter]
  rw [sum_comm]

theorem inc {N D : ℕ} (hD : 2*D < N/2) (hD' : N/2 ≤ D^2)
    (S T : Finset ℕ) (hs : S ⊆ F N) (ht : T ⊆ F N)
    (he : ∀ d ∈ Finset.Icc 1 D, (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card) :
    2*Nat.dist (S.filter Nat.Prime).card (T.filter Nat.Prime).card ≤ (tailD N D).card := by
  have hpos : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; simp at hD'; omega)
  have hc : S.card = T.card := by simpa using he 1 (mem_Icc.mpr ⟨le_rfl, hpos⟩)
  have e := sumCount hD hD' S hs
  have f := sumCount hD hD' T ht
  have hsum := sum_congr (s₁ := small D) rfl (fun d hd =>
    he d (mem_Icc.mpr (by simp only [small, mem_filter, mem_Icc] at hd; omega)))
  rw [hsum, hc] at e
  have bound (A : Finset ℕ) : (A.filter fun x => x ∈ tailD N D).card ≤ (tailD N D).card :=
    card_le_card fun _ hx => (mem_filter.mp hx).2
  have := bound S
  have := bound T
  unfold Nat.dist
  omega

end DBEnd
