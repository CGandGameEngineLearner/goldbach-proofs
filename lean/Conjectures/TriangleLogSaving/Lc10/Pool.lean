import Mathlib
import Conjectures.TriangleLogSaving.Lc10.Rows
import Conjectures.TriangleLogSaving.Lc10.Prime

namespace LCTen

open Finset
open scoped Classical


def pool : Finset ℕ := {4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481}

noncomputable def price (x : ℕ) : ℕ :=
  if (V D x).Nonempty ∧ (∀ p ∈ pool, V D x ≠ {p}) then 1 else 0

noncomputable def bill (j : ℕ) : ℕ :=
  if j ∈ A then price (X j 0) + price (X j 1) + price (X j 2) else 0

theorem price_le (x : ℕ) : price x ≤ 1 := by
  unfold price
  split <;> decide

private theorem pool_row_bounds {x : ℕ} (hx : x ∈ R) :
    D < x ∧ x < N ∧ N < x.minFac^3 := by
  unfold R rows at hx
  simp only [unwrap] at hx
  obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
  unfold A at hj
  simp only [unwrap] at hj
  obtain ⟨hl, hu, _, hc, _⟩ := (mem_filter.mp hj).2 x hxj
  have hD : 4*D < N := by decide
  exact ⟨by omega, by omega, hc⟩

theorem price_prime {x : ℕ} (hx : x ∈ R) (hp : x.Prime) : price x = 0 := by
  apply if_neg
  rintro ⟨⟨q, hq⟩, _⟩
  unfold V at hq
  simp only [unwrap] at hq
  obtain ⟨hI, hqp, hd⟩ := mem_filter.mp hq
  have he := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hd
  exact (pool_row_bounds hx).1.not_ge (he ▸ (mem_Icc.mp hI).2)

private theorem pool_bounds : ∀ p ∈ pool, 2 ≤ p ∧ p ≤ D := by decide

theorem price_rare {x p : ℕ} (hx : x ∈ R) (h : p ∈ pool) (hd : p ∣ x)
    (hq : D < x/p) : price x = 0 := by
  obtain ⟨hxD, hxn, hc⟩ := pool_row_bounds hx
  have hD : 1 < D := by decide
  obtain ⟨hp₂, hpd⟩ := pool_bounds p h
  have hp := prime_of_small hp₂ hpd hd hc (hD.trans hxD)
  have hq' := hD.trans hq
  have hco : (x/p).Prime := by
    by_contra hn
    have hm := Nat.minFac_le_of_dvd (Nat.minFac_prime hq'.ne').two_le
      ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hd))
    apply (hxn.trans hc).not_ge
    calc
      x.minFac^3 = x.minFac*x.minFac^2 := pow_succ' _ 2
      _ ≤ p*(x/p) := Nat.mul_le_mul (Nat.minFac_le_of_dvd hp₂ hd)
        ((Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self (by omega) hn))
      _ = x := Nat.mul_div_cancel' hd
  apply if_neg
  intro hprice
  apply hprice.2 p h
  unfold V
  simp only [unwrap]
  ext q
  rw [mem_singleton]
  constructor
  · intro hmem
    obtain ⟨hI, hqp, hqx⟩ := mem_filter.mp hmem
    have hdiv : q ∣ p*(x/p) := by rw [Nat.mul_div_cancel' hd]; exact hqx
    rcases hqp.dvd_mul.mp hdiv with h₁ | h₂
    · exact (Nat.prime_dvd_prime_iff_eq hqp hp).mp h₁
    · have he := (Nat.prime_dvd_prime_iff_eq hqp hco).mp h₂
      exact (hq.not_ge (he ▸ (mem_Icc.mp hI).2)).elim
  · rintro rfl
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp₂, hpd⟩, hp, hd⟩

private noncomputable def outside (j : ℕ) : Finset (Finset ℕ) :=
  ((range 3).filter fun i => price (X j i) = 1).image fun i => V D (X j i)

private theorem outside_le {j : ℕ} (hj : j ∈ A) : (outside j).card ≤ bill j := by
  unfold outside
  refine card_image_le.trans ?_
  rw [card_filter, bill, if_pos hj]
  have step (i : ℕ) : (if price (X j i) = 1 then 1 else 0 : ℕ) = price (X j i) := by
    have := price_le (X j i)
    split <;> omega
  simp only [sum_range_succ, sum_range_zero, step, zero_add, le_refl]

theorem pool_bound (h : ∑ j ∈ A, bill j ≤ 209861) :
    ((R.filter fun x => (V D x).Nonempty).image (V D)).card ≤ 209874 := by
  have hsub : ((R.filter fun x => (V D x).Nonempty).image (V D)) ⊆
      ((pool.image fun p => ({p} : Finset ℕ)) ∪ A.biUnion outside) := by
    intro S hS
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hS
    obtain ⟨hr, hne⟩ := mem_filter.mp hx
    apply mem_union.mpr
    by_cases hex : ∃ p ∈ pool, V D x = {p}
    · obtain ⟨p, hp, he⟩ := hex
      exact Or.inl (mem_image.mpr ⟨p, hp, he.symm⟩)
    right
    have hcost : price x = 1 := if_pos ⟨hne, fun p hp he => hex ⟨p, hp, he⟩⟩
    unfold R rows at hr
    simp only [unwrap] at hr
    obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨j, hj, mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hcost⟩, rfl⟩⟩
  have hcount : (A.biUnion outside).card ≤ 209861 :=
    card_biUnion_le.trans ((sum_le_sum fun j hj => outside_le hj).trans h)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (show pool.card ≤ 13 by decide)) hcount))

end LCTen
