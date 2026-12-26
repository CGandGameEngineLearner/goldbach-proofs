import Mathlib
import Conjectures.Goldbach.BuchstabD1aMultibandL2c
import Conjectures.Goldbach.ChenG3SwitchedUpper6633800

/- SPDX-License-Identifier: Apache-2.0

The lower estimate uses the count before CubicStudy.reduce, following the
last proof in BuchstabD1aMultibandL2c. The upper estimate uses GThree.result
before the final restriction of sources in ChenG3SwitchedUpper6633800.
Both are from the Goldbach-Proofs contributors at revision
f0e308466cd828fef25f4eb8aa162e6b3126ecd8.

The remainder argument discards small products and all squares.
Outside the switched strip the factors satisfy r < N^0.41 and N^0.589 < q.
The two estimates leave at least 0.02 times the common scale.
-/

noncomputable section
namespace ExactChen
open Finset Filter
open scoped Classical

def pool (N : ℕ) : Finset ℕ :=
  (range N).filter fun p =>
    p.Prime ∧ (N - p).Coprime N ∧ (N - p).primeFactorsList.length ≤ 2

def strip (N : ℕ) : Finset ℕ :=
  (Ico 2 N).filter fun p =>
    p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧
      (N : ℝ) ^ (0.41 : ℝ) ≤ r ∧ (r * q).Coprime N ∧ N - p = r * q

theorem ordered_factors {m : ℕ} (hpos : 0 < m) (hlen : m.primeFactorsList.length ≤ 2) :
    m = 1 ∨ m.Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ m = r * q := by
  have hp := Nat.prod_primeFactorsList hpos.ne'
  cases he : m.primeFactorsList with
  | nil =>
    left
    simpa only [he, List.prod_nil, eq_comm] using hp
  | cons r xs =>
    right
    have hr := Nat.prime_of_mem_primeFactorsList (n := m) (p := r) (by simp [he])
    cases xs with
    | nil =>
      left
      simp only [he, List.prod_cons, List.prod_nil, mul_one] at hp
      exact hp ▸ hr
    | cons q ys =>
      right
      have hq := Nat.prime_of_mem_primeFactorsList (n := m) (p := q) (by simp [he])
      have hy : ys = [] := by
        simp only [he, List.length_cons] at hlen
        exact List.length_eq_zero_iff.mp (by omega)
      subst ys
      simp only [he, List.prod_cons, List.prod_nil, mul_one] at hp
      rcases le_total r q with h | h
      · exact ⟨r, q, hr, hq, h, hp.symm⟩
      · exact ⟨q, r, hq, hr, h, hp.symm.trans (Nat.mul_comm _ _)⟩

theorem many_survive {N : ℕ} {U : Finset ℕ} {H : ℝ}
    (hl : (2.5 : ℝ) * H ≤ (pool N).card)
    (hu : ((strip N).card : ℝ) ≤ 2.45 * H)
    (ht : (U.card : ℝ) ≤ 0.03 * H) :
    (0.02 : ℝ) * H ≤ ((pool N \ (strip N ∪ U)).card : ℝ) := by
  have h₁ : (pool N).card ≤ (pool N \ (strip N ∪ U)).card + (strip N ∪ U).card :=
    card_le_card_sdiff_add_card
  have h₂ := card_union_le (strip N) U
  have h₃ : ((pool N).card : ℝ) ≤
      ((pool N \ (strip N ∪ U)).card : ℝ) + ((strip N).card + (U.card : ℝ)) := by
    exact_mod_cast h₁.trans (Nat.add_le_add_left h₂ _)
  linarith only [hl, hu, ht, h₃]

theorem recover {N p : ℕ} {U : Finset ℕ}
    (hp : p ∈ pool N \ (strip N ∪ U))
    (hs : p < N → ((N - p : ℕ) : ℝ) ≤ (N : ℝ) ^ (0.999 : ℝ) → p ∈ U)
    (hd : ∀ r : ℕ, p < N → N - p = r * r → p ∈ U) :
    p.Prime ∧ p < N ∧
      ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
       ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ N = p + r * q ∧
         (N : ℝ) ^ (0.999 : ℝ) < ((r * q : ℕ) : ℝ) ∧
         (r : ℝ) < (N : ℝ) ^ (0.41 : ℝ)) := by
  obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
  obtain ⟨hpn, hprime, hc, hlen⟩ := mem_filter.mp hp
  have hlt := mem_range.mp hpn
  have hout : p ∉ U := fun h => hn (mem_union_right _ h)
  have hlarge := lt_of_not_ge (fun h => hout (hs hlt h))
  have hsum := (Nat.add_sub_of_le hlt.le).symm
  refine ⟨hprime, hlt, ?_⟩
  rcases ordered_factors (Nat.sub_pos_of_lt hlt) hlen with h | h | ⟨r, q, hr, hq, hle, heq⟩
  · exact False.elim (hout (hd 1 hlt (by simpa using h)))
  · exact Or.inl ⟨N - p, h, hsum⟩
  have hstrict : r < q :=
    lt_of_le_of_ne hle (by rintro rfl; exact hout (hd r hlt heq))
  right
  refine ⟨r, q, hr, hq, hstrict, hsum.trans (congrArg (p + ·) heq), heq ▸ hlarge, ?_⟩
  by_contra! h
  apply hn
  exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hprime.two_le, hlt⟩, hprime,
    r, q, hr, hq, hstrict, h, heq ▸ hc, heq⟩)

end ExactChen
end

noncomputable section

namespace ExactChen

private theorem exponentTransfer {N r q a b : ℕ}
    (hN : 1 < N) (hr : 0 < r) (hq : 0 < q)
    (hm : (N:ℝ) ^ (0.999:ℝ) < ((r*q:ℕ):ℝ))
    (hsmall : (r:ℝ) < (N:ℝ) ^ (0.41:ℝ))
    (hab : 0.41 * (a:ℝ) < 0.589 * (b:ℝ)) : r^a < q^b := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ) := zero_lt_one.trans hn
  have hu : (N:ℝ) ^ (0.589:ℝ) < (q:ℝ) := by
    apply lt_of_mul_lt_mul_left _ (Real.rpow_nonneg hpos.le (0.41:ℝ))
    rw [← Real.rpow_add hpos, show (0.41:ℝ) + 0.589 = 0.999 by norm_num]
    rw [Nat.cast_mul] at hm
    exact hm.trans (mul_lt_mul_of_pos_right hsmall (by exact_mod_cast hq))
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_pow]
  calc
    (r:ℝ)^a ≤ ((N:ℝ) ^ (0.41:ℝ))^a :=
      pow_le_pow_left₀ (by exact_mod_cast hr.le) hsmall.le _
    _ < ((N:ℝ) ^ (0.589:ℝ))^b := by
      rw [← Real.rpow_mul_natCast hpos.le, ← Real.rpow_mul_natCast hpos.le]
      exact Real.rpow_lt_rpow_of_exponent_lt hn hab
    _ ≤ (q:ℝ)^b := pow_le_pow_left₀ (by positivity) hu.le _

theorem strictPower {N r q : ℕ} (hN : 1 < N) (hr : r.Prime) (hq : q.Prime)
    (hm : (N:ℝ) ^ (0.999:ℝ) < ((r*q:ℕ):ℝ))
    (hsmall : (r:ℝ) < (N:ℝ) ^ (0.41:ℝ)) :
    r^100000000000000 < q^69719243072854 :=
  exponentTransfer hN hr.pos hq.pos hm hsmall (by norm_num)

theorem logPrice :
    (6.6338:ℝ) * Real.log ((1 - (0.41:ℝ))/0.41) + 0.01 < 2.45 := by
  have h : Real.log ((1 - (0.41:ℝ))/0.41) < 0.366 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.366) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith only [h]

end ExactChen

end

noncomputable section
namespace ExactChen
open Finset Filter

/-- Remove small complementary values and all complementary squares. -/
def tails (N : ℕ) : Finset ℕ :=
  let I := Icc 1 ⌊(N : ℝ) ^ (0.999 : ℝ)⌋₊
  I.image (fun m => N - m) ∪ I.image (fun r => N - r * r)

theorem small_mem {N p : ℕ} (h : p < N)
    (hm : ((N - p : ℕ) : ℝ) ≤ (N : ℝ) ^ (0.999 : ℝ)) : p ∈ tails N := by
  apply mem_union.mpr
  exact Or.inl (mem_image.mpr ⟨N - p, mem_Icc.mpr ⟨by omega, Nat.le_floor hm⟩, by omega⟩)

theorem square_mem {N p r : ℕ} (hN : 1 < N) (h : p < N) (hm : N - p = r * r) :
    p ∈ tails N := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero fun he => by rw [he, zero_mul] at hm; omega
  have hsq : (r : ℝ) ^ 2 ≤ (N : ℝ) := by
    rw [sq]
    exact_mod_cast hm.symm.le.trans (Nat.sub_le N p)
  have hbound : (r : ℝ) ≤ (N : ℝ) ^ (0.999 : ℝ) := by
    refine (Real.le_sqrt_of_sq_le hsq).trans ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) (by norm_num)
  apply mem_union.mpr
  exact Or.inr (mem_image.mpr ⟨r, mem_Icc.mpr ⟨hr, Nat.le_floor hbound⟩, by omega⟩)

theorem tails_card (N : ℕ) : ((tails N).card : ℝ) ≤ 2 * (N : ℝ) ^ (0.999 : ℝ) := by
  let I := Icc 1 ⌊(N : ℝ) ^ (0.999 : ℝ)⌋₊
  have hi : (I.card : ℝ) ≤ (N : ℝ) ^ (0.999 : ℝ) := by
    simp only [I, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hc : (tails N).card ≤ I.card + I.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  rw [two_mul]
  exact (show ((tails N).card : ℝ) ≤ I.card + (I.card : ℝ) by exact_mod_cast hc).trans
    (add_le_add hi hi)

theorem tails_bound (s : ℕ → ℝ) (hs : ∀ N, 1 / 2 ≤ s N) :
    ∀ᶠ N : ℕ in atTop, ((tails N).card : ℝ) ≤ 0.03 * (s N * (N : ℝ) / Real.log (N : ℝ) ^ 2) := by
  have hlog : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ^ 2 ≤ 0.0075 * (N : ℝ) ^ (0.001 : ℝ) := by
    have he := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 0.001 by norm_num)).bound
      (show (0 : ℝ) < 0.0075 by norm_num)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually he] with N hb
    simpa only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log (N : ℝ))),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (0.001 : ℝ))] using hb
  filter_upwards [hlog, eventually_gt_atTop 1] with N hb hn
  have hN : 1 < (N : ℝ) := by exact_mod_cast hn
  have hp := Real.log_pos hN
  refine (tails_card N).trans ?_
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2 * (N : ℝ) ^ (0.999 : ℝ)) * (0.0075 * (N : ℝ) ^ (0.001 : ℝ)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 0.03 * ((1 / 2 : ℝ) * (N : ℝ)) := by
      rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity),
        show (0.999 : ℝ) + 0.001 = 1 by norm_num, Real.rpow_one]
      ring
    _ ≤ _ := by gcongr; exact hs N

end ExactChen
end

noncomputable section
namespace ExactChen
open Finset Filter

def cut : GThree.RangeCut := ⟨0.41, by norm_num, by norm_num⟩

theorem density
    (hs : ∀ N, 1 / 2 ≤ WangSieve.sing N)
    (hlower : CubicStudy.CountBound)
    (hupper : ∀ᶠ N : ℕ in atTop, Even N →
      ((GThree.sources cut N).card : ℝ) / WangSieve.H N ≤
        6.6338 * Real.log ((1 - cut.a) / cut.a) + 0.01) :
    ∀ᶠ N : ℕ in atTop, Even N →
      0 < WangSieve.H N ∧
      0.02 * WangSieve.H N ≤ ((pool N \ (strip N ∪ tails N)).card : ℝ) := by
  obtain ⟨n, hn⟩ := hlower 0.01 (by norm_num)
  filter_upwards [eventually_ge_atTop n, hupper, tails_bound WangSieve.sing hs,
    eventually_gt_atTop 1] with N hlow hup ht hN he
  have hreal : (1 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < WangSieve.H N :=
    div_pos (mul_pos (by linarith only [hs N]) (zero_lt_one.trans hreal))
      (pow_pos (Real.log_pos hreal) 2)
  have hcount := hn N hlow he
  change (2516771 / 1000000 - 0.01) * L2c07.theta N ≤ _ at hcount
  rw [← L2c07.scale_eq, L2c07.good_eq] at hcount
  refine ⟨hpos, many_survive ?_ ?_ ht⟩
  · refine le_trans ?_ hcount
    exact mul_le_mul_of_nonneg_right (by norm_num) hpos.le
  · exact (div_le_iff₀ hpos).mp ((hup he).trans logPrice.le)

theorem finish
    (hs : ∀ N, 1 / 2 ≤ WangSieve.sing N)
    (hlower : CubicStudy.CountBound)
    (hupper : ∀ᶠ N : ℕ in atTop, Even N →
      ((GThree.sources cut N).card : ℝ) / WangSieve.H N ≤
        6.6338 * Real.log ((1 - cut.a) / cut.a) + 0.01) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ p < N ∧
        ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
          ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧
            N = p + r * q ∧ r^100000000000000 < q^69719243072854) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((density hs hlower hupper).and (eventually_gt_atTop 1))
  refine ⟨T, ?_⟩
  intro N he hN
  obtain ⟨h, hbig⟩ := hT N hN
  obtain ⟨hpos, hmass⟩ := h he
  have hcard : 0 < (pool N \ (strip N ∪ tails N)).card :=
    Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hmass)
  obtain ⟨p, hp⟩ := card_pos.mp hcard
  obtain ⟨hpr, hlt, hrepr⟩ :=
    recover hp small_mem (fun _ => square_mem hbig)
  refine ⟨p, hpr, hlt, ?_⟩
  rcases hrepr with hq | ⟨r, q, hr, hq, hlt, heq, hm, hsmall⟩
  · exact Or.inl hq
  · exact Or.inr ⟨r, q, hr, hq, hlt, heq, strictPower hbig hr hq hm hsmall⟩

end ExactChen
end

theorem Conjectures.CenterManuscripts.ChenJournalExactBound : (by
  classical
  exact (∀ q : ℕ, ∀ [NeZero q], ∀ (χ : DirichletCharacter ℂ q) (s : ℂ), 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) → ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → ∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p+q) ∨ ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p+r*q ∧ r^100000000000000 < q^69719243072854)) := by
  intro _
  refine ExactChen.finish WangSieve.sing_half ?_
    (GThree.result GThree.complete ExactChen.cut (by norm_num))
  apply L2c07.lower_bound
  apply EXBrick.SW613.brick_ready
  apply EXBrick.SW613.High.ready
  apply EXBrick.SW613.Star.feasible
  exact EXBrick.SW613.Star.finish
    (fun {_} h₁ h₂ => EXBrick.SW613.Cones.windows3 h₁ h₂)
    (fun {_} h₁ h₂ => EXBrick.SW613.Cones.windows5 h₁ h₂)
    (fun {_} h₁ h₂ => EXBrick.SW613.Cones.windows7 h₁ h₂)
