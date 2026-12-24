import Conjectures.CenterManuscripts.GoelRationalQuotients.G22Finite

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat
open Real
variable {x : ℚ} {B : ℕ} {s : List ℕ} {w : Place ℚ} {S : Finset (Place ℚ)}

def SmallPrimes (B : ℕ) (S : Finset (Place ℚ)) : Prop :=
  (∀ w ∉ S, ∃ v : PrimeQ, w = Place.finite v ∧ B < v.p) ∧
  truncatedCount {v | Place.finite v ∈ S} ≤ 2 * (B.factorial:ℝ)

theorem exists_smallPrimes (B : ℕ) : ∃ S, SmallPrimes B S := by
  let b : Unit → ℚ := fun _ ↦ B.factorial
  have hn (i) : b i ≠ 0 := by unfold b; exact_mod_cast (Nat.factorial_pos B).ne'
  obtain ⟨S,hi,hu,hc⟩ := PowerSum.exists_places hn
  refine ⟨S,fun w hw ↦ ?_,hc.trans ?_⟩
  · cases w with
    | infinite z => exact (hw (hi z)).elim
    | finite v =>
      have hd := (Place.abs_finite_eq_one_iff v).mp (hu (Place.finite v) hw ())
      exact ⟨v,rfl,lt_of_not_ge (fun h ↦ v.valuation_natCast_eq_one_iff.mp hd
        (v.prime_p.dvd_factorial.mpr h))⟩
  · simp only [b, Fintype.sum_unique, absLogHeight₁_natCast]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) (by positivity)

theorem SmallPrimes.unit (h : SmallPrimes B S) (hw : w ∉ S) (hx : Box B x)
    (hn : x ≠ 0) : w.abs x = 1 := by
  obtain ⟨v,rfl,hv⟩ := h.1 w hw
  have h1 : ¬ v.p ∣ x.num.natAbs :=
    Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hn)) (hx.1.trans_lt hv)
  have h2 : ¬ v.p ∣ x.den := Nat.not_dvd_of_pos_of_lt x.den_pos (hx.2.trans_lt hv)
  rw [finite_value,abs_nat_eq h1,abs_nat_eq h2,div_one]

theorem SmallPrimes.integral (h : SmallPrimes B S) (hw : w ∉ S)
    (hs : ∀ p ∈ s, p ≤ B) (hx : GoodDen s x) : w.abs x ≤ 1 := by
  obtain ⟨v,rfl,hv⟩ := h.1 w hw
  exact hx.off (fun h' ↦ hv.not_ge (hs _ h'))

theorem SmallPrimes.infinity (h : SmallPrimes B S) (v : InfinitePlace ℚ) :
    Place.infinite v ∈ S := by
  by_contra hv
  obtain ⟨_,he,_⟩ := h.1 _ hv
  cases he

theorem SmallPrimes.log_bound (h : SmallPrimes B S) (x : ℚ) :
    log |(x:ℝ)| ≤ PowerSum.proximityOn S x := by
  let i : InfinitePlace ℚ := Classical.arbitrary _
  have hx := i.map_ratCast x
  rw [Rat.cast_id] at hx
  have hl := PowerSum.log_le_finrank_mul_proximityOn (h.infinity i) x
  rw [← Rat.norm_cast_real, Real.norm_eq_abs] at hx
  simpa [hx] using hl
end SparseRat
