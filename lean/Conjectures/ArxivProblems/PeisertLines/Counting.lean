import Mathlib

section Energy

namespace PeisertLines

open Finset Polynomial
open scoped Classical

/-- Count ordered pairs of elements of `D` with equal `m`th powers, first by
their common value in `C`, then by their ratio among the `m`th roots of unity.
The ratio one accounts for the diagonal. -/
theorem class_energy {K : Type*} [Field K] (D C : Finset K) (m k : ℕ) (hm : 0 < m)
    (hn : ∀ t ∈ D, t ≠ 0) (hc : ∀ t ∈ D, t ^ m ∈ C)
    (hd : ∀ ξ : K, ξ ^ m = 1 → ξ ≠ 1 → (D.filter fun t => ξ * t ∈ D).card ≤ 2 * k) :
    D.card ^ 2 ≤ C.card * (D.card + (m - 1) * (2 * k)) := by
  let U := nthRootsFinset m (1 : K)
  let A (c : K) := (D.filter fun t => t ^ m = c).card
  let B (ξ : K) := (D.filter fun t => ξ * t ∈ D).card
  have hmass : D.card = ∑ c ∈ C, A c :=
    card_eq_sum_card_fiberwise (f := fun t => t ^ m) (s := D) (t := C) fun t ht => hc t ht
  have hratio (t : K) (ht : t ∈ D) :
      A (t ^ m) = (U.filter fun ξ => ξ * t ∈ D).card := by
    symm
    refine card_bij (fun ξ _ => ξ * t) ?_ ?_ ?_
    · intro ξ hξ
      obtain ⟨hξ, hξt⟩ := mem_filter.mp hξ
      refine mem_filter.mpr ⟨hξt, ?_⟩
      rw [mul_pow, (mem_nthRootsFinset hm _).mp hξ, one_mul]
    · exact fun _ _ _ _ h => mul_right_cancel₀ (hn t ht) h
    · intro z hz
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      have hzt := div_mul_cancel₀ z (hn t ht)
      refine ⟨z / t, mem_filter.mpr ⟨?_, by rwa [hzt]⟩, hzt⟩
      exact (mem_nthRootsFinset hm _).mpr (by rw [div_pow, he, div_self (pow_ne_zero _ (hn t ht))])
  have hpairs : ∑ c ∈ C, A c ^ 2 = ∑ ξ ∈ U, B ξ := by
    calc
      _ = ∑ c ∈ C, ∑ t ∈ D with t ^ m = c, A c := by
        refine sum_congr rfl fun c _ => ?_
        rw [sq, sum_const, Nat.nsmul_eq_mul]
      _ = ∑ t ∈ D, A (t ^ m) := sum_fiberwise_of_maps_to' (g := fun t => t ^ m) hc A
      _ = ∑ t ∈ D, (U.filter fun ξ => ξ * t ∈ D).card := sum_congr rfl hratio
      _ = ∑ ξ ∈ U, B ξ := by
        simp only [B, card_filter]
        rw [sum_comm]
  have hone : 1 ∈ U := one_mem_nthRootsFinset hm
  have hU : U.card ≤ m := by
    rw [show U = _ from nthRootsFinset_def m (1 : K)]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have hoff := sum_le_card_nsmul (U.erase 1) B (2 * k) (by
    intro ξ hξ
    obtain ⟨hne, hroot⟩ := mem_erase.mp hξ
    exact hd ξ ((mem_nthRootsFinset hm _).mp hroot) hne)
  rw [Nat.nsmul_eq_mul, card_erase_of_mem hone] at hoff
  calc
    D.card ^ 2 = (∑ c ∈ C, A c) ^ 2 := congrArg (· ^ 2) hmass
    _ ≤ C.card * ∑ c ∈ C, A c ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ C.card * (D.card + (m - 1) * (2 * k)) := by
      rw [hpairs, ← add_sum_erase U B hone]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (card_filter_le D _)
        (hoff.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hU 1))))

end PeisertLines

end Energy

section EnergyGap

/-! A numerical gap from the pair count for cyclotomic directions. -/

namespace PeisertLines

/-- The pair count forces the gap `q + 1 + r - 2*r*m` to be at most `(r-2)*s`,
and the two bounds on the direction count give `s^2 ≤ q`. -/
theorem energy_gap (q Q s k r m : ℕ) (hQ : 2 ≤ Q) (hs : 2 ≤ s) (hqs : q = Q * s)
    (hr : 2 ≤ r) (hm : 0 < m) (hd : 2 * r * m ≤ q + 1)
    (hbound : Q ≤ s * k) (he : 1 + s * k ≤ Q + k)
    (hpair : (1 + s * k) ^ 2 ≤ r * (1 + s * k + (m - 1) * (2 * k)))
    (hgap : (r - 2) ^ 2 * q < (q + 1 + r - 2 * r * m) ^ 2) : False := by
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega, mul_zero] at hbound
    omega
  have aux (n : ℕ) (hn : 1 ≤ n) : n + k ≤ 1 + n * k := by
    nlinarith only [hn, hk]
  have hsQ : s ≤ Q := Nat.le_of_add_le_add_right ((aux s (by omega)).trans he)
  have hs2 : s ^ 2 ≤ q := by
    rw [sq, hqs]
    exact Nat.mul_le_mul_right s hsQ
  have hqk : q * k ≤ (s * k) ^ 2 := by
    rw [hqs, mul_assoc, sq]
    exact Nat.mul_le_mul_right _ hbound
  -- Use additive witnesses to expand the pair count without truncated subtraction.
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m from hm)
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le (show 2 * r * m ≤ q + 1 + r by omega)
  rw [hD, Nat.add_sub_cancel_left, hu, Nat.add_sub_cancel_left] at hgap
  rw [hv, Nat.add_sub_cancel_left] at hpair
  rw [hv] at hD
  have hscale : D * k ≤ u * s * k := by
    have hDk := congrArg (· * k) hD
    have husk := congrArg (· * s * k) hu
    have hrk := aux r (by omega)
    nlinarith only [hpair, hqk, hrk, hDk, husk]
  have hlim : D ≤ u * s := Nat.le_of_mul_le_mul_right hscale hk
  apply hgap.not_ge
  calc
    D ^ 2 ≤ (u * s) ^ 2 := Nat.pow_le_pow_left hlim _
    _ = u ^ 2 * s ^ 2 := mul_pow _ _ _
    _ ≤ u ^ 2 * q := Nat.mul_le_mul_left _ hs2

end PeisertLines

end EnergyGap
