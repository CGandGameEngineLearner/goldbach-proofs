import Conjectures.CenterManuscripts.GoelRationalQuotients.G21Approx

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
open IsDedekindDomain
abbrev PrimeQ := HeightOneSpectrum (𝓞 ℚ)
def GoodDen (s : List ℕ) (x : ℚ) : Prop := ∀ p ∈ x.den.primeFactors, p ∈ s

variable {x : ℚ} {v : PrimeQ} {s : List ℕ}

theorem abs_nat_eq {m : ℕ} (hm : ¬ v.p ∣ m) :
    (Place.finite v).abs (m:ℚ) = 1 :=
  (Place.abs_finite_eq_one_iff v).mpr (v.valuation_natCast_eq_one_iff.mpr hm)

theorem abs_num_eq (v : PrimeQ) (z : ℤ) :
    (Place.finite v).abs (z:ℚ) = (Place.finite v).abs (z.natAbs:ℚ) := by
  rw [Nat.cast_natAbs,Int.cast_abs]
  rcases le_total 0 (z : ℚ) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, AbsoluteValue.map_neg]

theorem finite_value (v : PrimeQ) (x : ℚ) :
    (Place.finite v).abs x =
    (Place.finite v).abs (x.num.natAbs:ℚ) / (Place.finite v).abs (x.den:ℚ) := by
  conv => lhs; rw [← Rat.num_div_den x]
  rw [map_div₀, abs_num_eq]

theorem GoodDen.off (h : GoodDen s x) (hv : v.p ∉ s) : (Place.finite v).abs x ≤ 1 := by
  have hd : ¬ v.p ∣ x.den := fun he ↦ hv
    (h _ (Nat.mem_primeFactors.mpr ⟨v.prime_p,he,x.den_pos.ne'⟩))
  rw [finite_value, abs_nat_eq hd, div_one]
  exact Place.abs_finite_le_one_of_isIntegral v (isIntegral_natCast _)

theorem finite_lower (h : v.p ∣ x.den) : (v.p:ℝ) ≤ (Place.finite v).abs x := by
  have nu : ¬v.p ∣ x.num.natAbs :=
    v.prime_p.coprime_iff_not_dvd.mp (x.reduced.symm.of_dvd_left h)
  have pos : 0 < (v.p : ℝ) := by exact_mod_cast v.prime_p.pos
  have den : (Place.finite v).abs (x.den:ℚ) ≤ (v.p:ℝ)⁻¹ := by
    obtain ⟨d,hd⟩ := h
    rw [hd,Nat.cast_mul,map_mul,Place.abs_finite_p]
    exact mul_le_of_le_one_right (by positivity)
      (Place.abs_finite_le_one_of_isIntegral v (isIntegral_natCast _))
  rw [finite_value, abs_nat_eq nu, le_div_iff₀ ((Place.finite v).abs.pos
    (by exact_mod_cast x.den_pos.ne'))]
  exact (mul_le_mul_of_nonneg_left den pos.le).trans_eq (mul_inv_cancel₀ pos.ne')

theorem bad_place (h : ¬ GoodDen s x) :
    ∃ v : PrimeQ, v.p ∉ s ∧ 2 ≤ (Place.finite v).abs x := by
  unfold GoodDen at h
  push Not at h
  obtain ⟨p, hp, hs⟩ := h
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨v, hv⟩ := exists_prime_above ℚ p
  exact ⟨v, by simpa only [hv] using hs,
    (show (2:ℝ) ≤ v.p by exact_mod_cast v.prime_p.two_le).trans (finite_lower (hv.symm ▸ dvd))⟩

theorem goodDen_iff : GoodDen s x ↔ ∀ v : PrimeQ, v.p ∉ s → (Place.finite v).abs x ≤ 1 := by
  refine ⟨fun h _ ↦ h.off,fun h ↦ ?_⟩
  by_contra hn
  obtain ⟨v,hv,hx⟩ := bad_place hn
  exact (by norm_num : ¬ (2:ℝ) ≤ 1) (hx.trans (h v hv))
end SparseRat
