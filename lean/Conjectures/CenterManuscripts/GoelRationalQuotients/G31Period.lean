import Conjectures.CenterManuscripts.GoelRationalQuotients.G30Modular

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
variable {B n : ℕ} {s : List ℕ} {a b : ℚ}

theorem cross_div {p q u v z : ℚ} {m n : ℕ} (hq : q ≠ 0) (hv : v ≠ 0)
    (e : p^m * q^n - p^n * q^m = v*z) :
    u/v * ((p/q)^m - (p/q)^n) = u*z / (q^m * q^n) := by
  rw [div_pow, div_pow]
  field_simp
  linear_combination u * e

theorem good_step (ha : a.den ≤ B) (hb : GoodDen s b) (hn : B ≤ n) :
    GoodDen s (a * b^(n+B.factorial) - a * b^n) := by
  obtain ⟨z,hz⟩ := cross_dvd b.num (b.den:ℤ) a.den_pos ha hn
  have e : (b.num:ℚ)^(n+B.factorial) * (b.den:ℚ)^n -
      (b.num:ℚ)^n * (b.den:ℚ)^(n+B.factorial) = (a.den:ℚ)*(z:ℚ) := by exact_mod_cast hz
  have eq := cross_div (u := (a.num:ℚ))
    (by exact_mod_cast b.den_pos.ne') (by exact_mod_cast a.den_pos.ne') e
  rw [Rat.num_div_den, Rat.num_div_den,mul_sub] at eq
  rw [eq,goodDen_iff]
  intro v hv
  have hu : ¬ v.p ∣ b.den := fun h ↦ hv
    (hb _ (Nat.mem_primeFactors.mpr ⟨v.prime_p,h,b.den_pos.ne'⟩))
  rw [map_div₀, map_mul (Place.finite v).abs ((b.den:ℚ)^(n+B.factorial)),
    map_pow, map_pow, abs_nat_eq hu, one_pow, one_pow, one_mul,div_one]
  exact ((good_int s a.num).mul (good_int s z)).off hv

theorem stable_difference {ι : Type} [Fintype ι] {c d : ι → ℚ}
    (ha : ∀ i, (c i).den ≤ B) (hb : ∀ i, c i ≠ 0 → GoodDen s (d i)) (hn : B ≤ n) :
    GoodDen s (∑ i, c i * d i ^ n) ↔ GoodDen s (∑ i, c i * d i ^ (n+B.factorial)) := by
  have ht : GoodDen s ((∑ i, c i * d i ^ (n+B.factorial)) - (∑ i, c i * d i ^ n)) := by
    rw [← sum_sub_distrib]
    apply good_sum
    intro i _
    by_cases he : c i = 0
    · simpa [he] using good_int s 0
    exact good_step (ha i) (hb i he) hn
  exact ⟨fun h ↦ by simpa using ht.add h, fun h ↦ by simpa using ht.neg.add h⟩
end SparseRat
