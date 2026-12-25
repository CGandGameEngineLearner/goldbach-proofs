import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U19
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.EvenIdeal

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.MazurThirteenRationalLocus.PrimeTwo.
-/
namespace X13
open NumberField Polynomial
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {θ i : 𝓞 K}

abbrev J (i : 𝓞 K) : Ideal (𝓞 K) := Ideal.span {1+i}

theorem J_square (hi : i^2 = -1) : J i ^ 2 = Ideal.span {(2 : 𝓞 K)} := by
  rw [J, Ideal.span_singleton_pow, show (1+i)^2 = 2*i by linear_combination hi]
  rw [← Ideal.span_singleton_mul_span_singleton]
  have h : IsUnit i := isUnit_iff_exists_inv.mpr ⟨-i, by linear_combination -hi⟩
  rw [Ideal.span_singleton_eq_top.mpr h, Ideal.mul_top]

theorem J_norm (hd : Module.finrank ℚ K = 6) (hi : i^2 = -1) : Ideal.absNorm (J i) = 8 := by
  have h := congrArg Ideal.absNorm (J_square hi)
  rw [map_pow, show (2:𝓞 K) = ((2:ℕ) : 𝓞 K) by norm_num,
    Ideal.absNorm_span_natCast, RingOfIntegers.rank K, hd] at h
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) (h.trans (by decide : 2^6 = 8^2))

theorem two_mem_J (hi : i^2 = -1) : (2 : 𝓞 K) ∈ J i := by
  rw [← Ideal.span_singleton_le_iff_mem, ← J_square hi]
  exact Ideal.pow_le_self (by decide : 2 ≠ 0)

theorem cubic_aux {R : Type*} [CommRing R] {x : R} (h2 : (2:R) = 0)
    (hc : x^3+x^2+1 = 0) : x^7 = 1 := by
  linear_combination (x^4-x^3+x^2-2*x+3)*hc + (-2*x^2+x-2)*h2

theorem cubic_order {R : Type*} [CommRing R] [Nontrivial R] {x : R} (h2 : (2:R) = 0)
    (hc : x^3+x^2+1 = 0) : orderOf x = 7 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply orderOf_eq_prime (cubic_aux h2 hc)
  intro he
  rw [he] at hc
  apply one_ne_zero (α := R)
  linear_combination hc - h2

theorem cubic_map {R : Type*} [CommRing R] (f : 𝓞 K →+* R) (h2 : (2:R) = 0)
    (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0) : (f θ)^3+(f θ)^2+1=0 := by
  have h := congrArg f ht
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one, map_sub, map_zero] at h
  linear_combination h + (f θ + 1 - f i*f θ*(f θ + 1))*h2

theorem J_max (hd : Module.finrank ℚ K = 6) (hi : i^2 = -1)
    (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0) : (J i).IsMaximal := by
  have hn := J_norm hd hi
  have hn1 : J i ≠ ⊤ := by rw [ne_eq, ← Ideal.absNorm_eq_one_iff, hn]; decide
  obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal (J i) hn1
  have hp8 := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [hn] at hp8
  haveI : Finite (𝓞 K ⧸ P) :=
    (Ideal.absNorm_ne_zero_iff P).mp (ne_zero_of_dvd_ne_zero (by decide) hp8)
  letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  let f := Ideal.Quotient.mk P
  have h2 : (2 : 𝓞 K ⧸ P) = 0 := by
    simpa only [map_ofNat] using (show f 2 = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle (two_mem_J hi)))
  have hc := cubic_map f h2 ht
  have hx : f θ ≠ 0 := by
    intro hz
    rw [hz] at hc
    norm_num at hc
  have hv := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one (f θ) hx)
  rw [cubic_order h2 hc] at hv
  have hcard := Fintype.one_lt_card (α := 𝓞 K ⧸ P)
  have hlo : 8 ≤ Ideal.absNorm P := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
    omega
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr hle
  rw [hA, map_mul] at hn
  have hA1 : A = ⊤ := Ideal.absNorm_eq_one_iff.mp (by nlinarith)
  rw [hA, hA1, Ideal.mul_top]
  exact hp

theorem J_seven (hd : Module.finrank ℚ K = 6) (hi : i^2 = -1)
    (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0) (z : 𝓞 K) (hz : z ∉ J i) :
    z^7 - 1 ∈ J i := by
  haveI := J_max hd hi ht
  haveI : Finite (𝓞 K ⧸ J i) :=
    (Ideal.absNorm_ne_zero_iff _).mp (by rw [J_norm hd hi]; decide)
  letI : Field (𝓞 K ⧸ J i) := Ideal.Quotient.field _
  letI : Fintype (𝓞 K ⧸ J i) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 K ⧸ J i) = 8 := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, J_norm hd hi]
  have h := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk (J i) z)
    (fun h => hz (Ideal.Quotient.eq_zero_iff_mem.mp h))
  rw [hcard] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, sub_eq_zero]
  exact h

theorem form_not_mem (hm : minpoly ℚ (θ : K) = F)
    (hd : Module.finrank ℚ K = 6) (hi : i^2 = -1)
    (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0)
    {u : ℤ[X]} (hu : Form u) : aeval θ u ∉ J i := by
  haveI := J_max hd hi ht
  letI : Field (𝓞 K ⧸ J i) := Ideal.Quotient.field _
  let f := Ideal.Quotient.mk (J i)
  have h2 : (2 : 𝓞 K ⧸ J i) = 0 := by
    simpa only [map_ofNat] using (show f 2 = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (two_mem_J hi))
  have h0 : aeval θ LocalSquare.sextic = 0 := by
    simpa only [LocalSquare.sextic, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X]
      using sextic_eq hm
  intro h
  apply LocalSquare.two_cubic (x := f θ) h2 _ hu
  · rw [LocalSquare.map_eval]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  · rw [LocalSquare.map_eval,h0,map_zero]

end
end X13
