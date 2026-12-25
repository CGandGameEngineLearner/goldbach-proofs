import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U21

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.MazurThirteenRationalLocus.ModTwo.
-/
namespace X13
open NumberField Polynomial
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {θ i : 𝓞 K}

abbrev Dual (K : Type*) [Field K] [NumberField K] :=
  𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}
abbrev cell2 : 𝓞 K →+* Dual K := Ideal.Quotient.mk (Ideal.span {(2 : 𝓞 K)})

theorem two_zero (K : Type*) [Field K] [NumberField K] : (2 : Dual K) = 0 := by
  simpa only [map_ofNat] using (show cell2 (2:𝓞 K) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))

theorem red2_fourteen (hd : Module.finrank ℚ K = 6) (hi : i^2 = -1)
    (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0) (z : 𝓞 K) (hz : z ∉ J i) :
    cell2 z ^ 14 = 1 := by
  have hn := J_seven hd hi ht z hz
  have hp : z^7+1 ∈ J i := by
    rw [show z^7+1 = z^7-1+2 by ring]
    exact (J i).add_mem hn (two_mem_J hi)
  have h := Ideal.mul_mem_mul hn hp
  rw [← pow_two, J_square hi, show (z^7-1)*(z^7+1) = z^14-1 by ring] at h
  have hh := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rwa [map_sub, map_pow, map_one, sub_eq_zero] at hh

theorem unit_fourteen (hd : Module.finrank ℚ K = 6) (hi : i^2 = -1)
    (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0) (e : (𝓞 K)ˣ) :
    cell2 (e : 𝓞 K) ^ 14 = 1 := by
  apply red2_fourteen hd hi ht
  intro he
  have htop := Ideal.eq_top_of_isUnit_mem _ he e.isUnit
  exact (J_max hd hi ht).ne_top htop

theorem red2_form (hm : minpoly ℚ (θ : K) = F) (hd : Module.finrank ℚ K = 6)
    (hi : i^2 = -1) (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0)
    {u : ℤ[X]} (hu : Form u) {e : (𝓞 K)ˣ} {z : 𝓞 K}
    (he : aeval θ u = (e : 𝓞 K)*z^2) : cell2 (e : 𝓞 K)^7 = 1 := by
  have ht2 := two_zero K
  have hne : Ideal.span {(2:𝓞 K)} ≠ ⊤ := by
    intro h
    have hle : Ideal.span {(2 : 𝓞 K)} ≤ J i := by rw [Ideal.span_singleton_le_iff_mem]; exact two_mem_J hi
    rw [h] at hle
    exact (J_max hd hi ht).ne_top (top_unique hle)
  letI : Nontrivial (Dual K) := Ideal.Quotient.nontrivial_iff.mpr hne
  letI : CharP (Dual K) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using ht2)
  have hx := cubic_aux ht2 (cubic_map cell2 ht2 ht)
  let fr := iterateFrobenius (Dual K) 2 3
  have hfr : fr (cell2 θ) = cell2 θ := by
    rw [iterateFrobenius_def, show 2^3 = 7+1 by decide, pow_succ, hx, one_mul]
  have hg : cell2 (aeval θ u)^8 = cell2 (aeval θ u) := by
    change fr (cell2 (aeval θ u)) = cell2 (aeval θ u)
    rw [← LocalSquare.map_eval, ← LocalSquare.map_eval, hfr]
  have hz : z ∉ J i := by
    intro h
    apply form_not_mem hm hd hi ht hu
    rw [he, pow_two]
    exact (J i).mul_mem_left _ ((J i).mul_mem_left _ h)
  have hz' := red2_fourteen hd hi ht z hz
  have hzu : IsUnit (cell2 z ^ 2) :=
    isUnit_iff_exists_inv.mpr ⟨cell2 z^12, by rw [← pow_add]; exact hz'⟩
  have hcu : IsUnit (cell2 (aeval θ u)) := by
    rw [he, map_mul, map_pow]
    exact (e.isUnit.map cell2).mul hzu
  have h7 : cell2 (aeval θ u)^7 = 1 := by
    apply hcu.mul_right_cancel
    rw [← pow_succ, one_mul]
    exact hg
  rw [he, map_mul, map_pow, mul_pow, ← pow_mul] at h7
  rw [show 2*7 = 14 by decide, hz', mul_one] at h7
  exact h7

theorem red2_cancel (hi : i^2 = -1) {a b : 𝓞 K}
    (h : cell2 (1+i) * cell2 a = cell2 (1+i) * cell2 b) :
    Ideal.Quotient.mk (J i) a = Ideal.Quotient.mk (J i) b := by
  rw [← map_mul, ← map_mul] at h
  have he := Ideal.Quotient.eq.mp h
  rw [← mul_sub, ← J_square hi, J, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at he
  have hne : (1+i) ≠ 0 := by
    intro h0
    have h1 : i = -1 := by linear_combination h0
    rw [h1] at hi
    norm_num at hi
  obtain ⟨x,hx⟩ := he
  rw [Ideal.Quotient.eq, J, Ideal.mem_span_singleton]
  exact ⟨x,mul_left_cancel₀ hne (hx.trans (by ring))⟩

end
end X13
