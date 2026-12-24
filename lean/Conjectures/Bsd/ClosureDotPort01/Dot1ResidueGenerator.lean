import Mathlib

namespace Dot1Sha.LocalQuotient
open Polynomial

variable {O : Type*} [CommRing O]

theorem residue_generator (p : ℕ) [Fact p.Prime]
    (P : Ideal O) [P.IsMaximal] [Finite (O ⧸ P)] (hp : (p : O) ∈ P) :
    ∃ b : O, ∃ F : Polynomial ℤ, F.Monic ∧ aeval b F ∈ P ∧
      aeval b F.derivative ∉ P ∧
      ∀ z : O, ∃ G : Polynomial ℤ, z - aeval b G ∈ P := by
  classical
  let k := O ⧸ P
  letI : Field k := Ideal.Quotient.field P
  letI : Finite k := ‹Finite (O ⧸ P)›
  let q := Ideal.Quotient.mkₐ ℤ P
  have hp0 : (p : k) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  letI : CharP k p := (CharP.charP_iff_prime_eq_zero (R := k) (Fact.out : p.Prime)).mpr hp0
  letI : Algebra (ZMod p) k := (ZMod.castHom (dvd_refl p) k).toAlgebra
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element_of_finite_top (ZMod p) k
  obtain ⟨b, hb⟩ := Ideal.Quotient.mkₐ_surjective ℤ P β
  have hi : IsIntegral (ZMod p) β := IsIntegral.of_finite _ _
  have hadj : Algebra.adjoin (ZMod p) ({β} : Set k) = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element hi.isAlgebraic hβ
  let ϕ := Int.castRingHom (ZMod p)
  have heval (G : Polynomial ℤ) (z : O) :
      q (aeval z G) = aeval (q z) (G.map ϕ) := by
    exact Polynomial.map_aeval_eq_aeval_map (RingHom.ext_int _ _) G z
  let f := minpoly (ZMod p) β
  have hfm : f.Monic := minpoly.monic hi
  have hfa : aeval β f = 0 := minpoly.aeval _ _
  have hfs : f.Separable := PerfectField.separable_of_irreducible (minpoly.irreducible hi)
  have hfd := hfs.aeval_derivative_ne_zero hfa
  obtain ⟨F, hFmap, _, hFm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := ϕ) ZMod.intCast_surjective f) hfm
  refine ⟨b, F, hFm, ?_, ?_, ?_⟩
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (aeval b F) = 0
    rw [heval, hb, hFmap, hfa]
  · intro h
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr h
    change q (aeval b F.derivative) = 0 at hz
    rw [heval, hb, ← Polynomial.derivative_map, hFmap] at hz
    exact hfd hz
  · intro z
    have hz : q z ∈ Algebra.adjoin (ZMod p) ({β} : Set k) := by simp [hadj]
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨g, hg⟩ := hz
    obtain ⟨G, hG⟩ := Polynomial.map_surjective ϕ ZMod.intCast_surjective g
    refine ⟨G, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change q (z - aeval b G) = 0
    change aeval β g = q z at hg
    rw [map_sub,heval,hb,hG]
    exact sub_eq_zero.mpr hg.symm

end Dot1Sha.LocalQuotient
