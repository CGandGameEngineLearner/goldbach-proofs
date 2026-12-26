import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Ring

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Geo.Algebra.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Extract a monic factor representing the open part of a separable family. -/
noncomputable section
namespace OGP.Geo
open Polynomial
abbrev Poly := Polynomial ℤ[X]
abbrev K := FractionRing ℤ[X]
abbrev inc := algebraMap ℤ[X] K
theorem incl : Function.Injective inc := IsFractionRing.injective _ _

def Regular (P : Poly) := (P.map inc).Separable
def Bez (P Q : Poly) (R : ℤ[X]) := ∃ L H : Poly, L*P+H*Q=C R

theorem Bez.scale {P Q : Poly} {R : ℤ[X]} (h : Bez P Q R) {D : ℤ[X]} (d : R ∣ D) :
    Bez P Q D := by
  rcases h with ⟨L,H,e⟩
  obtain ⟨T,rfl⟩ := d
  refine ⟨C T * L,C T * H,?_⟩
  rw [mul_assoc,mul_assoc,← mul_add,e,← C_mul,mul_comm T]

theorem normalize_aux (f : K[X]) :
    ∃ (A : Poly) (s : ℤ[X]), s ≠ 0 ∧ A.map inc = C (inc s)*f := by
  obtain ⟨s,a,e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ[X]) f
  refine ⟨_,s,mem_nonZeroDivisors_iff_ne_zero.mp a,e.trans ?_⟩
  ext n
  rw [Polynomial.coeff_smul,coeff_C_mul,Algebra.smul_def]

theorem coprime_bez (P Q : Poly) (h : IsCoprime (P.map inc) (Q.map inc)) :
    ∃ R, R ≠ 0 ∧ Bez P Q R := by
  obtain ⟨l,r,e⟩ := h
  obtain ⟨L,s,hs,a⟩ := normalize_aux l
  obtain ⟨H,t,ht,b⟩ := normalize_aux r
  refine ⟨s*t,mul_ne_zero hs ht,C t*L,C s*H,?_⟩
  apply Polynomial.map_injective inc incl
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C,a,b,map_mul]
  rw [show C (inc t) * (C (inc s) * l) * P.map inc +
      C (inc s) * (C (inc t) * r) * Q.map inc =
      C (inc s)*C (inc t)*(l*P.map inc + r*Q.map inc) by ring,e,mul_one]

theorem Regular.bez {P : Poly} (h : Regular P) :
    ∃ R, R ≠ 0 ∧ Bez P (derivative P) R := by
  apply coprime_bez
  rw [← derivative_map]
  exact h

theorem extract_aux {k : Type} [Field k] [DecidableEq k] (f g : k[X]) (m : f.Monic)
    (s : f.Separable) :
    ∃ d q : k[X], d.Monic ∧ q.Monic ∧ f = d*q ∧ d ∣ g ∧
      IsCoprime q g ∧ q.Separable := by
  let d := gcd f g
  have n : d ≠ 0 := fun h => m.ne_zero ((gcd_eq_zero_iff _ _).mp h).1
  have u : d.Monic := by
    have a := monic_normalize n
    rwa [show normalize d = d from normalize_gcd _ _] at a
  have e : f = d * (f/d) := (EuclideanDomain.mul_div_cancel' n (gcd_dvd_left f g)).symm
  have a : g = d * (g/d) := (EuclideanDomain.mul_div_cancel' n (gcd_dvd_right f g)).symm
  have b : (d * (f/d)).Separable := e ▸ s
  refine ⟨d,f/d,u,u.of_mul_monic_left (e ▸ m),e,gcd_dvd_right f g,?_,
    s.of_dvd (dvd_of_mul_left_eq _ e.symm)⟩
  have c : IsCoprime (f/d) (g/d) := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero n
  exact a.symm ▸ b.isCoprime.symm.mul_right c

theorem monic_lift {P : Poly} (m : P.Monic) {g : K[X]} (a : g ∣ P.map inc) (b : g.Monic) :
    ∃ Q : Poly, Q.map inc = g := by
  obtain ⟨Q,h⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K m a
  rw [b.leadingCoeff,C_1,mul_one] at h
  exact ⟨_,h⟩

theorem extract (P B : Poly) (m : P.Monic) (s : Regular P) :
    ∃ Q : Poly, Q.Monic ∧ Regular Q ∧ (∃ D : Poly, P = D*Q ∧ D ∣ B) ∧
      ∃ R, R ≠ 0 ∧ Bez Q B R := by
  classical
  obtain ⟨d,q,u,v,e,h,a,b⟩ := extract_aux _ (B.map inc) (m.map inc) s
  obtain ⟨D,rfl⟩ := monic_lift m (dvd_of_mul_right_eq _ e.symm) u
  obtain ⟨Q,rfl⟩ := monic_lift m (dvd_of_mul_left_eq _ e.symm) v
  refine ⟨Q,monic_of_injective incl v,show (Q.map inc).Separable from b,⟨D,?_,?_⟩,
    coprime_bez Q B a⟩
  · apply Polynomial.map_injective inc incl
    rwa [Polynomial.map_mul]
  exact (map_dvd_map inc incl (monic_of_injective incl u)).mp h
end OGP.Geo
