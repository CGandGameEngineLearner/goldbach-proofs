import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U20
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.ThreeUnits

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.MazurThirteenRationalLocus.UnitWitness.
-/
namespace X13
open NumberField

section
variable {R : Type*} [CommRing R] {x j d : R}

private theorem lift_seven (h2 : (2 : R) = 0) (hd : d^2 = 0) (a : R) :
    (1 + d*a)^7 = 1 + d*a := by
  have h : (1 + d*a)^2 = 1 := by
    linear_combination a^2*hd + d*a*h2
  rw [show 7 = 2*3+1 by decide, pow_succ, pow_mul, h, one_pow, one_mul]

private theorem lift_values (h2 : (2 : R) = 0) (hc : x^3 + x^2 + 1 = 0)
    (hd : (1+j)^2 = 0) :
    j^7 = 1 + (1+j)*1 ∧
    (1-j*x)^7 = 1 + (1+j)*(x^2+1) ∧
    (x+1+j)^7 = 1 + (1+j)*(x^2+x) := by
  have h7 : x^7 = 1 := cubic_aux h2 hc
  have h7' : (x+1)^7 = 1 := by
    have h : x^2*(x+1) = 1 := by linear_combination hc - h2
    have he := congrArg (fun y : R => y^7) h
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, h7, one_pow, one_mul, one_pow] at he
    exact he
  refine ⟨?_,?_,?_⟩
  · have h : 1 + (1+j)*1 = j := by linear_combination h2
    exact (congrArg (fun y => y^7) h.symm).trans (lift_seven h2 hd 1)
  · have h : 1-j*x = (x+1)*(1+(1+j)*(x^2+1)) := by
      linear_combination -(1+j)*hc - (1+j)*x*h2
    rw [h, mul_pow, h7', one_mul, lift_seven h2 hd]
  · have h : x+1+j = x*(1+(1+j)*(x^2+x)) := by
      linear_combination -(1+j)*hc + (1+j)*h2
    rw [h, mul_pow, h7, one_mul, lift_seven h2 hd]
end

theorem residue_lifts {K : Type*} [Field K] [NumberField K] {θ i : 𝓞 K}
    (hi : i^2 = -1) (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0) (n : ℕ) :
    ∃ e : (𝓞 K)ˣ, cell2 (e : 𝓞 K)^7 = 1 + cell2 (1+i)*cell2 (θ^n) := by
  let x := cell2 θ
  let j := cell2 i
  have h2 := two_zero K
  have hc : x^3+x^2+1=0 := cubic_map cell2 h2 ht
  have hj : j^2 = -1 := by rw [show j = cell2 i from rfl, ← map_pow, hi, map_neg, map_one]
  have hd : (1+j)^2 = 0 := by linear_combination hj + j*h2
  let P : Dual K → Prop := fun a =>
    ∃ e : (𝓞 K)ˣ, cell2 (e : 𝓞 K)^7 = 1 + (1+j)*a
  have hadd {a b : Dual K} (ha : P a) (hb : P b) : P (a+b) := by
    obtain ⟨e,he⟩ := ha
    obtain ⟨f,hf⟩ := hb
    refine ⟨e*f,?_⟩
    rw [Units.val_mul, map_mul, mul_pow, he, hf]
    linear_combination a*b*hd
  obtain ⟨hi',hb',hc'⟩ := three_units hi ht
  obtain ⟨h7,h7b,h7c⟩ := lift_values h2 hc hd
  have hp : P 1 := ⟨hi'.unit, by rw [hi'.unit_spec]; exact h7⟩
  have hq : P (x^2+1) := by
    refine ⟨hb'.unit,?_⟩
    rw [hb'.unit_spec, map_sub, map_one, map_mul]
    exact h7b
  have hr : P (x^2+x) := by
    refine ⟨hc'.unit,?_⟩
    rw [hc'.unit_spec, map_add, map_add, map_one]
    exact h7c
  have hs : P (x^2) := by
    rw [show x^2 = x^2+1+1 by linear_combination -h2]
    exact hadd hq hp
  have h1 : P x := by
    rw [show x = x^2+x+x^2 by linear_combination -x^2*h2]
    exact hadd hr hs
  rw [map_add, map_one, map_pow]
  change P (x^n)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [pow_zero]; exact hp
    | 1 => rw [pow_one]; exact h1
    | 2 => exact hs
    | m+3 =>
      have h3 : x^3 = x^2+1 := by linear_combination hc - (x^2+1)*h2
      rw [pow_add, h3, mul_add, mul_one, ← pow_add]
      exact hadd (ih (m+2) (by omega)) (ih m (by omega))

end X13
