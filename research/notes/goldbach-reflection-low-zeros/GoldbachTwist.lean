module

public import GoldbachCharacters
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The modulus-four twist projector

Twice the sum over the new block is written with the factor
1 - χ (1+2N). This avoids dividing by 2 in the coefficient ring.
-/
@[expose] public section
namespace GoldbachTwist
open Finset

section
variable (R : Type*) [CommRing R] [IsDomain R] {q : ℕ} [NeZero q]
    [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod q)ˣ)]

theorem delta_difference (c z : ZMod q) {b : ZMod q} (hb : IsUnit b) :
    (∑ χ : DirichletCharacter R q, (1-χ c) * χ z * χ (b⁻¹)) =
    (if b=z then (q.totient : R) else 0) -
    (if b=c*z then (q.totient : R) else 0) := by
  rw [← DirichletCharacter.sum_char_inv_mul_char_eq R hb z,
      ← DirichletCharacter.sum_char_inv_mul_char_eq R hb (c*z),
      ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro χ _
  rw [map_mul]
  ring
end

theorem four_zero (N : ℕ) : 4*(N : ZMod (4*N)) = 0 := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (4*N)

theorem square_zero (N : ℕ) (he : Even N) :
    2*(N : ZMod (4*N))*N = 0 := by
  obtain ⟨k,hk⟩ := he
  have hx : (N : ZMod (4*N)) = (k:ZMod (4*N))+k := by
    simpa only [Nat.cast_add] using congrArg (fun a : ℕ => (a : ZMod (4*N))) hk
  calc
    _ = 4*(N:ZMod (4*N))*k := by rw [hx]; ring
    _ = 0 := by rw [four_zero N, zero_mul]

/-- Finite pointwise version of the projector, for every even N > 0,
    odd m and invertible b. The coefficient in parentheses is the new
    block selector. The two outputs detect m+b = N and m+b = 3N mod 4N. -/
theorem twist_project (R : Type*) [CommRing R] [IsDomain R] (N m : ℕ)
    [NeZero (4*N)] [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod (4*N))ˣ)]
    (he : Even N) (ho : Odd m) {b : ZMod (4*N)} (hb : IsUnit b) :
    (∑ χ : DirichletCharacter R (4*N), (1-χ (1+2*N)) * χ (N-1) *
        (if m%4=1 then (1:R) else -1) * χ m * χ (b⁻¹)) =
    (if b=(N:ZMod (4*N))-m then ((4*N).totient : R) else 0) -
    (if b=3*(N:ZMod (4*N))-m then ((4*N).totient : R) else 0) := by
  let x : ZMod (4*N) := N
  let z := (x-1)*(m:ZMod (4*N))
  let c := 1+2*x
  have hf : 4*x=0 := four_zero N
  have hs : 2*x*x=0 := square_zero N he
  have aux :
      (∑ χ : DirichletCharacter R (4*N), (1-χ c) * χ (x-1) *
        (if m%4=1 then (1:R) else -1) * χ m * χ (b⁻¹)) =
      (if m%4=1 then (1:R) else -1) *
        ∑ χ : DirichletCharacter R (4*N), (1-χ c) * χ z * χ (b⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    dsimp only [z]
    rw [map_mul]
    ring
  rw [aux, delta_difference R c z hb]
  let r : ZMod (4*N) := ↑(m/4)
  obtain ⟨k,hk⟩ := ho
  by_cases hu : m%4 = 1
  · have hr : (m:ZMod (4*N)) = 4*r+1 := by
      have ht : m = 4*(m/4)+1 := by omega
      dsimp only [r]
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        congrArg (fun a : ℕ => (a : ZMod (4*N))) ht
    have hz : z = x-m := by
      dsimp only [z]
      rw [hr]
      linear_combination r * hf
    have hc : c*z = 3*x-m := by
      rw [hz,hr]
      dsimp only [c]
      linear_combination hs - (1+2*r) * hf
    rw [hc,hz,ite_eq_left hu,one_mul]
  · have hr : (m:ZMod (4*N)) = 4*r+3 := by
      have ht : m = 4*(m/4)+3 := by omega
      dsimp only [r]
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        congrArg (fun a : ℕ => (a : ZMod (4*N))) ht
    have hz : z = 3*x-m := by
      dsimp only [z]
      rw [hr]
      linear_combination r * hf
    have hc : c*z = x-m := by
      rw [hz,hr]
      dsimp only [c]
      linear_combination 3 * hs - (1+2*r) * hf
    rw [hc,hz,ite_eq_right hu,neg_one_mul,neg_sub]

end GoldbachTwist
#print axioms GoldbachTwist.delta_difference
#print axioms GoldbachTwist.four_zero
#print axioms GoldbachTwist.square_zero
#print axioms GoldbachTwist.twist_project
