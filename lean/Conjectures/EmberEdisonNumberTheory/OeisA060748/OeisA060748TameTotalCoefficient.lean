import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748TameCharacter

/-! Tame local descent expressed in terms of the first and total coefficients. -/

namespace OEIS.A060748

open IsLocalRing

variable {R F : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [HenselianLocalRing R]
  [Field F] [Algebra R F] [IsFractionRing R F]

private theorem modThree_difference (e r : Fin 3) :
    (r.val + (e - r).val) % 3 = e.val ∧
      (r.val + (e - r).val = e.val ∨ r.val + (e - r).val = e.val + 3) := by
  revert e r
  decide

/-- At a tame prime, writing the total coefficient as `π^e * M` with
`e = 1` or `e = 2` gives the character equation for the coefficient
`π^r * B`, including when the other coefficient has negative valuation. -/
theorem tame_cubic_total_iff_character {π : R}
    (hπ : π ≠ 0) (hgen : maximalIdeal R = Ideal.span ({π} : Set R))
    (hthree : (3 : ResidueField R) ≠ 0)
    (χ : Rˣ →* Multiplicative (ZMod 3))
    (hχ : ∀ a b : Rˣ,
      (∃ t : ResidueField R, residue R (a : R) * t ^ 3 = residue R (b : R)) ↔ χ a = χ b)
    (e r : Fin 3) (he : e ≠ 0) (B M : Rˣ) :
    let p := algebraMap R F π
    let b := p ^ r.val * algebraMap R F (B : R)
    let m := p ^ e.val * algebraMap R F (M : R)
    lambdaCubicHasPoint b (m / b) ↔
      (e.val : ZMod 3) * Multiplicative.toAdd (χ B) =
        (r.val : ZMod 3) * Multiplicative.toAdd (χ M) := by
  let f := algebraMap R F
  let p := f π
  let b := p ^ r.val * f (B : R)
  let m := p ^ e.val * f (M : R)
  let C := B⁻¹ * M
  let s := e - r
  let c := p ^ s.val * f (C : R)
  have hp : p ≠ 0 := by
    simpa only [p, f, map_zero] using (IsFractionRing.injective R F).ne hπ
  have hB : f (B : R) ≠ 0 := by
    simpa only [f, map_zero] using (IsFractionRing.injective R F).ne B.ne_zero
  have hb : b ≠ 0 := mul_ne_zero (pow_ne_zero _ hp) hB
  have hcM : f (B : R) * f (C : R) = f (M : R) := by
    rw [← f.map_mul, ← Units.val_mul, show B * C = M by simp [C]]
  have hbc : b * c = p ^ (r.val + s.val) * f (M : R) := by
    dsimp [b, c]
    rw [pow_add, mul_mul_mul_comm, hcM]
  have hs := modThree_difference e r
  have heval : e.val ≠ 0 := fun h => he (Fin.ext h)
  have hsum : (r.val + s.val) % 3 ≠ 0 := hs.1.trans_ne heval
  have hsol : lambdaCubicHasPoint b (m / b) ↔ lambdaCubicHasPoint b c := by
    rcases hs.2 with h | h
    · have h' : b * c = m := by rwa [h] at hbc
      rw [show m / b = c by
        rw [← h', mul_comm b c, mul_div_cancel_right₀ _ hb]]
    · have h' : b * c = m * p ^ 3 := by
        rw [h, pow_add] at hbc
        simpa only [m, mul_assoc, mul_left_comm, mul_comm] using hbc
      have hmul : (m / b) * p ^ 3 = c := by
        apply (mul_right_cancel₀ hb)
        rw [mul_comm c b, h', div_mul_eq_mul_div₀, div_mul_cancel₀ _ hb]
      have heq := lambdaCubicHasPoint_cube_rescale b (m / b) (1 : F) p one_ne_zero hp
      rw [one_pow, mul_one, hmul] at heq
      exact heq.symm
  have hchar := tame_cubic_fraction_field_iff_character (F := F) hπ hgen hthree
    (fun u => Multiplicative.toAdd (χ u)) (by rw [map_one]; rfl)
    (fun a b => (hχ a b).trans Multiplicative.toAdd.injective.eq_iff.symm)
    r s hsum B C
  have hcast : ((r.val + s.val : ℕ) : ZMod 3) = (e.val : ZMod 3) := by
    rcases hs.2 with h | h
    · rw [h]
    · rw [h, Nat.cast_add, show ((3 : ℕ) : ZMod 3) = 0 by decide, add_zero]
  have hchi : Multiplicative.toAdd (χ B) + Multiplicative.toAdd (χ C) =
      Multiplicative.toAdd (χ M) := by
    change Multiplicative.toAdd (χ B * χ C) = _
    rw [← map_mul, show B * C = M by simp [C]]
  change lambdaCubicHasPoint b (m / b) ↔ _
  rw [hsol]
  change (lambdaCubicHasPoint b c ↔ _) at hchar
  rwa [hcast, hchi] at hchar

end OEIS.A060748

#print axioms OEIS.A060748.tame_cubic_total_iff_character
