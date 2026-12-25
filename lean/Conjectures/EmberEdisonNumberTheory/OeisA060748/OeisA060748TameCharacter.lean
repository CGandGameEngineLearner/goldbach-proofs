import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748CubicFractionField
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748CubicRescaling
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748TameLocalCubic
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748TameSelmerRow
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748ResidueCubicCharacter
import Mathlib.Data.Fintype.Prod

/-! Converting the tame local condition to a row over `ZMod 3`. -/

namespace OEIS.A060748

open IsLocalRing

private theorem tame_character_cases (r s : Fin 3) (b c : ZMod 3) :
    (r.val + s.val) % 3 ≠ 0 →
      (((r = 0 ∧ b = 0) ∨ (s = 0 ∧ c = 0) ∨ (r = s ∧ b = c)) ↔
        (((r.val + s.val : ℕ) : ZMod 3) * b = (r.val : ZMod 3) * (b + c))) := by
  revert r s b c
  decide

variable {R F : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [HenselianLocalRing R]
  [Field F] [Algebra R F] [IsFractionRing R F]

/-- A cubic character with the residue-cube kernel converts the normalized
tame cubic test into one linear equation over `ZMod 3`. -/
theorem tame_cubic_fraction_field_iff_character {π : R}
    (hπ : π ≠ 0) (hgen : maximalIdeal R = Ideal.span ({π} : Set R))
    (hthree : (3 : ResidueField R) ≠ 0)
    (χ : Rˣ → ZMod 3) (hχone : χ 1 = 0)
    (hχ : ∀ a b : Rˣ,
      (∃ t : ResidueField R, residue R (a : R) * t ^ 3 = residue R (b : R)) ↔ χ a = χ b)
    (r s : Fin 3) (he : (r.val + s.val) % 3 ≠ 0) (b c : Rˣ) :
    lambdaCubicHasPoint
        ((algebraMap R F π) ^ r.val * algebraMap R F (b : R))
        ((algebraMap R F π) ^ s.val * algebraMap R F (c : R)) ↔
      ((r.val + s.val : ℕ) : ZMod 3) * χ b = (r.val : ZMod 3) * (χ b + χ c) := by
  have hprim := (primitive_cubic_iff_fraction_field (K := F) 1
    (π ^ r.val * (b : R)) (π ^ s.val * (c : R))).symm
  simp only [map_one, one_mul, map_mul, map_pow, ← residue_ne_zero_iff_isUnit] at hprim
  unfold lambdaCubicHasPoint
  refine hprim.trans ((tame_cubic_residue_condition hπ hgen hthree b c r.isLt s.isLt he).trans ?_)
  have hcub (a : Rˣ) : (∃ t : ResidueField R, t ^ 3 = residue R (a : R)) ↔ χ a = 0 := by
    rw [← hχone]
    exact Iff.trans (by simpa only [Units.val_one, map_one, one_mul] using hχ 1 a) eq_comm
  rw [hcub b, hcub c, hχ b c]
  simpa only [Fin.ext_iff, Fin.val_zero] using tame_character_cases r s (χ b) (χ c) he

/-- With the valuations and unit characters of the generators supplied,
the tame local condition is the vanishing of the corresponding Selmer row. -/
theorem tame_cubic_fraction_field_iff_row {I : Type*} [Fintype I] [DecidableEq I] {π : R}
    (hπ : π ≠ 0) (hgen : maximalIdeal R = Ideal.span ({π} : Set R))
    (hthree : (3 : ResidueField R) ≠ 0)
    (χ : Rˣ → ZMod 3) (hχone : χ 1 = 0)
    (hχ : ∀ a b : Rˣ,
      (∃ t : ResidueField R, residue R (a : R) * t ^ 3 = residue R (b : R)) ↔ χ a = χ b)
    (r s : Fin 3) (he : (r.val + s.val) % 3 ≠ 0) (b c : Rˣ)
    (i : I) (e μ : ZMod 3) (he₀ : e ≠ 0) (ch x : I → ZMod 3)
    (heq : ((r.val + s.val : ℕ) : ZMod 3) = e) (hr : (r.val : ZMod 3) = x i)
    (hb : χ b = ∑ j ∈ Finset.univ.erase i, ch j * x j) (hm : χ b + χ c = μ) :
    lambdaCubicHasPoint
        ((algebraMap R F π) ^ r.val * algebraMap R F (b : R))
        ((algebraMap R F π) ^ s.val * algebraMap R F (c : R)) ↔
      (∑ j, tameSelmerRow i e μ ch j * x j) = 0 := by
  rw [tame_cubic_fraction_field_iff_character hπ hgen hthree χ hχone hχ r s he b c,
    tameSelmerRow_eval_eq_zero_iff i he₀, heq, hr, hm, hb, mul_comm (x i) μ]

/-- A primitive third root in the finite residue field gives the cubic
character used for a tame local matrix row. -/
theorem tame_cubic_fraction_field_iff_residue_character [Finite (ResidueField R)] {π : R}
    (hπ : π ≠ 0) (hgen : maximalIdeal R = Ideal.span ({π} : Set R))
    (hthree : (3 : ResidueField R) ≠ 0)
    {ζ : (ResidueField R)ˣ} (hζ : IsPrimitiveRoot ζ 3)
    (r s : Fin 3) (he : (r.val + s.val) % 3 ≠ 0) (b c : Rˣ) :
    let hcard : 3 ∣ Nat.card (ResidueField R)ˣ := by
      rw [hζ.eq_orderOf]
      exact orderOf_dvd_natCard ζ
    let χ := fun a => Multiplicative.toAdd (tameResidueCubicCharacter hζ hcard a)
    lambdaCubicHasPoint
        ((algebraMap R F π) ^ r.val * algebraMap R F (b : R))
        ((algebraMap R F π) ^ s.val * algebraMap R F (c : R)) ↔
      ((r.val + s.val : ℕ) : ZMod 3) * χ b = (r.val : ZMod 3) * (χ b + χ c) := by
  let hcard : 3 ∣ Nat.card (ResidueField R)ˣ := by
    rw [hζ.eq_orderOf]
    exact orderOf_dvd_natCard ζ
  let f := tameResidueCubicCharacter hζ hcard
  let χ := fun a => Multiplicative.toAdd (f a)
  have hχone : χ 1 = 0 := by
    change Multiplicative.toAdd (f 1) = 0
    rw [map_one]
    rfl
  have hχ (u v : Rˣ) :
      (∃ t : ResidueField R, residue R (u : R) * t ^ 3 = residue R (v : R)) ↔
        χ u = χ v :=
    (tameResidueCubicCharacter_eq_iff_cube hζ hcard u v).symm
  exact tame_cubic_fraction_field_iff_character hπ hgen hthree χ hχone hχ r s he b c

end OEIS.A060748

#print axioms OEIS.A060748.tame_cubic_fraction_field_iff_character
#print axioms OEIS.A060748.tame_cubic_fraction_field_iff_row
#print axioms OEIS.A060748.tame_cubic_fraction_field_iff_residue_character
