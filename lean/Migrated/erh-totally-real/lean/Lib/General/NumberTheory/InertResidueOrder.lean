import Lib.General.NumberTheory.FrobeniusOrbits
import Lib.General.NumberTheory.InvolutionResidue

/-!
# The residue field of a place fixed by conjugation, without roots of unity

`New.exists_sq_eq_q_of_star_eq` (`Lib.General.NumberTheory.FrobeniusOrbits`) shows, for a CM field
containing a square root `i` of `-1` and a place `w = w̄` not above `2`, that `w.q = r ^ 2` with
`r ≡ 3` modulo `4`: conjugation moves the image of `i` in the residue field.

Here `i` is replaced by any integer `y` with `y - ȳ ∉ w` (for instance a unit `y - ȳ`, which exists
when the field is unramified over its maximal real subfield): then `w.q = r ^ 2`, and there is an
integer `x ∉ w` such that `x̄ ^ d ≡ x ^ d` modulo `w` only if `r + 1` divides `d`. The quotient
`x / x̄` is a unit of norm one at `w` whose residue has order `r + 1`; it replaces the rotation by
`i` in the evaluation of the sign of the hermitian Gauss sum
(`New.eq_one_of_perm_period_dvd`).
-/

noncomputable section

open Nat NumberField New Ideal Quotient selfAdjoint

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {w : FinPlace E}

/-- Let `w = w̄` be a finite place of the CM field `E` and `y` an integer with `y - ȳ ∉ w`. Then
`w.q = r ^ 2` with `r ≥ 2`, and there is an integer `x ∉ w` such that `x̄ ^ d - x ^ d ∈ w` only if
`r + 1` divides `d`. -/
theorem New.exists_sq_eq_q_and_order_of_star_eq (hw : star w = w) {y : 𝓞 E}
    (hy : y - star y ∉ w.asIdeal) :
    ∃ r : ℕ, 2 ≤ r ∧ r ^ 2 = w.q ∧ ∃ x : 𝓞 E, x ∉ w.asIdeal ∧
      ∀ d : ℕ, star x ^ d - x ^ d ∈ w.asIdeal → (r + 1) ∣ d := by
  -- Conjugation descends to an involution of the residue field, which moves the image of `y`.
  let : Field (𝓞 E ⧸ w.asIdeal) := Quotient.field w.asIdeal
  let π : 𝓞 E →+* 𝓞 E ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal
  let conj : 𝓞 E ⧸ w.asIdeal →+* 𝓞 E ⧸ w.asIdeal :=
    quotientMap w.asIdeal (starRingEnd (𝓞 E)) fun x hx ↦ mem_star_place.1 (by rwa [hw])
  let : StarRing (𝓞 E ⧸ w.asIdeal) := starRingOfInvolution conj <|
    Ideal.Quotient.mk_surjective.forall.2 fun x ↦ congrArg π (star_star x)
  have hstar (x : 𝓞 E) : star (π x) = π (star x) := rfl
  have hmoved : star (π y) ≠ π y := by
    intro h
    apply hy
    rw [hstar] at h
    exact Ideal.Quotient.eq.1 h.symm
  obtain ⟨g, hg0, hg⟩ := exists_generator_star_pow hmoved
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective g
  have : Finite (𝓞 E ⧸ w.asIdeal) :=
    Nat.finite_of_card_ne_zero (by
      rw [← Submodule.cardQuot_apply, ← absNorm_apply]
      exact Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)
  refine ⟨Nat.card (selfAdjoint (𝓞 E ⧸ w.asIdeal)), two_le_card_selfAdjoint, ?_, x, fun hx ↦ ?_,
    fun d hd ↦ hg d ?_⟩
  · rw [FinPlace.q, absNorm_apply, Submodule.cardQuot_apply]
    exact card_selfAdjoint_sq hmoved
  · exact hg0 (Ideal.Quotient.eq_zero_iff_mem.2 hx)
  · change star (π x ^ d) = π x ^ d
    rw [← map_pow, hstar, star_pow]
    exact Ideal.Quotient.eq.2 hd

/-- If `E` is unramified over its maximal real subfield in the sense of `New.LocallyUnramifiedCM`,
the conclusion holds at every finite place fixed by conjugation. -/
theorem New.exists_sq_eq_q_and_order_of_inert [LocallyUnramifiedCM E] (hw : star w = w) :
    ∃ r : ℕ, 2 ≤ r ∧ r ^ 2 = w.q ∧ ∃ x : 𝓞 E, x ∉ w.asIdeal ∧
      ∀ d : ℕ, star x ^ d - x ^ d ∈ w.asIdeal → (r + 1) ∣ d := by
  obtain ⟨u, hu⟩ := LocallyUnramifiedCM.exists_sub_star_notMem_of_star_eq w hw
  exact exists_sq_eq_q_and_order_of_star_eq hw hu
