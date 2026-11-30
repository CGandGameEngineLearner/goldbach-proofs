import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Raynaud's fundamental character over the coefficient ring

An embedding of the scalar field into the residue field lifts uniquely to an
integral multiplicative character. For valuation rings in an algebraically
closed field the proof constructs the required roots of unity in the ring.
This is the coefficient-ring input to Raynaud 1974, §1.1 and Proposition 1.3.1.
-/

noncomputable section

namespace New.Raynaud

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Reduction is injective on roots of any order invertible in a local ring. -/
theorem injective_residue_rootsOfUnity [IsDomain R] {n : ℕ} (hn : IsUnit (n : R)) :
    Function.Injective (restrictRootsOfUnity (residue R) n) := by
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  apply rootsOfUnity.coe_injective
  change ((z.val : Rˣ) : R) = 1
  by_contra h
  have hd := sub_one_dvd_natCast_of_pow_eq_one ((mem_rootsOfUnity' ..).mp z.property) h
  have hu := (isUnit_of_dvd_unit hd hn).map (residue R)
  apply hu.ne_zero
  have eq : residue R (z.val : R) = 1 := congrArg (fun t : rootsOfUnity n (ResidueField R) ↦
    (t.val : ResidueField R)) hz
  simp [eq]

open Polynomial in
/-- Hensel's lemma for the polynomial X^n − 1 gives all residue roots of tame
order on the original complete coefficient ring. -/
theorem bijective_henselian_residue_rootsOfUnity [IsDomain R] [HenselianRing R (maximalIdeal R)]
    (n : ℕ) [NeZero n] (hn : IsUnit (n : R)) :
    Function.Bijective (restrictRootsOfUnity (residue R) n) := by
  refine ⟨injective_residue_rootsOfUnity hn, fun z ↦ ?_⟩
  obtain ⟨a, ha⟩ := residue_surjective (z.val : ResidueField R)
  let f : R[X] := X ^ n - 1
  have root : (z.val : ResidueField R) ^ n = 1 := (mem_rootsOfUnity' ..).mp z.property
  have approx : f.eval a ∈ maximalIdeal R := by
    apply (residue_eq_zero_iff _).mp
    simp [f, ha, root]
  have simple : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (f.derivative.eval a)) := by
    change IsUnit (residue R (f.derivative.eval a))
    simpa only [f, derivative_sub, derivative_one, sub_zero, derivative_X_pow,
      eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, ha] using
      (hn.map (residue R)).mul (z.val.isUnit.pow (n - 1))
  obtain ⟨b, hb, hba⟩ := HenselianRing.is_henselian f
    (monic_X_pow_sub_C 1 (NeZero.ne n)) a approx simple
  have powb : b ^ n = 1 := sub_eq_zero.mp (by simpa [Polynomial.IsRoot, f] using hb)
  refine ⟨rootsOfUnity.mkOfPowEq b powb, rootsOfUnity.coe_injective ?_⟩
  change residue R b = (z.val : ResidueField R)
  rw [← ha, ← sub_eq_zero, ← map_sub]
  exact (residue_eq_zero_iff _).mpr hba

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- Every primitive root in the fraction field is integral. -/
theorem exists_valuation_primitiveRoot (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    ∃ z : O, IsPrimitiveRoot z n := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hi : IsIntegral O z := IsIntegral.of_pow (NeZero.pos n) (hz.pow_eq_one ▸ isIntegral_one)
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (x : K) = z at hx
  exact ⟨x, IsPrimitiveRoot.coe_submonoidClass_iff.mp (hx ▸ hz)⟩

/-- Every root of tame order in the residue field lifts uniquely. This also
works over smaller coefficient fields containing the roots of that order. -/
theorem bijective_residue_rootsOfUnity (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (hn : IsUnit (n : O)) : Function.Bijective (restrictRootsOfUnity (residue O) n) := by
  obtain ⟨z, hz⟩ := exists_valuation_primitiveRoot O n
  apply (injective_residue_rootsOfUnity hn).bijective_of_nat_card_le
  rw [hz.card_rootsOfUnity]
  exact card_rootsOfUnity _ _

open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The order of the scalar group is a unit over any chosen residue embedding. -/
theorem isUnit_card_units_of_embedding (ι : F →+* ResidueField R) :
    IsUnit (Fintype.card Fˣ : R) := by
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [map_natCast, ← map_natCast ι]
  rw [← map_zero ι]
  apply ι.injective.ne
  rw [Fintype.card_units, Nat.cast_sub (Fintype.card_pos : 0 < Fintype.card F),
    FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

private theorem lift_of_bijective (ι : F →+* ResidueField R)
    (h : Function.Bijective (restrictRootsOfUnity (residue R) (Fintype.card Fˣ))) :
    ∃! χ : MulChar F R, ∀ x, residue R (χ x) = ι x := by
  let n := Fintype.card Fˣ
  let reduction := restrictRootsOfUnity (residue R) n
  let e := MulEquiv.ofBijective reduction h
  let unitsMap := Units.map ι.toMonoidHom
  let labels : Fˣ →* rootsOfUnity n (ResidueField R) :=
    unitsMap.codRestrict _ fun u ↦ (mem_rootsOfUnity ..).mpr (by rw [← map_pow]; simp [n, pow_card_eq_one])
  let lift := (rootsOfUnity n R).subtype.comp (e.symm.toMonoidHom.comp labels)
  let χ : MulChar F R := MulChar.ofUnitHom lift
  have hu (u : Fˣ) : residue R (χ u) = ι u := by
    rw [show χ u = (lift u : R) from MulChar.ofUnitHom_coe _ _]
    exact congrArg (fun z : rootsOfUnity n (ResidueField R) ↦ (z.val : ResidueField R))
      (e.apply_symm_apply (labels u))
  have hall (x : F) : residue R (χ x) = ι x := by
    obtain rfl | hx := eq_or_ne x 0
    · simp [MulChar.map_nonunit]
    · exact hu (Units.mk0 x hx)
  refine ⟨χ, hall, fun ψ hψ ↦ MulChar.ext fun u ↦ ?_⟩
  let value (η : MulChar F R) : rootsOfUnity n R :=
    ⟨MulChar.equivToUnitHom η u, MulChar.apply_mem_rootsOfUnity u⟩
  have eq : reduction (value ψ) = reduction (value χ) :=
    rootsOfUnity.coe_injective ((hψ u).trans (hu u).symm)
  exact congrArg (fun t : rootsOfUnity n R ↦ (t.val : R)) (e.injective eq)

/-- On the coefficient ring complete at its maximal ideal, every chosen residue
embedding has one integral fundamental character, without extending the field. -/
theorem existsUnique_henselianFundamentalCharacter [IsDomain R] [HenselianRing R (maximalIdeal R)]
    (ι : F →+* ResidueField R) :
    ∃! χ : MulChar F R, ∀ x, residue R (χ x) = ι x :=
  lift_of_bijective ι (bijective_henselian_residue_rootsOfUnity _ (isUnit_card_units_of_embedding ι))

/-- A specified residue embedding also lifts over a valuation ring whose
fraction field contains all roots of this order, with no completeness required. -/
theorem existsUnique_fundamentalCharacter [HasEnoughRootsOfUnity K (Fintype.card Fˣ)]
    (ι : F →+* ResidueField O) :
    ∃! χ : MulChar F O, ∀ x, residue O (χ x) = ι x :=
  lift_of_bijective ι (bijective_residue_rootsOfUnity O _ (isUnit_card_units_of_embedding ι))

/-- In the physical geometric valuation ring, the characteristic-zero
algebraically closed fraction field supplies all the required roots. -/
theorem existsUnique_geometricFundamentalCharacter [CharZero K] [IsAlgClosed K]
    (ι : F →+* ResidueField O) :
    ∃! χ : MulChar F O, ∀ x, residue O (χ x) = ι x :=
  existsUnique_fundamentalCharacter O ι

end New.Raynaud
