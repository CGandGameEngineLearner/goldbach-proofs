import Lib.ClassField.Places.InertiaFieldDVR
import Lib.ClassField.Places.InertiaFieldHensel
import Lib.General.Algebra.AbsIntegrallyClosed

/-! # Residue field of the inertia-fixed valuation ring at a number-field place -/

noncomputable section
open IsLocalRing Polynomial IntermediateField
namespace New

variable {K : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
  {v : FinPlace K} {A : ClosurePlace}

/-- Each element of the residue of the algebraic closure belongs to a
finite residue field: take a number field containing a representative
and use the decomposition field of its place. -/
private theorem exists_residue_frobenius_power (h : IsPlaceOver A v) (a : ResidueField A) :
    ∃ q : ℕ, 1 < q ∧ (q : ResidueField A) = 0 ∧ a ^ q = a := by
  classical
  obtain ⟨b,rfl⟩ := residue_surjective a
  let T := K⟮(b : Ω)⟯
  have : FiniteDimensional K T := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) (b : Ω))
  have : NumberField T := NumberField.of_module_finite K T
  have : IsGalois K Ω := {}
  obtain ⟨w,hw⟩ := exists_isPlaceOver_of_val_ne_one T (x := (v.q : Ω))
    (Nat.cast_ne_zero.mpr v.one_lt_q.ne_zero) h.valuation_q_lt_one.ne
  let D : IntermediateField T Ω := fixedFieldOf (decompGroup Gal(Ω/T) A)
  let W := A.comap D.val.toRingHom
  have eqW : W = valRingBelow D A := SetLike.ext fun x ↦ (A.valuation_le_one_iff _).symm
  have : Finite (ResidueField W) := eqW ▸ (hw.isLocalGalois_decompGroup Gal(Ω/T)).finite_residue
  let _ := Fintype.ofFinite (ResidueField W)
  let q := Fintype.card (ResidueField W)
  let t : T := ⟨b,mem_adjoin_simple_self K _⟩
  let d : W := ⟨algebraMap T D t,b.2⟩
  let j := valuationRingInclusion A D
  let ρ := ResidueField.map j
  have eq : ρ (residue W d) = residue A b := by rw [ResidueField.map_residue]; rfl
  refine ⟨q,Fintype.one_lt_card,?_,?_⟩
  · exact (map_natCast ρ q) ▸ ((congrArg ρ (FiniteField.cast_card_eq_zero (K := ResidueField W))).trans (map_zero ρ))
  · rw [← eq, ← map_pow, FiniteField.pow_card]

/-- The residue inclusion from the inertia-fixed field is an isomorphism
onto the entire geometric residue field. -/
theorem IsPlaceOver.residueMap_surjective_inertiaField (h : IsPlaceOver A v) :
    Function.Surjective (ResidueField.map (valuationRingInclusion A
      (IntermediateField.fixedField (inertiaGroup Gal(Ω/K) A)))) := by
  intro a
  obtain ⟨q,hq,zero,pow⟩ := exists_residue_frobenius_power h a
  let F := IntermediateField.fixedField (inertiaGroup Gal(Ω/K) A)
  let V := A.comap F.val.toRingHom
  let j := valuationRingInclusion A F
  let f : V[X] := X ^ q - X
  have mon : f.Monic := monic_X_pow_sub (by simpa using hq)
  have red : (f.map j).map (residue A) = X ^ q - X := by
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, map_X]
  have root : ((f.map j).map (residue A)).IsRoot a := by rw [red]; simp [IsRoot, pow]
  have simple : ((f.map j).derivative.map (residue A)).eval a ≠ 0 := by
    rw [← derivative_map, red, derivative_sub, derivative_X_pow, derivative_X]
    simp [zero]
  obtain ⟨b,_,hb⟩ := inertiaField_lift_simple_root A f mon a root simple
  exact ⟨residue V b,(ResidueField.map_residue j b).trans hb⟩

/-- The residue field at the inertia field of a finite place is algebraically closed. -/
theorem IsPlaceOver.isAlgClosed_residue_inertiaField (h : IsPlaceOver A v) :
    IsAlgClosed (ResidueField (A.comap (IntermediateField.fixedField (inertiaGroup Gal(Ω/K) A)).val.toRingHom)) := by
  have : Variety.IsAbsIntegrallyClosed A := Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn Ω
  have : IsAlgClosed (ResidueField A) := Variety.IsAbsIntegrallyClosed.isAlgClosed
    (Variety.IsAbsIntegrallyClosed.of_surjective residue_surjective)
  let j := ResidueField.map (valuationRingInclusion A (IntermediateField.fixedField (inertiaGroup Gal(Ω/K) A)))
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective j ⟨j.injective,h.residueMap_surjective_inertiaField⟩).symm

end New
