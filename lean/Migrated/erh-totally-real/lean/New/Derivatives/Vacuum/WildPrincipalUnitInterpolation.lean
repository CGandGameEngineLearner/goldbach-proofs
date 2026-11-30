import New.Derivatives.Vacuum.MarkedCharacterTranslate

/-! # Integral interpolation of the unit corrections on a CRT row -/

noncomputable section

open NumberField AlgebraicGeometry New.LevelPrimeJetImage Matrix
namespace New.GeneralLevelSurj

variable {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {E : Type} [Field E] [CMType E] [WeilData E] {𝔪 : Modulus E}
    {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B] [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    {e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B}

private abbrev H (R_B : Type) := Multiplicative R_B
private abbrev VR (p : ℕ) [Fact p.Prime] [PadicPlace p] := embValRing (p := p)
private abbrev C (p : ℕ) [Fact p.Prime] [PadicPlace p] (R_B : Type) [CommRing R_B] :=
  MonoidAlgebra (VR p) (H R_B →* ℂˣ)

private def evalMat (T : CRTWeilLevelBundle (p := p) 𝔪 e) : Matrix (H R_B) (H R_B) ℂ :=
  Matrix.of fun h z ↦ (T.η z h : ℂ)

private def inverseMat (T : CRTWeilLevelBundle (p := p) 𝔪 e) : Matrix (H R_B) (H R_B) ℂ :=
  Matrix.of fun z h ↦ (Fintype.card (H R_B) : ℂ)⁻¹ * (((T.η z h)⁻¹ : ℂˣ) : ℂ)

private lemma leftInverse (T : CRTWeilLevelBundle (p := p) 𝔪 e) : inverseMat T * evalMat T = 1 := by
  classical
  ext z w
  simp only [Matrix.mul_apply,evalMat,inverseMat, Matrix.of_apply,mul_assoc, ← Finset.mul_sum,T.orthH]
  by_cases he : z = w <;> simp [he,Matrix.one_apply]

private lemma unitValues (T : CRTWeilLevelBundle (p := p) 𝔪 e) (x : C p R_B) :
    (fun h : H R_B ↦ ((MonoidAlgebra.lift (VR p) (VR p) _ (integralEvaluation h) x : VR p) : ℂ)) =
    evalMat T *ᵥ (fun z ↦ (x.coeff (T.η z) : ℂ)) := by
  classical
  let : Fintype (H R_B →* ℂˣ) := Fintype.ofEquiv (H R_B) T.dualEquiv
  ext h
  rw [MonoidAlgebra.lift_apply', Finsupp.sum_fintype _ _ (by simp)]
  change (algebraMap (VR p) ℂ) (∑ χ : H R_B →* ℂˣ, _) = _
  rw [map_sum]
  change (∑ χ : H R_B →* ℂˣ, (algebraMap (VR p) ℂ) _) = ∑ z : H R_B, _ * _
  symm
  apply Fintype.sum_equiv T.dualEquiv
  intro z
  change (T.η z h : ℂ) * (x.coeff (T.η z) : ℂ) = (x.coeff (T.η z) : ℂ) * (T.η z h : ℂ)
  exact mul_comm ..

/-- The values of the characters separate integral functions on the wild character
scheme, including when the residue characteristic divides the group order. -/
theorem CRTWeilLevelBundle.evaluation_injective (T : CRTWeilLevelBundle (p := p) 𝔪 e) :
    Function.Injective (fun a : MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ) ↦
      fun h : Multiplicative R_B ↦ MonoidAlgebra.lift (embValRing (p := p)) (embValRing (p := p)) _
        (integralEvaluation h) a) := by
  classical
  intro a b eq
  have v₁ := unitValues T a
  have v₂ := unitValues T b
  have evEq := congrArg (fun f : H R_B → VR p ↦ fun h ↦ (f h : ℂ)) eq
  have cols := congrArg (fun f : H R_B → ℂ ↦ inverseMat T *ᵥ f) (v₁.symm.trans (evEq.trans v₂))
  simp only [mulVec_mulVec,leftInverse,one_mulVec] at cols
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro χ
  obtain ⟨z,rfl⟩ := T.dualEquiv.surjective χ
  exact Subtype.ext (congrFun cols z)

/-- A family of integral values extends to the character scheme exactly when each
normalized inverse Fourier coefficient lies in the valuation ring. -/
theorem CRTWeilLevelBundle.exists_interpolant_iff (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    (v : Multiplicative R_B → embValRing (p := p)) :
    (∃ c : MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ),
      ∀ h : Multiplicative R_B, MonoidAlgebra.lift (embValRing (p := p)) (embValRing (p := p)) _
        (integralEvaluation h) c = v h) ↔
    ∀ z : Multiplicative R_B, (Fintype.card (Multiplicative R_B) : ℂ)⁻¹ *
      ∑ h : Multiplicative R_B, (((T.η z h)⁻¹ : ℂˣ) : ℂ) * (v h : ℂ) ∈ embValRing (p := p) := by
  classical
  let u : H R_B → ℂ := fun h ↦ (v h : VR p)
  let fc := inverseMat T *ᵥ u
  have read z : fc z = (Fintype.card (H R_B) : ℂ)⁻¹ *
      ∑ h : H R_B, (((T.η z h)⁻¹ : ℂˣ) : ℂ) * u h := by
    simp [fc,inverseMat, Matrix.mulVec,dotProduct, Finset.mul_sum, mul_assoc]
  change (∃ c : C p R_B, _) ↔ ∀ z, _ ∈ VR p
  constructor
  · rintro ⟨c,hc⟩ z
    have eqn : u = evalMat T *ᵥ fun w ↦ (c.coeff (T.η w) : ℂ) :=
      (funext fun h ↦ congrArg (fun r : VR p ↦ (r : ℂ)) (hc h).symm).trans (unitValues T _)
    have cols : fc = fun w ↦ (c.coeff (T.η w) : ℂ) := by
      rw [show fc = inverseMat T *ᵥ u from rfl,eqn,mulVec_mulVec,leftInverse,one_mulVec]
    change (Fintype.card (H R_B) : ℂ)⁻¹ * ∑ h : H R_B, _ * u h ∈ VR p
    rw [← read, cols]
    exact (c.coeff (T.η z)).property
  · intro hint
    let r : H R_B → VR p := fun z ↦ ⟨fc z, read z ▸ hint z⟩
    let : Fintype (H R_B →* ℂˣ) := Fintype.ofEquiv (H R_B) T.dualEquiv
    let x : C p R_B := ⟨Finsupp.equivFunOnFinite.symm (r ∘ T.dualEquiv.symm)⟩
    have coeff z : (x.coeff (T.η z) : ℂ) = fc z := by
      change (r (T.dualEquiv.symm (T.dualEquiv z)) : ℂ) = fc z
      rw [Equiv.symm_apply_apply]
    have right : evalMat T * inverseMat T = 1 := mul_eq_one_comm.mp (leftInverse T)
    have reads h : MonoidAlgebra.lift (VR p) (VR p) _ (integralEvaluation h) x = (v h : VR p) := by
      apply Subtype.ext
      have H := congrFun (unitValues T x) h
      simpa only [coeff, show fc = inverseMat T *ᵥ u from rfl, mulVec_mulVec,right,one_mulVec] using H
    exact ⟨x,reads⟩

/-- A family of individual signed corrections on one wild CRT row is induced
by a single unit over the character scheme exactly when every normalized
complex Fourier coefficient belongs to the original valuation ring. -/
theorem CRTWeilLevelBundle.exists_interpolatingUnit_iff (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    (kill : ∀ h : Multiplicative R_B, h ^ p = 1)
    (v : Multiplicative R_B → (embValRing (p := p))ˣ) :
    (∃ c : (MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ))ˣ,
      ∀ h : Multiplicative R_B, MonoidAlgebra.lift (embValRing (p := p)) (embValRing (p := p)) _
        (integralEvaluation h) (c : MonoidAlgebra _ _) = (v h : embValRing (p := p))) ↔
    ∀ z : Multiplicative R_B,
      (Fintype.card (Multiplicative R_B) : ℂ)⁻¹ *
        ∑ h : Multiplicative R_B, (((T.η z h)⁻¹ : ℂˣ) : ℂ) * ((v h : embValRing (p := p)) : ℂ) ∈
          embValRing (p := p) := by
  classical
  constructor
  · rintro ⟨c,reads⟩
    exact (T.exists_interpolant_iff (fun h ↦ (v h : VR p))).mp ⟨c,reads⟩
  · intro coeffs
    obtain ⟨x,reads⟩ := (T.exists_interpolant_iff (fun h ↦ (v h : VR p))).mpr coeffs
    let : Fintype (H R_B →* ℂˣ) := Fintype.ofEquiv (H R_B) T.dualEquiv
    let : CharP (IsLocalRing.ResidueField (VR p)) p := ERH.VacuumDescent.CubicalFibreModel.charP_placeResidue p
    let : IsLocalRing (C p R_B) := wildGroupAlgebra_local (p := p) fun χ ↦ by
      apply MonoidHom.ext
      intro h
      change χ h ^ p = 1
      rw [← map_pow, kill, map_one]
    let aug := (MonoidAlgebra.lift (VR p) (VR p) _ (integralEvaluation (1 : H R_B))).toRingHom
    have onto : Function.Surjective aug := fun r ↦ ⟨algebraMap (VR p) (C p R_B) r,
      (MonoidAlgebra.lift (VR p) (VR p) _ (integralEvaluation (1 : H R_B))).commutes r⟩
    let : IsLocalHom aug := .of_surjective aug onto
    have ux : IsUnit x := isUnit_of_map_unit aug x ((reads 1).symm ▸ (v 1).isUnit)
    exact ⟨ux.unit, fun h ↦ by simpa only [IsUnit.unit_spec] using reads h⟩

end New.GeneralLevelSurj

namespace New.GeneralLevelSurj

open CategoryTheory New.Variety New.DiagonalizableSectionWeights New.Space
open scoped MonoidalCategory

variable {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {E : Type} [Field E] [CMType E] [WeilData E]
    {𝔪 : Modulus E} {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B] [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    {e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B}

/-- A scalar times a genuine character always admits a unit interpolation.
This covers phase corrections satisfying a character law, including nontrivial
p-power roots of unity in the wild residue directions. -/
theorem CRTWeilLevelBundle.characterCorrection_integral (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    (ρ : Multiplicative R_B →* ℂˣ) (c : (embValRing (p := p))ˣ)
    (v : Multiplicative R_B → (embValRing (p := p))ˣ)
    (phase : ∀ h, ((v h : embValRing (p := p)) : ℂ) = (ρ h : ℂ) * ((c : embValRing (p := p)) : ℂ)) :
    ∀ z : Multiplicative R_B, (Fintype.card (Multiplicative R_B) : ℂ)⁻¹ *
      ∑ h : Multiplicative R_B, (((T.η z h)⁻¹ : ℂˣ) : ℂ) * ((v h : embValRing (p := p)) : ℂ) ∈
        embValRing (p := p) := by
  classical
  obtain ⟨w,rfl⟩ := T.dualEquiv.surjective ρ
  intro z
  simp_rw [phase]
  change (Fintype.card (H R_B) : ℂ)⁻¹ * ∑ h : H R_B,
    (((T.η z h)⁻¹ : ℂˣ) : ℂ) * ((T.η w h : ℂ) * ((c : VR p) : ℂ)) ∈ VR p
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,T.orthH]
  by_cases eq : z = w <;> simp [eq]

/-- Rescaling the geometric pullback frame by a unit simultaneously rescales
the operator on all sections, over any commutative base ring. -/
private theorem lift_smul_unit {R : Type} [CommRing R] {A : Over (Spec (CommRingCat.of R))}
    {I : Type} (L : LineBundle A.left I) (t : A.left ⟶ A.left) (U : Module.End R (L.H0 R))
    (hu : IsSectionLift L L t U) (c : Rˣ) : IsSectionLift L L t ((c : R) • U : Module.End R _) := by
  obtain ⟨f,⟨⟨reg,trans⟩,unit⟩,read⟩ := hu
  refine ⟨fun i ↦ (c : R) • f i, ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i B D φ s hs
    simp [HSMul.hSMul,SMul.smul,reg i φ s hs]
  · intro i j B s hi hj
    simp [HSMul.hSMul,SMul.smul,trans i j B s hi hj,mul_left_comm]
  · intro i B s hi
    exact (c.isUnit.map (Spec.preimage (s ≫ A.hom)).hom).mul (unit i B s hi)
  · intro v i a B s hi ha
    change (Spec.preimage (s ≫ A.hom)).hom (c : R) * (U v).val i B s =
      ((Spec.preimage (s ≫ A.hom)).hom (c : R) * f (i,a) B s) * _
    rw [read v i a B s hi ha,mul_assoc]

/-- The integral Fourier criterion corrects one entire geometric operator.
Every corrected coefficient on the given principal pullback then reads as the
exact receiver CRT basis vector, retaining the signed Heisenberg normalization. -/
theorem CRTWeilLevelBundle.corrected_principalRow_weights (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    (kill : ∀ h : Multiplicative R_B, h ^ p = 1)
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))}
    {Z : Over (Spec (CommRingCat.of (MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ))))}
    (j : Z.left ⟶ A.left) (cart : IsPullback j Z.hom A.hom (specMap (algebraMap (embValRing (p := p)) _)))
    {I : Type} (L : LineBundle A.left I) (F : Z ⟶ Z)
    (U : Module.End (MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ)) ((L.pull j).H0 (MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ))))
    (lift : IsSectionLift (L.pull j) (L.pull j) F.left U)
    (s : L.H0 (embValRing (p := p)))
    (φ : L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ] levelIndicatorSpan 𝔪)
    (x : Multiplicative R_P × Multiplicative R_C) (v : Multiplicative R_B → (embValRing (p := p))ˣ)
    (integral : ∀ z : Multiplicative R_B, (Fintype.card (Multiplicative R_B) : ℂ)⁻¹ *
      ∑ h : Multiplicative R_B, (((T.η z h)⁻¹ : ℂˣ) : ℂ) * ((v h : embValRing (p := p)) : ℂ) ∈
        embValRing (p := p))
    (read : ∀ h : Multiplicative R_B,
      ((φ ((v h : embValRing (p := p)) • sectionAtCharacter j cart L (integralEvaluation h)
        (universalTranslate j cart L U s)) : levelIndicatorSpan 𝔪) : 𝒮 (rankOneModel (E := E))) =
      (rankOneModel (E := E)).finHeisenbergOp (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦
        e.symm ((Multiplicative.toAdd x.1,Multiplicative.toAdd x.2),Multiplicative.toAdd h)))
        (rankOneModel (E := E)).vacElem) :
    ∃ V : Module.End (MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ)) ((L.pull j).H0 (MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ))), IsSectionLift (L.pull j) (L.pull j) F.left V ∧
      ∀ z, φ (weightSection j cart L (universalTranslate j cart L V s) (T.η z)) = T.basis (x,z) := by
  obtain ⟨c,hc⟩ := (T.exists_interpolatingUnit_iff kill v).mpr integral
  let V := (c : C p R_B) • U
  refine ⟨V,lift_smul_unit _ _ U lift c, T.generic_weightSection j cart L φ x _ ?_⟩
  intro h
  have scale : sectionAtCharacter j cart L (integralEvaluation h) (universalTranslate j cart L V s) =
      (v h : VR p) • sectionAtCharacter j cart L (integralEvaluation h) (universalTranslate j cart L U s) := by
    simp only [V,sectionAtCharacter,universalTranslate,LinearMap.smul_apply,map_smulₛₗ]
    change MonoidAlgebra.lift (VR p) (VR p) _ (integralEvaluation h) (c : C p R_B) • _ = _
    rw [hc]
  rw [scale]
  exact read h

end New.GeneralLevelSurj
