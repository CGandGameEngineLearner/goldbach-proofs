import Lib.Shimura.DiagonalizableSectionWeights
import New.Derivatives.Vacuum.GeneralLevelSurj
import New.Derivatives.Vacuum.PrincipalThetaModel

/-! # Integral coefficients of the translated level vacuum in the CRT basis

The character scheme of the finite group is evaluated over the original valuation
ring. Extracting coefficients there avoids division by the order of its wild part.
The specialization identity determines their images in the genuine finite Weil model. -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open New.LevelPrimeJetImage New.DiagonalizableSectionWeights New.Space
namespace New.GeneralLevelSurj

variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {H : Type} [CommGroup H] [Fintype H]

/-- Every character of a finite group has integral values at a padic place.
Evaluation at a group element is a ring-valued point of the dual diagonalizable group. -/
def integralEvaluation (h : H) : (H →* ℂˣ) →* embValRing (p := p) where
  toFun χ := ⟨χ h, (((ιₚ : ℂ →* ℂ_[p]).comp ((Units.coeHom ℂ).comp χ)).isOfFinOrder
    (isOfFinOrder_of_finite h)).norm_eq_one.le⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem card_dual : Nat.card (H →* ℂˣ) = Nat.card H := by
  have : NeZero (Monoid.exponent H) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity H ℂ

private theorem dual_finite : Finite (H →* ℂˣ)  := Nat.finite_of_card_ne_zero <| by
  rw [card_dual, Nat.card_eq_fintype_card]
  exact Fintype.card_ne_zero

private theorem character_orth (χ ψ : H →* ℂˣ) :
    ∑ h : H, (((χ h)⁻¹ : ℂˣ) : ℂ) * (ψ h : ℂ) =
      if χ = ψ then (Fintype.card H : ℂ) else 0 := by
  classical
  by_cases e : χ = ψ
  · subst ψ
    simp
  · rw [ite_eq_right e]
    obtain ⟨h,hh⟩ : ∃ h, χ h ≠ ψ h := by
      by_contra! he
      exact e (MonoidHom.ext he)
    let ρ := (Units.coeHom ℂ).comp (χ⁻¹ * ψ)
    have hρ : ρ h ≠ 1 := by
      change ((χ h)⁻¹ * ψ h : ℂˣ).val ≠ 1
      exact fun he ↦ hh (inv_mul_eq_one.mp (Units.ext he))
    have hs : ρ h * ∑ v : H, ρ v = ∑ v : H, ρ v := by
      rw [Finset.mul_sum]
      simp_rw [← map_mul]
      exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl
    change ∑ v : H, ρ v = 0
    apply (mul_eq_zero.1 (show (ρ h - 1) * ∑ v : H, ρ v = 0 by rw [sub_mul,hs,one_mul,sub_self])).resolve_left
    exact sub_ne_zero.mpr hρ


/-- Character evaluations on the integral parameter scheme recover an individual
coefficient. Orthogonality is used in the faithful complex reading. -/
theorem weightSection_of_scalar_specializations
    {A : Over (Spec (.of (embValRing (p := p))))}
    {Z : Over (Spec (.of (MonoidAlgebra (embValRing (p := p)) (H →* ℂˣ))))}
    (j : Z.left ⟶ A.left) (sq : IsPullback j Z.hom A.hom
      (specMap (algebraMap (embValRing (p := p)) (MonoidAlgebra (embValRing (p := p)) (H →* ℂˣ)))))
    {I : Type} (L : LineBundle A.left I) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (read : L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ] V)
    (inj : Function.Injective read) (v : L.H0 (embValRing (p := p))) (ψ : H →* ℂˣ)
    (S : (L.pull j).H0 (MonoidAlgebra (embValRing (p := p)) (H →* ℂˣ)))
    (value : ∀ h, sectionAtCharacter j sq L (integralEvaluation h) S = integralEvaluation h ψ • v)
    (χ : H →* ℂˣ) [Decidable (χ = ψ)] :
    weightSection j sq L S χ = if χ = ψ then v else 0 := by
  classical
  have := dual_finite (H := H)
  let := Fintype.ofFinite (H →* ℂˣ)
  let w (θ : H →* ℂˣ) := read (weightSection j sq L S θ)
  have eval (h : H) : ∑ θ, (θ h : ℂ) • w θ = (ψ h : ℂ) • read v := by
    calc
      _ = read (sectionAtCharacter j sq L (integralEvaluation h) S) := by
        rw [sectionAtCharacter_eq_sum,map_sum]
        apply Finset.sum_congr rfl
        intro θ _
        rw [read.map_smulₛₗ]
        rfl
      _ = _ := by rw [value, map_smulₛₗ]; rfl
  have coeff : (Fintype.card H : ℂ) • w χ = (∑ h, (((χ h)⁻¹ : ℂˣ) : ℂ) * (ψ h : ℂ)) • read v := by
    calc
      _ = ∑ h, (((χ h)⁻¹ : ℂˣ) : ℂ) • ∑ θ, (θ h : ℂ) • w θ := by
        simp_rw [Finset.smul_sum,smul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul,character_orth]
        simp
      _ = _ := by simp_rw [eval,smul_smul]; rw [Finset.sum_smul]
  rw [character_orth] at coeff
  apply inj
  by_cases eqn : χ = ψ
  · rw [ite_eq_left eqn]
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card H : ℂ) ≠ 0)
      (by simpa only [ite_eq_left eqn] using coeff)
  · rw [ite_eq_right eqn,map_zero]
    exact (smul_eq_zero.mp (by simpa only [ite_eq_right eqn,zero_smul] using coeff)).resolve_left
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card H : ℂ) ≠ 0)

variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔪 : Modulus E}
    {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B]
    [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    {e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B}


/-- The CRT weight labels enumerate the *actual* characters, for any chosen CRT basis. -/
def CRTWeilLevelBundle.dualEquiv (T : CRTWeilLevelBundle (p := p) 𝔪 e) : (Multiplicative R_B) ≃ (Multiplicative R_B →* ℂˣ) := by
  classical
  have inj : Function.Injective T.η := by
    intro x y hxy
    by_contra h
    have hy := T.orthH x y
    rw [hxy, ite_eq_right h] at hy
    simp at hy
  have := dual_finite (H := (Multiplicative R_B))
  exact Equiv.ofBijective T.η (inj.bijective_of_nat_card_le (card_dual (H := (Multiplicative R_B))).le)

variable {A : Over (Spec (CommRingCat.of (embValRing (p := p))))}
    {Z : Over (Spec (CommRingCat.of (MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ))))}
    (j : Z.left ⟶ A.left) (cart : IsPullback j Z.hom A.hom (specMap (algebraMap (embValRing (p := p)) (MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ)))))
    {ι : Type} (L : LineBundle A.left ι)
    (generic : L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ] levelIndicatorSpan 𝔪)

/-- Integral coefficients of an actual section on the diagonalizable base change
are precisely the CRT weights if its finite character specializations realize the
physical Heisenberg translates. No scalar or group order is inverted over (embValRing (p := p)). -/
theorem CRTWeilLevelBundle.generic_weightSection (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    (x : Multiplicative R_P × Multiplicative R_C) (S : (L.pull j).H0 (MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ)))
    (translates : ∀ h : (Multiplicative R_B),
      ((generic (sectionAtCharacter j cart L (integralEvaluation h) S) : levelIndicatorSpan 𝔪) :
        𝒮 (rankOneModel (E := E))) = (rankOneModel (E := E)).finHeisenbergOp
          (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦
            e.symm ((Multiplicative.toAdd x.1, Multiplicative.toAdd x.2), Multiplicative.toAdd h)))
          (rankOneModel (E := E)).vacElem) (z : (Multiplicative R_B)) :
    generic (weightSection j cart L S (T.η z)) = T.basis (x,z) := by
  classical
  have := dual_finite (H := (Multiplicative R_B))
  let := Fintype.ofFinite (Multiplicative R_B →* ℂˣ)
  let w (χ : (Multiplicative R_B →* ℂˣ)) := generic (weightSection j cart L S χ)
  have specialize (h : (Multiplicative R_B)) : T.action (x,h) (levelProjection 𝔪 (rankOneModel (E := E)).vacElem) =
      ∑ χ : (Multiplicative R_B →* ℂˣ), (χ h : ℂ) • w χ := by
    have eqn : T.action (x,h) (levelProjection 𝔪 (rankOneModel (E := E)).vacElem) =
        generic (sectionAtCharacter j cart L (integralEvaluation h) S) :=
      Subtype.ext ((T.action_vac (x,h)).trans (translates h).symm)
    rw [eqn, sectionAtCharacter_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun χ _ ↦ generic.map_smulₛₗ _ _
  symm
  rw [T.basis_eq_mean_action, inv_smul_eq_iff₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := (Multiplicative R_B))) : (Fintype.card (Multiplicative R_B) : ℂ) ≠ 0)]
  simp_rw [specialize, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, character_orth]
  simp [w]

/-- With arbitrary units at the individual character evaluations, the integral
coefficient sections of all the rows have the same determinant line as the canonical
CRT basis. The precise change of determinant is the product of the inverse units. -/
theorem CRTWeilLevelBundle.det_weightSections_of_projectiveRows (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    (row : Multiplicative R_P × Multiplicative R_C →
      (L.pull j).H0 (MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ)))
    (v : (Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B → (embValRing (p := p))ˣ)
    (normalized : ∀ w,
      generic ((v w : embValRing (p := p)) • sectionAtCharacter j cart L (integralEvaluation w.2) (row w.1)) =
        T.action w (levelProjection 𝔪 (rankOneModel (E := E)).vacElem)) :
    (T.basis.toMatrix (fun w ↦ generic (weightSection j cart L (row w.1) (T.η w.2)))).det =
      algebraMap (embValRing (p := p)) ℂ (↑((∏ w, v w)⁻¹) : embValRing (p := p)) := by
  classical
  let X := Multiplicative R_P × Multiplicative R_C
  let B := Multiplicative R_B
  let R := embValRing (p := p)
  let : Fintype (B →* ℂˣ) := Fintype.ofEquiv B T.dualEquiv
  let F : Matrix (X × B) (X × B) ℂ := fun i j ↦ if i.1 = j.1 then (T.η i.2 j.2 : ℂ) else 0
  let G : Matrix (X × B) (X × B) ℂ := fun i j ↦ if i.1 = j.1 then
    (((T.η j.2 i.2)⁻¹ : ℂˣ) : ℂ) * (Fintype.card B : ℂ)⁻¹ else 0
  have inv : F * G = 1 := by
    ext ⟨x,i⟩ ⟨y,j⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    by_cases h : x = y
    · subst y
      simp only [F,G,ite_mul,mul_ite,zero_mul,mul_zero]
      simp [mul_comm (T.η i _ : ℂ), Matrix.one_apply,eq_comm]
      by_cases eq : i = j
      · subst j
        simp [mul_comm, Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := B))]
      · rw [ite_eq_right eq]
        have hz := T.orthH j i
        rw [ite_eq_right (Ne.symm eq)] at hz
        calc (0 : ℂ) = (∑ h : B, (((T.η j h)⁻¹ : ℂˣ) : ℂ) * (T.η i h : ℂ)) * (Fintype.card B : ℂ)⁻¹ := by rw [hz,zero_mul]
             _ = _ := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro h _; simp [mul_right_comm]
    · simp [F,G,h,ite_mul,mul_ite,eq_comm]
  have nz := Matrix.det_ne_zero_of_right_inverse inv
  let sec (w : X × B) : levelIndicatorSpan 𝔪 := generic (weightSection j cart L (row w.1) (T.η w.2))
  let A := T.basis.toMatrix sec
  let d (w : X × B) : ℂ := algebraMap R ℂ (v w : R)
  have spec (x : X) (h : B) : generic (sectionAtCharacter j cart L (integralEvaluation h) (row x)) =
      ∑ z : B, (T.η z h : ℂ) • sec (x,z) := by
    rw [sectionAtCharacter_eq_sum,map_sum]
    exact (Fintype.sum_equiv T.dualEquiv _ _ (fun z ↦ by
      rw [map_smulₛₗ]
      rfl)).symm
  have prod : (A * F) * Matrix.diagonal d = F := by
    ext i ⟨x,h⟩
    have eqn := congrArg (T.basis.coord i) (normalized (x,h))
    rw [map_smulₛₗ,spec,T.vacuum,one_smul,map_smul,map_sum,map_sum] at eqn
    simp only [map_smul,smul_eq_mul,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply] at eqn
    rw [Matrix.mul_diagonal, Matrix.mul_apply,Fintype.sum_prod_type]
    obtain ⟨irow,icol⟩ := i
    by_cases same : x = irow
    · subst irow
      simpa [F,A,Module.Basis.toMatrix_apply,d,sec,Finset.mul_sum,Finset.sum_mul,
        mul_ite,ite_mul,eq_comm,mul_comm,mul_left_comm,mul_assoc] using eqn
    · have unequal (k : B) : (x,k) ≠ (irow,icol) := fun he ↦ same (congrArg Prod.fst he)
      simpa [F,A,Module.Basis.toMatrix_apply,d,sec,same,Ne.symm same,unequal,Finset.mul_sum,Finset.sum_mul,
      mul_ite,ite_mul,eq_comm,mul_comm,mul_left_comm,mul_assoc] using eqn
  have det := congrArg Matrix.det prod
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal] at det
  have cancel : A.det * ∏ w, d w = 1 := by
    apply mul_right_cancel₀ nz
    simpa [mul_right_comm] using det
  let unit := ∏ w, v w
  have scalar : ∏ w, d w = algebraMap R ℂ (unit : R) := by simp [unit,d]; rfl
  rw [scalar] at cancel
  change A.det = algebraMap R ℂ (↑unit⁻¹ : R)
  calc A.det = (A.det * algebraMap R ℂ (unit : R)) * algebraMap R ℂ (↑unit⁻¹ : R) := by
         rw [mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]
       _ = _ := by rw [cancel,one_mul]

/-- The identity point sums every coefficient exactly once over the original ring. -/
theorem CRTWeilLevelBundle.neutral_eq_sum_weightSection (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    (S : (L.pull j).H0 (MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ))) :
    sectionAtCharacter j cart L (integralEvaluation (1 : Multiplicative R_B)) S =
      ∑ z : Multiplicative R_B, weightSection j cart L S (T.η z) := by
  classical
  have := dual_finite (H := Multiplicative R_B)
  let := Fintype.ofFinite (Multiplicative R_B →* ℂˣ)
  rw [sectionAtCharacter_eq_sum]
  have aug (χ : Multiplicative R_B →* ℂˣ) : integralEvaluation (p := p) 1 χ = 1 :=
    Subtype.ext (by simp [integralEvaluation])
  simp_rw [aug,one_smul]
  exact (Fintype.sum_equiv T.dualEquiv _ _ (fun _ ↦ rfl)).symm

/-- If all integral coefficients of the neutral row realize the actual CRT basis,
the sum is exactly the projected vacuum with its original normalization. -/
theorem CRTWeilLevelBundle.generic_neutral (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    (S : (L.pull j).H0 (MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ)))
    (hw : ∀ z, generic (weightSection j cart L S (T.η z)) = T.basis (1,z)) :
    generic (sectionAtCharacter j cart L (integralEvaluation (1 : Multiplicative R_B)) S) =
      levelProjection 𝔪 (rankOneModel (E := E)).vacElem := by
  rw [T.neutral_eq_sum_weightSection j cart L S, map_sum]
  simp_rw [hw]
  have neutral := T.vacuum 1 1
  change T.action 1 _ = _ at neutral
  simpa only [map_one,one_apply_eq_self, Units.val_one,one_smul] using neutral.symm

/-- Produce the principal integral section map using the identity specialization of
the same lifted universal theta translation as the weights. A neutral specialization
covering a deck translation still lifts the very same principal level isogeny. -/
theorem CRTWeilLevelBundle.exists_principal_pull {K : Type} [Field K] [NumberField K]
    (D : ERH.VacuumDescent.PrincipalThetaModel K) (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    (g : A.left ⟶ D.group.left) (pull₀ : D.line.H0 (𝓞 K) → L.H0 (embValRing (p := p)))
    (base : Variety.IsSectionLift (X := D.group) (X' := A) L D.line g pull₀)
    (F : Z ⟶ Z) (U : Module.End _ ((L.pull j).H0 (MonoidAlgebra (embValRing (p := p)) (Multiplicative R_B →* ℂˣ))))
    (lift : Variety.IsSectionLift (L.pull j) (L.pull j) F.left U)
    (over_level : (characterPoint j cart (integralEvaluation (1 : Multiplicative R_B)) ≫ F.left ≫ j) ≫ g = g)
    (hw : ∀ z, generic (weightSection j cart L (universalTranslate j cart L U (pull₀ (D.basis ()))) (T.η z)) =
      T.basis (1,z)) :
    ∃ pull : D.line.H0 (𝓞 K) → L.H0 (embValRing (p := p)),
      Variety.IsSectionLift (X := D.group) (X' := A) L D.line g pull ∧
      generic (pull (D.basis ())) = levelProjection 𝔪 (rankOneModel (E := E)).vacElem := by
  let χ := integralEvaluation (p := p) (1 : Multiplicative R_B)
  let P := fun s ↦ sectionAtCharacter j cart L χ (universalTranslate j cart L U s)
  have hp := specializedTranslate_isSectionLift j cart L U F lift χ
  refine ⟨P ∘ pull₀, ?_, T.generic_neutral j cart L generic _ hw⟩
  have hdesc : (characterPoint j cart χ ≫ F.left ≫ j) ≫ g = g := over_level
  simpa only [hdesc] using hp.comp base

open New New.Variety CategoryTheory.Limits

/-- A single integral lift on the character algebra supplies every specialization
in each CRT row. The units record the signed analytic normalization at the labels. -/
def HasProjectiveWildRows {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {𝔪 : Modulus E}
    {W T B : Type} [CommRing W] [CommRing T] [CommRing B]
    (e : 𝔪.ResidueRing ≃+* (W × T) × B)
    {A : Over (Spec (.of (embValRing (p := p))))} {I : Type} (L : LineBundle A.left I)
    (generic : L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ] levelIndicatorSpan 𝔪)
    (vacuum : L.H0 (embValRing (p := p))) : Prop :=
    let R := embValRing (p := p)
    let H := Multiplicative B
    letI : Fintype B := @Fintype.ofFinite B (Finite.of_surjective (fun r ↦ (e r).2)
      (fun z ↦ ⟨e.symm ((0,0),z),congrArg Prod.snd (e.apply_symm_apply _)⟩))
    let C := MonoidAlgebra R (H →* ℂˣ)
    let u := specMap (algebraMap R C)
    let Z := (Over.pullback u).obj A
    let j : Z.left ⟶ A.left := pullback.fst A.hom u
    let cart : IsPullback j Z.hom A.hom u := .of_hasPullback _ _
    ∀ x : Multiplicative W × Multiplicative T,
      ∃ (f : Z ≅ Z) (U : Module.End C ((L.pull j).H0 C)), IsSectionLift (L.pull j) (L.pull j) f.hom.left U ∧
        ∀ h : H, ∃ v : Rˣ, (generic ((v : R) • sectionAtCharacter j cart L (integralEvaluation h)
          (universalTranslate j cart L U vacuum))).val =
          (rankOneModel (E := E)).finHeisenbergOp (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦
            e.symm ((x.1.toAdd,x.2.toAdd),h.toAdd))) (rankOneModel (E := E)).vacElem

/-- The integral geometric coefficients of the projectively normalized rows span
the canonical determinant line. Each coefficient uses the actual universal section
of its row. No individual wild group order is inverted in its construction. -/
theorem HasProjectiveWildRows.integralDeterminant {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {𝔪 : Modulus E}
    {W T B : Type} [CommRing W] [CommRing T] [CommRing B]
    [Fintype W] [Fintype T] [Fintype B] [DecidableEq W] [DecidableEq T] [DecidableEq B]
    {e : 𝔪.ResidueRing ≃+* (W × T) × B}
    {A : Over (Spec (.of (embValRing (p := p))))} {I : Type} {L : LineBundle A.left I}
    {generic : L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ] levelIndicatorSpan 𝔪}
    {vacuum : L.H0 (embValRing (p := p))} (rows : HasProjectiveWildRows e L generic vacuum)
    (D : CRTWeilLevelBundle (p := p) 𝔪 e) :
    ∃ (w : (Multiplicative W × Multiplicative T) × Multiplicative B → L.H0 (embValRing (p := p)))
      (c : (embValRing (p := p))ˣ), (D.basis.toMatrix (generic ∘ w)).det = algebraMap _ ℂ (c : embValRing (p := p)) ∧
      ∀ x h, ∃ u : (embValRing (p := p))ˣ, generic ((u : embValRing (p := p)) •
        ∑ z : Multiplicative B, integralEvaluation h (D.η z) • w (x,z)) =
        D.action (x,h) (levelProjection 𝔪 (rankOneModel (E := E)).vacElem) := by
  classical
  let R := embValRing (p := p)
  let H := Multiplicative B
  let C := MonoidAlgebra R (H →* ℂˣ)
  let u := specMap (algebraMap R C)
  let Z := (Over.pullback u).obj A
  let j : Z.left ⟶ A.left := pullback.fst A.hom u
  let cart : IsPullback j Z.hom A.hom u := .of_hasPullback _ _
  choose f U lift readings using rows
  choose v hv using readings
  let sectionRow x := universalTranslate j cart L (U x) vacuum
  let weights := fun w : (Multiplicative W × Multiplicative T) × H ↦ weightSection j cart L (sectionRow w.1) (D.η w.2)
  let phase := fun w : (Multiplicative W × Multiplicative T) × H ↦ v w.1 w.2
  have acts (w : (Multiplicative W × Multiplicative T) × H) :
      generic ((phase w : R) • sectionAtCharacter j cart L (integralEvaluation w.2) (sectionRow w.1)) =
        D.action w (levelProjection 𝔪 (rankOneModel (E := E)).vacElem) :=
    Subtype.ext ((hv w.1 w.2).trans (D.action_vac w).symm)
  refine ⟨weights,(∏ w, phase w)⁻¹,D.det_weightSections_of_projectiveRows j cart L generic sectionRow phase acts,
    fun x h ↦ ⟨phase (x,h),?_⟩⟩
  let := Fintype.ofEquiv H D.dualEquiv
  have eqn := acts (x,h)
  rw [sectionAtCharacter_eq_sum] at eqn
  have reindex := Fintype.sum_equiv D.dualEquiv
    (fun z : H ↦ integralEvaluation h (D.η z) • weights (x,z))
    (fun χ ↦ integralEvaluation h χ • weightSection j cart L (sectionRow x) χ) (fun _ ↦ rfl)
  rwa [reindex]

end New.GeneralLevelSurj
