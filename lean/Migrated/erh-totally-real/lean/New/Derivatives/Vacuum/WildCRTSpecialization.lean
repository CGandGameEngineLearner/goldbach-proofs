import Lib.General.Algebra.NakayamaTateProjective
import New.Derivatives.Sharpness.TameOrbitReduction
import New.Derivatives.Vacuum.MarkedFullWeilAction

/-! # The wild character sections on the actual level residue fibre -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField New.Variety
open New.DiagonalizableSectionWeights ERH.VacuumDescent.CubicalFibreModel

namespace New.GeneralLevelSurj

variable {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {H : Type} [CommGroup H] [Fintype H]

/-- The reduction of an integral character at a point killed by the residue prime. -/
theorem residue_integralEvaluation (h : H) (hh : h ^ p = 1) (χ : H →* ℂˣ) :
    IsLocalRing.residue (embValRing (p := p)) (integralEvaluation h χ) = 1 := by
  let R := embValRing (p := p)
  let κ := IsLocalRing.ResidueField R
  let : CharP κ p := charP_placeResidue p
  let : ExpChar κ p := ExpChar.prime hp.out
  apply frobenius_inj κ p
  change (IsLocalRing.residue R (integralEvaluation h χ)) ^ p = (1 : κ) ^ p
  have hχ : (integralEvaluation (p := p) h χ) ^ p = 1 :=
    Subtype.ext (by change (χ h : ℂ) ^ p = 1; rw [← Units.val_pow_eq_pow_val, ← map_pow, hh, map_one]; rfl)
  rw [← map_pow, hχ, map_one, one_pow]

private theorem residue_lift_eval (h : H) (hh : h ^ p = 1) :
    let R := embValRing (p := p)
    let q := IsLocalRing.residue R
    let eval (t : H) := (MonoidAlgebra.lift R R (H →* ℂˣ) (integralEvaluation t)).toRingHom
    q.comp (eval h) = q.comp (eval 1) := by
  intro R q eval
  apply RingHom.ext
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb
  | single χ r =>
    simp [eval, q, R, residue_integralEvaluation h hh, residue_integralEvaluation (1 : H) (one_pow p)]

/-- On the residue scheme, every specialization at a wild character point agrees with
the identity specialization, including after arbitrary endomorphisms of the universal
family. This holds scheme-theoretically on the complete residue fibre. -/
theorem residue_characterPoint (h : H) (hh : h ^ p = 1)
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))}
    {Z : Over (Spec (CommRingCat.of (MonoidAlgebra (embValRing (p := p)) (H →* ℂˣ))))}
    (j : Z.left ⟶ A.left)
    (cart : IsPullback j Z.hom A.hom (specMap (algebraMap (embValRing (p := p))
      (MonoidAlgebra (embValRing (p := p)) (H →* ℂˣ)))))
    {A₀ : Over (Spec (CommRingCat.of (IsLocalRing.ResidueField (embValRing (p := p)))))}
    (i : A₀.left ⟶ A.left)
    (w : i ≫ A.hom = A₀.hom ≫ specMap (IsLocalRing.residue (embValRing (p := p)))) :
    i ≫ characterPoint j cart (integralEvaluation h) = i ≫ characterPoint j cart (integralEvaluation (1 : H)) := by
  apply cart.hom_ext
  · simp [characterPoint, Category.assoc]
  · simp only [Category.assoc, characterPoint, IsPullback.lift_snd]
    rw [← Category.assoc, w, Category.assoc, ← Category.assoc i, w, Category.assoc]
    congr 1
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact residue_lift_eval h hh

/-- The dual wild part indexing the receiver's CRT rows has exponent dividing p;
therefore every one of its character points is the identity after reduction. -/
theorem levelDualWild_exponent {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (h : Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)) : h ^ p = 1 := by
  have hfac := mixedRow_level_factorization P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hmem⟩ := hfac
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (Multiplicative.toAdd h)
  rw [← hr, ← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul]
  exact Ideal.mul_mem_right r _ hmem

/-- The pointwise wild translates of any one universal level section have exactly
the same reduction on the special fibre of the marked group. The pointwise data
retain the distinct weights only before reduction. -/
theorem levelDualWild_reduction {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    {K : Type} [Field K] (σ : K →+* ℂ)
    (M : ERH.VacuumDescent.CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (n : ℕ) [Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)] :
    let H := Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)
    let R := embValRing (p := p)
    let A := placeModel σ M p
    let L := placeLine σ M p n
    let u := specMap (algebraMap R (MonoidAlgebra R (H →* ℂˣ)))
    let Z := (Over.pullback u).obj A
    let j : Z.left ⟶ A.left := Limits.pullback.fst A.hom u
    let cart : IsPullback j Z.hom A.hom u := IsPullback.of_hasPullback _ _
    let red := pullSections (X := A) (X' := specialFibre σ M p) (L := L)
      (IsLocalRing.residue R) (fibreToPlace_isPullback σ M p).w rfl
    ∀ (S : (L.pull j).H0 (MonoidAlgebra R (H →* ℂˣ))) (h : H),
      red (sectionAtCharacter j cart L (integralEvaluation h) S) =
      red (sectionAtCharacter j cart L (integralEvaluation (1 : H)) S) := by
  intro H R A L u Z j cart red S h
  have eqPt := residue_characterPoint h
    (levelDualWild_exponent P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop h)
    j cart _ (fibreToPlace_isPullback σ M p).w
  ext i B x
  change S.val i B ((x ≫ fibreToPlace σ M p) ≫ _) = S.val i B ((x ≫ fibreToPlace σ M p) ≫ _)
  rw [Category.assoc, eqPt, Category.assoc]

open New.LevelPrimeJetImage New.Space

/-- The normalized sections along a mixed row are all primitive. On the given
closed fibre their reductions generate one and the same line, including for the
dual-wild characters whose evaluations coincide with the augmentation there. -/
theorem HasProjectiveWildRows.primitiveResidueRows
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {E : Type} [Field E] [CMType E] [WeilData E]
    {𝔪 : Modulus E} {W T B : Type} [CommRing W] [CommRing T] [CommRing B]
    {e : 𝔪.ResidueRing ≃+* (W × T) × B}
    {A : Over (Spec (.of (embValRing (p := p))))} {I : Type} {L : LineBundle A.left I}
    {generic : L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ] levelIndicatorSpan 𝔪}
    {vacuum : L.H0 (embValRing (p := p))} (rows : HasProjectiveWildRows e L generic vacuum)
    (kill : ∀ h : Multiplicative B, h ^ p = 1)
    {A₀ : Over (Spec (.of (IsLocalRing.ResidueField (embValRing (p := p)))))} [AddObj A₀]
    (i : A₀.left ⟶ A.left) (square : IsPullback i A₀.hom A.hom (specMap (IsLocalRing.residue (embValRing (p := p)))))
    (constant : HasConstFunctions A₀.hom) :
    let R := embValRing (p := p)
    let red := pullSections (L := L) (IsLocalRing.residue R) square.w rfl
    red vacuum ≠ 0 → ∀ x : Multiplicative W × Multiplicative T,
      ∃ w : Multiplicative B → L.H0 R, (∀ h, (generic (w h)).val =
        (rankOneModel (E := E)).finHeisenbergOp (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦ e.symm ((x.1.toAdd,x.2.toAdd),h.toAdd)))
          (rankOneModel (E := E)).vacElem) ∧
        (∀ h, red (w h) ≠ 0) ∧ ∀ h, ∃ c : Rˣ,
          red (w h) = IsLocalRing.residue R (c : R) • red (w 1) := by
  classical
  intro R red primitive x
  let H := Multiplicative B
  let : Fintype B := @Fintype.ofFinite B (Finite.of_surjective (fun r ↦ (e r).2)
    (fun z ↦ ⟨e.symm ((0,0),z),congrArg Prod.snd (e.apply_symm_apply _)⟩))
  let C := MonoidAlgebra R (H →* ℂˣ)
  let b := specMap (algebraMap R C)
  let Z := (Over.pullback b).obj A
  let j : Z.left ⟶ A.left := CategoryTheory.Limits.pullback.fst A.hom b
  let cart : IsPullback j Z.hom A.hom b := .of_hasPullback _ _
  obtain ⟨f,U,lift,signed⟩ := rows x
  choose v hv using signed
  let S := universalTranslate j cart L U vacuum
  let raw (h : H) := sectionAtCharacter j cart L (integralEvaluation h) S
  let w (h : H) := (v h : R) • raw h
  have same (h : H) : red (raw h) = red (raw 1) := by
    have eqPt := residue_characterPoint h (kill h) j cart i square.w
    ext a D z
    change S.val a D ((z ≫ i) ≫ _) = S.val a D ((z ≫ i) ≫ _)
    rw [Category.assoc,eqPt,Category.assoc]
  obtain ⟨f₁,V,equiv,acts⟩ := exists_specializedAutomorphism j cart L U f lift (integralEvaluation (1 : H))
  obtain ⟨V₀,faithful,commute⟩ :=
    LevelPrimeJetImage.exists_reduced_operator i (IsLocalRing.residue R) square L f₁ equiv constant primitive
  have nz : red (raw 1) ≠ 0 := by
    rw [show raw 1 = V vacuum from (acts vacuum).symm,← commute]
    exact fun hz ↦ primitive (faithful (hz.trans V₀.map_zero.symm))
  have scaled (h : H) : red (w h) = IsLocalRing.residue R (v h : R) • red (raw 1) := by
    change red ((v h : R) • raw h) = _
    rw [map_smulₛₗ,same]
  refine ⟨w,hv,fun h ↦ ?_,fun h ↦ ⟨v h * (v 1)⁻¹,?_⟩⟩
  · rw [scaled]
    intro zero
    apply nz
    have eq := congrArg ((IsLocalRing.residue R (↑((v h)⁻¹) : R)) • ·) zero
    rwa [smul_smul,← map_mul,Units.inv_mul,map_one,one_smul,smul_zero] at eq
  · rw [scaled,scaled,smul_smul,← map_mul]
    simp

/-- An endomorphism acting by a period character on the primitive row carries its
integral Fourier coefficient to the translated dual character.  Fourier inversion
is applied only after taking the faithful characteristic-zero reading. -/
theorem CRTWeilLevelBundle.weight_shift_of_row_eigen
    {E : Type} [Field E] [CMType E] [WeilData E] {𝔪 : Modulus E}
    {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {e : 𝔪.ResidueRing ≃+* (A × B) × C} (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    {V : Type*} [AddCommGroup V] [Module (embValRing (p := p)) V]
    (read : V →ₛₗ[algebraMap (embValRing (p := p)) ℂ] levelIndicatorSpan 𝔪)
    (faithful : Function.Injective read) (x : Multiplicative A × Multiplicative B)
    (w v : Multiplicative C → V) (weight : ∀ z, read (w z) = T.basis (x,z))
    (row : ∀ h, read (v h) = T.action (x,h) (levelProjection 𝔪 LevelPrimeJetImage.rankOneModel.vacElem))
    (φ : Module.End (embValRing (p := p)) V) (χ : Multiplicative C →* ℂˣ)
    (eigen : ∀ h, φ (v h) = integralEvaluation h χ • v h)
    (i j : Multiplicative C) (shift : T.η i = χ * T.η j) : φ (w i) = w j := by
  classical
  let R := embValRing (p := p)
  let m := Fintype.card (Multiplicative C)
  have nz : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have recover (z : Multiplicative C) :
      ∑ h, integralEvaluation (p := p) h (T.η z)⁻¹ • v h = (m : R) • w z := by
    apply faithful
    simp only [map_sum,map_smulₛₗ,map_natCast,weight,row]
    exact (inv_smul_eq_iff₀ nz).mp (T.basis_eq_mean_action x z).symm
  have scaled : (m : R) • φ (w i) = (m : R) • w j := by
    rw [← φ.map_smul, ← recover, map_sum, ← recover]
    apply Finset.sum_congr rfl
    intro h _
    rw [map_smul, eigen, smul_smul, ← map_mul, shift, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  apply faithful
  apply (smul_right_injective _ nz)
  simpa only [map_smulₛₗ,map_natCast] using congrArg read scaled


section DualWildPeriods

variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔪 : Modulus E}
    {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {e : 𝔪.ResidueRing ≃+* (A × B) × C} (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    {V V₀ : Type*} [AddCommGroup V] [Module (embValRing (p := p)) V]
    [AddCommGroup V₀] [Module (IsLocalRing.ResidueField (embValRing (p := p))) V₀]
    (read : V →ₛₗ[algebraMap (embValRing (p := p)) ℂ] levelIndicatorSpan 𝔪)
    (red : V →ₛₗ[IsLocalRing.residue (embValRing (p := p))] V₀)

/-- Period translations with prescribed complex character on the full CRT label.
The common scalar has been absorbed in both integral and residue operators. -/
def HasCRTPeriodAction : Prop :=
  ∀ χ : (Multiplicative A × Multiplicative B) × Multiplicative C →* ℂˣ,
    ∃ (φ : Module.End (embValRing (p := p)) V)
      (f : Module.End (IsLocalRing.ResidueField (embValRing (p := p))) V₀),
      (∀ w, f (red w) = red (φ w)) ∧
      ∀ x h w, read w = T.action (x,h) (levelProjection 𝔪 LevelPrimeJetImage.rankOneModel.vacElem) →
        φ w = integralEvaluation (x,h) χ • w

/-- A primitive row of the signed line gives an independent family of
dual-wild Fourier coefficients on the special fibre. -/
theorem CRTWeilLevelBundle.linearIndependent_reduced_row
    (faithful : Function.Injective read) (action : HasCRTPeriodAction T read red)
    (expC : ∀ h : Multiplicative C, h ^ p = 1) (x : Multiplicative A × Multiplicative B)
    (w v : Multiplicative C → V) (weight : ∀ z, read (w z) = T.basis (x,z))
    (row : ∀ h, read (v h) = T.action (x,h) (levelProjection 𝔪 LevelPrimeJetImage.rankOneModel.vacElem))
    (primitive : red (v 1) ≠ 0) :
    LinearIndependent (IsLocalRing.ResidueField (embValRing (p := p))) (fun z ↦ red (w z)) := by
  classical
  let κ := IsLocalRing.ResidueField (embValRing (p := p))
  let D := Multiplicative C →* ℂˣ
  let lab := T.dualEquiv
  let : Fintype D := Fintype.ofEquiv _ lab
  let : CharP κ p := charP_placeResidue p
  let b (χ : D) := red (w (lab.symm χ))
  have pgroup : IsPGroup p D := by
    intro χ
    refine ⟨1,?_⟩
    rw [pow_one]
    apply MonoidHom.ext
    intro h
    change χ h ^ p = 1
    rw [← map_pow,expC,map_one]
  have perms (d : D) : ∃ f : Module.End κ V₀, ∀ g : D, f (b g) = b (d * g) := by
    let χ := (d⁻¹).comp (MonoidHom.snd (Multiplicative A × Multiplicative B) (Multiplicative C))
    obtain ⟨φ,f,spec,eigen⟩ := action χ
    refine ⟨f,fun g ↦ (spec _).trans (congrArg red ?_)⟩
    apply T.weight_shift_of_row_eigen read faithful x w v weight row φ d⁻¹ (fun h ↦ eigen x h _ (row h))
    change lab (lab.symm g) = d⁻¹ * lab (lab.symm (d*g))
    simp
  choose f perm using perms
  have sum : v 1 = ∑ z, w z := by
    apply faithful
    rw [row,T.vacuum,one_smul,map_sum]
    simp [weight]
  have nz : ∑ g, b g ≠ 0 := by
    rw [sum, map_sum] at primitive
    exact fun zero ↦ primitive ((Fintype.sum_equiv lab (fun z ↦ red (w z)) b
      (fun z ↦ by simp [b])).trans zero)
  have independent := Selmer.linearIndependent_of_permuted_orbit_sum_ne_zero (p := p) pgroup b f perm nz
  simpa only [Function.comp_def,b,Equiv.symm_apply_apply] using independent.comp lab lab.injective

/-- At any fixed first wild label, all reduced tame rows and all their
dual-wild Fourier weights are independent together. Tame period translations
act by one scalar throughout each Fourier row. -/
theorem CRTWeilLevelBundle.linearIndependent_reduced_tame_dualWild
    (faithful : Function.Injective read) (action : HasCRTPeriodAction T read red)
    (tame : ¬ p ∣ Fintype.card (Multiplicative B)) (expC : ∀ h : Multiplicative C, h ^ p = 1)
    (a : Multiplicative A) (w v : Multiplicative B → Multiplicative C → V)
    (weight : ∀ t z, read (w t z) = T.basis ((a,t),z))
    (row : ∀ t h, read (v t h) = T.action ((a,t),h) (levelProjection 𝔪 LevelPrimeJetImage.rankOneModel.vacElem))
    (primitive : ∀ t, red (v t 1) ≠ 0) :
    LinearIndependent (IsLocalRing.ResidueField (embValRing (p := p)))
      (fun i : Multiplicative B × Multiplicative C ↦ red (w i.1 i.2)) := by
  classical
  let R := embValRing (p := p)
  let κ := IsLocalRing.ResidueField R
  let m := Fintype.card (Multiplicative C)
  have nonzero : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let proj := (MonoidHom.snd (Multiplicative A) (Multiplicative B)).comp
    (MonoidHom.fst (Multiplicative A × Multiplicative B) (Multiplicative C))
  let χ (ξ : Multiplicative B) := ((Units.map (algebraMap R ℂ).toMonoidHom).comp (T.χ ξ)).comp proj
  choose φ f spec eigen using fun ξ ↦ action (χ ξ)
  have ev (ξ : Multiplicative B) (u : (Multiplicative A × Multiplicative B) × Multiplicative C) :
      integralEvaluation (p := p) u (χ ξ) = (T.χ ξ u.1.2 : R) := Subtype.ext rfl
  have recover (t : Multiplicative B) (z : Multiplicative C) :
      ∑ h, integralEvaluation (p := p) h (T.η z)⁻¹ • v t h = (m : R) • w t z := by
    apply faithful
    simp only [map_sum,map_smulₛₗ,map_natCast,weight,row]
    exact (inv_smul_eq_iff₀ nonzero).mp (T.basis_eq_mean_action (a,t) z).symm
  have weightEigen (ξ t : Multiplicative B) (z : Multiplicative C) :
      f ξ (red (w t z)) = IsLocalRing.residue R (T.χ ξ t : R) • red (w t z) := by
    rw [spec,← red.map_smulₛₗ]
    apply congrArg red
    apply faithful
    apply smul_right_injective _ nonzero
    have scaled : (m : R) • φ ξ (w t z) = (m : R) • ((T.χ ξ t : R) • w t z) := calc
      _ = φ ξ (∑ h, integralEvaluation (p := p) h (T.η z)⁻¹ • v t h) := by rw [recover,map_smul]
      _ = (T.χ ξ t : R) • ∑ h, integralEvaluation (p := p) h (T.η z)⁻¹ • v t h := by
        rw [map_sum,Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro h _
        rw [map_smul,eigen ξ (a,t) h _ (row t h),ev,smul_comm]
      _ = _ := by rw [recover,smul_comm]
    simpa only [map_smulₛₗ,map_natCast] using congrArg read scaled
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  let u (t : Multiplicative B) := ∑ z, c (t,z) • red (w t z)
  have rel : ∑ t, u t = 0 := by simpa only [u,Fintype.sum_prod_type] using hc
  have eig (ξ t : Multiplicative B) : f ξ (u t) = IsLocalRing.residue R (T.χ ξ t : R) • u t := by
    simp only [u,map_sum,map_smul,weightEigen,Finset.smul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ smul_comm _ _ _
  have zero := T.eq_zero_of_tame_period_relation 𝔪 tame f u eig rel i.1
  have ind := T.linearIndependent_reduced_row read red faithful action expC (a,i.1) (w i.1) (v i.1)
    (weight i.1) (row i.1) (primitive i.1)
  exact Fintype.linearIndependent_iff.mp ind (fun z ↦ c (i.1,z)) zero i.2

/-- Extract the component of a prescribed first-wild row while preserving the
kernel of specialization. The operator is defined on the entire integral line. -/
def HasFirstWildRowProjectors : Prop :=
  ∀ a : Multiplicative A, ∃ Q : Module.End (embValRing (p := p)) V,
    (∀ u, red u = 0 → red (Q u) = 0) ∧
    ∀ x h w, read w = T.action (x,h) (levelProjection 𝔪 LevelPrimeJetImage.rankOneModel.vacElem) →
      Q w = if x.1 = a then w else 0

/-- Integral coefficient projection separates the first wild labels in a relation
over the residue field. Together with the tame and dual-wild row theorem this
gives independence of every reduced CRT weight. -/
theorem CRTWeilLevelBundle.linearIndependent_reduced_weights
    (faithful : Function.Injective read) (periods : HasCRTPeriodAction T read red)
    (projectors : HasFirstWildRowProjectors T read red)
    (tame : ¬ p ∣ Fintype.card (Multiplicative B)) (expC : ∀ h : Multiplicative C, h ^ p = 1)
    (w v : (Multiplicative A × Multiplicative B) × Multiplicative C → V)
    (weight : ∀ i, read (w i) = T.basis i)
    (row : ∀ i, read (v i) = T.action i (levelProjection 𝔪 LevelPrimeJetImage.rankOneModel.vacElem))
    (primitive : ∀ x, red (v (x,1)) ≠ 0) :
    LinearIndependent (IsLocalRing.ResidueField (embValRing (p := p))) (red ∘ w) := by
  classical
  let R := embValRing (p := p)
  let κ := IsLocalRing.ResidueField R
  let m := Fintype.card (Multiplicative C)
  have nz : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have recover (x : Multiplicative A × Multiplicative B) (z : Multiplicative C) :
      ∑ h, integralEvaluation (p := p) h (T.η z)⁻¹ • v (x,h) = (m : R) • w (x,z) := by
    apply faithful
    simp only [map_sum,map_smulₛₗ,map_natCast,weight,row]
    exact (inv_smul_eq_iff₀ nz).mp (T.basis_eq_mean_action x z).symm
  refine Fintype.linearIndependent_iff.mpr fun c rel i ↦ ?_
  obtain ⟨Q,kernel,eigen⟩ := projectors i.1.1
  have select (j : (Multiplicative A × Multiplicative B) × Multiplicative C) :
      Q (w j) = if j.1.1 = i.1.1 then w j else 0 := by
    have scaled : (m : R) • Q (w j) = (m : R) • (if j.1.1 = i.1.1 then w j else 0) := by
      rw [← Q.map_smul, ← recover j.1 j.2,map_sum]
      simp only [map_smul,fun h ↦ eigen j.1 h (v (j.1,h)) (row (j.1,h))]
      split_ifs <;> simp only [recover,smul_zero,Finset.sum_const_zero]
    apply faithful
    exact smul_right_injective _ nz (by simpa only [map_smulₛₗ,map_natCast] using congrArg read scaled)
  choose d hd using fun j ↦ IsLocalRing.residue_surjective (R := R) (c j)
  have lifts (j) : IsLocalRing.residue (embValRing (p := p)) (d j) = c j := hd j
  have zero : red (∑ j, d j • w j) = 0 := by
    simp only [map_sum,map_smulₛₗ,lifts]
    exact rel
  have part := kernel _ zero
  simp only [map_sum,map_smul,map_smulₛₗ,lifts,select,apply_ite, map_zero,
    Fintype.sum_prod_type,smul_zero] at part
  have part' : ∑ t : Multiplicative B, ∑ z : Multiplicative C,
      c ((i.1.1,t),z) • red (w ((i.1.1,t),z)) = 0 := by
    simpa only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using part
  have ind := T.linearIndependent_reduced_tame_dualWild read red faithful periods tame expC i.1.1
    (fun t z ↦ w ((i.1.1,t),z)) (fun t h ↦ v ((i.1.1,t),h))
    (fun t z ↦ weight ((i.1.1,t),z)) (fun t h ↦ row ((i.1.1,t),h)) (fun t ↦ primitive (i.1.1,t))
  exact Fintype.linearIndependent_iff.mp ind (fun j ↦ c ((i.1.1,j.1),j.2))
    (by simpa only [Fintype.sum_prod_type] using part') (i.1.2,i.2)

end DualWildPeriods

end New.GeneralLevelSurj
