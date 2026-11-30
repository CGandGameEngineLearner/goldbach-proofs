import Lib.Shimura.ThetaGroup
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Integral coefficients of a section along a diagonalizable group

A section of the level line pulled back to `A × Spec R[P]` has a coefficient
section on `A` for every character label in `P`. Coefficients are computed on
ring-valued points and glue over the original integral base.
-/

noncomputable section

namespace New.DiagonalizableSectionWeights

open CategoryTheory AlgebraicGeometry

variable {R P : Type} [CommRing R] [CommGroup P]
  {A : Over (Spec (CommRingCat.of R))}
  {Z : Over (Spec (CommRingCat.of (MonoidAlgebra R P)))}
  (j : Z.left ⟶ A.left) (cart : IsPullback j Z.hom A.hom (specMap (algebraMap R (MonoidAlgebra R P))))

private theorem groupBase_square {B : CommRingCat} (x : Spec B ⟶ A.left) :
    (specMap (algebraMap B (MonoidAlgebra B P)) ≫ x) ≫ A.hom =
      specMap (MonoidAlgebra.mapRingHom P (Spec.preimage (x ≫ A.hom)).hom) ≫
        specMap (algebraMap R (MonoidAlgebra R P)) := by
  rw [Category.assoc]
  conv_lhs => rhs; rw [← Spec.map_preimage (x ≫ A.hom)]
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change algebraMap B (MonoidAlgebra B P) _ = MonoidAlgebra.mapRingHom P _ (algebraMap R _ r)
  simp [MonoidAlgebra.coe_algebraMap]
  rfl

/-- Extend a point to its group algebra with the universal character. -/
def universalPoint {B : CommRingCat} (x : Spec B ⟶ A.left) :
    Spec (CommRingCat.of (MonoidAlgebra B P)) ⟶ Z.left :=
  cart.lift _ _ (groupBase_square (P := P) x)

theorem universalPoint_fst {B : CommRingCat} (x : Spec B ⟶ A.left) :
    universalPoint j cart x ≫ j = specMap (algebraMap B (MonoidAlgebra B P)) ≫ x :=
  cart.lift_fst _ _ _

theorem universalPoint_snd {B : CommRingCat} (x : Spec B ⟶ A.left) :
    universalPoint j cart x ≫ Z.hom =
      specMap (MonoidAlgebra.mapRingHom P (Spec.preimage (x ≫ A.hom)).hom) :=
  cart.lift_snd _ _ _

private theorem universalPoint_natural {B C : CommRingCat} (φ : B ⟶ C) (x : Spec B ⟶ A.left) :
    universalPoint j cart (Spec.map φ ≫ x) =
      specMap (MonoidAlgebra.mapRingHom P φ.hom) ≫ universalPoint j cart x := by
  apply cart.hom_ext
  · rw [universalPoint_fst, Category.assoc, universalPoint_fst, ← Category.assoc, ← Category.assoc]
    congr 1
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change algebraMap C (MonoidAlgebra C P) (φ r) = MonoidAlgebra.mapRingHom P _ (algebraMap B _ r)
    simp [MonoidAlgebra.coe_algebraMap]
  · simp only [Category.assoc, universalPoint_snd]
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    change MonoidAlgebra.mapRingHom P (Spec.preimage (Spec.map φ ≫ (x ≫ A.hom))).hom = _
    rw [Spec.preimage_comp, Spec.preimage_map]
    exact MonoidAlgebra.mapRingHom_comp _ _

variable {ι : Type} (L : LineBundle A.left ι)

private theorem inFrame {B : CommRingCat} {x : Spec B ⟶ A.left} {i : ι}
    (hx : LandsIn x (L.opens i)) : LandsIn (universalPoint j cart x) ((L.pull j).opens i) := by
  change LandsIn (universalPoint j cart x ≫ j) (L.opens i)
  rw [universalPoint_fst]
  exact hx.comp _

/-- Coefficient of a universal translated section, in the integral level line.
This construction also applies when the residue characteristic divides the
order of the diagonalizable group. -/
def weightSection (S : (L.pull j).H0 (MonoidAlgebra R P)) (a : P) : L.H0 R := by
  classical
  let v : ι → PointFn A.left := fun i B x ↦ if LandsIn x (L.opens i) then
    (S.val i _ (universalPoint j cart x)).coeff a else 0
  refine ⟨v, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro i B C φ x hx
    simp only [v, ite_eq_left hx, ite_eq_left (hx.comp (Spec.map φ)), universalPoint_natural]
    rw [S.prop.1.1 i (CommRingCat.ofHom (MonoidAlgebra.mapRingHom P φ.hom)) _
      (inFrame j cart L hx)]
    exact MonoidAlgebra.coeff_mapRingHom _ _ _
  · intro i i' B x hi hi'
    simp only [v, ite_eq_left hi, ite_eq_left hi']
    rw [S.prop.1.2 i i' _ _ (inFrame j cart L hi) (inFrame j cart L hi')]
    change ((L.transition i i' _ (universalPoint j cart x ≫ j)) * _).coeff a = _
    rw [universalPoint_fst]
    have hr := L.regular i i' (CommRingCat.ofHom (algebraMap B (MonoidAlgebra B P))) x
      (landsIn_inf.mpr ⟨hi, hi'⟩)
    rw [hr]
    exact MonoidAlgebra.coeff_single_one_mul ..
  · intro i B x hx
    simp [v, hx]

theorem weightSection_apply (S : (L.pull j).H0 (MonoidAlgebra R P)) (a : P)
    (i : ι) (B : CommRingCat) (x : Spec B ⟶ A.left) (hi : LandsIn x (L.opens i)) :
    (weightSection j cart L S a).val i B x = (S.val i _ (universalPoint j cart x)).coeff a := by
  classical
  simp [weightSection, hi]

/-- Evaluate the same geometric section after choosing any character. The
result is its integral coefficient sections weighted by that character.
No division by the group order occurs in this identity. -/
theorem characterValue_eq_sum_weights [Fintype P] (S : (L.pull j).H0 (MonoidAlgebra R P))
    (i : ι) (B : CommRingCat) (x : Spec B ⟶ A.left) (hi : LandsIn x (L.opens i))
    (χ : P →* B) :
    S.val i B (specMap (MonoidAlgebra.lift B B P χ).toRingHom ≫ universalPoint j cart x) =
      ∑ a : P, χ a * (weightSection j cart L S a).val i B x := by
  classical
  let ψ : CommRingCat.of (MonoidAlgebra B P) ⟶ B := CommRingCat.ofHom (MonoidAlgebra.lift B B P χ).toRingHom
  refine (S.prop.1.1 i ψ _ (inFrame j cart L hi)).trans ?_
  change MonoidAlgebra.lift B B P χ _ = _
  simp [MonoidAlgebra.lift_apply', Finsupp.sum_fintype, weightSection_apply j cart L S _ i B x hi, mul_comm]

private abbrev charEval {B : Type} [CommRing B] (χ : P →* B) : MonoidAlgebra B P →+* B :=
  (MonoidAlgebra.lift B B P χ).toRingHom

private theorem charEval_base {B : CommRingCat} (χ : P →* B) :
    specMap (charEval χ) ≫ specMap (algebraMap B (MonoidAlgebra B P)) = 𝟙 _ := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (MonoidAlgebra.lift B B P χ).comp_algebraMap

private theorem charEval_map {B : CommRingCat} (φ : R →+* B) (χ : P →* R) :
    (charEval (φ.toMonoidHom.comp χ)).comp (MonoidAlgebra.mapRingHom P φ) = φ.comp (charEval χ) := by
  apply RingHom.ext
  intro v
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single a r => simp [charEval]

/-- A character over the ground ring gives a section of the group-algebra base change. -/
def characterPoint (χ : P →* R) : A.left ⟶ Z.left :=
  cart.lift (𝟙 A.left) (A.hom ≫ specMap (charEval χ)) (by
    rw [Category.assoc, charEval_base (B := CommRingCat.of R), Category.comp_id, Category.id_comp])

private theorem characterPoint_fst (χ : P →* R) : characterPoint j cart χ ≫ j = 𝟙 A.left :=
  cart.lift_fst _ _ _

private theorem characterPoint_snd (χ : P →* R) :
    characterPoint j cart χ ≫ Z.hom = A.hom ≫ specMap (charEval χ) := cart.lift_snd _ _ _

private theorem characterPoint_eval (χ : P →* R) {B : CommRingCat} (x : Spec B ⟶ A.left) :
    x ≫ characterPoint j cart χ =
      specMap (charEval ((Spec.preimage (x ≫ A.hom)).hom.toMonoidHom.comp χ)) ≫ universalPoint j cart x := by
  apply cart.hom_ext
  · simp only [Category.assoc, characterPoint_fst, universalPoint_fst, Category.comp_id]
    rw [← Category.assoc, charEval_base]
    exact (Category.id_comp x).symm
  · simp only [Category.assoc, characterPoint_snd, universalPoint_snd]
    rw [← Category.assoc]
    conv_lhs => lhs; rw [← Spec.map_preimage (x ≫ A.hom)]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact (charEval_map (Spec.preimage (x ≫ A.hom)).hom χ).symm

/-- Specialize the whole section along a ground-ring character. -/
def sectionAtCharacter (χ : P →* R) (S : (L.pull j).H0 (MonoidAlgebra R P)) : L.H0 R :=
  Variety.pullSections (charEval χ) (characterPoint_snd j cart χ)
    (show L = (L.pull j).pull (characterPoint j cart χ) by
      rw [← LineBundle.pull_comp, characterPoint_fst]; rfl) S

/-- The full section identity for physical vacuum translates, in the integral
lattice and with no choices of generators of its weight submodules. -/
theorem sectionAtCharacter_eq_sum [Fintype P] (χ : P →* R) (S : (L.pull j).H0 (MonoidAlgebra R P)) :
    sectionAtCharacter j cart L χ S = ∑ a : P, χ a • weightSection j cart L S a := by
  classical
  ext i B x
  by_cases hx : LandsIn x (L.opens i)
  · change S.val i B (x ≫ characterPoint j cart χ) = _
    rw [characterPoint_eval j cart χ x, characterValue_eq_sum_weights j cart L S i B x hx]
    simp [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    rfl
  · exact ((sectionAtCharacter j cart L χ S).prop.2 i B x hx).trans
      ((∑ a : P, χ a • weightSection j cart L S a).prop.2 i B x hx).symm

variable (U : Module.End (MonoidAlgebra R P) ((L.pull j).H0 (MonoidAlgebra R P)))

/-- Translate a level section by the chosen lifted universal group element. -/
def universalTranslate (s : L.H0 R) : (L.pull j).H0 (MonoidAlgebra R P) :=
  U (Variety.pullSections (algebraMap R (MonoidAlgebra R P)) cart.w rfl s)

/-- Specializing the universal lift gives an actual section lift on the
integral model, with the two changes of base cancelling. -/
theorem specializedTranslate_isSectionLift (F : Z ⟶ Z)
    (hU : Variety.IsSectionLift (L.pull j) (L.pull j) F.left U) (χ : P →* R) :
    Variety.IsSectionLift L L (characterPoint j cart χ ≫ F.left ≫ j)
      (fun s ↦ sectionAtCharacter j cart L χ (universalTranslate j cart L U s)) := by
  have hj := Variety.isSectionLift_pullSections (L := L) (algebraMap R (MonoidAlgebra R P)) cart.w rfl
  have ht := Variety.isSectionLift_pullSections (L := L.pull j) (charEval χ) (characterPoint_snd j cart χ)
    (show L = (L.pull j).pull (characterPoint j cart χ) by
      rw [← LineBundle.pull_comp, characterPoint_fst]; rfl)
  exact ht.comp (hU.comp hj)

/-- Evaluation of the lifted translation at a ring-valued character is
linear over the original base. -/
def specializedOperator (χ : P →* R) : Module.End R (L.H0 R) :=
    { toFun := fun s ↦ sectionAtCharacter j cart L χ (universalTranslate j cart L U s)
      map_add' := fun s t ↦ by simp only [sectionAtCharacter,universalTranslate,map_add]
      map_smul' := fun r s ↦ by
        simp only [sectionAtCharacter,universalTranslate,map_smulₛₗ]
        change MonoidAlgebra.lift R R P χ (algebraMap R _ r) • _ = r • _
        rw [(MonoidAlgebra.lift R R P χ).commutes]
        rfl }

/-- A geometric automorphism over the character algebra specializes to an
automorphism of the integral model, with its original section lift. -/
theorem exists_specializedAutomorphism (F : Z ≅ Z)
    (hU : Variety.IsSectionLift (L.pull j) (L.pull j) F.hom.left U) (χ : P →* R) :
    ∃ (f : A ≅ A) (V : Module.End R (L.H0 R)), Variety.IsSectionLift L L f.hom.left V ∧
      ∀ s, V s = sectionAtCharacter j cart L χ (universalTranslate j cart L U s) := by
  let q := characterPoint j cart χ
  have fst : q ≫ j = 𝟙 _ := characterPoint_fst j cart χ
  have snd : q ≫ Z.hom = A.hom ≫ specMap (charEval χ) := characterPoint_snd j cart χ
  let spec (f : Z ⟶ Z) : A ⟶ A := Over.homMk (q ≫ f.left ≫ j) (by
    calc (q ≫ f.left ≫ j) ≫ A.hom = q ≫ f.left ≫ Z.hom ≫ specMap (algebraMap R (MonoidAlgebra R P)) := by simp only [Category.assoc,cart.w]
         _ = q ≫ j ≫ A.hom := by rw [Over.w_assoc,cart.w]
         _ = A.hom := by rw [← Category.assoc,fst,Category.id_comp])
  have back (f : Z ⟶ Z) : (spec f).left ≫ q = q ≫ f.left := by
    apply cart.hom_ext
    · change (q ≫ f.left ≫ j) ≫ q ≫ j = (q ≫ f.left) ≫ j
      simp only [fst,Category.comp_id,Category.assoc]
    · rw [Category.assoc,snd,← Category.assoc,(spec f).w,← snd,Category.assoc,f.w]
  have cancel (f g : Z ⟶ Z) (fg : f ≫ g = 𝟙 Z) : spec f ≫ spec g = 𝟙 A := by
    apply Over.OverMorphism.ext
    change (spec f).left ≫ q ≫ g.left ≫ j = 𝟙 _
    rw [← Category.assoc,back,Category.assoc,← Category.assoc f.left,← Over.comp_left,fg,Over.id_left,Category.id_comp,fst]
  let f : A ≅ A := ⟨spec F.hom,spec F.inv,cancel _ _ F.hom_inv_id,cancel _ _ F.inv_hom_id⟩
  let V := specializedOperator j cart L U χ
  exact ⟨f,V,specializedTranslate_isSectionLift j cart L U F.hom hU χ,fun _ ↦ rfl⟩

/-- The integral vacuum-character identity after any scalar-compatible
generic realization. These coefficient sections can be used as the columns
`e` of the physical jet matrix. -/
theorem realized_vacuum_weights [Fintype P] {K W : Type*} [CommRing K] [Algebra R K]
    [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]
    (generic : L.H0 R →ₗ[R] W) (s : L.H0 R) (χ : P →* R) :
    generic (sectionAtCharacter j cart L χ (universalTranslate j cart L U s)) =
      ∑ a : P, algebraMap R K (χ a) • generic (weightSection j cart L (universalTranslate j cart L U s) a) := by
  rw [sectionAtCharacter_eq_sum, map_sum]
  simp only [map_smul, algebraMap_smul]

/-- The coefficient projector on actual integral level sections, defined by
the universal lift and the coefficient extraction. -/
def weightProjector (a : P) : L.H0 R →ₗ[R] L.H0 R where
  toFun s := weightSection j cart L (universalTranslate j cart L U s) a
  map_add' s v := by
    ext i B x
    by_cases hx : LandsIn x (L.opens i)
    · change (weightSection j cart L (universalTranslate j cart L U (s+v)) a).val i B x =
        (weightSection j cart L (universalTranslate j cart L U s) a).val i B x +
        (weightSection j cart L (universalTranslate j cart L U v) a).val i B x
      simp [weightSection_apply j cart L _ a i B x hx, universalTranslate, map_add]
    · exact ((weightSection j cart L (universalTranslate j cart L U (s+v)) a).prop.2 _ _ _ hx).trans
        ((weightSection j cart L (universalTranslate j cart L U s) a +
          weightSection j cart L (universalTranslate j cart L U v) a).prop.2 _ _ _ hx).symm
  map_smul' r s := by
    ext i B x
    by_cases hx : LandsIn x (L.opens i)
    · change (weightSection j cart L (universalTranslate j cart L U (r • s)) a).val i B x =
        (r • weightSection j cart L (universalTranslate j cart L U s) a).val i B x
      rw [Variety.H0_smul, weightSection_apply _ _ _ _ _ _ _ _ hx, weightSection_apply _ _ _ _ _ _ _ _ hx]
      have hr : universalTranslate j cart L U (r • s) =
          algebraMap R (MonoidAlgebra R P) r • universalTranslate j cart L U s := by
        simp [universalTranslate]
      rw [hr, Variety.H0_smul, universalPoint_snd]
      simp [specMap, MonoidAlgebra.coe_algebraMap]
    · exact ((weightSection j cart L (universalTranslate j cart L U (r • s)) a).prop.2 _ _ _ hx).trans
        ((r • weightSection j cart L (universalTranslate j cart L U s) a).prop.2 _ _ _ hx).symm

/-- On a section with scheme-theoretic character `a`, the projector to
`b` is the Kronecker delta, even if the field has only the trivial p-power
root of unity. The eigencondition is tested at the universal element. -/
theorem weightProjector_on_character [DecidableEq P] (a b : P) (s : L.H0 R)
    (eigen : universalTranslate j cart L U s = MonoidAlgebra.single a (1:R) •
      Variety.pullSections (algebraMap R (MonoidAlgebra R P)) cart.w rfl s) :
    weightProjector j cart L U b s = if a = b then s else 0 := by
  ext i B x
  by_cases hx : LandsIn x (L.opens i)
  · change (weightSection j cart L (universalTranslate j cart L U s) b).val i B x = _
    have scal : (Spec.preimage (universalPoint j cart x ≫ Z.hom)).hom (MonoidAlgebra.single a (1:R)) =
        MonoidAlgebra.single a (1:B) := by
      rw [universalPoint_snd]
      simp [specMap]
    rw [weightSection_apply _ _ _ _ _ _ _ _ hx, eigen, Variety.H0_smul, scal]
    change (MonoidAlgebra.single a (1:B) *
      s.val i _ (universalPoint j cart x ≫ j)).coeff b = _
    rw [universalPoint_fst, s.prop.1.1 i (CommRingCat.ofHom (algebraMap B (MonoidAlgebra B P))) x hx]
    by_cases hab : a = b <;> simp [MonoidAlgebra.coe_algebraMap, hab]
    rfl
  · exact ((weightProjector j cart L U b s).prop.2 i B x hx).trans
      ((if a = b then s else 0).prop.2 i B x hx).symm

section BaseChange

variable {R' : Type} [CommRing R'] (ρ : R →+* R')
  {A' : Over (Spec (CommRingCat.of R'))}
  {Z' : Over (Spec (CommRingCat.of (MonoidAlgebra R' P)))}
  (iA : A'.left ⟶ A.left) (hiA : iA ≫ A.hom = A'.hom ≫ specMap ρ)
  (j' : Z'.left ⟶ A'.left)
  (cart' : IsPullback j' Z'.hom A'.hom (specMap (algebraMap R' (MonoidAlgebra R' P))))

private theorem groupBase_natural :
    specMap (MonoidAlgebra.mapRingHom P ρ) ≫ specMap (algebraMap R (MonoidAlgebra R P)) =
      specMap (algebraMap R' (MonoidAlgebra R' P)) ≫ specMap ρ := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change MonoidAlgebra.mapRingHom P ρ (algebraMap R _ r) = algebraMap R' _ (ρ r)
  simp [MonoidAlgebra.coe_algebraMap]

/-- The map between group-algebra base changes induced by a map of models. -/
def mapGroupBase : Z'.left ⟶ Z.left :=
  cart.lift (j' ≫ iA) (Z'.hom ≫ specMap (MonoidAlgebra.mapRingHom P ρ)) (by
    rw [Category.assoc, hiA, ← Category.assoc, cart'.w, Category.assoc, Category.assoc, groupBase_natural])

private theorem mapGroupBase_fst : mapGroupBase j cart ρ iA hiA j' cart' ≫ j = j' ≫ iA :=
  cart.lift_fst _ _ _

private theorem mapGroupBase_snd :
    mapGroupBase j cart ρ iA hiA j' cart' ≫ Z.hom = Z'.hom ≫ specMap (MonoidAlgebra.mapRingHom P ρ) :=
  cart.lift_snd _ _ _

private theorem map_universalPoint {B : CommRingCat} (x : Spec B ⟶ A'.left) :
    universalPoint j' cart' x ≫ mapGroupBase j cart ρ iA hiA j' cart' =
      universalPoint j cart (x ≫ iA) := by
  apply cart.hom_ext
  · simp only [Category.assoc, mapGroupBase_fst, universalPoint_fst]
    rw [← Category.assoc, universalPoint_fst, Category.assoc]
  · simp only [Category.assoc, mapGroupBase_snd, universalPoint_snd]
    rw [← Category.assoc, universalPoint_snd]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    change (MonoidAlgebra.mapRingHom P (Spec.preimage (x ≫ A'.hom)).hom).comp
      (MonoidAlgebra.mapRingHom P ρ) = MonoidAlgebra.mapRingHom P (Spec.preimage ((x ≫ iA) ≫ A.hom)).hom
    rw [← MonoidAlgebra.mapRingHom_comp, Category.assoc, hiA, ← Category.assoc, Spec.preimage_comp,
      Spec.preimage_map]
    rfl

/-- Pull the universal section to the new model with its induced group
parameters. Both the line and the section are pulled back geometrically. -/
def pullUniversalSection (S : (L.pull j).H0 (MonoidAlgebra R P)) :
    ((L.pull iA).pull j').H0 (MonoidAlgebra R' P) :=
  Variety.pullSections (MonoidAlgebra.mapRingHom P ρ) (mapGroupBase_snd j cart ρ iA hiA j' cart')
    (show (L.pull iA).pull j' = (L.pull j).pull (mapGroupBase j cart ρ iA hiA j' cart') by
      rw [← LineBundle.pull_comp, ← LineBundle.pull_comp, mapGroupBase_fst]) S

/-- Integral weight extraction commutes with arbitrary scalar change,
including reduction at the wild level prime. -/
theorem pull_weightSection (S : (L.pull j).H0 (MonoidAlgebra R P)) (a : P) :
    Variety.pullSections ρ hiA rfl (weightSection j cart L S a) =
      weightSection j' cart' (L.pull iA) (pullUniversalSection j cart L ρ iA hiA j' cart' S) a := by
  ext i B x
  by_cases hx : LandsIn x ((L.pull iA).opens i)
  · have hx' : LandsIn (x ≫ iA) (L.opens i) := hx
    change (weightSection j cart L S a).val i B (x ≫ iA) = _
    rw [weightSection_apply _ _ _ _ _ _ _ _ hx', weightSection_apply _ _ _ _ _ _ _ _ hx]
    change _ = (S.val i _ (universalPoint j' cart' x ≫ mapGroupBase j cart ρ iA hiA j' cart')).coeff a
    rw [map_universalPoint]
  · exact ((Variety.pullSections ρ hiA rfl (weightSection j cart L S a)).prop.2 i B x hx).trans
      ((weightSection j' cart' (L.pull iA) (pullUniversalSection j cart L ρ iA hiA j' cart' S) a).prop.2 i B x hx).symm


/-- The coefficient operator of a geometric translate preserves the kernel of
arbitrary base change. In particular it acts on liftable special-fibre sections
even when the diagonalizable translation group is nonreduced there. -/
theorem weightProjector_baseChange_zero (sqA : IsPullback iA A'.hom A.hom (specMap ρ))
    (F : Z ⟶ Z) (lift : Variety.IsSectionLift (L.pull j) (L.pull j) F.left U)
    (a : P) (s : L.H0 R) (zero : Variety.pullSections (L := L) ρ hiA rfl s = 0) :
    Variety.pullSections (L := L) ρ hiA rfl (weightProjector j cart L U a s) = 0 := by
  let Z' := (Over.pullback (specMap (algebraMap R' (MonoidAlgebra R' P)))).obj A'
  let j' : Z'.left ⟶ A'.left := Limits.pullback.fst _ _
  have sq : IsPullback j' Z'.hom A'.hom (specMap (algebraMap R' (MonoidAlgebra R' P))) :=
    .of_hasPullback _ _
  let k := mapGroupBase j cart ρ iA hiA j' sq
  have overBase : (k ≫ F.left ≫ j) ≫ A.hom = (j' ≫ A'.hom) ≫ specMap ρ := by
    calc
      _ = k ≫ F.left ≫ Z.hom ≫ specMap (algebraMap R (MonoidAlgebra R P)) := by
        simp only [Category.assoc,cart.w]
      _ = (k ≫ j) ≫ A.hom := by rw [Category.assoc,cart.w,F.w_assoc]
      _ = _ := by rw [mapGroupBase_fst,Category.assoc,hiA,Category.assoc]
  let g := sqA.lift (k ≫ F.left ≫ j) (j' ≫ A'.hom) overBase
  have gi : g ≫ iA = k ≫ F.left ≫ j := sqA.lift_fst _ _ _
  let S := universalTranslate j cart L U s
  have killed : pullUniversalSection j cart L ρ iA hiA j' sq S = 0 := by
    obtain ⟨u,_,eqn⟩ := lift
    refine Variety.H0_ext fun {i} hr hz ↦ hr.ext_of_dominant (𝟙 _) hz ((L.pull iA).pull g)
      fun l B x hx hl ↦ ?_
    simp only [Category.comp_id] at hx hl ⊢
    have hi : LandsIn (x ≫ k) ((L.pull j).opens i) := by
      change LandsIn x (((L.pull iA).pull j').opens i) at hx
      change LandsIn (x ≫ k) (j ⁻¹ᵁ L.opens i)
      apply landsIn_preimage.mpr
      simpa only [k,Category.assoc,mapGroupBase_fst] using landsIn_preimage.mp (landsIn_preimage.mp hx)
    have ha := landsIn_preimage.mp (landsIn_preimage.mp hl)
    have hleft : ((x ≫ k) ≫ F.left) ≫ j = (x ≫ g) ≫ iA := by simp only [Category.assoc,gi]
    change (U (Variety.pullSections (L := L) (algebraMap R (MonoidAlgebra R P)) cart.w rfl s)).val i B (x ≫ k) = 0
    rw [eqn _ i l B (x ≫ k) hi (landsIn_preimage.mpr (hleft ▸ ha))]
    change _ * s.val l B (((x ≫ k) ≫ F.left) ≫ j) = 0
    have z := congrArg (fun w : (L.pull iA).H0 R' ↦ w.val l B (x ≫ g)) zero
    change s.val l B ((x ≫ g) ≫ iA) = 0 at z
    rw [hleft,z,mul_zero]
  change Variety.pullSections ρ hiA rfl (weightSection j cart L S a) = 0
  rw [pull_weightSection j cart L ρ iA hiA j' sq, killed]
  ext i B x
  by_cases hx : LandsIn x ((L.pull iA).opens i)
  · rw [weightSection_apply _ _ _ _ _ _ _ _ hx]
    rfl
  · exact ((weightSection j' sq (L.pull iA) 0 a).prop.2 i B x hx)

end BaseChange

end New.DiagonalizableSectionWeights

end
