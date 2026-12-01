import Lib.General.Geometry.SerreTheorem
import Lib.Shimura.AbelianScheme.CubeAbelianGeometry
import New.Derivatives.Vacuum.IsogenyThetaSection
import New.Derivatives.Vacuum.MarkedGenericFibre

/-! # Specialization of positive powers of a theta line along a valuative arc -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits New New.Space NumberField
open New.Variety
open scoped MonoidalCategory
namespace ERH.VacuumDescent.ThetaPushforward

open Filter

variable {R : Type} [CommRing R] [IsLocalRing R] (A : Over (Spec (.of R)))

/-- Specialize all sections of the indicated line along the residue-field
map of its base ring. -/
def reduceLine {I : Type} (L : LineBundle A.left I) :
    L.H0 R →ₛₗ[IsLocalRing.residue R]
      (L.pull (pullback.fst A.hom (specMap (IsLocalRing.residue R)))).H0
        (X := ((Over.pullback (specMap (IsLocalRing.residue R))).obj A).left) (IsLocalRing.ResidueField R) :=
  pullSections (X := A) (X' := (Over.pullback (specMap (IsLocalRing.residue R))).obj A)
    (IsLocalRing.residue R) pullback.condition rfl

/-- All sections of the high powers of a relative projective embedding on
the residue fibre lift. Serre's spanning theorem is used over the residue
field, so the base ring can be a nondiscrete valuation ring. -/
theorem eventually_surjective_reduceLine_of_embedding [IsAbelianScheme A] {I : Type} [Finite I]
    {L : LineBundle A.left I} (emb : L.IsProjEmbedding A.hom) :
    ∀ᶠ n : ℕ in atTop, Function.Surjective (reduceLine A (L.pow n)) := by
  let k := IsLocalRing.ResidueField R
  let g := specMap (IsLocalRing.residue R)
  let B := (Over.pullback g).obj A
  let π := pullback.fst A.hom g
  let N := L.pull π
  let : IsIntegral B.left := IsAbelianScheme.isIntegral_over_field B
  have hN : N.IsProjEmbedding B.hom := emb.of_isPullback (IsPullback.of_hasPullback ..)
  have serre := eventually_span_coordSection B hN (IsPullback.id_horiz B.hom)
  filter_upwards [serre, eventually_ne_atTop (0 : ℕ)] with n span hn
  let lin := (emb.pow hn).isLinearSystem
  have eqn : (L.pow n).pull π = ((N.pull (𝟙 B.left)).pow n) := LineBundle.pull_pi ..
  have top : Submodule.span k (Set.range (coordSection (X := B) (lin.pull π))) = ⊤ := by
    rw [← eqn] at span
    exact span (lin.pull π)
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← top]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact ⟨coordSection lin j, pullSections_coordSection ..⟩

/-- Surjectivity of reduction of sections depends only on the integral
Picard class. The linear lifts over the two bases can differ by a scalar,
which itself lifts through the residue map. -/
theorem surjective_reduceLine_of_class_eq [IsAbelianScheme A] {I J : Type}
    {L : LineBundle A.left I} {N : LineBundle A.left J} (cls : L.picClass = N.picClass)
    (surj : Function.Surjective (reduceLine A L)) : Function.Surjective (reduceLine A N) := by
  let g := specMap (IsLocalRing.residue R)
  let B := (Over.pullback g).obj A
  let π := pullback.fst A.hom g
  let : IsIntegral B.left := IsAbelianScheme.isIntegral_over_field B
  have constant : HasConstFunctions B.hom := hasConstFunctions_of_isPullback (A := B) (IsPullback.id_horiz _)
  obtain ⟨j, hj⟩ := exists_isSectionLift (L := L) (N := N) (𝟙 A) (by simpa only [Over.id_left, Pic.pull_id] using cls.symm)
  obtain ⟨i, hi⟩ := exists_isSectionLift (L := N.pull π) (N := L.pull π) (𝟙 B)
    (by simpa only [Over.id_left, Pic.pull_id, ← Pic.pull_picClass] using congrArg (Pic.pull π) cls)
  have square : π ≫ A.hom = B.hom ≫ g := pullback.condition
  have hL : IsSectionLift (X := A) (X' := B) (L.pull π) L π (reduceLine A L) :=
    isSectionLift_pullSections (X := A) (X' := B) (IsLocalRing.residue R) square rfl
  have hN : IsSectionLift (X := A) (X' := B) (N.pull π) N π (reduceLine A N) :=
    isSectionLift_pullSections (X := A) (X' := B) (IsLocalRing.residue R) square rfl
  have comp : IsSectionLift (X := A) (X' := B) (L.pull π) L π (i ∘ (reduceLine A N) ∘ j) := by
    simpa only [Over.id_left, Category.id_comp, Category.comp_id, Function.comp_assoc] using hi.comp (hN.comp hj)
  obtain ⟨c, hc⟩ := hL.exists_eq_smul constant comp
  obtain ⟨d, hd⟩ := IsLocalRing.residue_surjective c
  intro v
  obtain ⟨w, hw⟩ := surj (i v)
  refine ⟨d • j w, hi.injective ?_⟩
  rw [map_smulₛₗ, hd, map_smul, ← hw]
  exact (hc w).symm

/-- If the multiplication-by-m class of the signed line embeds the integral
abelian scheme, every special-fibre section in degree n m² lifts for all
sufficiently large n. -/
theorem eventually_surjective_reduceLine_of_multiplication [IsAbelianScheme A] {I J : Type} [Finite J]
    (L : LineBundle A.left I) (par : Pic.ParallelogramLaw (A := A) L.picClass)
    {N : LineBundle A.left J} (emb : N.IsProjEmbedding A.hom) {m : ℕ}
    (cls : N.picClass = (L.pull (m • 𝟙 A).left).picClass) :
    ∀ᶠ n : ℕ in atTop, Function.Surjective (reduceLine A (L.pow (n * m ^ 2))) := by
  filter_upwards [eventually_surjective_reduceLine_of_embedding A emb] with n lifts
  exact surjective_reduceLine_of_class_eq A (by
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow, cls, ← Pic.pull_picClass, pull_nsmul_eq_sq_smul par m, mul_smul]) lifts

open MonoidalCategory CartesianMonoidalCategory

/-- An integral lift after pullback by a tame multiplication gives an
integral lift before that pullback. The normalized torsion trace commutes
with reduction on every affine test scheme of the special fibre. -/
theorem surjective_reduceLine_of_tame_pull {O : Type} [CommRing O] [ValuativeArc O]
    (A : Over (Spec (.of O))) [IsAbelianScheme A] {V : Type} [FinComplexSpace V]
    (u : Uniformisation A V) {g : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    {m : ℕ} (unit : IsUnit (m : O)) (hm : m ≠ 0) {I : Type} (L : LineBundle A.left I)
    (lift : Function.Surjective (reduceLine A (L.pull (m • 𝟙 A).left))) :
    Function.Surjective (reduceLine A L) := by
  let k := IsLocalRing.ResidueField O
  let ρ := specMap (IsLocalRing.residue O)
  let B := (Over.pullback ρ).obj A
  let j := pullback.fst A.hom ρ
  let f := m • 𝟙 A
  let f₀ := m • 𝟙 B
  let N := L.pull f.left
  let C := L.pull j
  let T := {a : 𝟙_ _ ⟶ A // m • a = 0}
  have card : Nat.card T = m ^ (Module.finrank ℂ V * 2) := u.card_torsion hm
  have : Finite T := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero _ hm))
  let := Fintype.ofFinite T
  have cUnit : IsUnit (Fintype.card T : k) := by
    rw [← Nat.card_eq_fintype_card, card, Nat.cast_pow]
    exact (by simpa using unit.map (IsLocalRing.residue O) : IsUnit (m : k)).pow _
  have bc := isGroupBaseChange_counit (O := ℤ) (A := A) ρ
  have commute : f₀.left ≫ j = j ≫ f.left := bc.nsmul_id_comp m
  have pullEq : N.pull j = C.pull f₀.left := congrArg L.pull commute.symm
  let mult : C.H0 (X := B.left) k →ₗ[k] (N.pull j).H0 (X := B.left) k :=
    pullSections (X := B) (X' := B) (.id k) (by simp) pullEq
  have isog := (finiteEtale_nsmul_of_unit (A := B)
    ((smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback (IsPullback.of_hasPullback A.hom ρ) dim)
    (m := m) (by simpa using unit.map (IsLocalRing.residue O))).1
  have inject := (isSectionLift_pullSections (X := B) (X' := B) (RingHom.id k) (by simp)
    (f := f₀.left) pullEq).injective
  intro s
  obtain ⟨w, hw⟩ := lift (mult s)
  obtain ⟨v, hv⟩ := exists_tameTraceSection dim unit L w
  have traced : reduceLine A L v = (Fintype.card T : k) • s := by
    apply inject
    change mult (reduceLine A L v) = mult ((Fintype.card T : k) • s)
    rw [map_smul]
    apply H0_ext
    intro i _ _ D x hit
    let y := x ≫ j
    have read (a : T) :
        w.val i D (y ≫ (translation a.val).left) = s.val i D (x ≫ f₀.left) := by
      let b := bc.pullSection a.val
      have back : (x ≫ (translation b).left) ≫ j = y ≫ (translation a.val).left := by
        have comp : (translation b).left ≫ j = j ≫ (translation a.val).left := bc.translation_comp a.val
        exact (Category.assoc ..).trans ((congrArg (x ≫ ·) comp).trans (Category.assoc ..).symm)
      have killed : m • b = 0 := by
        change m • bc.pullSection a.val = 0
        rw [← map_nsmul, a.property, map_zero]
      have orbit : translation b ≫ f₀ = f₀ := translation_comp_nsmul_of_killed killed
      have eq := congrArg (fun h : (N.pull j).H0 (X := B.left) k ↦ h.val i D (x ≫ (translation b).left)) hw
      change w.val i D ((x ≫ (translation b).left) ≫ j) = s.val i D ((x ≫ (translation b).left) ≫ f₀.left) at eq
      have same : (x ≫ (translation b).left) ≫ f₀.left = x ≫ f₀.left :=
        (Category.assoc ..).trans (congrArg (fun h : B ⟶ B ↦ x ≫ h.left) orbit)
      rwa [back, same] at eq
    have eq := hv i D y
    rw [Finset.sum_congr rfl (fun a _ ↦ read a), Finset.sum_const, Finset.card_univ] at eq
    change v.val i D ((x ≫ f₀.left) ≫ j) = (Spec.preimage (x ≫ B.hom)).hom (Fintype.card T : k) * s.val i D (x ≫ f₀.left)
    rw [Category.assoc, commute, ← Category.assoc]
    simpa only [map_natCast, nsmul_eq_mul] using eq
  exact (Submodule.smul_mem_iff_of_isUnit (reduceLine A L).range cUnit).mp
    (show (Fintype.card T : k) • s ∈ (reduceLine A L).range from ⟨v, traced⟩)

/-- On an arc where a tame multiplication class embeds, every positive
power of the signed line specializes onto all its residue sections. -/
theorem surjective_reduceLine_of_tame_embedding {O : Type} [CommRing O] [ValuativeArc O]
    (A : Over (Spec (.of O))) [IsAbelianScheme A] {g : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    {I J : Type} [Finite J] (L : LineBundle A.left I) (par : L.picClass.ParallelogramLaw)
    {M : LineBundle A.left J} (emb : M.IsProjEmbedding A.hom) {d : ℕ} (hd : 0 < d)
    (tame : IsUnit (d : O)) (cls : M.picClass = (L.pull (d • 𝟙 A).left).picClass)
    {n : ℕ} (hn : 0 < n) : Function.Surjective (reduceLine A (L.pow n)) := by
  have bc := isGroupBaseChange_counit (O := ℤ) (A := A) (ValuativeArc.genericPt (O := O))
  obtain ⟨u⟩ := (emb.of_isPullback bc.isPullback).nonempty_uniformisation
    ((smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback bc.isPullback dim)
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 (eventually_surjective_reduceLine_of_multiplication A L par emb cls)
  obtain ⟨c, hc, cu⟩ : ∃ c : ℕ, b + 1 ≤ c ∧ IsUnit (c : O) := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (-((b + 1 : ℕ) : O)) with h | h
    · exact ⟨b + 1, le_rfl, by simpa only [neg_neg] using h.neg⟩
    · exact ⟨b + 2, by omega, by
        convert h using 1
        push_cast
        ring⟩
  have hc0 : 0 < c := by omega
  have high := hb (n * c ^ 2) (by nlinarith [Nat.le_mul_of_pos_left (c ^ 2) hn, Nat.le_mul_of_pos_left c hc0])
  apply surjective_reduceLine_of_tame_pull A (uniformisationOfComplexFibre bc u) dim (m := d * c) (by simpa using tame.mul cu)
    (Nat.mul_ne_zero hd.ne' hc0.ne')
  apply surjective_reduceLine_of_class_eq A (L := L.pow (n * c ^ 2 * d ^ 2)) _ high
  rw [LineBundle.picClass_pow, ← Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul,
    pull_nsmul_eq_sq_smul par, smul_smul]
  congr 1
  ring

/-- Surjectivity on sections is the same in every cartesian presentation
of the residue fibre. -/
theorem surjective_pullSections_of_reduceLine {R : Type} [CommRing R] [IsLocalRing R]
    {A : Over (Spec (.of R))} {I : Type} (L : LineBundle A.left I)
    {Y : Over (Spec (.of (IsLocalRing.ResidueField R)))} {j : Y.left ⟶ A.left}
    (sq : IsPullback j Y.hom A.hom (specMap (IsLocalRing.residue R))) {N : LineBundle Y.left I}
    (eqn : N = L.pull j) (surj : Function.Surjective (reduceLine A L)) :
    Function.Surjective (pullSections (X := A) (X' := Y) (IsLocalRing.residue R) sq.w eqn) := by
  subst N
  let k := IsLocalRing.ResidueField R
  let r := specMap (IsLocalRing.residue R)
  let B := (Over.pullback r).obj A
  let f := pullback.fst A.hom r
  have overBase : sq.isoPullback.inv ≫ Y.hom = B.hom ≫ specMap (RingHom.id k) := by
    rw [show specMap (RingHom.id k) = 𝟙 _ from Spec.map_id _, Category.comp_id]
    exact sq.isoPullback_inv_snd
  have eqL : L.pull f = (L.pull j).pull sq.isoPullback.inv := by
    rw [← LineBundle.pull_comp, sq.isoPullback_inv_fst]
  intro w
  obtain ⟨v, hv⟩ := surj (pullSections (X := Y) (X' := B) (.id k) overBase eqL w)
  refine ⟨v, H0_ext fun {i} _ _ D x _ ↦ ?_⟩
  have h := congrArg (fun s : (L.pull f).H0 (X := B.left) k ↦ s.val i D (x ≫ sq.isoPullback.hom)) hv
  change v.val i D ((x ≫ sq.isoPullback.hom) ≫ f) = w.val i D ((x ≫ sq.isoPullback.hom) ≫ sq.isoPullback.inv) at h
  have back : sq.isoPullback.hom ≫ f = j := sq.isoPullback_hom_fst
  change v.val i D (x ≫ j) = w.val i D x
  simpa only [Category.assoc, back, Iso.hom_inv_id, Category.comp_id] using h

end ERH.VacuumDescent.ThetaPushforward
