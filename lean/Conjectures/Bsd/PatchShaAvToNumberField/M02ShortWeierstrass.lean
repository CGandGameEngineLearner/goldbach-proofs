import Mathlib

/-!
Reduction from general elliptic Weierstrass curves over characteristic zero fields
to short Weierstrass normal form, preserving the discrete Galois representation
on Kbar-points.
-/

noncomputable section

namespace Conjectures.Bsd.PatchShaAvToNumberFieldProof

open CategoryTheory Topology TopRep
open scoped Classical

def geoRep (K : Type) [Field K] (E : WeierstrassCurve.Affine K) :
    TopRep ℤ (Field.absoluteGaloisGroup K) :=
  letI : TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥
  letI : DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
  let act := fun σ : Field.absoluteGaloisGroup K =>
    (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom :
        (E.baseChange (AlgebraicClosure K)).Point →+
        (E.baseChange (AlgebraicClosure K)).Point).toIntLinearMap,
      continuous_of_discreteTopology⟩ :
      (E.baseChange (AlgebraicClosure K)).Point →L[ℤ]
        (E.baseChange (AlgebraicClosure K)).Point)
  TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
    (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))

private lemma vc_equation {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
    (r s t : F) (x y : F) :
    (WeierstrassCurve.VariableChange.mk 1 r s t • W).toAffine.Equation
      (x - r) (y - s * (x - r) - t) ↔ W.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.Affine.equation_iff']
  simp only [WeierstrassCurve.variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
  constructor <;> intro h <;> linear_combination h

private lemma vc_negY {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
    (r s t : F) (x y : F) :
    (WeierstrassCurve.VariableChange.mk 1 r s t • W).toAffine.negY
      (x - r) (y - s * (x - r) - t) = W.negY x y - s * (x - r) - t := by
  simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_def,
    inv_one, Units.val_one, one_pow, one_mul]
  ring

private lemma vc_nonsingular {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (r s t : F) (x y : F) :
    (WeierstrassCurve.VariableChange.mk 1 r s t • W).toAffine.Nonsingular
      (x - r) (y - s * (x - r) - t) ↔ W.Nonsingular x y := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
    ← WeierstrassCurve.Affine.equation_iff_nonsingular]
  exact vc_equation W r s t x y

private lemma vc_slope {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
    (r s t : F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    (WeierstrassCurve.VariableChange.mk 1 r s t • W).toAffine.slope
      (x₁ - r) (x₂ - r) (y₁ - s * (x₁ - r) - t) (y₂ - s * (x₂ - r) - t) =
      W.slope x₁ x₂ y₁ y₂ - s := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ W.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy_eq : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy_eq
    have hy' : y₁ - s * (x₁ - r) - t ≠
        (WeierstrassCurve.VariableChange.mk 1 r s t • W).toAffine.negY
          (x₁ - r) (y₁ - s * (x₁ - r) - t) := by
      rw [vc_negY]
      intro h
      apply hy
      linear_combination h
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy',
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, vc_negY]
    have hden_eq : (y₁ - s * (x₁ - r) - t) - (W.negY x₁ y₁ - s * (x₁ - r) - t) =
        y₁ - W.negY x₁ y₁ := by ring
    rw [hden_eq]
    have hne : y₁ - W.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    rw [div_eq_iff hne, sub_mul, div_mul_cancel₀ _ hne]
    simp only [WeierstrassCurve.variableChange_def, WeierstrassCurve.Affine.negY,
      inv_one, Units.val_one, one_pow, one_mul]
    ring
  · have hx' : x₁ - r ≠ x₂ - r := fun h => hx (sub_left_inj.mp h)
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx', WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hsub : x₁ - r - (x₂ - r) = x₁ - x₂ := by ring
    rw [hsub]
    have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [div_eq_iff hne]
    simp only [sub_mul, div_mul_cancel₀ _ hne]
    ring

private lemma vc_addX {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
    (r s t : F) (x₁ x₂ ℓ : F) :
    (WeierstrassCurve.VariableChange.mk 1 r s t • W).toAffine.addX (x₁ - r) (x₂ - r) (ℓ - s) =
      W.addX x₁ x₂ ℓ - r := by
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.variableChange_def,
    inv_one, Units.val_one, one_pow, one_mul]
  ring

private lemma vc_addY {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
    (r s t : F) (x₁ x₂ y₁ ℓ : F) :
    (WeierstrassCurve.VariableChange.mk 1 r s t • W).toAffine.addY
      (x₁ - r) (x₂ - r) (y₁ - s * (x₁ - r) - t) (ℓ - s) =
      W.addY x₁ x₂ y₁ ℓ - s * (W.addX x₁ x₂ ℓ - r) - t := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
  ring

private def vcPointEquiv {F : Type} [Field F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (r s t : F) :
    W.Point ≃+ (WeierstrassCurve.VariableChange.mk 1 r s t • W).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (x - r) (y - s * (x - r) - t) ((vc_nonsingular W r s t x y).mpr h)
  invFun
    | .zero => .zero
    | .some x y h =>
        .some (x + r) (y + s * x + t) ((vc_nonsingular W r s t (x + r) (y + s * x + t)).mp (by
          convert h using 1 <;> ring))
  left_inv := by
    intro P
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> ring
  right_inv := by
    intro P
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> ring
  map_add' := by
    intro P Q
    cases P with
    | zero => cases Q <;> rfl
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
        · have hx' : x₁ - r = x₂ - r := congrArg (· - r) hxy.1
          have hy' : y₁ - s * (x₁ - r) - t =
              (WeierstrassCurve.VariableChange.mk 1 r s t • W).toAffine.negY
                (x₂ - r) (y₂ - s * (x₂ - r) - t) := by
            rw [vc_negY, hxy.1, hxy.2]
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
            WeierstrassCurve.Affine.Point.add_of_Y_eq hx' hy']
          rfl
        · have hxy' : ¬(x₁ - r = x₂ - r ∧ y₁ - s * (x₁ - r) - t =
              (WeierstrassCurve.VariableChange.mk 1 r s t • W).toAffine.negY
                (x₂ - r) (y₂ - s * (x₂ - r) - t)) := by
            rintro ⟨hx', hy'⟩
            have hx : x₁ = x₂ := sub_left_inj.mp hx'
            rw [vc_negY, hx] at hy'
            exact hxy ⟨hx, by linear_combination hy'⟩
          rw [WeierstrassCurve.Affine.Point.add_some hxy,
            WeierstrassCurve.Affine.Point.add_some hxy']
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          rw [vc_slope W r s t h₁.1 h₂.1 hxy, vc_addX, vc_addY]
          exact ⟨rfl, rfl⟩

def pointCast {F : Type} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) :
    W₁.Point ≃+ W₂.Point := by
  subst h
  exact AddEquiv.refl _

lemma pointCast_zero {F : Type} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) :
    pointCast h .zero = .zero := by
  subst h
  rfl

lemma pointCast_some {F : Type} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂)
    (x y : F) (hns : W₁.Nonsingular x y) :
    pointCast h (.some x y hns) = .some x y (h ▸ hns) := by
  subst h
  rfl

def geoRepShortIso (K : Type) [Field K] [CharZero K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    letI : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
    letI : Invertible (3 : K) := invertibleOfNonzero (by norm_num)
    geoRep K E ≅ geoRep K (E.toShortNF • E).toAffine := by
  letI : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  letI : Invertible (3 : K) := invertibleOfNonzero (by norm_num)
  let C : WeierstrassCurve.VariableChange K := E.toShortNF
  have hCu : C.u = 1 := by
    simp [C, WeierstrassCurve.toShortNF, WeierstrassCurve.toCharNeTwoNF,
      WeierstrassCurve.VariableChange.mul_def]
  have hCeq : C = WeierstrassCurve.VariableChange.mk 1 C.r C.s C.t :=
    WeierstrassCurve.VariableChange.ext hCu rfl rfl rfl
  let algMap : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  haveI : (E.baseChange (AlgebraicClosure K)).IsElliptic := by
    change (WeierstrassCurve.map E algMap).IsElliptic
    infer_instance
  have hbase : (C • E).toAffine.baseChange (AlgebraicClosure K) =
      (WeierstrassCurve.VariableChange.mk 1 (algMap C.r) (algMap C.s) (algMap C.t) •
        (E.baseChange (AlgebraicClosure K))).toAffine := by
    have hm := WeierstrassCurve.map_variableChange E C algMap
    exact hm.symm.trans (by rw [hCeq]; rfl)
  let e0 : (E.baseChange (AlgebraicClosure K)).Point ≃+
      ((C • E).toAffine.baseChange (AlgebraicClosure K)).Point :=
    (vcPointEquiv (E.baseChange (AlgebraicClosure K)) (algMap C.r) (algMap C.s) (algMap C.t)).trans
      (pointCast hbase.symm)
  have heq_hom : ∀ (σ : Field.absoluteGaloisGroup K) (P : (E.baseChange (AlgebraicClosure K)).Point),
      e0 (WeierstrassCurve.Affine.Point.map σ.toAlgHom P) =
        WeierstrassCurve.Affine.Point.map σ.toAlgHom (e0 P) := by
    intro σ P
    cases P with
    | zero =>
      simp only [e0, AddEquiv.trans_apply]
      change pointCast hbase.symm .zero = WeierstrassCurve.Affine.Point.map σ.toAlgHom (pointCast hbase.symm .zero)
      rw [pointCast_zero]
      rfl
    | some x y h =>
      have hr : σ.toAlgHom (algMap C.r) = algMap C.r := σ.commutes C.r
      have hs : σ.toAlgHom (algMap C.s) = algMap C.s := σ.commutes C.s
      have ht : σ.toAlgHom (algMap C.t) = algMap C.t := σ.commutes C.t
      simp only [e0, AddEquiv.trans_apply]
      change pointCast hbase.symm (.some _ _ _) =
        WeierstrassCurve.Affine.Point.map σ.toAlgHom (pointCast hbase.symm (.some _ _ _))
      rw [pointCast_some, pointCast_some]
      change WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _
      simp only [map_sub, map_mul, hr, hs, ht]
  letI : TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥
  letI : DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
  letI : TopologicalSpace ((C • E).toAffine.baseChange (AlgebraicClosure K)).Point := ⊥
  letI : DiscreteTopology ((C • E).toAffine.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
  let fHom : geoRep K E ⟶ geoRep K (C • E).toAffine :=
    TopRep.ofHom
      { toContinuousLinearMap :=
          { toLinearMap := e0.toAddMonoidHom.toIntLinearMap
            cont := continuous_of_discreteTopology }
        isIntertwining' := fun σ => by
          ext P
          exact heq_hom σ P }
  let gHom : geoRep K (C • E).toAffine ⟶ geoRep K E :=
    TopRep.ofHom
      { toContinuousLinearMap :=
          { toLinearMap := e0.symm.toAddMonoidHom.toIntLinearMap
            cont := continuous_of_discreteTopology }
        isIntertwining' := fun σ => by
          ext Q
          apply e0.injective
          change e0 (e0.symm (WeierstrassCurve.Affine.Point.map σ.toAlgHom Q)) =
            e0 (WeierstrassCurve.Affine.Point.map σ.toAlgHom (e0.symm Q))
          rw [e0.apply_symm_apply, heq_hom, e0.apply_symm_apply] }
  exact
    { hom := fHom
      inv := gHom
      hom_inv_id := by
        ext P
        exact e0.symm_apply_apply P
      inv_hom_id := by
        ext Q
        exact e0.apply_symm_apply Q }

end Conjectures.Bsd.PatchShaAvToNumberFieldProof
