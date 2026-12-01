import Lib.General.Geometry.SerreTheorem
import Lib.General.Geometry.MorphismCoefficients
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.EquationalCriterion
import New.Derivatives.Vacuum.PrincipalThetaBaseChange

/-! # Scalar extension of the global sections of the integral theta line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New New.Variety
open scoped TensorProduct Classical

namespace ERH.VacuumDescent.ThetaPushforward

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (X : Over (Spec (CommRingCat.of R))) {I : Type} (L : LineBundle X.left I)

abbrev schemeOver := (Over.pullback (specMap (algebraMap R S))).obj X
abbrev projection := pullback.fst X.hom (specMap (algebraMap R S))
abbrev lineOver : LineBundle (schemeOver (S := S) X).left I := L.pull (projection (S := S) X)

variable (S) in
/-- The canonical scalar extension of global sections of this very line. -/
def extend : S ⊗[R] (L.H0 R) →ₗ[S] ((lineOver (S := S) X L).H0 S) := by
  let f := projection (S := S) X
  let Y := schemeOver (S := S) X
  have h : f ≫ X.hom = Y.hom ≫ specMap (algebraMap R S) := pullback.condition
  let v := pullSections (X := X) (X' := Y) (f := f) (algebraMap R S) h (rfl : lineOver X L = L.pull f)
  letI := Module.compHom ((lineOver (S := S) X L).H0 S) (algebraMap R S)
  letI : IsScalarTower R S ((lineOver (S := S) X L).H0 S) :=
    ⟨fun r a t ↦ by change (r • a) • t = (algebraMap R S r) • a • t; rw [Algebra.smul_def, mul_smul]⟩
  exact (show (L.H0 R) →ₗ[R] _ from ⟨v.toAddHom, v.map_smul'⟩).liftBaseChange S

private abbrev base {B : CommRingCat} (x : Spec B ⟶ X.left) : R →+* B :=
  (Spec.preimage (x ≫ X.hom)).hom

private abbrev test {B : CommRingCat} (x : Spec B ⟶ X.left) :=
  letI := (base X x).toAlgebra
  B ⊗[R] S

private abbrev left {B : CommRingCat} (x : Spec B ⟶ X.left) : B →+* test (S := S) X x :=
  letI := (base X x).toAlgebra
  Algebra.TensorProduct.includeLeftRingHom

private abbrev right {B : CommRingCat} (x : Spec B ⟶ X.left) : S →+* test (S := S) X x :=
  letI := (base X x).toAlgebra
  Algebra.TensorProduct.includeRight.toRingHom

/-- The test point after extension to the tensor product of its coordinate algebra with S. -/
private def testPoint {B : CommRingCat} (x : Spec B ⟶ X.left) :
    Spec (CommRingCat.of (test (S := S) X x)) ⟶ (schemeOver (S := S) X).left := by
  letI := (base X x).toAlgebra
  refine pullback.lift (specMap (left (S := S) X x) ≫ x) (specMap (right (S := S) X x)) ?_
  rw [Category.assoc, ← Spec.map_preimage (x ≫ X.hom), ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext r
  change (algebraMap R B r) ⊗ₜ[R] (1 : S) = (1 : B) ⊗ₜ[R] (algebraMap R S r)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

private abbrev extract {B : CommRingCat} (x : Spec B ⟶ X.left) (φ : S →ₗ[R] R) :
    test (S := S) X x →+ B :=
  letI := (base X x).toAlgebra
  ((Algebra.linearMap R B).comp φ).liftBaseChange B |>.toAddHom

@[simp, reassoc] private theorem testPoint_fst {B : CommRingCat} (x : Spec B ⟶ X.left) :
    testPoint (S := S) X x ≫ projection X = specMap (left X x) ≫ x := pullback.lift_fst ..

@[simp, reassoc] private theorem testPoint_snd {B : CommRingCat} (x : Spec B ⟶ X.left) :
    testPoint (S := S) X x ≫ (schemeOver X).hom = specMap (right X x) := pullback.lift_snd ..

private def testMap {B C : CommRingCat} (x : Spec B ⟶ X.left) (f : B ⟶ C) :
    test (S := S) X x →+* test (S := S) X (Spec.map f ≫ x) := by
  letI := (base X x).toAlgebra
  letI := (base X (Spec.map f ≫ x)).toAlgebra
  let g : B →ₐ[R] C := ⟨f.hom, fun r ↦ by
    change f.hom ((Spec.preimage (x ≫ X.hom)).hom r) = (Spec.preimage ((Spec.map f ≫ x) ≫ X.hom)).hom r
    simp [Category.assoc]⟩
  exact (Algebra.TensorProduct.map g (AlgHom.id R S)).toRingHom

private theorem testMap_comp {B C : CommRingCat} (x : Spec B ⟶ X.left) (f : B ⟶ C) :
    specMap (testMap (S := S) X x f) ≫ testPoint X x = testPoint X (Spec.map f ≫ x) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, testPoint_fst]
    change specMap _ ≫ specMap _ ≫ x = specMap _ ≫ Spec.map f ≫ x
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  · simp only [Category.assoc, testPoint, pullback.lift_snd]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    let := (base X (Spec.map f ≫ x)).toAlgebra
    change (f.hom 1) ⊗ₜ[R] a = (1 : C) ⊗ₜ[R] a
    rw [map_one]

private theorem extract_map {B C : CommRingCat} (x : Spec B ⟶ X.left) (f : B ⟶ C)
    (φ : S →ₗ[R] R) (v : test (S := S) X x) :
    extract X (Spec.map f ≫ x) φ (testMap X x f v) = f.hom (extract X x φ v) := by
  let := (base X x).toAlgebra
  let := (base X (Spec.map f ≫ x)).toAlgebra
  induction v using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add, h, k]
  | tmul b a =>
    change f.hom b * (base X (Spec.map f ≫ x)) (φ a) = f.hom (b * (base X x) (φ a))
    simp [base, Category.assoc]

private theorem extract_mul_left {B : CommRingCat} (x : Spec B ⟶ X.left) (φ : S →ₗ[R] R)
    (b : B) (v : test (S := S) X x) :
    extract X x φ (left X x b * v) = b * extract X x φ v := by
  let := (base X x).toAlgebra
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simp only [mul_add, map_add, hv, hw]
  | tmul c a =>
    change extract X x φ ((b ⊗ₜ[R] 1) * (c ⊗ₜ[R] a)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact mul_assoc _ _ _

/-- The coefficient of a section along an R-linear functional on the finite extension. -/
private def coordinate (φ : S →ₗ[R] R) (s : (lineOver (S := S) X L).H0 S) (i : I) : PointFn X.left :=
  fun _ x ↦ if LandsIn x (L.opens i) then extract X x φ (s.val i _ (testPoint X x)) else 0

/-- A scalar component is regular even on a nonaffine scheme. Naturality is
tested on the tensor-extended point for each affine test algebra. -/
private def coordinateSection (φ : S →ₗ[R] R) (s : (lineOver (S := S) X L).H0 S) : L.H0 R := by
  refine ⟨coordinate X L φ s, ⟨fun i B C f x hx ↦ ?_, fun i j B x hi hj ↦ ?_⟩, ?_⟩
  · simp only [coordinate, ite_eq_left hx, ite_eq_left (hx.comp (Spec.map f))]
    rw [← extract_map X x f φ, ← testMap_comp X x f]
    congr 1
    apply s.property.1.1 i
    change LandsIn (testPoint X x ≫ projection X) _
    rw [testPoint_fst (S := S)]; exact hx.comp _
  · simp only [coordinate, ite_eq_left hi, ite_eq_left hj]
    have h (k : I) (hk : LandsIn x (L.opens k)) : LandsIn (testPoint (S := S) X x) ((lineOver X L).opens k) := by
      change LandsIn (testPoint X x ≫ projection X) _
      rw [testPoint_fst]; exact hk.comp _
    rw [s.property.1.2 i j _ _ (h i hi) (h j hj)]
    change extract X x φ (L.transition i j _ (testPoint X x ≫ projection X) * _) = _
    rw [testPoint_fst, L.regular i j (CommRingCat.ofHom (left X x)) x (landsIn_inf.mpr ⟨hi,hj⟩)]
    exact extract_mul_left X x φ _ _
  · intro i B x hx; simp only [coordinate, ite_eq_right hx]

private theorem extend_tmul_apply (a : S) (v : L.H0 R) (i : I) {B : CommRingCat}
    (y : Spec B ⟶ (schemeOver (S := S) X).left) :
    (extend S X L (a ⊗ₜ[R] v)).val i B y =
      (Spec.preimage (y ≫ (schemeOver X).hom)).hom a * v.val i B (y ≫ projection X) := by
  rfl

private theorem coordinateSection_add (φ : S →ₗ[R] R) (u v : (lineOver (S := S) X L).H0 S) :
    coordinateSection X L φ (u + v) = coordinateSection X L φ u + coordinateSection X L φ v := by
  ext i B x
  by_cases h : LandsIn x (L.opens i) <;> simp [coordinateSection, coordinate, h, Submodule.coe_add]

private theorem extract_simple {B : CommRingCat} (x : Spec B ⟶ X.left) (φ : S →ₗ[R] R)
    (a : S) (b : B) : extract X x φ (right X x a * left X x b) = b * base X x (φ a) := by
  let := (base X x).toAlgebra
  change extract X x φ ((1 ⊗ₜ[R] a) * (b ⊗ₜ[R] 1)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rfl

private theorem coordinateSection_tmul (φ : S →ₗ[R] R) (a : S) (v : L.H0 R) :
    coordinateSection X L φ (extend S X L (a ⊗ₜ[R] v)) = φ a • v := by
  ext i B x
  rw [H0_smul]
  change (if _ then _ else _) = _
  by_cases h : LandsIn x (L.opens i)
  · rw [ite_eq_left h, extend_tmul_apply, testPoint_snd, Spec.preimage_map, testPoint_fst,
      v.property.1.1 i (CommRingCat.ofHom (left (S := S) X x)) x h]
    exact (extract_simple X x φ a _).trans (mul_comm _ _)
  · rw [ite_eq_right h, v.property.2 i B x h, mul_zero]

private abbrev scalar {B : CommRingCat} (y : Spec B ⟶ (schemeOver (S := S) X).left) : S →+* B :=
  (Spec.preimage (y ≫ (schemeOver X).hom)).hom

private theorem base_projection {B : CommRingCat} (y : Spec B ⟶ (schemeOver (S := S) X).left) :
    base X (y ≫ projection X) = (scalar X y).comp (algebraMap R S) := by
  change (Spec.preimage ((y ≫ pullback.fst _ _) ≫ X.hom)).hom = _
  rw [Category.assoc, pullback.condition, ← Category.assoc, Spec.preimage_comp, Spec.preimage_map]
  rfl

private def specialize {B : CommRingCat} (y : Spec B ⟶ (schemeOver (S := S) X).left) :
    test (S := S) X (y ≫ projection X) →+* B := by
  letI := (base X (y ≫ projection X)).toAlgebra
  let g : S →ₐ[R] B := ⟨scalar X y, fun r ↦ (DFunLike.congr_fun (base_projection X y) r).symm⟩
  exact (Algebra.TensorProduct.lift (AlgHom.id R B) g (fun _ _ ↦ Commute.all ..)).toRingHom

private theorem specializePoint {B : CommRingCat} (y : Spec B ⟶ (schemeOver (S := S) X).left) :
    specMap (specialize X y) ≫ testPoint X (y ≫ projection X) = y := by
  apply pullback.hom_ext
  · simp only [Category.assoc, testPoint, pullback.lift_fst]
    rw [← Category.assoc, ← Spec.map_comp]
    have h : (CommRingCat.ofHom (left X (y ≫ projection X))) ≫ CommRingCat.ofHom (specialize X y) = 𝟙 B := by
      ext b
      change b * scalar X y 1 = b
      simp
    have hid : Spec.map (𝟙 B) = 𝟙 (Spec B) := Spec.map_id B
    rw [h, hid]
    exact Category.id_comp (y ≫ projection X)
  · simp only [Category.assoc, testPoint, pullback.lift_snd]
    rw [← Spec.map_comp, ← Spec.map_preimage (y ≫ pullback.snd _ _)]
    apply congrArg Spec.map
    ext a
    change 1 * scalar X y a = scalar X y a
    exact one_mul _

private theorem specialize_sum {B : CommRingCat} (y : Spec B ⟶ (schemeOver (S := S) X).left)
    {n : ℕ} (a : Fin n → S) (φ : Fin n → S →ₗ[R] R)
    (frame : ∀ t : S, ∑ j, φ j t • a j = t)
    (v : test (S := S) X (y ≫ projection X)) :
    specialize X y v = ∑ j, scalar X y (a j) * extract X (y ≫ projection X) (φ j) v := by
  let := (base X (y ≫ projection X)).toAlgebra
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add, hv, hw, mul_add, Finset.sum_add_distrib]
  | tmul b t =>
    change b * scalar X y t = ∑ j, scalar X y (a j) * (b * base X (y ≫ projection X) (φ j t))
    conv_lhs => rw [← frame t]
    simp only [map_sum, Finset.mul_sum, Algebra.smul_def, map_mul, base_projection, RingHom.comp_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private def restore {n : ℕ} (a : Fin n → S) (φ : Fin n → S →ₗ[R] R) (s : (lineOver (S := S) X L).H0 S) :
    S ⊗[R] (L.H0 R) :=
  ∑ j, a j ⊗ₜ[R] coordinateSection X L (φ j) s

private theorem restore_extend {n : ℕ} (a : Fin n → S) (φ : Fin n → S →ₗ[R] R)
    (frame : ∀ t : S, ∑ j, φ j t • a j = t) (w : S ⊗[R] (L.H0 R)) :
    restore X L a φ (extend S X L w) = w := by
  induction w using TensorProduct.inductionOn with
  | add v w hv hw =>
    simpa only [restore, map_add, coordinateSection_add, TensorProduct.tmul_add, Finset.sum_add_distrib] using
      congrArg₂ (· + ·) hv hw
  | tmul b v =>
    simp only [restore, coordinateSection_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, frame]

private theorem extend_restore {n : ℕ} (a : Fin n → S) (φ : Fin n → S →ₗ[R] R)
    (frame : ∀ t : S, ∑ j, φ j t • a j = t) (v : (lineOver (S := S) X L).H0 S) :
    extend S X L (restore X L a φ v) = v := by
  ext i B y
  by_cases h : LandsIn y ((lineOver X L).opens i)
  · have h' : LandsIn (y ≫ projection X) (L.opens i) := h
    have lift : LandsIn (testPoint (S := S) X (y ≫ projection X)) ((lineOver X L).opens i) := by
      change LandsIn (testPoint X _ ≫ projection X) _
      rw [testPoint_fst]
      exact h'.comp _
    have reg := v.property.1.1 i (CommRingCat.ofHom (specialize X y)) _ lift
    rw [specializePoint] at reg
    refine Eq.trans ?_ reg.symm
    change _ = specialize X y _
    rw [specialize_sum X y a φ frame]
    simp [restore, map_sum, Finset.sum_apply, extend_tmul_apply, coordinateSection, coordinate, h', scalar]
  · exact ((extend S X L _).property.2 i B y h).trans (v.property.2 i B y h).symm

/-- Global sections of a line commute with extension by a finite projective
coefficient algebra. The inverse takes the scalar components of the same
section at the universal scalar-extended affine test point. -/
def equivOfFiniteProjective [Module.Finite R S] [Module.Projective R S] :
    S ⊗[R] (L.H0 R) ≃ₗ[S] (lineOver (S := S) X L).H0 S := by
  apply LinearEquiv.ofBijective (extend S X L)
  obtain ⟨n, f, g, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R S
  let a (j : Fin n) := f (Pi.single j 1)
  let φ (j : Fin n) : S →ₗ[R] R := (LinearMap.proj j).comp g
  have frame (t : S) : ∑ j, φ j t • a j = t := by
    calc
      _ = f (∑ j, (g t j) • Pi.single j (1 : R)) := by simp [a, φ]
      _ = f (g t) := by
        congr 1; ext j
        simp [Pi.single_apply, Finset.sum_apply]
      _ = t := DFunLike.congr_fun h t
  exact ⟨Function.LeftInverse.injective (restore_extend X L a φ frame),
    Function.RightInverse.surjective (extend_restore X L a φ frame)⟩

/-- A nonzero algebraic section after extension by a free coefficient algebra
has at least one nonzero coefficient section over the original base. No finite
rank or quasi-compactness assumption is needed for this implication. -/
theorem exists_nonzero_of_free_baseChange [Module.Free R S]
    (s : (lineOver (S := S) X L).H0 S) (hs : s ≠ 0) : ∃ v : L.H0 R, v ≠ 0 := by
  classical
  by_contra! allzero
  apply hs
  apply H0_ext
  intro i _ _ B y hy
  let x := y ≫ projection X
  let b := Module.Free.chooseBasis R S
  let := (base X x).toAlgebra
  have hx : LandsIn x (L.opens i) := hy
  have ht : LandsIn (testPoint (S := S) X x) ((lineOver X L).opens i) := by
    change LandsIn (testPoint X x ≫ projection X) _
    rw [testPoint_fst]
    exact hx.comp _
  let w := s.val i _ (testPoint X x)
  have coords (j) (t : test (S := S) X x) :
      (b.baseChange B).repr t j = extract X x (b.coord j) t := by
    induction t using TensorProduct.inductionOn with
    | add t t' h h' => simp only [map_add, Finsupp.add_apply, h, h']
    | tmul a c =>
      rw [Module.Basis.baseChange_repr_tmul]
      change (b.repr c j) • a = a * base X x (b.repr c j)
      rw [Algebra.smul_def, mul_comm]
      rfl
  have hw : w = 0 := by
    apply (b.baseChange B).repr.injective
    ext j
    rw [map_zero, Finsupp.zero_apply, coords]
    have eq := congrArg (fun v : L.H0 R ↦ v.val i B x) (allzero (coordinateSection X L (b.coord j) s))
    change (if LandsIn x (L.opens i) then extract X x (b.coord j) w else 0) = 0 at eq
    exact (ite_eq_left hx).symm.trans eq
  have eq := s.property.1.1 i (CommRingCat.ofHom (specialize X y)) (testPoint X x) ht
  rw [specializePoint] at eq
  exact eq.trans (show specialize X y w = 0 by rw [hw, map_zero])

open AlgebraicGeometry.Scheme in
/-- Scalar extension of sections on an integral scheme over a field is surjective
for every extension field. At the base change of the generic point a section has
only finitely many coefficients. Their global coefficient sections reconstruct
it there, and schematic dominance detects equality. -/
theorem extend_surjective_of_integral {K C : Type} [Field K] [Field C] [Algebra K C]
    (X : Over (Spec (.of K))) [IsIntegral X.left] {I : Type} (L : LineBundle X.left I) :
    Function.Surjective (extend C X L) := by
  classical
  intro s
  let η : X.left := genericPoint X.left
  let ζ := X.left.fromSpecResidueField η
  have : IsDominant ζ :=
    ⟨by simp [DenseRange, ζ, η, dense_iff_closure_eq, range_fromSpecResidueField]⟩
  have : IsSchemeTheoreticallyDominant ζ := .of_isDominant ζ
  let p := projection (S := C) X
  have sq : IsPullback p (schemeOver (S := C) X).hom X.hom (specMap (algebraMap K C)) :=
    IsPullback.of_hasPullback ..
  have : Flat p := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsAffineHom p := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨B, φ, y, hy : IsPullback y (Spec.map φ) p ζ⟩ := exists_isPullback_SpecMap p ζ
  have : IsSchemeTheoreticallyDominant y := by rw [← hy.isoPullback_hom_fst]; infer_instance
  have : QuasiCompact y := MorphismProperty.of_isPullback hy.flip inferInstance
  obtain ⟨i, hi⟩ := L.exists_landsIn ζ
  let x := y ≫ p
  have hx : LandsIn x (L.opens i) := by simpa only [x, hy.w] using hi.comp (Spec.map φ)
  have hit : LandsIn (testPoint (S := C) X x) ((lineOver X L).opens i) := by
    change LandsIn (testPoint X x ≫ projection X) _
    rw [testPoint_fst]
    exact hx.comp _
  let b := Module.Free.chooseBasis K C
  let := (base X x).toAlgebra
  let w := s.val i _ (testPoint X x)
  let T := ((b.baseChange B).repr w).support
  let v := ∑ j ∈ T, b j ⊗ₜ[K] coordinateSection X L (b.coord j) s
  refine ⟨v, sub_eq_zero.mp (eq_zero_of_apply_eq_zero_of_dominant y (L := lineOver X L)
    (i := i) hx _ (sub_eq_zero.mpr ?_))⟩
  have coords (j) (t : test (S := C) X x) :
      (b.baseChange B).repr t j = extract X x (b.coord j) t := by
    induction t using TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, Finsupp.add_apply, h, h']
    | tmul a c =>
      rw [Module.Basis.baseChange_repr_tmul]
      change (b.repr c j) • a = a * base X x (b.repr c j)
      rw [Algebra.smul_def, mul_comm]
      rfl
  have hsum : ∑ j ∈ T, ((b.baseChange B).repr w j) ⊗ₜ[K] b j = w := by
    simpa only [T, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, Finsupp.linearCombination_apply, Finsupp.sum] using (b.baseChange B).linearCombination_repr w
  have hval := s.property.1.1 i (CommRingCat.ofHom (specialize X y)) (testPoint X x) hit
  rw [specializePoint] at hval
  refine Eq.trans ?_ hval.symm
  change _ = specialize X y w
  conv_rhs => rw [← hsum]
  simp only [v, map_sum, Submodule.coe_sum, Finset.sum_apply, extend_tmul_apply, coordinateSection, coordinate]
  apply Finset.sum_congr rfl
  intro j _
  rw [ite_eq_left (show LandsIn (y ≫ projection X) (L.opens i) from hx)]
  change scalar X y (b j) * extract X x (b.coord j) w =
    ((b.baseChange B).repr w j) * scalar X y (b j)
  rw [coords, mul_comm]

/-- A finite generating linear system after scalar extension supplies a finite
linear system in the same Picard class over the original field. -/
private theorem coefficientSystem {K C : Type} [Field K] [Field C] [Algebra K C]
    (X : Over (Spec (.of K))) [IsIntegral X.left] {I : Type} (L : LineBundle X.left I)
    {J : Type} [Finite J] (s : J → (lineOver (S := C) X L).H0 C)
    (gen : ∀ i (F : Type) [Field F] (y : Spec (.of F) ⟶ (schemeOver (S := C) X).left),
      LandsIn y ((lineOver X L).opens i) → ∃ j, (s j).val i _ y ≠ 0) :
    ∃ (T : Type) (_ : Finite T) (M : LineBundle X.left T) (u : T → L.H0 K),
      M.picClass = L.picClass ∧ M.IsLinearSystem ∧
      (∀ i (B : CommRingCat) (y : Spec B ⟶ X.left), LandsIn y (L.opens i) →
        M.IsHomogeneousCoords y (fun t ↦ (u t).val i B y)) ∧
      ∀ j, s j ∈ Submodule.span C (Set.range (fun t ↦ extend C X L (1 ⊗ₜ[K] u t))) := by
  classical
  choose w hw using fun j ↦ extend_surjective_of_integral (C := C) X L (s j)
  choose n c v hv using fun j ↦ TensorProduct.exists_sum_tmul_eq (w j)
  let V (t : Σ j, Fin (n j)) := (v t.1 t.2).val
  let p := projection (S := C) X
  have sq : IsPullback p (schemeOver (S := C) X).hom X.hom (specMap (algebraMap K C)) :=
    IsPullback.of_hasPullback ..
  have : Surjective p := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨f, cls, homogeneous⟩ := L.exists_picClass_eq_pull_hyperplane p
    (s := V) (fun t ↦ (v t.1 t.2).property.1) (by
      intro i F _ y hit
      obtain ⟨j, hj⟩ := gen i F y hit
      by_contra! allzero
      apply hj
      rw [← hw j, hv j, map_sum]
      change (∑ a, (extend C X L (c j a ⊗ₜ[K] v j a))).val i _ y = 0
      simp only [Submodule.coe_sum, Finset.sum_apply, extend_tmul_apply]
      exact Finset.sum_eq_zero fun a _ ↦ by rw [show (v j a).val i _ (y ≫ p) = 0 from allzero ⟨j,a⟩, mul_zero])
  refine ⟨_, inferInstance, _, (fun t : Σ j, Fin (n j) ↦ v t.1 t.2), cls.symm,
    ProjSpace.isLinearSystem_hyperplaneBundle.pull f, homogeneous, ?_⟩
  intro j
  rw [← hw j, hv j, map_sum]
  apply Submodule.sum_mem
  intro a _
  rw [show c j a ⊗ₜ[K] v j a = c j a • ((1 : C) ⊗ₜ[K] v j a) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,a⟩,rfl⟩)

/-- A finite linear system on a proper scheme over a field separates
ring-valued points if its scalar extension does. -/
private theorem embedding_descends {K C : Type} [Field K] [Field C] [Algebra K C]
    (X : Over (Spec (.of K))) [IsProper X.hom] {I : Type} (M : LineBundle X.left I)
    (sys : M.IsLinearSystem) (emb : (lineOver (S := C) X M).IsProjEmbedding (schemeOver X).hom) :
    M.IsProjEmbedding X.hom := by
  refine ⟨sys, inferInstance, ?_⟩
  intro i B a b ha hb coords hbase
  let g := specMap (algebraMap K C)
  obtain ⟨T, φ, r, sq : IsPullback r (Spec.map φ) g (a ≫ X.hom)⟩ :=
    exists_isPullback_SpecMap g (a ≫ X.hom)
  let f := Spec.map φ
  have : Flat f := MorphismProperty.of_isPullback sq inferInstance
  have : Surjective f := MorphismProperty.of_isPullback sq inferInstance
  have : Epi f := Flat.epi_of_flat_of_surjective f
  let A : Spec T ⟶ (schemeOver (S := C) X).left :=
    pullback.lift (f ≫ a) r (by simpa [Category.assoc] using sq.w.symm)
  let D : Spec T ⟶ (schemeOver (S := C) X).left :=
    pullback.lift (f ≫ b) r (by simpa [Category.assoc, ← hbase] using sq.w.symm)
  have hA : A ≫ projection X = f ≫ a := pullback.lift_fst ..
  have hD : D ≫ projection X = f ≫ b := pullback.lift_fst ..
  have eqn : A = D := emb.eq_of_transition_eq (i := i)
    (show LandsIn (A ≫ projection X) (M.opens i) from hA ▸ ha.comp _)
    (show LandsIn (D ≫ projection X) (M.opens i) from hD ▸ hb.comp _)
    (fun j ↦ by
      change M.transition i j _ (A ≫ projection X) = M.transition i j _ (D ≫ projection X)
      rw [hA, hD, sys.isRegularOn_transition i j φ a ha, sys.isRegularOn_transition i j φ b hb, coords])
    (by simp [A, D, schemeOver])
  exact (cancel_epi f).mp (hA.symm.trans ((congrArg (· ≫ projection X) eqn).trans hD))

open scoped Ring in
/-- Including sections which already separate the points of a proper scheme
preserves separation. The two families may use different charts of the line. -/
private theorem embedding_of_subsystem {K : Type} [Field K] (X : Over (Spec (.of K)))
    {I T J : Type} (L : LineBundle X.left I) (M : LineBundle X.left T) (H : LineBundle X.left J)
    (v : T → L.H0 K) (s : J → L.H0 K) (sys : M.IsLinearSystem) (emb : H.IsProjEmbedding X.hom)
    (large : ∀ i (B : CommRingCat) (y : Spec B ⟶ X.left), LandsIn y (L.opens i) →
      M.IsHomogeneousCoords y (fun t ↦ (v t).val i B y))
    (small : ∀ i j (B : CommRingCat) (y : Spec B ⟶ X.left), LandsIn y (L.opens i) → LandsIn y (H.opens j) →
      H.IsHomogeneousCoords y (fun t ↦ (s t).val i B y))
    (span : ∀ j, s j ∈ Submodule.span K (Set.range v)) : M.IsProjEmbedding X.hom := by
  classical
  refine ⟨sys, emb.isProper, ?_⟩
  intro k B a b ha hb eqn hbase
  let V := (L.pull a).mul (H.pull a)
  let W := (L.pull b).mul (H.pull b)
  refine hom_ext_of_isOpenCover (isOpenCover_inf V.isOpenCover W.isOpenCover) ?_
  rintro ⟨⟨i,j⟩,⟨i',j'⟩⟩ D t hit
  obtain ⟨ax,ay⟩ := landsIn_inf.mp (landsIn_inf.mp hit).1
  obtain ⟨bx,by'⟩ := landsIn_inf.mp (landsIn_inf.mp hit).2
  let x := t ≫ a
  let y := t ≫ b
  have hx := large i D x ax
  have hy := large i' D y bx
  let d := (v k).val i D x
  let e := (v k).val i' D y
  have hd : IsUnit d := ((hx.landsIn_iff_isUnit k).mp (ha.comp t))
  have he : IsUnit e := ((hy.landsIn_iff_isUnit k).mp (hb.comp t))
  have hxy : x ≫ X.hom = y ≫ X.hom := by simp [x, y, hbase]
  have coords (l : T) : M.transition k l D x = M.transition k l D y := by
    obtain ⟨φ,rfl⟩ := Spec.map_surjective t
    rw [show x = Spec.map φ ≫ a from rfl, show y = Spec.map φ ≫ b from rfl,
      sys.isRegularOn_transition k l φ a ha, sys.isRegularOn_transition k l φ b hb, eqn]
  have ratio (w : L.H0 K) (hw : w ∈ Submodule.span K (Set.range v)) :
      w.val i D x * d⁻¹ʳ = w.val i' D y * e⁻¹ʳ := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l,rfl⟩ := hw
      exact (hx.transition_eq_mul_inverse hd l).symm.trans ((coords l).trans (hy.transition_eq_mul_inverse he l))
    | zero => simp only [Submodule.coe_zero, Pi.zero_apply, zero_mul]
    | add u v _ _ h h' => simpa only [Submodule.coe_add, Pi.add_apply, add_mul] using congrArg₂ (· + ·) h h'
    | smul c w _ h =>
      simp only [H0_smul, mul_assoc, hxy, h]
  have sx := (small i j D x ax ay).smul hd.ringInverse
  have sy := (small i' j' D y bx by').smul he.ringInverse
  have same : d⁻¹ʳ • (fun l ↦ (s l).val i D x) = e⁻¹ʳ • (fun l ↦ (s l).val i' D y) := by
    funext l
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using ratio (s l) (span l)
  exact emb.eq_of_isHomogeneousCoords hxy (same ▸ sx) sy ⟨j, ay⟩

/-- Very ampleness of a specified Picard class descends along an arbitrary
field extension on a proper integral scheme. The larger ground-field system
contains all coefficient sections of the given geometric embedding. -/
theorem exists_embedding_of_geometric_class {K C : Type} [Field K] [Field C] [Algebra K C]
    (X : Over (Spec (.of K))) [IsIntegral X.left] [IsProper X.hom] {I : Type} (L : LineBundle X.left I)
    {J : Type} [Finite J] (H : LineBundle (schemeOver (S := C) X).left J)
    (cls : (lineOver X L).picClass = H.picClass) (emb : H.IsProjEmbedding (schemeOver X).hom) :
    ∃ (T : Type) (_ : Finite T) (M : LineBundle X.left T),
      M.picClass = L.picClass ∧ M.IsProjEmbedding X.hom := by
  classical
  let Y := schemeOver (S := C) X
  let N := lineOver (S := C) X L
  obtain ⟨Φ, w, frame, eval⟩ := exists_isSectionLift (𝟙 Y) (N := N) (L := H) (by
    change N.picClass = Pic.pull (𝟙 _) H.picClass
    rw [Pic.pull_id]
    exact cls)
  let s (j : J) := Φ (coordSection emb.isLinearSystem j)
  have small (i : I) (j : J) (B : CommRingCat) (y : Spec B ⟶ Y.left)
      (hi : LandsIn y (N.opens i)) (hj : LandsIn y (H.opens j)) :
      H.IsHomogeneousCoords y (fun l ↦ (s l).val i B y) := by
    have unit := frame.2 (i,j) B y (landsIn_inf.mpr ⟨hi, by simpa using hj⟩)
    convert (emb.isLinearSystem.isHomogeneousCoords_transition hj).smul unit using 1
    funext l
    simpa [s, coordSection_val] using eval (coordSection emb.isLinearSystem l) i j B y hi (by simpa using hj)
  obtain ⟨T, _, M, v, hclass, sys, large, span⟩ :=
    coefficientSystem X L s (fun i F _ y hi ↦ by
      obtain ⟨j, hj⟩ := H.exists_landsIn y
      exact ⟨j, (((small i j _ y hi hj).landsIn_iff_isUnit j).mp hj).ne_zero⟩)
  let V (t : T) := extend C X L (1 ⊗ₜ[K] v t)
  have geom := embedding_of_subsystem Y N (lineOver (S := C) X M) H V s
    (sys.pull _) emb (fun i B y hi ↦ by
      change M.IsHomogeneousCoords (y ≫ projection X) _
      simpa [V, extend_tmul_apply] using large i B (y ≫ projection X) hi) small span
  exact ⟨T, inferInstance, M, hclass, embedding_descends X M sys geom⟩

/-- A basis of a one-dimensional geometric section space comes from a basis
over the ground field, up to a nonzero scalar. The scalar extension may have
infinite degree. -/
theorem exists_basis_of_geometric_line {K C : Type} [Field K] [Field C] [Algebra K C]
    (X : Over (Spec (.of K))) {I : Type} (L : LineBundle X.left I)
    (b : Module.Basis Unit C ((lineOver (S := C) X L).H0 C)) :
    ∃ (e : Module.Basis Unit K (L.H0 K)) (a : Cˣ),
      extend C X L (1 ⊗ₜ[K] e ()) = (a : C) • b () := by
  classical
  obtain ⟨v, hv⟩ := exists_nonzero_of_free_baseChange X L (b ()) (b.ne_zero ())
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : C) ≠ 0)
  let V := extend C X L (1 ⊗ₜ[K] v)
  have retract (w : L.H0 K) :
      coordinateSection X L φ (extend C X L (1 ⊗ₜ[K] w)) = w := by
    rw [coordinateSection_tmul, hφ, one_smul]
  have nz : V ≠ 0 := by
    intro h
    apply hv
    have same : V = extend C X L (1 ⊗ₜ[K] (0 : L.H0 K)) := h.trans (by simp)
    exact (retract v).symm.trans ((congrArg (coordinateSection X L φ) same).trans (retract 0))
  let c := b.repr V ()
  have hc : c • b () = V := by simpa [c] using b.sum_repr V
  have hc0 : c ≠ 0 := fun h ↦ nz (by rw [← hc, h, zero_smul])
  have span (w : L.H0 K) : ∃ k : K, k • v = w := by
    let W := extend C X L (1 ⊗ₜ[K] w)
    let a := b.repr W () / c
    have hw : b.repr W () • b () = W := by simpa using b.sum_repr W
    have eq : a • V = W := by rw [← hc, smul_smul, div_mul_cancel₀ _ hc0, hw]
    have lifted : extend C X L (a ⊗ₜ[K] v) = W := by
      rw [show a ⊗ₜ[K] v = a • (1 ⊗ₜ[K] v) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        map_smul, eq]
    exact ⟨φ a, (coordinateSection_tmul X L φ a v).symm.trans
      ((congrArg (coordinateSection X L φ) lifted).trans (retract w))⟩
  let e := Module.Basis.mk (v := fun _ : Unit ↦ v) (linearIndependent_unique_iff.mpr hv) (by
    intro w _
    obtain ⟨k, rfl⟩ := span w
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩))
  exact ⟨e, Units.mk0 c hc0, by simpa [e, V] using hc.symm⟩

section Specialization

variable {k B D : Type} [Field k] [IsAlgClosed k] [Field B] [Algebra k B]
    [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D]

private theorem exists_point_avoiding {r : D} (hr : r ≠ 0) :
    ∃ v : D →ₐ[k] k, v r ≠ 0 := by
  let : IsJacobsonRing D := isJacobsonRing_of_finiteType (A := k)
  have hm : ∃ m : Ideal D, m.IsMaximal ∧ r ∉ m := by
    by_contra! all
    apply hr
    change r ∈ (⊥ : Ideal D)
    rw [← IsJacobsonRing.out' _ (Ideal.isPrime_bot.isRadical), Ideal.jacobson, Ideal.mem_sInf]
    exact fun m h ↦ all m h.2
  obtain ⟨m, max, avoid⟩ := hm
  let := Ideal.Quotient.field m
  let : Module.Finite k (D ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  let v : D ⧸ m →ₐ[k] k := IsAlgClosed.lift
  refine ⟨v.comp (Ideal.Quotient.mkₐ k m), fun hz ↦ avoid ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact v.injective (hz.trans (map_zero v).symm)

/-- A nonzero scalar on the product of a parameter space with a coefficient
field remains nonzero at some point of the parameter space over its
algebraically closed ground field. The same point works for two scalars. -/
theorem exists_specialization_pair (x y : B ⊗[k] D) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ v : D →ₐ[k] k,
      let e := Algebra.TensorProduct.productMap (AlgHom.id k B) ((Algebra.ofId k B).comp v)
      e x ≠ 0 ∧ e y ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis k B
  let coords := TensorProduct.equivFinsuppOfBasisLeft (N := D) b
  have index (z : B ⊗[k] D) (hz : z ≠ 0) : ∃ i, coords z i ≠ 0 := by
    by_contra! all
    exact hz (coords.injective ((Finsupp.ext all).trans (map_zero coords).symm))
  obtain ⟨i, hi⟩ := index x hx
  obtain ⟨j, hj⟩ := index y hy
  obtain ⟨v, hv⟩ := exists_point_avoiding (k := k) (mul_ne_zero hi hj)
  let e := Algebra.TensorProduct.productMap (AlgHom.id k B) ((Algebra.ofId k B).comp v)
  have natural (z : B ⊗[k] D) (l) : b.repr (e z) l = v (coords z l) := by
    induction z using TensorProduct.inductionOn with
    | tmul a c =>
      simp only [e, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.comp_apply,
        Algebra.ofId_apply, coords, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
      rw [mul_comm a, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    | add a c ha hc => simp [ha, hc]
  have detects (z : B ⊗[k] D) (l) (hl : v (coords z l) ≠ 0) : e z ≠ 0 := by
    intro eq
    exact hl (by rw [← natural, eq, map_zero, Finsupp.zero_apply])
  rw [map_mul, mul_ne_zero_iff] at hv
  exact ⟨v, detects x i hv.1, detects y j hv.2⟩

/-- After extending an integral finite-type parameter algebra from an
algebraically closed field to a field, its generic point is still defined
by a domain. -/
theorem isDomain_parameter_baseChange : IsDomain (B ⊗[k] D) := by
  suffices h : NoZeroDivisors (B ⊗[k] D) from @NoZeroDivisors.to_isDomain _ _ _ h
  refine ⟨fun {a b} hz ↦ ?_⟩
  by_contra! h
  obtain ⟨v, ha, hb⟩ := exists_specialization_pair a b h.1 h.2
  let e := Algebra.TensorProduct.productMap (AlgHom.id k B) ((Algebra.ofId k B).comp v)
  exact mul_ne_zero ha hb ((map_mul e a b).symm.trans ((congrArg e hz).trans (map_zero e)))

end Specialization

section FractionField

open TopologicalSpace (IsOpenCover)

open scoped nonZeroDivisors

variable {F : Type} [Field F] [IsDomain R] [Algebra R F] [IsFractionRing R F]

omit [IsDomain R] in
/-- One base denominator clears one element of the scalar-extended test algebra. -/
private theorem exists_denominator {B : CommRingCat} (x : Spec B ⟶ X.left) (v : test (S := F) X x) :
    ∃ (d : R⁰) (a : B), left (S := F) X x a = right X x (algebraMap R F d) * v := by
  let := (base X x).toAlgebra
  have scalar_eq (r : R) : left (S := F) X x (base X x r) = right X x (algebraMap R F r) := by
    change (algebraMap R B r) ⊗ₜ[R] (1 : F) = (1 : B) ⊗ₜ[R] (algebraMap R F r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  induction v using TensorProduct.inductionOn with
  | tmul b c =>
    obtain ⟨⟨a, d⟩, ha⟩ := IsLocalization.surj (R⁰) c
    refine ⟨d, b * base X x a, ?_⟩
    rw [map_mul, scalar_eq, ← ha]
    change (b ⊗ₜ[R] (1 : F)) * ((1 : B) ⊗ₜ[R] (c * algebraMap R F d)) = _
    simp [right, Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
    rw [mul_comm c, mul_comm b, ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul]
  | add v w hv hw =>
    obtain ⟨d, a, ha⟩ := hv
    obtain ⟨e, b, hb⟩ := hw
    refine ⟨d * e, base X x e * a + base X x d * b, ?_⟩
    simp only [Submonoid.coe_mul, map_add, map_mul, scalar_eq, ha, hb, mul_add]
    ring

omit [IsDomain R] in
/-- Clear a generic section in a single affine trivialization, at all test points there. -/
private theorem clear_on_affine (s : (lineOver (S := F) X L).H0 F) (i : I)
    {U : X.left.Opens} (aff : IsAffineOpen U) (le : U ≤ L.opens i) :
    ∃ (d : R⁰) (a : Γ(X.left, U)), ∀ (B : CommRingCat) (y : Spec B ⟶ (schemeOver (S := F) X).left),
      LandsIn (y ≫ projection X) U →
      PointFn.ofSection a B (y ≫ projection X) = scalar X y (algebraMap R F d) * s.val i B y := by
  let x := aff.fromSpec
  let t := testPoint (S := F) X x
  have hit : LandsIn t ((lineOver X L).opens i) := by
    change LandsIn (testPoint X x ≫ projection X) (L.opens i)
    rw [testPoint_fst]
    exact (landsIn_fromSpec aff _).mono le
  obtain ⟨d, a, ha⟩ := exists_denominator X x (s.val i _ t)
  refine ⟨d, a, fun B y hy ↦ ?_⟩
  let u := y ≫ projection X
  let f := PointFn.evalSection u hy
  have pt : Spec.map f ≫ x = u := PointFn.map_evalSection_fromSpec aff hy
  let h : test (S := F) X x →+* B := by
    letI := (base X x).toAlgebra
    letI := ((scalar X y).comp (algebraMap R F)).toAlgebra
    let g : Γ(X.left, U) →ₐ[R] B := ⟨f.hom, fun r ↦ by
      have eq : base X u r = f (base X x r) := by rw [← pt]; simp [base, Category.assoc]
      exact eq.symm.trans (DFunLike.congr_fun (base_projection X y) r)⟩
    let j : F →ₐ[R] B := ⟨scalar X y, fun _ ↦ rfl⟩
    exact (Algebra.TensorProduct.lift g j (fun _ _ ↦ Commute.all ..)).toRingHom
  have hl (b) : h (left X x b) = f b := by
    change f b * scalar X y 1 = _
    simp
  have hr (c) : h (right X x c) = scalar X y c := by
    change f 1 * scalar X y c = _
    simp
  have eqpt : specMap h ≫ t = y := by
    apply pullback.hom_ext
    · rw [Category.assoc, testPoint_fst, ← Category.assoc, ← Spec.map_comp]
      exact (congrArg (fun j ↦ Spec.map j ≫ x) (CommRingCat.hom_ext (RingHom.ext hl))).trans pt
    · change (specMap h ≫ testPoint X x) ≫ (schemeOver X).hom = y ≫ (schemeOver X).hom
      rw [Category.assoc, testPoint_snd, ← Spec.map_comp, ← Spec.map_preimage (y ≫ (schemeOver X).hom)]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hr))
  have eq := congrArg h ha
  have read : s.val i B y = h (s.val i _ t) := eqpt ▸ s.property.1.1 i (CommRingCat.ofHom h) t hit
  rw [map_mul, hl, hr, ← read] at eq
  exact (PointFn.ofSection_eq hy a).trans eq

/-- Agreement with a generic section on a cover of the integral model glues the
local equations to a section of the original line. Flatness detects equality on overlaps. -/
private theorem glue_generic [Flat X.hom] (s : (lineOver (S := F) X L).H0 F) (d : R)
    {J : Type} (V : J → X.left.Opens) (cover : IsOpenCover V) (idx : J → I)
    (le : ∀ j, V j ≤ L.opens (idx j)) (a : ∀ j, Γ(X.left, V j))
    (read : ∀ j (B : CommRingCat) (y : Spec B ⟶ (schemeOver (S := F) X).left),
      LandsIn (y ≫ projection X) (V j) →
      PointFn.ofSection (a j) B (y ≫ projection X) = scalar X y (algebraMap R F d) * s.val (idx j) B y) :
    ∃ v : L.H0 R, extend F X L (1 ⊗ₜ[R] v) = algebraMap R F d • s := by
  let π := projection (S := F) X
  let jF := specMap (algebraMap R F)
  have : IsDominant jF := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr (by
    change RingHom.ker (algebraMap R F) ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective R F)]
    exact bot_le)⟩
  have : IsSchemeTheoreticallyDominant jF := .of_isDominant _
  let f (i : I) (j : J) : PointFn X.left := L.transition i (idx j) * PointFn.ofSection (a j)
  have reg (i j) : (f i j).IsRegularOn (L.opens i ⊓ V j) :=
    ((L.regular i (idx j)).mul (PointFn.isRegularOn_ofSection (a j))).mono
      (le_inf (inf_le_inf_left _ (le j)) inf_le_right)
  have eq (i j) (B : CommRingCat) (y : Spec B ⟶ (schemeOver (S := F) X).left)
      (h : LandsIn (y ≫ π) (L.opens i)) (hj : LandsIn (y ≫ π) (V j)) :
      f i j B (y ≫ π) = scalar X y (algebraMap R F d) * s.val i B y := by
    change L.transition i (idx j) B (y ≫ π) * PointFn.ofSection (a j) B (y ≫ π) = _
    rw [read j B y hj, s.property.1.2 i (idx j) B y h (hj.mono (le j))]
    exact mul_left_comm _ _ _
  have glueChart (i : I) : ∃ v : Γ(X.left, L.opens i), ∀ j (B : CommRingCat) (x : Spec B ⟶ X.left),
      LandsIn x (L.opens i) → LandsIn x (V j) → PointFn.ofSection v B x = f i j B x := by
    apply (by simpa only [Scheme.Hom.id_preimage, Category.comp_id] using
      (PointFn.exists_ofSection_glue (U := L.opens i) (𝟙 X.left) cover (f i)) :
        (∀ j, (f i j).IsRegularOn (L.opens i ⊓ V j)) →
        (∀ j k (B : CommRingCat) (x y : Spec B ⟶ X.left), x = y → LandsIn x (L.opens i) →
          LandsIn x (V j) → LandsIn y (V k) → f i j B x = f i k B y) → _)
    · exact reg i
    · rintro j k B x _ rfl hx hj hk
      let U := (L.opens i ⊓ V j) ⊓ V k
      have left : (f i j).IsRegularOn U := (reg i j).mono inf_le_left
      have right : (f i k).IsRegularOn U := (reg i k).mono
        (le_inf (le_trans inf_le_left inf_le_left) inf_le_right)
      apply left.ext_of_dominant_of_isOpenCover π right isOpenCover_top _ B x
        (landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hx, hj⟩, hk⟩)
      intro _ A y hy _
      obtain ⟨hij, hk⟩ := landsIn_inf.mp hy
      obtain ⟨hi, hj⟩ := landsIn_inf.mp hij
      exact (eq i j A y hi hj).trans (eq i k A y hi hk).symm
  choose w hw using glueChart
  let val (i : I) := PointFn.ofSection (w i)
  have law i j (B : CommRingCat) (y : Spec B ⟶ (schemeOver (S := F) X).left)
      (hi : LandsIn (y ≫ π) (L.opens i)) (hj : LandsIn (y ≫ π) (V j)) :
      val i B (y ≫ π) = scalar X y (algebraMap R F d) * s.val i B y :=
    (hw i j B (y ≫ π) hi hj).trans (eq i j B y hi hj)
  have sec : L.IsSection val := by
    refine ⟨fun i ↦ PointFn.isRegularOn_ofSection _, fun i k B x hi hk ↦ ?_⟩
    have rhs : (L.transition i k * val k).IsRegularOn (L.opens i ⊓ L.opens k) :=
      ((L.regular i k).mul (PointFn.isRegularOn_ofSection (w k))).mono (le_inf le_rfl inf_le_right)
    apply ((PointFn.isRegularOn_ofSection (w i)).mono inf_le_left).ext_of_dominant_of_isOpenCover π rhs
      (isOpenCover_preimage cover π) _ B x (landsIn_inf.mpr ⟨hi, hk⟩)
    intro j A y hy hj
    obtain ⟨hi, hk⟩ := landsIn_inf.mp hy
    change val i A (y ≫ π) = _ * val k A (y ≫ π)
    rw [law i j A y hi hj, law k j A y hk hj, s.property.1.2 i k A y hi hk]
    exact mul_left_comm _ _ _
  let v : L.H0 R := ⟨val, sec, fun i _ _ h ↦ PointFn.ofSection_eq_zero h _⟩
  refine ⟨v, ?_⟩
  apply H0_ext
  intro i hi hk
  apply hi.ext_of_dominant_of_isOpenCover (𝟙 _) hk (isOpenCover_preimage cover π)
  intro j B y hy hj
  simp only [Category.comp_id] at *
  rw [extend_tmul_apply, map_one, one_mul, H0_smul]
  exact law i j B y hy hj

/-- A section on the generic fibre of a quasi-compact flat model extends to a
section of the same line after multiplication by a single nonzero base denominator. -/
theorem exists_integral_multiple [Flat X.hom] [CompactSpace X.left]
    (s : (lineOver (S := F) X L).H0 F) :
    ∃ (d : R⁰) (v : L.H0 R), extend F X L (1 ⊗ₜ[R] v) = algebraMap R F d • s := by
  classical
  have neigh (x : X.left) : ∃ (i : I) (V : X.left.Opens), IsAffineOpen V ∧ x ∈ V ∧ V ≤ L.opens i := by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (show x ∈ ⨆ i, L.opens i from L.isOpenCover ▸ trivial)
    obtain ⟨V, ha, hx, hl⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.left.isBasis_affineOpens) hi
    exact ⟨i, V, ha, hx, hl⟩
  choose idx V aff mem le using neigh
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (V x : Set X.left)) (fun x ↦ (V x).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem x⟩)
  have cover : IsOpenCover (fun j : t ↦ V j) := by
    apply top_unique
    intro x _
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
    obtain ⟨hjt, h⟩ := Set.mem_iUnion.mp hj
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨j, hjt⟩, h⟩
  choose d a ha using fun j : t ↦ clear_on_affine X L s (idx j) (aff j) (le j)
  let m : R⁰ := ∏ j, d j
  let e (j : t) : R⁰ := ∏ k ∈ Finset.univ.erase j, d k
  have he (j : t) : e j * d j = m := Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  let f (j : t) := base X (aff j.val).fromSpec (e j) * a j
  refine ⟨m, glue_generic X L s m (fun j : t ↦ V j) cover (fun j ↦ idx j) (fun j ↦ le j) f ?_⟩
  intro j B y hy
  let u := y ≫ projection X
  let g := PointFn.evalSection u hy
  have pt : Spec.map g ≫ (aff j.val).fromSpec = u := PointFn.map_evalSection_fromSpec (aff j.val) hy
  have coeff : g (base X (aff j.val).fromSpec (e j)) = scalar X y (algebraMap R F (e j)) := by
    calc
      _ = base X (Spec.map g ≫ (aff j.val).fromSpec) (e j) := by simp [base, Category.assoc]
      _ = _ := pt ▸ DFunLike.congr_fun (base_projection X y) (e j : R)
  rw [PointFn.ofSection_eq hy, show f j = _ from rfl, map_mul, coeff,
    ← PointFn.ofSection_eq hy (a j), ha j B y hy, ← mul_assoc, ← map_mul, ← map_mul]
  exact congrArg (fun r : R⁰ ↦ scalar X y (algebraMap R F r) * s.val (idx j) B y) (he j)

/-- Every generic section is the extension of a single integral section
divided by a nonzero scalar of the base. -/
theorem exists_integral_fraction [Flat X.hom] [CompactSpace X.left]
    (s : (lineOver (S := F) X L).H0 F) :
    ∃ (d : R⁰) (v : L.H0 R), extend F X L ((algebraMap R F d)⁻¹ ⊗ₜ[R] v) = s := by
  obtain ⟨d, v, hv⟩ := exists_integral_multiple X L s
  have hd : algebraMap R F d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
    (nonZeroDivisors.ne_zero d.property)
  refine ⟨d, v, ?_⟩
  have eq := congrArg ((algebraMap R F d)⁻¹ • ·) hv
  rwa [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, inv_smul_smul₀ hd] at eq

open PointFn in
/-- A generic frame of a line on a proper flat family extends as a frame over
a nonempty basic open of the base. The open is found by projecting the zero
locus of one integral multiple of the generic section. -/
theorem exists_basicOpen_of_generic_frame [IsProper X.hom] [Flat X.hom]
    (hc : (lineOver (S := F) X L).picClass = 0) :
    ∃ r : R, r ≠ 0 ∧ ∀ {Y : Scheme.{0}} (j : Y ⟶ X.left),
      (∀ y : Y, X.hom (j y) ∈ PrimeSpectrum.basicOpen r) → (L.pull j).picClass = 0 := by
  classical
  let Y := schemeOver (S := F) X
  let π := projection (S := F) X
  let M := lineOver (S := F) X L
  obtain ⟨u, hu⟩ := M.exists_isFrame_of_picClass_eq_zero hc
  choose a ha using fun i ↦ (hu.1.1 i).exists_ofSection
  let s : M.H0 F := ⟨fun i ↦ PointFn.ofSection (a i),
    ⟨fun _ ↦ PointFn.isRegularOn_ofSection _, fun i j B t hi hj ↦ by
      change PointFn.ofSection (a i) B t = M.transition i j B t * PointFn.ofSection (a j) B t
      rw [ha i B t hi, ha j B t hj]; exact hu.1.2 i j B t hi hj⟩,
    fun i _ t ht ↦ PointFn.ofSection_eq_zero ht _⟩
  have unit_s (i) (B : CommRingCat) (t : Spec B ⟶ Y.left) (ht : LandsIn t (M.opens i)) :
      IsUnit (s.val i B t) := by change IsUnit (PointFn.ofSection (a i) B t); rw [ha i B t ht]; exact hu.2 i B t ht
  let : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨d, v, h⟩ := exists_integral_multiple X L s
  choose b hb using fun i ↦ (v.prop.1.1 i).exists_ofSection
  have residue {Z : Scheme.{0}} (x : Z) (V : Z.Opens) : LandsIn (Z.fromSpecResidueField x) V ↔ x ∈ V :=
    landsIn_iff_mem.trans ((congrArg (fun y : Z ↦ y ∈ V) (Z.fromSpecResidueField_apply x _)).to_iff)
  let G := ⨆ i, X.left.basicOpen (b i)
  have closed : IsClosed (X.hom '' (G : Set X.left)ᶜ) := X.hom.isClosedMap _ G.isOpen.isClosed_compl
  let z : Spec (CommRingCat.of F) := (⊥ : PrimeSpectrum F)
  have outside : specMap (algebraMap R F) z ∈ (X.hom '' (G : Set X.left)ᶜ)ᶜ := by
    rintro ⟨x, hx, eq⟩
    obtain ⟨y, rfl, -⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback X.hom (specMap (algebraMap R F))) x z eq
    obtain ⟨i, hi⟩ := L.isOpenCover.exists_mem (π y)
    let t := Y.left.fromSpecResidueField y
    have ht : LandsIn (t ≫ π) (L.opens i) := landsIn_preimage.mp ((residue y _).mpr hi)
    have hm : LandsIn t (M.opens i) := landsIn_preimage.mpr ht
    have eval := congrArg (fun w : M.H0 F ↦ w.val i _ t) h
    rw [extend_tmul_apply, map_one, one_mul, H0_smul] at eval
    have hd : IsUnit (algebraMap R F d) := IsLocalization.map_units F d
    have hv : IsUnit (v.val i _ (t ≫ π)) := eval ▸ ((hd.map _).mul (unit_s i _ t hm))
    have hits := (landsIn_basicOpen ht (b i)).mpr ((hb i _ _ ht).symm ▸ hv)
    exact hx (TopologicalSpace.Opens.mem_iSup.mpr ⟨i, (residue y _).mp (landsIn_preimage.mpr hits)⟩)
  obtain ⟨_, ⟨r, rfl⟩, hr, sub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open outside closed.isOpen_compl
  have nz : algebraMap R F r ≠ 0 := hr
  refine ⟨r, fun eq ↦ nz (eq ▸ map_zero _), fun {Z} j good ↦ ?_⟩
  have hit (y : Z) : j y ∈ G := by by_contra bad; exact sub (good y) ⟨j y, bad, rfl⟩
  have frame : (L.pull j).IsFrame (fun i ↦ (v.val i).pull j) := by
    refine ⟨v.prop.1.pull j, fun i B t ht ↦ ?_⟩
    have ht' := landsIn_preimage.mp ht
    change IsUnit (v.val i B (t ≫ j))
    rw [← hb i _ _ ht', ← landsIn_basicOpen ht']
    apply landsIn_preimage.mp
    refine ht.mono fun y hy ↦ ?_
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp (hit y)
    let w := X.left.fromSpecResidueField (j y)
    have hi : LandsIn w (L.opens i) := (residue (j y) _).mpr hy
    have hu₀ : LandsIn w (X.left.basicOpen (b k)) := (residue (j y) _).mpr hk
    have hk' := hu₀.mono (X.left.basicOpen_le _)
    have hunit := (landsIn_basicOpen hk' (b k)).mp hu₀
    rw [hb k _ _ hk'] at hunit
    have hunit' := (L.isUnit_transition hi hk').mul hunit
    rw [← v.prop.1.2 i k _ w hi hk', ← hb i _ w hi, ← landsIn_basicOpen hi] at hunit'
    exact (residue (j y) _).mp hunit'
  rw [← LineBundle.picClass_one]
  have one : (LineBundle.one : LineBundle Z Unit).IsFrame 1 := by
    simp [LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]
  exact LineBundle.picClass_eq_iff.mpr ⟨_, frame.mul one.inv⟩

/-- A nonzero algebraic section on any field extension of the generic fibre
gives a nonzero section of the original integral line. -/
theorem exists_nonzero_of_geometric_section {C : Type} [Field C] [Algebra F C] [Algebra R C]
    [IsScalarTower R F C] [Flat X.hom] [CompactSpace X.left]
    (s : (lineOver (S := C) X L).H0 C) (hs : s ≠ 0) : ∃ v : L.H0 R, v ≠ 0 := by
  let A := schemeOver (S := F) X
  let B := schemeOver (S := C) A
  let π := projection (S := C) A
  have base_eq : specMap (algebraMap F C) ≫ specMap (algebraMap R F) = specMap (algebraMap R C) := by
    rw [specMap, specMap, ← Spec.map_comp, specMap]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R F C).symm)
  have sq : IsPullback (π ≫ projection X) B.hom X.hom (specMap (algebraMap R C)) := by
    rw [← base_eq]
    exact (IsPullback.of_hasPullback A.hom (specMap (algebraMap F C))).paste_horiz
      (IsPullback.of_hasPullback X.hom (specMap (algebraMap R F)))
  let J := sq.isoPullback
  have lines : lineOver (S := C) A (lineOver X L) = (lineOver (S := C) X L).pull J.hom :=
    congrArg (fun q ↦ L.pull q) sq.isoPullback_hom_fst.symm
  let t := pullSections (X := schemeOver (S := C) X) (X' := B) (f := J.hom) (RingHom.id C)
    (by
      have h : J.hom ≫ (schemeOver X).hom = B.hom := sq.isoPullback_hom_snd
      rw [h]
      exact (Category.comp_id B.hom).symm.trans (congrArg (B.hom ≫ ·) (Spec.map_id _).symm)) lines s
  have ht : t ≠ 0 := by
    intro eq
    apply hs
    apply H0_ext
    intro i _ _ U x _
    have e := congrArg (fun w : (lineOver (S := C) A (lineOver X L)).H0 C ↦ w.val i U (x ≫ J.inv)) eq
    change s.val i U ((x ≫ J.inv) ≫ J.hom) = 0 at e
    rw [Category.assoc, J.inv_hom_id] at e
    exact (congrArg (s.val i U) (Category.comp_id x)).symm.trans e
  obtain ⟨g, hg⟩ := exists_nonzero_of_free_baseChange A (lineOver X L) t ht
  obtain ⟨d, v, hv⟩ := exists_integral_multiple X L g
  refine ⟨v, fun hz ↦ ?_⟩
  have hd : algebraMap R F d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).2
    (nonZeroDivisors.ne_zero d.property)
  exact hg (by simpa [hz, hd] using hv.symm)

end FractionField

section ParameterClass

variable {K k B D : Type} [Field K] [Field k] [Algebra K k] [IsAlgClosed k] [Field B] [Algebra k B]
    [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D]
    [Algebra K B] [Algebra K D] [IsScalarTower K k B] [IsScalarTower K k D]

/-- A generic equality of two classes on the constant abelian variety extends
to a specialization of the parameter in the algebraically closed ground
field. The other coefficient field and its fibre stay fixed. -/
theorem exists_specialization_of_generic_class (X : Over (Spec (.of K))) [IsProper X.hom] [Flat X.hom]
    (b : Pic (schemeOver (S := B) X).left) (d : Pic (schemeOver (S := D) X).left)
    (generic : let R := B ⊗[k] D
      letI : IsDomain R := isDomain_parameter_baseChange
      let Y := schemeOver (S := R) X
      let i : B →ₐ[k] R := Algebra.TensorProduct.includeLeft
      let j : D →ₐ[k] R := Algebra.TensorProduct.includeRight
      Pic.pull (projection (S := FractionRing R) Y)
        (Pic.pull (ModelDescent.bcMap X.hom (i.restrictScalars K)) b - Pic.pull (ModelDescent.bcMap X.hom (j.restrictScalars K)) d) = 0) :
    ∃ v : D →ₐ[k] k, b = Pic.pull (ModelDescent.bcMap X.hom (((Algebra.ofId k B).comp v).restrictScalars K)) d := by
  let R := B ⊗[k] D
  let : IsDomain R := isDomain_parameter_baseChange
  let Y := schemeOver (S := R) X
  let i : B →ₐ[k] R := Algebra.TensorProduct.includeLeft
  let j : D →ₐ[k] R := Algebra.TensorProduct.includeRight
  let c := Pic.pull (ModelDescent.bcMap X.hom (i.restrictScalars K)) b - Pic.pull (ModelDescent.bcMap X.hom (j.restrictScalars K)) d
  obtain ⟨_, L, hc⟩ := c.exists_picClass_eq
  have g : (lineOver (S := FractionRing R) Y L).picClass = 0 := by
    rw [← Pic.pull_picClass, hc]
    exact generic
  have : IsProper Y.hom := inferInstanceAs (IsProper (pullback.snd X.hom _))
  have : Flat Y.hom := inferInstanceAs (Flat (pullback.snd X.hom _))
  obtain ⟨r, hr, frame⟩ := exists_basicOpen_of_generic_frame Y L g
  obtain ⟨v, hv, _⟩ := exists_specialization_pair r r hr hr
  let e := Algebra.TensorProduct.productMap (AlgHom.id k B) ((Algebra.ofId k B).comp v)
  let f := ModelDescent.bcMap X.hom (e.restrictScalars K)
  have openAt (x : (schemeOver (S := B) X).left) : Y.hom (f x) ∈ PrimeSpectrum.basicOpen r := by
    change (f ≫ pullback.snd _ _) x ∈ _
    rw [ModelDescent.bcMap_snd]
    change e r ∉ ((schemeOver (S := B) X).hom x).asIdeal
    exact fun hm ↦ ((schemeOver (S := B) X).hom x).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hm (isUnit_iff_ne_zero.mpr hv))
  have eq := frame f openAt
  rw [← Pic.pull_picClass, hc] at eq
  change Pic.pull f (_ - _) = 0 at eq
  rw [map_sub, sub_eq_zero, ← Pic.pull_comp, ← Pic.pull_comp] at eq
  have left : f ≫ ModelDescent.bcMap X.hom (i.restrictScalars K) = 𝟙 _ := by
    rw [ModelDescent.bcMap_comp]
    exact ModelDescent.bcMap_eq_id _ _ (AlgHom.congr_fun
      (Algebra.TensorProduct.productMap_left (AlgHom.id k B) ((Algebra.ofId k B).comp v)))
  have right : f ≫ ModelDescent.bcMap X.hom (j.restrictScalars K) =
      ModelDescent.bcMap X.hom (((Algebra.ofId k B).comp v).restrictScalars K) := by
    apply ModelDescent.bcMap_comp_of_eq
    exact AlgHom.congr_fun (Algebra.TensorProduct.productMap_right (AlgHom.id k B) ((Algebra.ofId k B).comp v))
  exact ⟨v, by simpa only [left, right, Pic.pull_id] using eq⟩

end ParameterClass

end ERH.VacuumDescent.ThetaPushforward

open NumberField
open scoped MonoidalCategory

namespace ERH.VacuumDescent.PrincipalThetaModel

/-- Sections commute with inclusion of number fields because the larger
integer ring is finite projective over the smaller one. -/
def sectionsEquivOver
    {W : Type} [Field W] [CharZero W] {K T : IntermediateField ℚ W} [NumberField K] [NumberField T]
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) {I : Type} (L : LineBundle A.left I) (j : K ≤ T) :
    letI := (ringOfIntegersIncl j).toAlgebra
    (𝓞 T) ⊗[𝓞 K] (L.H0 (𝓞 K)) ≃ₗ[𝓞 T] (lineOver A L j).H0 (𝓞 T) := by
  let := (ringOfIntegersIncl j).toAlgebra
  have : Module.Finite (𝓞 K) (𝓞 T) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 T)
  have : Module.IsTorsionFree (𝓞 K) (𝓞 T) := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun _ _ eq ↦ RingOfIntegers.ext (Subtype.ext (congrArg (fun z : 𝓞 T ↦ ((z : T) : W)) eq)))
  have : Module.FinitePresentation (𝓞 K) (𝓞 T) := Module.finitePresentation_of_finite (𝓞 K) (𝓞 T)
  have : Module.Projective (𝓞 K) (𝓞 T) := Module.Flat.projective_of_finitePresentation
  exact ThetaPushforward.equivOfFiniteProjective A L

/-- Over any coefficient extension, the pulled-back integral basis is a basis
of sections of the pulled line. Its generator evaluates to the original
section on the projected point of every test algebra. -/
theorem exists_pulled_basis
    {W : Type} [Field W] [CharZero W] {K T : IntermediateField ℚ W} [NumberField K] [NumberField T]
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) {I : Type} (L : LineBundle A.left I)
    (b : Module.Basis Unit (𝓞 K) (L.H0 (𝓞 K))) (j : K ≤ T) :
    ∃ b' : Module.Basis Unit (𝓞 T) ((lineOver A L j).H0 (𝓞 T)),
      ∀ (i : I) (B : CommRingCat) (x : Spec B ⟶ (groupOver A j).left),
        (b' ()).val i B x = (b ()).val i B (x ≫ pullback.fst A.hom (specMap (ringOfIntegersIncl j))) := by
  let := (ringOfIntegersIncl j).toAlgebra
  let e := sectionsEquivOver A L j
  refine ⟨(b.baseChange (𝓞 T)).map e, fun i B x ↦ ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  change (Spec.preimage (x ≫ (groupOver A j).hom)).hom 1 *
    (b ()).val i B (x ≫ pullback.fst A.hom (specMap (ringOfIntegersIncl j))) = _
  rw [map_one, one_mul]

/-- A good symmetric rigidified line with invertible integral pushforward
acquires a primitive generator after a finite extension. The pushed-forward
line commutes with all further scalar extensions by finite projectivity. -/
theorem exists_principalModel_of_invertible_pushforward
    {W : Type} [Field W] [CharZero W] [IsAlgClosed W] {K : IntermediateField ℚ W} [NumberField K]
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A]
    {I : Type} (N : LineBundle A.left I) [Module.Invertible (𝓞 K) (N.H0 (𝓞 K))]
    (r : I → PointFn (Spec (CommRingCat.of (𝓞 K))))
    (hr : (N.pull (0 : 𝟙_ _ ⟶ A).left).IsFrame r) (hs : (N.pull (-𝟙 A).left).IsIsomorphic N) :
    ∃ (L : IntermediateField ℚ W) (_ : NumberField L) (h : K ≤ L),
      ∀ (T : IntermediateField ℚ W) [NumberField T] (j : L ≤ T),
        ∃ b : Module.Basis Unit (𝓞 T) ((lineOver A N (h.trans j)).H0 (𝓞 T)),
          let D := ofBaseChange A N (h.trans j) r hr hs b
          D.group = groupOver A (h.trans j) ∧ D.section = (b ()).val := by
  obtain ⟨L, _, h, gen⟩ := exists_principalModel_of_good_extension A N r hr hs
  refine ⟨L, inferInstance, h, ?_⟩
  intro T _ j
  exact gen T j (sectionsEquivOver A N (h.trans j))

end ERH.VacuumDescent.PrincipalThetaModel
