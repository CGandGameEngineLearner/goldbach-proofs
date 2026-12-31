import Conjectures.Liuxiv.SpecialLinearWhittakerDescent

/-!
# General and special linear groups over the adele ring

For the type A restriction in Liu, liuxiv:2612.0205v1, Theorem 4.11, pp. 62–63.
Both a matrix and its inverse must be integral on the same cofinite set.
The full integral subgroup controls the topology of the restricted product.
-/

noncomputable section

namespace Liuxiv.GeneralLinearAdelicCoordinates

open Matrix RestrictedProduct Filter Topology SpecialLinearRestrictedProduct
open SpecialLinearWhittakerDescent
open scoped RestrictedProduct

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] (S : Subring R)

theorem subring_injective : Function.Injective (S.subtype.mapMatrix : Matrix m m S →+* Matrix m m R) :=
  Matrix.map_injective (f := S.subtype) Subtype.val_injective

/-- Lifting the two matrices separately gives an inverse pair by injectivity. -/
theorem integral_iff (x : GL m R) :
    x ∈ (GeneralLinearGroup.map S.subtype).range ↔
      (∀ i j, x.val i j ∈ S) ∧ ∀ i j, x.inv i j ∈ S := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun i j => (a.val i j).property, fun i j => (a.inv i j).property⟩
  · rintro ⟨hv, hi⟩
    let a : Matrix m m S := Matrix.of fun i j => ⟨x.val i j, hv i j⟩
    let b : Matrix m m S := Matrix.of fun i j => ⟨x.inv i j, hi i j⟩
    have ha : S.subtype.mapMatrix a = x.val := rfl
    have hb : S.subtype.mapMatrix b = x.inv := rfl
    have hab : a * b = 1 := by
      apply subring_injective S
      rw [map_mul, ha, hb, x.val_inv, map_one]
    have hba : b * a = 1 := by
      apply subring_injective S
      rw [map_mul, ha, hb, x.inv_val, map_one]
    exact ⟨⟨a, b, hab, hba⟩, Units.ext ha⟩

theorem integral_eq :
    (GeneralLinearGroup.map (n := m) S.subtype).range =
      (S.matrix : Subring (Matrix m m R)).toSubmonoid.units :=
  SetLike.ext fun x => integral_iff S x

section Topology
variable [TopologicalSpace R]

theorem matrix_open (ho : IsOpen (S : Set R)) :
    IsOpen (S.matrix (n := m) : Set (Matrix m m R)) :=
  ho.matrix

theorem matrix_compact (hc : IsCompact (S : Set R)) :
    IsCompact (S.matrix (n := m) : Set (Matrix m m R)) :=
  hc.matrix

theorem integral_open (ho : IsOpen (S : Set R)) :
    IsOpen ((GeneralLinearGroup.map (n := m) S.subtype).range : Set (GL m R)) := by
  rw [integral_eq]
  exact Submonoid.isOpen_units (matrix_open S ho)

theorem integral_compact [T1Space R] [IsTopologicalRing R] (hc : IsCompact (S : Set R)) :
    IsCompact ((GeneralLinearGroup.map (n := m) S.subtype).range : Set (GL m R)) := by
  rw [integral_eq]
  exact Submonoid.units_isCompact (matrix_compact S hc)

end Topology

variable {ι : Type*} {F : ι → Type*} [∀ v, Field (F v)] (O : ∀ v, Subring (F v))

abbrev Adeles (O : ∀ v, Subring (F v)) := Πʳ v, [F v, O v]

theorem mem_iff (v : ι) (x : GL m (F v)) :
    x ∈ integralGL O m v ↔ (∀ i j, x.val i j ∈ O v) ∧ ∀ i j, x.inv i j ∈ O v :=
  integral_iff (O v) x

def atPlace (m : Type*) [Fintype m] [DecidableEq m] (v : ι) : GL m (Adeles O) →* GL m (F v) :=
  GeneralLinearGroup.map (evalRingHom F (B := O) v)

theorem atPlace_val (v : ι) (x : GL m (Adeles O)) (i j : m) :
    (atPlace O m v x).val i j = x.val i j v := rfl

theorem atPlace_inv (v : ι) (x : GL m (Adeles O)) (i j : m) :
    (atPlace O m v x).inv i j = x.inv i j v := rfl

theorem eventually_integral (x : GL m (Adeles O)) :
    ∀ᶠ v in cofinite, atPlace O m v x ∈ integralGL O m v := by
  have aux (a : Matrix m m (Adeles O)) : ∀ᶠ v in cofinite, ∀ i j, a i j v ∈ O v :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (a i j).property
  exact ((aux x.val).and (aux x.inv)).mono fun v hv => (mem_iff O v _).mpr hv

def separate (m : Type*) [Fintype m] [DecidableEq m] : GL m (Adeles O) →* General O m where
  toFun x := ⟨fun v => atPlace O m v x, eventually_integral O x⟩
  map_one' := RestrictedProduct.ext _ _ fun v => map_one (atPlace O m v)
  map_mul' x y := RestrictedProduct.ext _ _ fun v => map_mul (atPlace O m v) x y

theorem separate_apply (x : GL m (Adeles O)) (v : ι) : separate O m x v = atPlace O m v x := rfl

theorem separate_det (x : GL m (Adeles O)) (v : ι) :
    (GeneralLinearGroup.det (separate O m x v)).val = (GeneralLinearGroup.det x).val v := by
  rw [separate_apply, atPlace, GeneralLinearGroup.map_det]
  rfl

/-- The local matrices assemble entrywise since the family is restricted. -/
def matrix (x : General O m) : Matrix m m (Adeles O) :=
  Matrix.of fun i j => ⟨fun v => (x v).val i j,
    x.property.mono fun v hv => ((mem_iff O v _).mp hv).1 i j⟩

theorem matrix_apply (x : General O m) (i j : m) (v : ι) :
    matrix O x i j v = (x v).val i j := rfl

theorem matrix_place (x : General O m) (v : ι) :
    (evalRingHom F (B := O) v).mapMatrix (matrix O x) = (x v).val := rfl

theorem matrix_ext {x y : Matrix m m (Adeles O)}
    (h : ∀ v, (evalRingHom F (B := O) v).mapMatrix x = (evalRingHom F (B := O) v).mapMatrix y) :
    x = y :=
  Matrix.ext fun i j => RestrictedProduct.ext _ _ fun v => congrArg (fun a => a i j) (h v)

theorem matrix_mul (x y : General O m) : matrix O (x*y) = matrix O x * matrix O y := by
  apply matrix_ext O
  intro v
  rw [map_mul, matrix_place, matrix_place, matrix_place]
  rfl

theorem matrix_one : matrix O (1 : General O m) = 1 := by
  apply matrix_ext O
  intro v
  rw [map_one, matrix_place]
  rfl

def assemble (m : Type*) [Fintype m] [DecidableEq m] : General O m →* GL m (Adeles O) where
  toFun x := ⟨matrix O x, matrix O x⁻¹, by rw [← matrix_mul, mul_inv_cancel, matrix_one],
    by rw [← matrix_mul, inv_mul_cancel, matrix_one]⟩
  map_one' := Units.ext (matrix_one O)
  map_mul' x y := Units.ext (matrix_mul O x y)

theorem assemble_val (x : General O m) : (assemble O m x).val = matrix O x := rfl

theorem assemble_separate (x : GL m (Adeles O)) : assemble O m (separate O m x) = x :=
  Units.ext (Matrix.ext fun _ _ => RestrictedProduct.ext _ _ fun _ => rfl)

theorem separate_assemble (x : General O m) : separate O m (assemble O m x) = x :=
  RestrictedProduct.ext _ _ fun _ => Units.ext rfl

def equiv (m : Type*) [Fintype m] [DecidableEq m] : GL m (Adeles O) ≃* General O m where
  __ := separate O m
  invFun := assemble O m
  left_inv := assemble_separate O
  right_inv := separate_assemble O

theorem equiv_apply (x : GL m (Adeles O)) : equiv O m x = separate O m x := rfl

theorem equiv_symm (x : General O m) : (equiv O m).symm x = assemble O m x := rfl

theorem det_iff (x : GL m (Adeles O)) :
    GeneralLinearGroup.det x = 1 ↔ separate O m x ∈ (incl (integralGL O m)).range := by
  rw [SpecialLinearRestrictedProduct.mem_range]
  constructor
  · intro h v
    apply Units.ext
    rw [separate_det, h]
    rfl
  · intro h
    apply Units.ext
    refine RestrictedProduct.ext _ _ fun v => ?_
    rw [← separate_det, h]
    rfl

variable [∀ v, TopologicalSpace (F v)] [∀ v, IsTopologicalRing (F v)]

omit [∀ v, IsTopologicalRing (F v)] in
theorem matrix_continuous : Continuous (matrix O (m := m)) := by
  refine continuous_matrix fun i j => ?_
  exact mapAlong_continuous (fun v => GL m (F v)) F (A₁ := fun v => integralGL O m v)
    (A₂ := fun v => O v) id (tendsto_id (x := cofinite)) (fun _ x => x.val i j)
    (Eventually.of_forall fun v x hx => ((mem_iff O v x).mp hx).1 i j)
    (fun _ => Units.continuous_val.matrix_elem i j)

theorem assemble_continuous : Continuous (assemble O m) :=
  Units.continuous_iff.mpr ⟨matrix_continuous O, (matrix_continuous O).comp continuous_inv⟩

omit [∀ v, IsTopologicalRing (F v)] in
theorem atPlace_continuous (v : ι) : Continuous (atPlace O m v) :=
  Units.continuous_iff.mpr
    ⟨continuous_matrix fun i j => (continuous_eval v).comp (Units.continuous_val.matrix_elem i j),
     continuous_matrix fun i j => (continuous_eval v).comp (Units.continuous_coe_inv.matrix_elem i j)⟩

omit [∀ v, IsTopologicalRing (F v)] in
theorem local_open (ho : ∀ v, IsOpen (O v : Set (F v))) (v : ι) :
    IsOpen (integralGL O m v : Set (GL m (F v))) :=
  integral_open (O v) (ho v)

theorem local_compact [∀ v, T1Space (F v)] (hc : ∀ v, IsCompact (O v : Set (F v))) (v : ι) :
    IsCompact (integralGL O m v : Set (GL m (F v))) :=
  integral_compact (O v) (hc v)

theorem sl_open (ho : ∀ v, IsOpen (O v : Set (F v))) (v : ι) :
    IsOpen (integralSL O m v : Set (SpecialLinearGroup m (F v))) := by
  rw [← pull_integral]
  exact open_pull _ v (local_open O ho v)

theorem sl_compact [∀ v, T1Space (F v)] (hc : ∀ v, IsCompact (O v : Set (F v))) (v : ι) :
    IsCompact (integralSL O m v : Set (SpecialLinearGroup m (F v))) := by
  rw [← pull_integral]
  exact compact_pull _ v (local_compact O hc v)

/-- The simultaneous integral level at all places. -/
def level (m : Type*) [Fintype m] [DecidableEq m] : Subgroup (GL m (Adeles O)) :=
  ⨅ v, (integralGL O m v).comap (atPlace O m v)

omit [∀ v, IsTopologicalRing (F v)] [∀ v, TopologicalSpace (F v)] in
theorem mem_level (x : GL m (Adeles O)) :
    x ∈ level O m ↔ ∀ v, separate O m x v ∈ integralGL O m v :=
  Subgroup.mem_iInf

omit [∀ v, IsTopologicalRing (F v)] [∀ v, TopologicalSpace (F v)] in
theorem level_entries (x : GL m (Adeles O)) :
    x ∈ level O m ↔
      (∀ i j v, x.val i j v ∈ O v) ∧ ∀ i j v, x.inv i j v ∈ O v := by
  rw [mem_level]
  constructor
  · intro h
    exact ⟨fun i j v => ((mem_iff O v _).mp (h v)).1 i j,
      fun i j v => ((mem_iff O v _).mp (h v)).2 i j⟩
  · rintro ⟨h, h'⟩ v
    exact (mem_iff O v _).mpr ⟨fun i j => h i j v, fun i j => h' i j v⟩

variable [ho : Fact (∀ v, IsOpen (O v : Set (F v)))]

omit [∀ v, IsTopologicalRing (F v)] in
theorem level_open : IsOpen (level O m : Set (GL m (Adeles O))) := by
  let A : Set (Adeles O) := {a | ∀ v, a v ∈ O v}
  have hA : IsOpen A := isOpen_forall_mem ho.out
  have hM : IsOpen (A.matrix : Set (Matrix m m (Adeles O))) := hA.matrix
  rw [show (level O m : Set (GL m (Adeles O))) =
      Units.val ⁻¹' A.matrix ∩ (fun x => (x⁻¹ : GL m (Adeles O)).val) ⁻¹' A.matrix from
    Set.ext fun x => level_entries O x]
  exact (hM.preimage Units.continuous_val).inter (hM.preimage Units.continuous_coe_inv)

/-- On the open integral level the coordinates land in an ordinary product.
The structure map gives continuity there, and translation gives it everywhere. -/
theorem separate_continuous : Continuous (separate O m) := by
  have : Fact (∀ v, IsOpen (integralGL O m v : Set (GL m (F v)))) := ⟨local_open O ho.out⟩
  let b : level O m → ∀ v, integralGL O m v :=
    fun x v => ⟨atPlace O m v x.val, (mem_level O x.val).mp x.property v⟩
  have hb : Continuous b := continuous_pi fun v =>
    ((atPlace_continuous O v).comp continuous_subtype_val).subtype_mk _
  have hs : Continuous (separate O m ∘ ((↑) : level O m → _)) :=
    (isEmbedding_structureMap (R := fun v => GL m (F v))
      (A := fun v => integralGL O m v) (𝓕 := cofinite)).continuous.comp hb
  exact continuous_of_continuousAt_one (separate O m)
    (((level_open O).isOpenEmbedding_subtypeVal.continuousAt_iff (x := 1)).mp hs.continuousAt)

def topEquiv (m : Type*) [Fintype m] [DecidableEq m] : GL m (Adeles O) ≃ₜ* General O m where
  __ := equiv O m
  continuous_toFun := separate_continuous O
  continuous_invFun := assemble_continuous O

theorem topEquiv_apply (x : GL m (Adeles O)) : topEquiv O m x = separate O m x := rfl

theorem topEquiv_symm (x : General O m) : (topEquiv O m).symm x = assemble O m x := rfl

theorem level_compact (hc : ∀ v, IsCompact (integralGL O m v : Set (GL m (F v)))) :
    IsCompact (level O m : Set (GL m (Adeles O))) := by
  have (v : ι) : CompactSpace (integralGL O m v) := isCompact_iff_compactSpace.mp (hc v)
  let b := structureMap (fun v => GL m (F v)) (fun v => integralGL O m v) cofinite
  have he : Set.range (assemble O m ∘ b) = (level O m : Set (GL m (Adeles O))) := by
    ext x
    rw [SetLike.mem_coe, mem_level]
    constructor
    · rintro ⟨y, rfl⟩ v
      rw [Function.comp_apply, separate_assemble]
      exact (y v).property
    · intro h
      exact ⟨fun v => ⟨separate O m x v, h v⟩, assemble_separate O x⟩
  rw [← he]
  exact isCompact_range ((topEquiv O m).continuous_invFun.comp isEmbedding_structureMap.continuous)

/-- The determinant-one family is obtained through the existing restricted SL inclusion. -/
def special (m : Type*) [Fintype m] [DecidableEq m] :
    SpecialLinearGroup m (Adeles O) →* Special O m :=
  factor (integralGL O m) ((separate O m).comp SpecialLinearGroup.toGL)
    (fun x => (SpecialLinearRestrictedProduct.mem_range _ _).mp
      ((det_iff O _).mp (SpecialLinearGroup.coeToGL_det x)))

omit [∀ v, TopologicalSpace (F v)] [∀ v, IsTopologicalRing (F v)]
    [Fact (∀ v, IsOpen (O v : Set (F v)))] in
theorem incl_special (x : SpecialLinearGroup m (Adeles O)) :
    incl (integralGL O m) (special O m x) = separate O m (SpecialLinearGroup.toGL x) :=
  incl_factor _ _ _ x

omit [∀ v, TopologicalSpace (F v)] [∀ v, IsTopologicalRing (F v)]
    [Fact (∀ v, IsOpen (O v : Set (F v)))] in
theorem special_bijective : Function.Bijective (special O m) := by
  constructor
  · intro x y h
    apply SpecialLinearGroup.toGL_injective
    apply (equiv O m).injective
    rw [equiv_apply, equiv_apply, ← incl_special, ← incl_special, h]
  · intro y
    let x := assemble O m (incl (integralGL O m) y)
    have hs : separate O m x = incl (integralGL O m) y := separate_assemble O _
    have hx : x ∈ (SpecialLinearGroup.toGL (n := m) (R := Adeles O)).range := by
      rw [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker, det_iff, hs]
      exact ⟨y, rfl⟩
    obtain ⟨a, ha⟩ := hx
    refine ⟨a, SpecialLinearRestrictedProduct.injective _ ?_⟩
    rw [incl_special, ha, hs]

theorem special_continuous : Continuous (special O m) := by
  have : Fact (∀ v, IsOpen (integralGL O m v : Set (GL m (F v)))) := ⟨local_open O ho.out⟩
  apply (embedding (integralGL O m)).isInducing.continuous_iff.mpr
  exact ((separate_continuous O).comp SpecialLinearGroup.continuous_toGL).congr
    fun x => (incl_special O x).symm

def slEquiv (m : Type*) [Fintype m] [DecidableEq m] :
    SpecialLinearGroup m (Adeles O) ≃ₜ* Special O m where
  __ := MulEquiv.ofBijective (special O m) (special_bijective O)
  continuous_toFun := special_continuous O
  continuous_invFun := by
    let e := MulEquiv.ofBijective (special O m) (special_bijective O)
    apply SpecialLinearGroup.isInducing_toGL.continuous_iff.mpr
    refine ((assemble_continuous O).comp (continuous_incl (integralGL O m))).congr fun y => ?_
    change assemble O m (incl (integralGL O m) y) = SpecialLinearGroup.toGL (e.symm y)
    conv_lhs => rw [← e.apply_symm_apply y]
    change assemble O m (incl (integralGL O m) (special O m (e.symm y))) = _
    rw [incl_special, assemble_separate]

theorem slEquiv_apply (x : SpecialLinearGroup m (Adeles O)) : slEquiv O m x = special O m x :=
  rfl

theorem sl_place (x : SpecialLinearGroup m (Adeles O)) (v : ι) :
    slEquiv O m x v = SpecialLinearGroup.map (evalRingHom F (B := O) v) x := by
  apply SpecialLinearGroup.toGL_injective
  rw [slEquiv_apply, ← incl_apply, incl_special, separate_apply, atPlace, commute_map]

end Liuxiv.GeneralLinearAdelicCoordinates
