import New.Congruences.FirstOrder.RitterWeissUnitLog
import New.Congruences.FirstOrder.RitterWeissPlaceLattice

/-! # The smoothed regulator on the actual exceptional divisors -/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem LinearMap
open scoped TensorProduct Classical

variable {K : Type} [Field K] [NumberField K] (B : Finset (FinPlace K))
local notation "arch" => InfinitePlace K
local notation "allArch" => (Finset.univ : Finset arch)
local notation "places" => B ⊕ allArch
local notation "markedArch" => (Sum.inr (Subtype.mk (w₀ : arch) (Finset.mem_univ _) : allArch) : places)
local notation "rest" => {v : places // v ≠ markedArch}

private def splitPlaces : (rest → ℝ) ≃ₗ[ℝ] ((B → ℝ) × logSpace K) where
  toFun x := (fun w ↦ x ⟨.inl w, by simp⟩, fun v ↦ x ⟨.inr ⟨v.val, Finset.mem_univ _⟩,
    fun h ↦ v.property (congrArg Subtype.val (Sum.inr.inj h))⟩)
  invFun x v := match hv : v.val with
    | .inl w => x.1 w
    | .inr u => x.2 ⟨u.val, fun h ↦ v.property (hv.trans (congrArg Sum.inr (Subtype.ext h)))⟩
  left_inv x := by funext ⟨p,hp⟩; cases p <;> rfl
  right_inv x := by rfl
  map_add' x y := rfl
  map_smul' r x := rfl

private def centeredCoordinates : ((B → ℝ) × logSpace K) ≃ₗ[ℝ] ((B → ℝ) × logSpace K) where
  toFun x := (x.1, fun v ↦ x.2 v + (∑ i, x.1 i) / Fintype.card arch)
  invFun x := (x.1, fun v ↦ x.2 v - (∑ i, x.1 i) / Fintype.card arch)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp [Finset.sum_add_distrib]; ring
  map_smul' r x := by ext <;> simp [← Finset.mul_sum]; ring

/-- Read finite coefficients and independent centered archimedean coordinates
of a real tensor of integral exceptional divisors of degree zero. -/
def placeLogCoordinates : (ℝ ⊗[ℤ] ker (placeAugmentation places)) ≃ₗ[ℝ] ((B → ℝ) × logSpace K) :=
  ((realOmitPlaceEquiv markedArch).trans (splitPlaces B)).trans (centeredCoordinates B)

theorem placeLogCoordinates_fst (x : ℝ ⊗[ℤ] ker (placeAugmentation places)) (w : B) :
    (placeLogCoordinates B x).1 w = realPlaceValues x (.inl w) :=
  realOmitPlaceEquiv_apply markedArch x _

theorem placeLogCoordinates_snd (x : ℝ ⊗[ℤ] ker (placeAugmentation places)) (v : {v : arch // v ≠ w₀}) :
    (placeLogCoordinates B x).2 v = realPlaceValues x (.inr ⟨v.val, Finset.mem_univ _⟩) +
      (∑ i : B, realPlaceValues x (.inl i)) / Fintype.card arch := by
  change realOmitPlaceEquiv markedArch x _ + (∑ i : B, realOmitPlaceEquiv markedArch x _) / _ = _
  simp only [realOmitPlaceEquiv_apply]

variable (T : Set (FinPlace K)) (hBT : Disjoint (B : Set (FinPlace K)) T) (hT : T.Finite)
local notation "U" => New.BrumerStark.sUnits K B T

/-- Compare the exact smoothed S-unit group with the integral degree-zero
place lattice over the reals. The target includes every infinite place. -/
def smoothedUnitPlaceEquiv (hf : Module.Free ℤ U) :
    (ℝ ⊗[ℤ] U) ≃ₗ[ℝ] (ℝ ⊗[ℤ] ker (placeAugmentation places)) :=
  (smoothedUnitLogEquiv B T hBT hT hf).trans (placeLogCoordinates B).symm

private def finiteReading (x : Kˣ) (w : B) : ℝ := (WithZero.log (w.val.valuation K (x : K)) : ℤ)
private def archReading (x : Kˣ) (w : arch) : ℝ := (w.mult : ℝ) * Real.log (w (x : K))

/-- Place readings in the augmentation lattice. The same centering is
used at every infinite place, including the distinguished one. -/
def unitPlaceReading (x : Kˣ) : places → ℝ
  | .inl w => finiteReading B x w
  | .inr w => archReading x w.val - ((∑ v, archReading x v) + ∑ i, finiteReading B x i) / Fintype.card arch

private theorem sum_reading (x : Kˣ) : ∑ v, unitPlaceReading B x v = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [unitPlaceReading]
  let e : allArch ≃ arch := Equiv.subtypeUnivEquiv (fun v : arch ↦ Finset.mem_univ v)
  rw [Finset.sum_sub_distrib, show (∑ w : allArch, archReading x w.val) = ∑ w, archReading x w from
    e.sum_comp _, Finset.sum_const, Finset.card_univ, Fintype.card_congr e, nsmul_eq_mul]
  have hn : (Fintype.card arch : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  ring

/-- At every actual place the real comparison takes the global unit to
its logarithm at that place. This includes the deleted archimedean coordinate. -/
theorem smoothedUnitPlaceEquiv_read (hf : Module.Free ℤ U) (y : U) :
    realPlaceValues (smoothedUnitPlaceEquiv B T hBT hT hf (1 ⊗ₜ[ℤ] y)) = unitPlaceReading B y.val.toMul.val := by
  let x := smoothedUnitPlaceEquiv B T hBT hT hf (1 ⊗ₜ[ℤ] y)
  have hx : placeLogCoordinates B x = smoothedUnitLog B T y := by
    change placeLogCoordinates B ((placeLogCoordinates B).symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    change (smoothedUnitLog B T).liftBaseChange ℝ _ = _
    rw [liftBaseChange_tmul, one_smul]
  have hv (w : B) : realPlaceValues x (.inl w) = finiteReading B y.val.toMul.val w := by
    rw [← placeLogCoordinates_fst, hx]
    rfl
  change realPlaceValues x = _
  apply eq_of_sum_of_rest markedArch (sum_realPlaceValues x) (sum_reading B _)
  rintro (w | v) h
  · exact hv w
  · have hne : v.val ≠ w₀ := fun e ↦ h (congrArg Sum.inr (Subtype.ext e))
    have h' := congrArg (fun t : (B → ℝ) × logSpace K ↦ t.2 ⟨v.val, hne⟩) hx
    change (placeLogCoordinates B x).2 _ = archReading y.val.toMul.val v.val -
      (∑ j, archReading y.val.toMul.val j) / Fintype.card arch at h'
    rw [placeLogCoordinates_snd] at h'
    simp only [hv] at h'
    change realPlaceValues x (.inr v) = archReading y.val.toMul.val v.val - _ / _
    rw [add_div]
    linarith


variable {F : Type} [Field F] [Algebra F K]
variable (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)

private def finitePerm (g : K ≃ₐ[F] K) : B ≃ B where
  toFun v := ⟨g • v.val, hB g _ v.property⟩
  invFun v := ⟨g⁻¹ • v.val, hB g⁻¹ _ v.property⟩
  left_inv v := Subtype.ext (inv_smul_smul g v.val)
  right_inv v := Subtype.ext (smul_inv_smul g v.val)

/-- Galois permutation on the same finite and infinite places used in
the arithmetic square. -/
def unitPlacePerm (g : K ≃ₐ[F] K) : places ≃ places :=
  Equiv.sumCongr (finitePerm B hB g)
    ((Equiv.subtypeUnivEquiv (fun v : arch ↦ Finset.mem_univ v)).trans
      ((MulAction.toPerm g).trans (Equiv.subtypeUnivEquiv (fun v : arch ↦ Finset.mem_univ v)).symm))

theorem indexedPlace_unitPlacePerm (g : K ≃ₐ[F] K) (v : places) :
    indexedPlace B allArch (unitPlacePerm B hB g v) = g • indexedPlace B allArch v := by
  cases v <;> rfl

private theorem finiteReading_galois (g : K ≃ₐ[F] K) (x : Kˣ) (v : B) :
    finiteReading B (g • x) (finitePerm B hB g v) = finiteReading B x v :=
  congrArg (fun z ↦ ((WithZero.log z : ℤ) : ℝ)) (GroundTheory.Global.SemiLocal.valuation_smul g v.val (x : K))

omit [NumberField K] in
private theorem archReading_galois (g : K ≃ₐ[F] K) (x : Kˣ) (v : arch) :
    archReading (g • x) (g • v) = archReading x v := by
  have hm : (g • v).mult = v.mult := by
    simp only [InfinitePlace.mult, InfinitePlace.isReal_smul_iff]
  change ((g • v).mult : ℝ) * Real.log ((g • v) (g (x : K))) = _
  rw [hm, InfinitePlace.smul_apply, g.symm_apply_apply]
  rfl

/-- Simultaneously translating a unit and its place preserves its coordinate.
In particular the centering at infinity is independent of the chosen basis. -/
theorem unitPlaceReading_galois (g : K ≃ₐ[F] K) (x : Kˣ) (v : places) :
    unitPlaceReading B (g • x) (unitPlacePerm B hB g v) = unitPlaceReading B x v := by
  have hf : (∑ w, finiteReading B (g • x) w) = ∑ w, finiteReading B x w := by
    rw [← (finitePerm B hB g).sum_comp]
    exact Finset.sum_congr rfl fun w _ ↦ finiteReading_galois B hB g x w
  have ha : (∑ w, archReading (g • x) w) = ∑ w, archReading x w := by
    rw [← Equiv.sum_comp (MulAction.toPerm g : arch ≃ arch) (archReading (g • x))]
    exact Finset.sum_congr rfl fun w _ ↦ archReading_galois g x w
  cases v with
  | inl w => exact finiteReading_galois B hB g x w
  | inr w =>
    change archReading (g • x) (g • w.val) - _ = archReading x w.val - _
    rw [archReading_galois, hf, ha]


end New.OddPart.RitterWeiss.Tate
