import Mathlib

/-!
Single-tile geometry for the seventeen-square frontier: one constrained rotated unit square has
measurable interior of Lebesgue area one, lies in the box `[0, x1]²`, and the box side is
nonnegative.

The tile is the preimage of the open unit square `(-1/2, 1/2)²` of the plane `Fin 2 → ℝ` under the
rotation `unrot a b` (determinant `a² + b² = 1`) followed by a translation, so
`Measure.addHaar_preimage_linearMap` plus translation invariance give area one.  The plane
`Fin 2 → ℝ` is identified with `ℝ × ℝ` by the volume-preserving measurable equivalence
`Complex.measurableEquivRealProd.symm.trans Complex.measurableEquivPi`.

Adapted from the fleet proof of `Conjectures.Cuts.Taskb7c2c04ad5525668bc23e1ed`
(area baseline), whose `Fin 2 → ℝ` lemmas are copied below.
-/

namespace Conjectures.Cuts.Task2c57e2979339974a893f46a3_aux

open MeasureTheory

/-- The open unit square centred at the origin of the plane `Fin 2 → ℝ`. -/
def unitSq : Set (Fin 2 → ℝ) := {p | |p 0| < 1/2 ∧ |p 1| < 1/2}

lemma unitSq_eq : unitSq = Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (-(1/2) : ℝ) (1/2)) := by
  ext p
  simp only [unitSq, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioo]
  constructor
  · intro hp i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · exact abs_lt.mp hp.1
    · exact abs_lt.mp hp.2
  · intro hp
    exact ⟨abs_lt.mpr (hp 0), abs_lt.mpr (hp 1)⟩

lemma volume_unitSq : volume unitSq = 1 := by
  rw [unitSq_eq]
  change Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) _ = 1
  rw [MeasureTheory.Measure.pi_pi]
  norm_num [Real.volume_Ioo]

/-- The inverse rotation attached to the unit frame `(a, b)`. -/
noncomputable def unrot (a b : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' !![a, b; -b, a]

lemma unrot_apply (a b : ℝ) (v : Fin 2 → ℝ) :
    unrot a b v = ![a * v 0 + b * v 1, -b * v 0 + a * v 1] := by
  ext i
  fin_cases i <;>
    simp [unrot, Matrix.toLin'_apply, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

lemma det_unrot (a b : ℝ) : LinearMap.det (unrot a b) = a ^ 2 + b ^ 2 := by
  rw [unrot, LinearMap.det_toLin', Matrix.det_fin_two_of]
  ring

/-- Centre of a tile as a point of `Fin 2 → ℝ`. -/
def ctr (x y : ℝ) : Fin 2 → ℝ := ![x, y]

/-- The open unit square with centre `(x, y)` and unit frame `(a, b)`. -/
def tile (a b x y : ℝ) : Set (Fin 2 → ℝ) :=
  {P | |a * (P 0 - x) + b * (P 1 - y)| < (1/2 : ℝ) ∧
       |-b * (P 0 - x) + a * (P 1 - y)| < (1/2 : ℝ)}

lemma tile_eq (a b x y : ℝ) :
    tile a b x y = (fun P => unrot a b (P - ctr x y)) ⁻¹' unitSq := by
  ext P
  simp only [tile, Set.mem_ofPred_eq, Set.mem_preimage, unitSq, unrot_apply, ctr,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

lemma volume_tile (a b x y : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : volume (tile a b x y) = 1 := by
  rw [tile_eq]
  have hpre : (fun P => unrot a b (P - ctr x y)) = (unrot a b) ∘ (fun P => -(ctr x y) + P) := by
    ext P; simp [Function.comp]; ring
  rw [hpre, Set.preimage_comp, measure_preimage_add volume (-(ctr x y))]
  have hdet : LinearMap.det (unrot a b) = 1 := by rw [det_unrot, hab]
  have hne : LinearMap.det (unrot a b) ≠ 0 := by rw [hdet]; norm_num
  rw [MeasureTheory.Measure.addHaar_preimage_linearMap volume hne, hdet]
  rw [volume_unitSq]
  norm_num

/-- Volume-preserving identification of `ℝ × ℝ` with the plane `Fin 2 → ℝ`. -/
noncomputable def planeEquiv : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) :=
  Complex.measurableEquivRealProd.symm.trans Complex.measurableEquivPi

lemma planeEquiv_apply (p : ℝ × ℝ) : planeEquiv p = ![p.1, p.2] := rfl

lemma volumePreserving_planeEquiv : MeasurePreserving planeEquiv volume volume := by
  have h : MeasurePreserving
      (Complex.measurableEquivPi ∘ Complex.measurableEquivRealProd.symm) volume volume :=
    Complex.volume_preserving_equiv_pi.comp Complex.volume_preserving_equiv_real_prod.symm
  convert h using 1
  funext p
  rfl

/-- The tile of the plane, read in the coordinates of `ℝ × ℝ`. -/
def tileProd (a b x y : ℝ) : Set (ℝ × ℝ) :=
  {p | |a * (p.1 - x) + b * (p.2 - y)| < (1/2 : ℝ) ∧
       |-b * (p.1 - x) + a * (p.2 - y)| < (1/2 : ℝ)}

lemma tileProd_eq (a b x y : ℝ) : tileProd a b x y = planeEquiv ⁻¹' tile a b x y := by
  ext p
  simp only [tileProd, Set.mem_ofPred_eq, Set.mem_preimage, tile, planeEquiv_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

lemma volume_tileProd (a b x y : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    volume (tileProd a b x y) = 1 := by
  rw [tileProd_eq, volumePreserving_planeEquiv.measure_preimage_equiv]
  exact volume_tile a b x y hab

lemma isOpen_tileProd (a b x y : ℝ) : IsOpen (tileProd a b x y) := by
  have h1 : IsOpen {p : ℝ × ℝ | |a * (p.1 - x) + b * (p.2 - y)| < (1/2 : ℝ)} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {p : ℝ × ℝ | |-b * (p.1 - x) + a * (p.2 - y)| < (1/2 : ℝ)} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

lemma abs_add_ge_one (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : 1 ≤ |a| + |b| := by
  have h2 : 0 ≤ (|a| + |b| - 1) * (|a| + |b| + 1) := by
    have h3 : (|a| + |b| - 1) * (|a| + |b| + 1) = |a| ^ 2 + |b| ^ 2 + 2 * (|a| * |b|) - 1 := by
      ring
    rw [h3, sq_abs, sq_abs, hab]
    linarith [mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  have h4 : 0 < |a| + |b| + 1 := by linarith [abs_nonneg a, abs_nonneg b]
  nlinarith [h2, h4]

lemma abs_sub_le_two (p q : ℝ) : |p - q| ≤ |p| + |q| := by
  rw [sub_eq_add_neg]
  simpa using abs_add_le p (-q)

/-- A constrained tile lies in the box `[0, s]²`. -/
lemma tileProd_subset (a b x y s : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (hx1 : |a| + |b| ≤ 2 * x) (hx2 : |a| + |b| ≤ 2 * (s - x))
    (hy1 : |a| + |b| ≤ 2 * y) (hy2 : |a| + |b| ≤ 2 * (s - y)) :
    tileProd a b x y ⊆ Set.Icc ((0 : ℝ), (0 : ℝ)) (s, s) := by
  rintro p ⟨h1, h2⟩
  have hd0 : p.1 - x =
      a * (a * (p.1 - x) + b * (p.2 - y)) - b * (-b * (p.1 - x) + a * (p.2 - y)) := by
    linear_combination -(p.1 - x) * hab
  have hd1 : p.2 - y =
      b * (a * (p.1 - x) + b * (p.2 - y)) + a * (-b * (p.1 - x) + a * (p.2 - y)) := by
    linear_combination -(p.2 - y) * hab
  have hb0 : |p.1 - x| ≤ (|a| + |b|) / 2 := by
    rw [hd0]
    calc |a * (a * (p.1 - x) + b * (p.2 - y)) - b * (-b * (p.1 - x) + a * (p.2 - y))|
        ≤ |a * (a * (p.1 - x) + b * (p.2 - y))| + |b * (-b * (p.1 - x) + a * (p.2 - y))| :=
          abs_sub_le_two _ _
      _ = |a| * |a * (p.1 - x) + b * (p.2 - y)| + |b| * |-b * (p.1 - x) + a * (p.2 - y)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a| * (1 / 2) + |b| * (1 / 2) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (le_of_lt h1) (abs_nonneg a)
          · exact mul_le_mul_of_nonneg_left (le_of_lt h2) (abs_nonneg b)
      _ = (|a| + |b|) / 2 := by ring
  have hb1 : |p.2 - y| ≤ (|a| + |b|) / 2 := by
    rw [hd1]
    calc |b * (a * (p.1 - x) + b * (p.2 - y)) + a * (-b * (p.1 - x) + a * (p.2 - y))|
        ≤ |b * (a * (p.1 - x) + b * (p.2 - y))| + |a * (-b * (p.1 - x) + a * (p.2 - y))| :=
          abs_add_le _ _
      _ = |b| * |a * (p.1 - x) + b * (p.2 - y)| + |a| * |-b * (p.1 - x) + a * (p.2 - y)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |b| * (1 / 2) + |a| * (1 / 2) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (le_of_lt h1) (abs_nonneg b)
          · exact mul_le_mul_of_nonneg_left (le_of_lt h2) (abs_nonneg a)
      _ = (|a| + |b|) / 2 := by ring
  have hc0 := abs_le.mp hb0
  have hc1 := abs_le.mp hb1
  simp only [Set.mem_Icc, Prod.le_def]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end Conjectures.Cuts.Task2c57e2979339974a893f46a3_aux

theorem Conjectures.Cuts.Task2c57e2979339974a893f46a3 :
    ∀ (x1 x2 x3 x4 x5 : ℝ),   x4 ^ (2 : ℕ) + x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4| + |x5| ≤ (2 : ℝ) * x2 ∧ |x4| + |x5| ≤ (2 : ℝ) * (x1 - x2) ∧ |x4| + |x5| ≤ (2 : ℝ) * x3 ∧ |x4| + |x5| ≤ (2 : ℝ) * (x1 - x3) →     have x7 : Set (ℝ × ℝ) := {x7 : ℝ × ℝ | |x4 * (x7.1 - x2) + x5 * (x7.2 - x3)| < (1 / 2 : ℝ) ∧ |-x5 * (x7.1 - x2) + x4 * (x7.2 - x3)| < (1 / 2 : ℝ)};     (0 : ℝ) ≤ x1 ∧ MeasurableSet x7 ∧ MeasureTheory.MeasureSpace.volume x7 = (1 : ENNReal) ∧ x7 ⊆ Set.Icc ((0 : ℝ), (0 : ℝ)) (x1, x1) := by
  intro x1 x2 x3 x4 x5 h
  obtain ⟨hab, hx2, hx1x2, hx3, hx1x3⟩ := h
  dsimp only
  have hset : {x7 : ℝ × ℝ | |x4 * (x7.1 - x2) + x5 * (x7.2 - x3)| < (1 / 2 : ℝ) ∧
      |-x5 * (x7.1 - x2) + x4 * (x7.2 - x3)| < (1 / 2 : ℝ)} =
      Conjectures.Cuts.Task2c57e2979339974a893f46a3_aux.tileProd x4 x5 x2 x3 := rfl
  have hnonneg : (0 : ℝ) ≤ x1 := by
    have h1 := Conjectures.Cuts.Task2c57e2979339974a893f46a3_aux.abs_add_ge_one x4 x5 hab
    linarith
  refine ⟨hnonneg, ?_, ?_, ?_⟩
  · rw [hset]
    exact (Conjectures.Cuts.Task2c57e2979339974a893f46a3_aux.isOpen_tileProd x4 x5 x2 x3).measurableSet
  · rw [hset]
    exact Conjectures.Cuts.Task2c57e2979339974a893f46a3_aux.volume_tileProd x4 x5 x2 x3 hab
  · rw [hset]
    exact Conjectures.Cuts.Task2c57e2979339974a893f46a3_aux.tileProd_subset x4 x5 x2 x3 x1 hab
      hx2 hx1x2 hx3 hx1x3
