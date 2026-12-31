
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.Complement



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open Matrix
open scoped Classical
variable {n k : ℕ}

section Parabolic
variable {α : Type*} [LinearOrder α] (b : Fin n → α) (R : Type*) [CommRing R]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Fibres of b are the ordered blocks. -/
def parabolic : Subgroup (GL (Fin n) R) where
  carrier := {x | x.val.BlockTriangular b}
  one_mem' := blockTriangular_one
  mul_mem' := fun hx hy => BlockTriangular.mul hx hy
  inv_mem' := by
    intro x hx
    let := x.invertible
    change (↑x⁻¹ : Matrix (Fin n) (Fin n) R).BlockTriangular b
    rw [GeneralLinearGroup.coe_inv]
    exact blockTriangular_inv_of_blockTriangular hx
variable {R}
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Only paths staying in one block contribute to its diagonal product. -/
def blocks : parabolic b R →* Matrix (Fin n) (Fin n) R where
  toFun x := of fun i j => if b i = b j then x.val.val i j else 0
  map_one' := by ext i j; change (if b i = b j then (1 : Matrix _ _ R) i j else 0) = _
                 by_cases h : i = j <;> simp [h]
  map_mul' x y := by
    ext i j
    change (if b i = b j then (x.val.val * y.val.val) i j else 0) = _
    rw [Matrix.mul_apply,Matrix.mul_apply]
    by_cases h : b i = b j
    · rw [ite_eq_left h]; refine Finset.sum_congr rfl fun k _ => ?_
      rcases lt_trichotomy (b k) (b i) with e|e|e
      · simp [e.ne', x.property e]
      · simp [e,h]
      · simp [e.ne,y.property (show b j < b k by rwa [← h])]
    · rw [ite_eq_right h]; symm; refine Finset.sum_eq_zero fun k _ => ?_
      by_cases e : b i = b k
      · simp [show b k ≠ b j from e ▸ h]
      simp [e]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def leviProjection : parabolic b R →* parabolic b R :=
  (blocks (R := R) b).toHomUnits.codRestrict (parabolic b R) (by
    intro x i j h
    change (if b i = b j then x.val.val i j else 0) = 0
    exact ite_eq_right (show b i ≠ b j from h.ne'))
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem levi_iff (x : parabolic b R) : x ∈ (leviProjection b).range ↔
    ∀ i j, b i ≠ b j → x.val.val i j = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ i j h; exact ite_eq_right h
  · intro h; refine ⟨x,Subtype.ext (GeneralLinearGroup.ext fun i j => ?_)⟩
    change (if b i = b j then x.val.val i j else 0) = _
    split <;> first | rfl | exact (h i j ‹_›).symm
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem radical_iff (x : parabolic b R) : x ∈ (leviProjection b).ker ↔
    ∀ i j, b i = b j → x.val.val i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  constructor
  · intro h i j e; exact (ite_eq_left e).symm.trans
      (congrArg (fun y : parabolic b R => y.val.val i j) (MonoidHom.mem_ker.mp h))
  · intro h; refine Subtype.ext (GeneralLinearGroup.ext fun i j => ?_)
    change (if b i = b j then x.val.val i j else 0) = (1 : Matrix (Fin n) (Fin n) R) i j
    split
    · exact h i j ‹_›
    exact (Matrix.one_apply_ne (mt (congrArg b) ‹_›)).symm
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem parabolic_levi (R : Type*) [CommRing R] :
    (leviProjection (R := R) b).ker.Normal ∧
    Subgroup.IsComplement' (leviProjection (R := R) b).range (leviProjection b).ker := by
  refine ⟨inferInstance,Subgroup.isComplement_iff_existsUnique_inv_mul_mem.mpr fun x => ?_⟩
  let f := leviProjection (R := R) b
  have idem (y : parabolic b R) : f (f y) = f y := by
    refine Subtype.ext (GeneralLinearGroup.ext fun i j => ?_)
    change (if b i = b j then (if b i = b j then y.val.val i j else 0) else 0) =
      (if b i = b j then y.val.val i j else 0)
    split <;> rfl
  refine ⟨⟨f x,x,rfl⟩,show f ((f x)⁻¹ * x) = 1 by rw [map_mul,map_inv,idem,inv_mul_cancel],?_⟩
  rintro ⟨_,y,rfl⟩ h; change f ((f y)⁻¹ * x) = 1 at h
  rw [map_mul,map_inv,idem,inv_mul_eq_one] at h
  exact Subtype.ext h
end Parabolic

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev Shape (n k : ℕ) := Fin n →o Fin k
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev Fibre (b : Shape n k) (a : Fin k) := {i // b i = a}
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev size (b : Shape n k) (a : Fin k) := Fintype.card (Fibre b a)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev Mat (n : ℕ) (F : Type*) [CommRing F] := GL (Fin n) F

variable (b : Shape n k) {F : Type*} [CommRing F]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def std (F : Type*) [CommRing F] : Subgroup (Mat n F) where
  carrier := {g | g.val.BlockTriangular b}
  one_mem' := blockTriangular_one
  mul_mem' hx hy := BlockTriangular.mul hx hy
  inv_mem' {g} h := by
    change (g⁻¹).val.BlockTriangular b
    rw [coe_units_inv]
    let := g.invertible
    exact blockTriangular_inv_of_blockTriangular h

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def upperBorel (R : Type*) [CommRing R] (m : ℕ) :=
  parabolic (n := m) id R

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem borel_le : upperBorel F n ≤ std b F :=
  fun _ h _ _ e => h (b.monotone.reflect_lt e)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def mask (m : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if b i = b j then m i j else 0

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem mask_one : mask b (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j; exact ite_eq_left rfl
  simp [mask,Matrix.one_apply_ne h]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem mask_mul {x y : Mat n F} (hx : x ∈ std b F) (hy : y ∈ std b F) :
    mask b (x*y).val = mask b x.val * mask b y.val := by
  ext i j
  simp only [mask,of_apply,Units.val_mul,Matrix.mul_apply,Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : b i = b j
  · by_cases a : b i = b l
    · simp [h,a.symm.trans h]
    rcases lt_or_gt_of_ne a with e|e
    · simp [h,show y.val l j = 0 from hy (h ▸ e : b j < b l)]
    simp [h,show x.val i l = 0 from hx e]
  by_cases a : b i = b l
  · simp [a,show b l ≠ b j from a ▸ h]
  simp [a,h]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def diagonalPart : std b F →* Mat n F where
  toFun g := {
    val := mask b g.val.val
    inv := mask b (g.val⁻¹).val
    val_inv := by rw [← mask_mul b g.property ((std b F).inv_mem g.property),mul_inv_cancel]; exact mask_one b
    inv_val := by rw [← mask_mul b ((std b F).inv_mem g.property) g.property,inv_mul_cancel]; exact mask_one b }
  map_one' := Units.ext (mask_one b)
  map_mul' g h := Units.ext (mask_mul b g.property h.property)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem mask_std (g : std b F) : diagonalPart b g ∈ std b F := by
  intro i j h
  change mask b _ i j = 0
  simp [mask,h.ne']

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem same (g : std b F) {i j : Fin n} (h : b i = b j) :
    (diagonalPart b g).val i j = g.val.val i j := ite_eq_left h

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem square (g : std b F) (a : Fin k) :
    (diagonalPart b g).val.toSquareBlock b a = g.val.val.toSquareBlock b a := by
  ext i j
  exact same b g (i.property.trans j.property.symm)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem det_part (g : std b F) :
    GeneralLinearGroup.det (diagonalPart b g) = GeneralLinearGroup.det g.val := by
  apply Units.ext
  change (diagonalPart b g).val.det = g.val.val.det
  rw [BlockTriangular.det_fintype (mask_std b g),BlockTriangular.det_fintype g.property]
  simp_rw [square]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def radical : Subgroup (std b F) := (diagonalPart b).ker

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def cut (g : std b F) : std b F := ⟨diagonalPart b g, mask_std b g⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem idem (g : std b F) : diagonalPart b (cut b g) = diagonalPart b g := by
  apply Units.ext
  ext i j
  change mask b (mask b _ ) i j = _
  by_cases h : b i = b j <;> simp [diagonalPart,mask,h]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem factor (g : std b F) :
    ∃ u ∈ radical (F := F) b, g = u * cut b g := by
  refine ⟨g * (cut b g)⁻¹,?_,(inv_mul_cancel_right _ _).symm⟩
  change diagonalPart b _ = 1
  rw [map_mul,map_inv,idem,mul_inv_cancel]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem radical_upper (u : std b F) (h : u ∈ radical (F := F) b) :
    u.val ∈ upperBorel F n ∧ ∀ i, u.val.val i i = 1 := by
  have t : diagonalPart b u = 1 := h
  constructor
  · intro i j l
    change j < i at l
    rcases (b.monotone l.le).eq_or_lt with e|e
    · rw [← same b u e.symm,t]
      exact one_apply_ne l.ne'
    exact u.property e
  intro i
  rw [← same b u rfl,t]
  exact one_apply_eq _

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem square_mul (g h : std b F) (a : Fin k) :
    (g*h).val.val.toSquareBlock b a = g.val.val.toSquareBlock b a * h.val.val.toSquareBlock b a := by
  ext i j
  change (g.val.val * h.val.val) i.val j.val = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  symm
  change ∑ l : Fibre b a, g.val.val i.val l.val * h.val.val l.val j.val = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun l => b l = a)) (fun l => by simp)
    (fun l => g.val.val i.val l * h.val.val l j.val)]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro l _ hl
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hl
  rcases lt_or_gt_of_ne hl with z|z
  · rw [show g.val.val i.val l = 0 from g.property (z.trans_eq i.property.symm),zero_mul]
  rw [show h.val.val l j.val = 0 from h.property (j.property.trans_lt z),mul_zero]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem square_one (a : Fin k) :
    (1 : Matrix (Fin n) (Fin n) F).toSquareBlock b a = 1 := by
  ext i j
  change (1 : Matrix (Fin n) (Fin n) F) i.val j.val = _
  by_cases h : i = j
  · subst j; exact (Matrix.one_apply_eq _).trans (Matrix.one_apply_eq _).symm
  exact (Matrix.one_apply_ne (show i.val ≠ j.val from fun e => h (Subtype.ext e))).trans (Matrix.one_apply_ne h).symm

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def block (a : Fin k) : std b F →* GL (Fibre b a) F where
  toFun g := {
    val := g.val.val.toSquareBlock b a
    inv := (g⁻¹).val.val.toSquareBlock b a
    val_inv := by rw [← square_mul,mul_inv_cancel]; exact square_one b a
    inv_val := by rw [← square_mul,inv_mul_cancel]; exact square_one b a }
  map_one' := Units.ext (square_one b a)
  map_mul' g h := Units.ext (square_mul b g h a)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def detBlock (a : Fin k) : std b F →* Fˣ :=
  GeneralLinearGroup.det.comp (block b a)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem total (g : std b F) :
    GeneralLinearGroup.det g.val = ∏ a, detBlock b a g := by
  apply Units.ext
  change g.val.val.det = _
  rw [BlockTriangular.det_fintype g.property]
  exact (map_prod (Units.coeHom F) (fun a => detBlock b a g) _).symm

end LFInfra.ParabolicEisensteinTheta
end
