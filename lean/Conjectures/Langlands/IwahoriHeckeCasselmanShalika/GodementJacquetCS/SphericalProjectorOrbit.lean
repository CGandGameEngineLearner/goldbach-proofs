
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Fourier


/-!
# The integral compact subgroup and its finite orbits

The simultaneous left and right pullbacks of a matrix lattice indicator form a finite set.
Indeed their centers belong to a compact image of two copies of the unit matrix lattice.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
open scoped MatrixFourier MatrixFourier.Data

namespace Data
variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

abbrev GroupMat (F : Type*) [Field F] (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) F

def pull (g h : GroupMat F n) (f : Mat F n → ℂ) : Mat F n → ℂ := fun X => f (g.val * X * h.val)

omit [MeasurableSpace F] in
theorem pull_pull (a b g h : GroupMat F n) (f : Mat F n → ℂ) :
    pull a b (pull g h f) = pull (g * a) (b * h) f := by
  funext X
  simp only [pull, Matrix.GeneralLinearGroup.coe_mul, mul_assoc]

omit [MeasurableSpace F] in
theorem pull_one (f : Mat F n → ℂ) : pull (1 : GroupMat F n) 1 f = f := by
  funext X
  simp [pull]

omit [MeasurableSpace F] in
theorem pull_inv (g h : GroupMat F n) (f : Mat F n → ℂ) : pull g⁻¹ h⁻¹ (pull g h f) = f := by
  rw [pull_pull, mul_inv_cancel, inv_mul_cancel, pull_one]

theorem unit_iff (A : Mat F n) : A ∈ D.lattice 0 ↔ ∀ i j, ‖A i j‖ ≤ 1 := by
  simp [lattice, box]

theorem one_integral : (1 : Mat F n) ∈ D.lattice 0 := by
  rw [D.unit_iff]
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

variable [IsUltrametricDist F]

theorem row_stable {A X : Mat F n} {k : ℤ} (hA : A ∈ D.lattice 0) (hX : X ∈ D.lattice k) :
    A * X ∈ D.lattice k := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (D.radius_pos _).le fun l _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((D.unit_iff A).mp hA i l)).trans (hX l j)

theorem col_stable {A X : Mat F n} {k : ℤ} (hA : A ∈ D.lattice 0) (hX : X ∈ D.lattice k) :
    X * A ∈ D.lattice k := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (D.radius_pos _).le fun l _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((D.unit_iff A).mp hA l j)).trans (hX i l)

/-- The matrices that, together with their inverses, have integral entries. -/
def K : Subgroup (GroupMat F n) where
  carrier := {g | g.val ∈ D.lattice 0 ∧ g⁻¹.val ∈ D.lattice 0}
  one_mem' := by
    change (1 : GroupMat F n).val ∈ D.lattice 0 ∧ (1 : GroupMat F n)⁻¹.val ∈ D.lattice 0
    rw [inv_one]
    exact ⟨D.one_integral, D.one_integral⟩
  inv_mem' := by
    intro g h
    exact ⟨h.2, by rw [inv_inv]; exact h.1⟩
  mul_mem' := by
    intro g h a b
    exact ⟨D.row_stable a.1 b.1, by rw [mul_inv_rev]; exact D.row_stable b.2 a.2⟩

theorem mem_K {g : GroupMat F n} : g ∈ D.K ↔ g.val ∈ D.lattice 0 ∧ g⁻¹.val ∈ D.lattice 0 := Iff.rfl

theorem K_stable {g h : GroupMat F n} (hg : g ∈ D.K) (hh : h ∈ D.K) (X : Mat F n) (k : ℤ) :
    g.val * X * h.val ∈ D.lattice k ↔ X ∈ D.lattice k := by
  refine ⟨fun hX => ?_, fun hX => D.col_stable hh.1 (D.row_stable hg.1 hX)⟩
  have e := D.col_stable hh.2 (D.row_stable hg.2 hX)
  rwa [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one] at e

theorem pull_cell {g h : GroupMat F n} (hg : g ∈ D.K) (hh : h ∈ D.K) (A : Mat F n) (k : ℤ) :
    pull g h (D.cell A k) = D.cell (g⁻¹.val * A * h⁻¹.val) k := by
  classical
  funext X
  have e : g.val * X * h.val - A ∈ D.lattice k ↔ X - g⁻¹.val * A * h⁻¹.val ∈ D.lattice k := by
    rw [← D.K_stable hg hh (X - _) k, mul_sub, sub_mul, ← mul_assoc g.val,
      ← mul_assoc g.val, Units.mul_inv, one_mul, mul_assoc A, Units.inv_mul, mul_one]
  unfold lattice at e
  simp only [pull, cell, D.tile_eq, e]

theorem pull_standard {g h : GroupMat F n} (hg : g ∈ D.K) (hh : h ∈ D.K) :
    pull g h D.standard = D.standard := by
  rw [standard, D.pull_cell hg hh, mul_zero, zero_mul]

def orbit (f : Mat F n → ℂ) : Set (Mat F n → ℂ) :=
  {u | ∃ g ∈ D.K, ∃ h ∈ D.K, pull g h f = u}

theorem mem_orbit (f : Mat F n → ℂ) : f ∈ D.orbit f :=
  ⟨1, D.K.one_mem, 1, D.K.one_mem, pull_one _⟩

theorem pull_mem_orbit {f u : Mat F n → ℂ} {g h : GroupMat F n} (hg : g ∈ D.K) (hh : h ∈ D.K)
    (hu : u ∈ D.orbit f) : pull g h u ∈ D.orbit f := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hu
  exact ⟨a * g, D.K.mul_mem ha hg, h * b, D.K.mul_mem hh hb, (pull_pull _ _ _ _ _).symm⟩

theorem cell_center {A B : Mat F n} {k : ℤ} (h : A ∈ D.coset B k) :
    D.cell A k = D.cell B k := by
  have ha : A ∈ D.coset A k := by
    show A - A ∈ D.lattice k
    rw [sub_self]
    exact D.mem_box_zero _
  have eq := Set.Subset.antisymm (D.coset_le le_rfl ha h) (D.coset_le le_rfl h ha)
  exact congrArg (fun s : Set (Mat F n) => s.indicator 1) eq

variable [ProperSpace F]

theorem finite_cell_orbit (A : Mat F n) (k : ℤ) : (D.orbit (D.cell A k)).Finite := by
  let U := D.lattice 0
  let t := fun z : Mat F n × Mat F n => z.1 * A * z.2
  have hc : IsCompact U := D.compact_box _
  have ht : Continuous t := (continuous_fst.mul continuous_const).mul continuous_snd
  obtain ⟨s, hs⟩ := ((hc.prod hc).image ht).elim_finite_subcover (fun X => D.coset X k)
    (fun X => D.open_coset X k) (fun X _ => Set.mem_iUnion.mpr
      ⟨X, show X - X ∈ D.lattice k by rw [sub_self]; exact D.mem_box_zero _⟩)
  apply (s.finite_toSet.image (fun X => D.cell X k)).subset
  rintro _ ⟨g, hg, h, hh, rfl⟩
  have hmem : g⁻¹.val * A * h⁻¹.val ∈ t '' (U ×ˢ U) := ⟨(_, _), ⟨hg.2, hh.2⟩, rfl⟩
  obtain ⟨B, hb⟩ := Set.mem_iUnion.mp (hs hmem)
  obtain ⟨hb, hB⟩ := Set.mem_iUnion.mp hb
  exact ⟨B, hb, (D.cell_center hB).symm.trans (D.pull_cell hg hh A k).symm⟩

theorem finite_orbit {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) : (D.orbit f).Finite := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨A, k⟩, rfl⟩ := h
    exact D.finite_cell_orbit A k
  | zero =>
    apply (Set.finite_singleton (0 : Mat F n → ℂ)).subset
    rintro _ ⟨g, _, h, _, rfl⟩
    exact rfl
  | add f u _ _ h₁ h₂ =>
    apply (Set.Finite.image2 (· + ·) h₁ h₂).subset
    rintro _ ⟨g, hg, h, hh, rfl⟩
    exact ⟨_, ⟨g, hg, h, hh, rfl⟩, _, ⟨g, hg, h, hh, rfl⟩, rfl⟩
  | smul c f _ h₁ =>
    apply (h₁.image (c • ·)).subset
    rintro _ ⟨g, hg, h, hh, rfl⟩
    exact ⟨_, ⟨g, hg, h, hh, rfl⟩, rfl⟩

theorem orbit_schwartz {f u : Mat F n → ℂ} (hf : f ∈ D.schwartz) (hu : u ∈ D.orbit f) :
    u ∈ D.schwartz := by
  obtain ⟨g, _, h, _, rfl⟩ := hu
  exact D.translate_mem _ _ g.det_ne_zero h.det_ne_zero hf

end Data
end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
