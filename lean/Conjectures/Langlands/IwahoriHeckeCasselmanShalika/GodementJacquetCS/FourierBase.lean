
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-!
# Self-dual matrix measure and rectangular lattices

The field norm is normalized by the scalar Haar measure. We use its product measure on
the full matrix space, with independent precisions on each coordinate. No Haar or
Fourier law on matrices enters the data.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier

abbrev Mat (F : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) F
abbrev Shape (n : ℕ) := Fin n → Fin n → ℤ

variable {n : ℕ} {F : Type*}

scoped instance measurableMat [MeasurableSpace F] : MeasurableSpace (Mat F n) :=
  inferInstanceAs (MeasurableSpace (Fin n → Fin n → F))



scoped instance secondMat [TopologicalSpace F] [SecondCountableTopology F] :
    SecondCountableTopology (Mat F n) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))



scoped instance borelMat [TopologicalSpace F] [SecondCountableTopology F] [MeasurableSpace F]
    [BorelSpace F] : BorelSpace (Mat F n) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → F))



scoped instance properMat [MetricSpace F] [ProperSpace F] : LocallyCompactSpace (Mat F n) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))



/-- Scalar local data. The character has conductor zero in the annihilator sense,
so the kernel need not equal the valuation ring. -/
structure Data (F : Type*) [NontriviallyNormedField F] [MeasurableSpace F] (n : ℕ) where
  q : ℕ
  q_gt : 1 < q
  π : F
  norm_π : ‖π‖ = (q : ℝ)⁻¹
  ψ : F → ℂ
  add : ∀ a b, ψ (a + b) = ψ a * ψ b
  norm_ψ : ∀ a, ‖ψ a‖ = 1
  cont : Continuous ψ
  trivial : ∀ a, ‖a‖ ≤ 1 → ψ a = 1
  detects : ∀ a, 1 < ‖a‖ → ∃ b, ‖b‖ ≤ 1 ∧ ψ (b * a) ≠ 1
  ν : Measure F
  haar : ν.IsAddHaarMeasure
  ball : ∀ a : F, a ≠ 0 → ν (Metric.closedBall 0 ‖a‖) = ENNReal.ofReal ‖a‖

namespace Data
variable [NontriviallyNormedField F] [MeasurableSpace F] (D : Data F n)

def μ : Measure (Mat F n) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => D.ν

def box (m : Shape n) : Set (Mat F n) := {X | ∀ i j, ‖X i j‖ ≤ ‖D.π‖ ^ m i j}

def lattice (k : ℤ) : Set (Mat F n) := D.box fun _ _ => k

def tile (A : Mat F n) (m : Shape n) : Mat F n → ℂ :=
  {X | X - A ∈ D.box m}.indicator 1

def cell (A : Mat F n) (k : ℤ) : Mat F n → ℂ := D.tile A (fun _ _ => k)

def standard : Mat F n → ℂ := D.cell 0 0

def schwartz : Submodule ℂ (Mat F n → ℂ) :=
  Submodule.span ℂ (Set.range fun p : Mat F n × ℤ => D.cell p.1 p.2)

def fourier (f : Mat F n → ℂ) (Y : Mat F n) : ℂ :=
  ∫ X, f X * D.ψ (X * Y).trace ∂D.μ

theorem q_pos : 0 < D.q := lt_trans Nat.zero_lt_one D.q_gt

theorem π_pos : 0 < ‖D.π‖ := by
  rw [D.norm_π]
  exact inv_pos.mpr (Nat.cast_pos.mpr D.q_pos)

theorem π_ne : D.π ≠ 0 := norm_pos_iff.mp D.π_pos

theorem radius_pos (k : ℤ) : 0 < ‖D.π‖ ^ k := zpow_pos D.π_pos k

theorem q_ne : (D.q : ℂ) ≠ 0 := by exact_mod_cast D.q_pos.ne'

theorem mem_box_zero (m : Shape n) : 0 ∈ D.box m := by
  intro i j
  simpa using (D.radius_pos (m i j)).le

theorem tile_zero (m : Shape n) : D.tile 0 m = (D.box m).indicator 1 := by
  simp [tile]

theorem cell_mem (A : Mat F n) (k : ℤ) : D.cell A k ∈ D.schwartz :=
  Submodule.subset_span ⟨(A, k), rfl⟩

theorem standard_mem : D.standard ∈ D.schwartz := D.cell_mem 0 0

section
variable [BorelSpace F] [SecondCountableTopology F] [ProperSpace F]

scoped instance haarMat : D.μ.IsAddHaarMeasure := by
  let := D.haar
  apply Measure.pi.isAddHaarMeasure

end

theorem box_eq (m : Shape n) : D.box m = Set.univ.pi (fun i =>
    Set.univ.pi (fun j => Metric.closedBall (0 : F) (‖D.π‖ ^ m i j))) := by
  ext X
  change (∀ i j, ‖X i j‖ ≤ ‖D.π‖ ^ m i j) ↔ ∀ i ∈ Set.univ, ∀ j ∈ Set.univ,
    X i j ∈ Metric.closedBall (0 : F) (‖D.π‖ ^ m i j)
  simp [Metric.mem_closedBall]

theorem compact_box [ProperSpace F] (m : Shape n) : IsCompact (D.box m) := by
  rw [D.box_eq]
  exact isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall _ _

theorem measurable_box [BorelSpace F] [SecondCountableTopology F] [ProperSpace F] (m : Shape n) : MeasurableSet (D.box m) :=
  (D.compact_box m).measurableSet

theorem open_box [IsUltrametricDist F] (m : Shape n) : IsOpen (D.box m) := by
  rw [D.box_eq]
  exact isOpen_set_pi Set.finite_univ fun i _ => isOpen_set_pi Set.finite_univ fun j _ =>
    IsUltrametricDist.isOpen_closedBall _ (D.radius_pos _).ne'


theorem prod_int {ι : Type*} (s : Finset ι) (e : ι → ℤ) {a : ℝ} (ha : a ≠ 0) :
    ∏ i ∈ s, a ^ e i = a ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]

variable [SecondCountableTopology F] [ProperSpace F]

theorem μ_orthotope (a : Fin n → Fin n → F) (h : ∀ i j, a i j ≠ 0) :
    D.μ {X | ∀ i j, ‖X i j‖ ≤ ‖a i j‖} =
      ∏ i, ∏ j, ENNReal.ofReal ‖a i j‖ := by
  let := D.haar
  let r i j := Metric.closedBall (0 : F) ‖a i j‖
  have eq : {X : Mat F n | ∀ i j, ‖X i j‖ ≤ ‖a i j‖} =
      Set.univ.pi (fun i => Set.univ.pi (r i)) := by
    ext X
    change (∀ i j, ‖X i j‖ ≤ ‖a i j‖) ↔ ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, X i j ∈ r i j
    simp [r, Metric.mem_closedBall]
  rw [eq]
  change Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => D.ν))
    (Set.univ.pi fun i => Set.univ.pi (r i)) = _
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun j _ => D.ball _ (h i j)

theorem μ_box (m : Shape n) : D.μ (D.box m) =
    ∏ i, ∏ j, ENNReal.ofReal (‖D.π‖ ^ m i j) := by
  simpa only [box, norm_zpow] using
    D.μ_orthotope (fun i j => D.π ^ m i j) (fun _ _ => zpow_ne_zero _ D.π_ne)

theorem real_box (m : Shape n) : D.μ.real (D.box m) = (D.q : ℝ) ^ (-(∑ i, ∑ j, m i j)) := by
  simp only [Measure.real, D.μ_box, ENNReal.toReal_prod, ENNReal.toReal_ofReal
    (D.radius_pos _).le, prod_int _ _ D.π_pos.ne']
  rw [D.norm_π, inv_zpow, zpow_neg]

theorem volume_box (m : Shape n) :
    (D.μ.real (D.box m) : ℂ) = (D.q : ℂ) ^ (-(∑ i, ∑ j, m i j)) := by
  simp [D.real_box]

end Data
end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
