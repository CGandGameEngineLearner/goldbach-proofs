
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Integral


/-!
# From rectangular cutoffs to an actual triangular integral

Strictly lower coordinates are dummy variables of mass one. All upper
coordinates run through F. The diagonal is first restricted to balls,
then to shells, with each shell assigned multiplicative mass one.
-/
noncomputable section
open Finset Filter MeasureTheory
open LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
namespace LanglandsAutomorphic.GodementJacquetCS.GJ
open scoped MatrixFourier MatrixFourier.Data

variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

def upper (X : Mat F n) : Mat F n := Matrix.of fun i j => if j < i then 0 else X i j

def lowerUnits (X : Mat F n) : Prop := ∀ i j, j < i → ‖X i j‖ ≤ 1

def disc (m : Indices n) (X : Mat F n) : Prop :=
  lowerUnits X ∧ ∀ i, ‖X i i‖ ≤ ‖D.π‖ ^ m i

def restrictBall (f : Mat F n → ℂ) (m : Indices n) (X : Mat F n) : ℂ := by
  classical
  exact if disc D m X then f (upper X) else 0

def center (m : Indices n) (A : Mat F n) (k : ℤ) : Mat F n :=
  Matrix.of fun i j => if i = j then (if k < m i then 0 else A i i)
    else if i < j then A i j else 0

def thickness (m : Indices n) (k : ℤ) : Shape n := fun i j =>
  if i = j then max k (m i) else if i < j then k else 0

def meets (m : Indices n) (A : Mat F n) (k : ℤ) (i j : Fin n) : Prop :=
  if i = j then ‖A i i‖ ≤ ‖D.π‖ ^ min k (m i) else i < j ∨ ‖A i j‖ ≤ ‖D.π‖ ^ k

variable [IsUltrametricDist F]

theorem upper_intersection (m : Indices n) (A : Mat F n) (k : ℤ) (X : Mat F n) :
    (disc D m X ∧ upper X - A ∈ D.lattice k) ↔
      ((∀ i j, meets D m A k i j) ∧ X - center m A k ∈ D.box (thickness m k)) := by
  have di : disc D m X ↔ ∀ i j, (j < i → ‖X i j‖ ≤ 1) ∧
      (i = j → ‖X i j‖ ≤ ‖D.π‖ ^ m i) := by
    exact ⟨fun h i j => ⟨h.1 i j, fun e => e ▸ h.2 i⟩,
      fun h => ⟨fun i j => (h i j).1, fun i => (h i i).2 rfl⟩⟩
  simp only [di, Data.lattice, Data.box, Set.mem_ofPred_eq, ← forall_and, Matrix.sub_apply,
    upper, center, Matrix.of_apply, thickness, meets]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rcases lt_trichotomy i j with h|h|h
  · simp [h, h.ne, h.not_gt]
  · subst j
    simp only [lt_self_iff_false, false_implies, true_implies, ↓reduceIte, true_and]
    rw [and_comm, overlap]
  · simp [h, h.ne', h.not_gt, and_comm]

theorem restrict_cell (m : Indices n) (A : Mat F n) (k : ℤ) :
    restrictBall D (D.cell A k) m = fun X => by
      classical
      exact if ∀ i j, meets D m A k i j then D.tile (center m A k) (thickness m k) X else 0 := by
  classical
  funext X
  simp only [restrictBall, Data.cell, D.tile_eq, ← ite_and]
  exact if_congr (upper_intersection D m A k X) rfl rfl

variable [BorelSpace F] [SecondCountableTopology F] [ProperSpace F]

theorem ball_integrable {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) (m : Indices n) :
    Integrable (restrictBall D f m) D.μ := by
  classical
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨A, k⟩, rfl⟩ := h
    rw [restrict_cell]
    by_cases hp : ∀ i j, meets D m A k i j
    · simp only [ite_eq_left hp]
      exact D.integrable (D.tile_mem _ _)
    · simp [hp]
  | zero =>
    rw [show restrictBall D 0 m = 0 by funext X; simp [restrictBall]]
    exact integrable_zero _ _ _
  | add f g _ _ h h' =>
    convert h.add h' using 1
    funext X
    by_cases he : disc D m X <;> simp [restrictBall, he]
  | smul a f _ h =>
    convert h.const_mul a using 1
    funext X
    by_cases he : disc D m X <;> simp [restrictBall, he]

theorem raw_cell (m : Indices n) (A : Mat F n) (k : ℤ) :
    (∫ X, restrictBall D (D.cell A k) m X ∂D.μ) = by
      classical
      exact ∏ i, ∏ j, if meets D m A k i j then
        (D.q : ℂ) ^ (-thickness m k i j) else 0 := by
  classical
  rw [restrict_cell]
  simp only [Fintype.prod_ite_zero]
  by_cases hp : ∀ i j, meets D m A k i j
  · simp only [ite_eq_left hp, ite_eq_left (hp _)]
    have he : D.tile (center m A k) (thickness m k) = fun X =>
        D.tile 0 (thickness m k) (X - center m A k) := by
      funext X
      simp only [D.tile_eq, sub_zero]
    rw [he, integral_sub_right_eq_self, D.integral_box]
    simp only [← sum_neg_distrib, pow_sum D.q_ne]
  · simp only [ite_eq_right hp, integral_zero]
    obtain ⟨i, hi⟩ := not_forall.mp hp
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

theorem average_raw_cell (A : Mat F n) (k : ℤ) (m : Indices n) :
    averages D (D.cell A k) m =
      (D.q : ℂ) ^ (∑ i, m i) * ∫ X, restrictBall D (D.cell A k) m X ∂D.μ := by
  classical
  rw [averages_cell, raw_cell]
  simp only [offDiagonal, pureTensor, pow_sum D.q_ne, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have eq : diagonalBall D k (A i i) (m i) =
      ∏ j, if i = j then diagonalBall D k (A i j) (m i) else 1 := by simp
  have he : (D.q : ℂ) ^ m i = ∏ j, if i = j then (D.q : ℂ) ^ m i else 1 := by simp
  rw [eq, he, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    simp only [meets, thickness, diagonalBall, ↓reduceIte, one_mul, mul_ite, mul_zero]
    rw [← zpow_add₀ D.q_ne, sub_eq_add_neg]
  by_cases hl : i < j
  · simp [meets, thickness, h, hl]
  · simp [meets, thickness, h, hl]

theorem average_raw {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) (m : Indices n) :
    averages D f m = (D.q : ℂ) ^ (∑ i, m i) * ∫ X, restrictBall D f m X ∂D.μ := by
  classical
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨A, k⟩, rfl⟩ := h
    exact average_raw_cell D A k m
  | zero =>
    have he : averages D 0 = 0 := by simpa using averages_smul D D.standard_mem 0
    simp [he, restrictBall]
  | add f g hf hg h h' =>
    have e : restrictBall D (f + g) m = fun X =>
        restrictBall D f m X + restrictBall D g m X := by
      funext X
      by_cases he : disc D m X <;> simp [restrictBall, he]
    rw [averages_add D hf hg, Pi.add_apply, h, h', e,
      integral_add (ball_integrable D hf m) (ball_integrable D hg m), mul_add]
  | smul a f hf h =>
    have e : restrictBall D (a • f) m = fun X => a * restrictBall D f m X := by
      funext X
      by_cases he : disc D m X <;> simp [restrictBall, he]
    rw [averages_smul D hf a, Pi.smul_apply, smul_eq_mul, h, e, integral_const_mul]
    ring
end LanglandsAutomorphic.GodementJacquetCS.GJ
