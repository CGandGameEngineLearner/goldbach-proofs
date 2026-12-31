
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Descent
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Tate


/-!
# Godement–Jacquet in Iwasawa coordinates

The multiplicative measure gives the unit group mass one. Taking the
difference of normalized nested additive integrals removes each coordinate
hyperplane. Summation is over all valuation vectors, including negative ones.
-/
noncomputable section
open Finset Filter MeasureTheory
open LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
namespace LanglandsAutomorphic.GodementJacquetCS.GJ
open scoped MatrixFourier MatrixFourier.Data

variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

def coefficients (f : Mat F n → ℂ) := boundary D.q (averages D f)

def shell (f : Mat F n → ℂ) := shells D.q (averages D f)

def normalized (t : Fin n → ℂ) (f : Mat F n → ℂ) := numerator D.q t (averages D f)

def continued (t : Fin n → ℂ) (f : Mat F n → ℂ) := normalized D t f * factor t

def integral (t : Fin n → ℂ) (f : Mat F n → ℂ) :=
  ∑' m, weight t m * shell D f m

theorem lower_add (A B : Indices n → ℂ) :
    lower 1 (A + B) = lower 1 A + lower 1 B := by
  funext m
  simp only [lower, Pi.add_apply, mul_add, sum_add_distrib]

theorem lower_smul (A : Indices n → ℂ) (c : ℂ) :
    lower 1 (c • A) = c • lower 1 A := by
  funext m
  simp only [lower, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

variable [IsUltrametricDist F] [BorelSpace F] [SecondCountableTopology F] [ProperSpace F]
variable {f g : Mat F n → ℂ}

theorem shell_cell (A : Mat F n) (k : ℤ) :
    shell D (D.cell A k) = fun m =>
      offDiagonal D A k * pureTensor (fun i => shell1 D k (A i i)) m := by
  rw [shell, averages_cell, shells_tensor]
  rfl

theorem coefficients_cell (A : Mat F n) (k : ℤ) :
    coefficients D (D.cell A k) = fun m =>
      offDiagonal D A k * pureTensor (fun i => jump (shell1 D k (A i i))) m := by
  change lower 1 (shell D _) = _
  rw [shell_cell, lower_tensor]
  rfl

theorem shell_add (hf : f ∈ D.schwartz) (hg : g ∈ D.schwartz) :
    shell D (f + g) = shell D f + shell D g := by
  funext m
  simp only [shell, shells, raise, averages_add D hf hg, Pi.add_apply, mul_add,
    sum_add_distrib, add_div]

theorem shell_smul (hf : f ∈ D.schwartz) (c : ℂ) :
    shell D (c • f) = c • shell D f := by
  funext m
  simp only [shell, shells, raise, averages_smul D hf, Pi.smul_apply, smul_eq_mul,
    ← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem coefficients_add (hf : f ∈ D.schwartz) (hg : g ∈ D.schwartz) :
    coefficients D (f + g) = coefficients D f + coefficients D g := by
  change lower 1 (shell D _) = _
  rw [shell_add D hf hg, lower_add]
  rfl

theorem coefficients_smul (hf : f ∈ D.schwartz) (c : ℂ) :
    coefficients D (c • f) = c • coefficients D f := by
  change lower 1 (shell D _) = _
  rw [shell_smul D hf c, lower_smul]
  rfl

theorem finite_coefficients (hf : f ∈ D.schwartz) :
    (Function.support (coefficients D f)).Finite := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨A, k⟩, rfl⟩ := h
    rw [coefficients_cell]
    refine (Set.Finite.pi' (fun i => finite_jump D k (A i i))).subset ?_
    intro m hm i
    by_contra he
    apply hm
    change ¬jump (shell1 D k (A i i)) (m i) ≠ 0 at he
    change offDiagonal D A k * (∏ j, jump (shell1 D k (A j j)) (m j)) = 0
    rw [prod_eq_zero (mem_univ i) (not_ne_iff.mp he), mul_zero]
  | zero =>
    have he : coefficients D 0 = 0 := by
      simpa using coefficients_smul D D.standard_mem 0
    simp [he]
  | add _ _ ha hb h g =>
    rw [coefficients_add D ha hb]
    exact (h.union g).subset (Function.support_add _ _)
  | smul c _ ha h =>
    rw [coefficients_smul D ha c]
    exact h.subset (Function.support_mul_subset_right (fun _ => c) _)

theorem normalized_series (hf : f ∈ D.schwartz) (t : Fin n → ℂ) :
    HasSum (fun m => weight t m * coefficients D f m) (normalized D t f) :=
  (summable_of_hasFiniteSupport ((finite_coefficients D hf).subset
    (Function.support_mul_subset_right (weight t) _))).hasSum

theorem normalized_cell (t : Fin n → ℂ) (A : Mat F n) (k : ℤ) :
    normalized D t (D.cell A k) =
      offDiagonal D A k * ∏ i, tate D (t i) k (A i i) := by
  refine (normalized_series D (D.cell_mem A k) t).unique ?_
  have h := product_series _ _ (fun i => jump_series D (t i) k (A i i))
  refine (h.mul_left _).congr_fun fun m => ?_
  simp only [weight, coefficients_cell, pureTensor, prod_mul_distrib]
  ring

theorem normalized_standard (t : Fin n → ℂ) : normalized D t D.standard = 1 := by
  have h : ‖(0 : F)‖ ≤ ‖D.π‖ ^ (0 : ℤ) := by simp
  simp [Data.standard, normalized_cell, tate_inside D _ _ _ h, offDiagonal]

theorem normalized_add (hf : f ∈ D.schwartz) (hg : g ∈ D.schwartz) (t : Fin n → ℂ) :
    normalized D t (f + g) = normalized D t f + normalized D t g := by
  refine (normalized_series D (D.schwartz.add_mem hf hg) t).unique ?_
  refine ((normalized_series D hf t).add (normalized_series D hg t)).congr_fun fun m => ?_
  rw [coefficients_add D hf hg, Pi.add_apply, mul_add]

theorem normalized_smul (hf : f ∈ D.schwartz) (a : ℂ) (t : Fin n → ℂ) :
    normalized D t (a • f) = a * normalized D t f := by
  refine (normalized_series D (D.schwartz.smul_mem a hf) t).unique ?_
  refine ((normalized_series D hf t).mul_left a).congr_fun fun m => ?_
  rw [coefficients_smul D hf, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem hasIntegral (hf : f ∈ D.schwartz) (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0)
    (hu : ∀ i, ‖t i‖ < 1) :
    HasSum (fun m => weight t m * shell D f m) (continued D t f) := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨A, k⟩, rfl⟩ := h
    have h := product_series _ _ (fun i => tate_series D (ht i) (hu i) k (A i i))
    rw [continued, normalized_cell, factor, mul_assoc, ← prod_mul_distrib]
    refine (h.mul_left _).congr_fun fun m => ?_
    simp only [weight, shell_cell, pureTensor, prod_mul_distrib]
    ring
  | zero =>
    have he : normalized D t 0 = 0 := by
      simpa using normalized_smul D D.standard_mem 0 t
    have hs : shell D 0 = 0 := by simpa using shell_smul D D.standard_mem 0
    simp [continued, he, hs]
  | add _ _ ha hb h g =>
    rw [continued, normalized_add D ha hb t, add_mul]
    refine (h.add g).congr_fun fun m => ?_
    rw [shell_add D ha hb, Pi.add_apply, mul_add]
  | smul c _ ha h =>
    rw [continued, normalized_smul D ha c, mul_assoc]
    refine (h.mul_left _).congr_fun fun m => ?_
    rw [shell_smul D ha c, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem integral_eq (hf : f ∈ D.schwartz) (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0)
    (hu : ∀ i, ‖t i‖ < 1) : integral D t f = normalized D t f * factor t :=
  (hasIntegral D hf t ht hu).tsum_eq
end LanglandsAutomorphic.GodementJacquetCS.GJ
