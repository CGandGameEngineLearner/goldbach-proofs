
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.FourierSpace
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Kernel


/-!
# The upper triangular restriction integral

With diagonal bounds m fixed, integrate over a rectangular box of upper
radius q^R and lower radius q^(-R). Divide by the volume in the constrained
coordinates (diagonal and lower). The result stabilizes, even on translated
tests. We compute the stable value by intersecting ultrametric balls.
-/
noncomputable section
open Finset Filter MeasureTheory
open LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
namespace LanglandsAutomorphic.GodementJacquetCS.GJ
open scoped MatrixFourier MatrixFourier.Data

variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

def window (m : Indices n) (R : ℤ) : Shape n := fun i j =>
  if i = j then m i else if i < j then -R else R

def normalize (m : Indices n) (R : ℤ) : Shape n := fun i j =>
  if i = j then m i else if i < j then 0 else R

def mass (w : Shape n) : ℤ := ∑ i, ∑ j, w i j

theorem dual_window (m : Indices n) (R : ℤ) :
    Data.dual (window m R) = window (-m) R := by
  funext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [Data.dual, window, h, h.ne, h.ne', h.not_gt]
  · simp [Data.dual, window, h]
  · simp [Data.dual, window, h, h.ne, h.ne', h.not_gt]

theorem mass_window (m : Indices n) (R : ℤ) :
    mass (window m R) = ∑ i, m i := by
  have h : mass (window m R) + mass (window m R) = ∑ i, ∑ j,
      if i = j then m i + m i else 0 := by
    unfold mass
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h|h|h
    · simp [window, h, h.ne, h.ne', h.not_gt]
    · simp [window, h]
    · simp [window, h, h.ne, h.ne', h.not_gt]
  simp [sum_add_distrib] at h
  omega

theorem mass_normal (m : Indices n) (R : ℤ) :
    mass (normalize m R) - mass (normalize (-m) R) = (∑ i, m i) + ∑ i, m i := by
  unfold mass
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp [normalize]
  · intro j _ h
    simp [normalize, h.symm]
  · simp

def cut (f : Mat F n → ℂ) (m : Indices n) (R : ℤ) :=
  (D.q : ℂ) ^ mass (normalize m R) *
    ∫ X, f X * D.tile 0 (window m R) X ∂D.μ

def averages (f : Mat F n → ℂ) (m : Indices n) : ℂ := atTop.limUnder (cut D f m)

theorem shrink {k l : ℤ} (h : k ≤ l) : ‖D.π‖ ^ l ≤ ‖D.π‖ ^ k :=
  (zpow_right_strictAnti₀ D.π_pos D.π_lt).antitone h

variable [IsUltrametricDist F]

omit [MeasurableSpace F] in
theorem same_ball {x y : F} {r : ℝ} (hy : ‖y‖ ≤ r) :
    ‖x - y‖ ≤ r ↔ ‖x‖ ≤ r := by
  constructor
  · intro h
    simpa using (IsUltrametricDist.norm_add_le_max (x - y) y).trans (max_le h hy)
  · intro h
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by simpa))

theorem overlap (x a : F) (k l : ℤ) :
    (‖x - a‖ ≤ ‖D.π‖ ^ k ∧ ‖x‖ ≤ ‖D.π‖ ^ l) ↔
      (‖a‖ ≤ ‖D.π‖ ^ min k l ∧ ‖x - (if k < l then 0 else a)‖ ≤ ‖D.π‖ ^ max k l) := by
  by_cases h : k < l
  · simp only [min_eq_left h.le, max_eq_right h.le, ite_eq_left h, sub_zero]
    by_cases hx : ‖x‖ ≤ ‖D.π‖ ^ l
    · rw [norm_sub_rev, same_ball (hx.trans (shrink D h.le))]
    · simp [hx]
  · simp only [min_eq_right (not_lt.mp h), max_eq_left (not_lt.mp h), ite_eq_right h]
    rw [and_comm]
    by_cases hx : ‖x - a‖ ≤ ‖D.π‖ ^ k
    · have e := same_ball (x := x) (hx.trans (shrink D (not_lt.mp h)))
      rw [sub_sub_cancel] at e
      rw [e]
    · simp [hx]

variable [BorelSpace F] [SecondCountableTopology F] [ProperSpace F]

theorem tiled_volume (A : Mat F n) (k : ℤ) (w : Shape n) :
    (∫ X, D.cell A k X * D.tile 0 w X ∂D.μ) =
      ∏ i, ∏ j, if ‖A i j‖ ≤ ‖D.π‖ ^ min k (w i j) then
        (D.q : ℂ) ^ (-max k (w i j)) else 0 := by
  classical
  let B : Mat F n := Matrix.of fun i j => if k < w i j then 0 else A i j
  let v : Shape n := fun i j => max k (w i j)
  let P := ∀ i j, ‖A i j‖ ≤ ‖D.π‖ ^ min k (w i j)
  have e (X : Mat F n) : (X - A ∈ D.lattice k ∧ X ∈ D.box w) ↔
      (P ∧ X - B ∈ D.box v) := by
    simp only [P, Data.lattice, Data.box, Set.mem_ofPred_eq, ← forall_and,
      Matrix.sub_apply, B, Matrix.of_apply, v, overlap]
  have eq : (fun X => D.cell A k X * D.tile 0 w X) =
      fun X => if P then D.tile 0 v (X - B) else 0 := by
    funext X
    simp only [Data.cell, D.tile_eq, sub_zero, ite_mul, one_mul, zero_mul, ← ite_and]
    exact if_congr (e X) rfl rfl
  rw [eq]
  simp only [Fintype.prod_ite_zero]
  by_cases hp : P
  · simp only [ite_eq_left hp, ite_eq_left (hp _), integral_sub_right_eq_self, D.integral_box,
      ← sum_neg_distrib, pow_sum D.q_ne, v]
  · simp only [ite_eq_right hp, integral_zero]
    symm
    obtain ⟨i, hi⟩ := not_forall.mp hp
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def diagonalBall (k : ℤ) (a : F) (j : ℤ) : ℂ :=
  if ‖a‖ ≤ ‖D.π‖ ^ min k j then (D.q : ℂ) ^ (j - max k j) else 0

def offDiagonal (A : Mat F n) (k : ℤ) : ℂ :=
  ∏ i, ∏ j, if i = j then 1 else if i < j then (D.q : ℂ) ^ (-k)
    else if ‖A i j‖ ≤ ‖D.π‖ ^ k then 1 else 0

theorem cut_cell (m : Indices n) (A : Mat F n) (k R : ℤ)
    (h₁ : -R ≤ k) (h₂ : k ≤ R) (h₃ : ∀ i j, ‖A i j‖ ≤ ‖D.π‖ ^ (-R)) :
    cut D (D.cell A k) m R =
      offDiagonal D A k * pureTensor (fun i => diagonalBall D k (A i i)) m := by
  simp only [cut, tiled_volume D, mass, pow_sum D.q_ne, offDiagonal, pureTensor,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have eq : diagonalBall D k (A i i) (m i) =
      ∏ j, if i = j then diagonalBall D k (A i j) (m i) else 1 := by simp
  rw [eq, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    simp only [window, normalize, ↓reduceIte, diagonalBall, one_mul, mul_ite, mul_zero]
    rw [← zpow_add₀ D.q_ne, sub_eq_add_neg]
  by_cases hl : i < j
  · simp only [window, normalize, ite_eq_right h, ite_eq_left hl, min_eq_right h₁,
      max_eq_left h₁, ite_eq_left (h₃ i j), zpow_zero, one_mul, mul_one]
  · simp only [window, normalize, ite_eq_right h, ite_eq_right hl, min_eq_left h₂,
      max_eq_right h₂, mul_ite, mul_zero, mul_one, ← zpow_add₀ D.q_ne, add_neg_cancel, zpow_zero]

omit [IsUltrametricDist F] [BorelSpace F] [SecondCountableTopology F] [ProperSpace F] in
theorem eventually_large (a : F) : ∀ᶠ R : ℤ in atTop, ‖a‖ ≤ ‖D.π‖ ^ (-R) := by
  obtain ⟨j, hj⟩ := exists_mem_Ico_zpow (show 0 < ‖a‖ + 1 by positivity)
    (show (1 : ℝ) < D.q by exact_mod_cast D.q_gt)
  filter_upwards [eventually_ge_atTop (j+1)] with R hR
  rw [D.norm_π, inv_zpow, zpow_neg, inv_inv]
  exact (le_add_of_nonneg_right zero_le_one).trans
    (hj.2.le.trans (zpow_right_mono₀ (by exact_mod_cast D.q_gt.le) hR))

theorem stable_cell (m : Indices n) (A : Mat F n) (k : ℤ) :
    ∀ᶠ R : ℤ in atTop, cut D (D.cell A k) m R =
      offDiagonal D A k * pureTensor (fun i => diagonalBall D k (A i i)) m := by
  have he : ∀ᶠ R : ℤ in atTop, ∀ i j, ‖A i j‖ ≤ ‖D.π‖ ^ (-R) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_large D (A i j)
  filter_upwards [he, eventually_ge_atTop k, eventually_ge_atTop (-k)] with R h hk hn
  exact cut_cell D m A k R (by omega) hk h

theorem averages_cell (A : Mat F n) (k : ℤ) :
    averages D (D.cell A k) = fun m =>
      offDiagonal D A k * pureTensor (fun i => diagonalBall D k (A i i)) m := by
  funext m
  exact (tendsto_const_nhds.congr' (show cut D (D.cell A k) m =ᶠ[atTop] _ from stable_cell D m A k).symm).limUnder_eq
end LanglandsAutomorphic.GodementJacquetCS.GJ
