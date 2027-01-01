
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.FieldSimp



/-! A full character table uses one index set for rows and columns.
The two enumerations need not be related. Only row orthogonality is
input. Column inversion and the regular character follow by matrix algebra. -/
noncomputable section
namespace LanglandsGaloisGeo.WeightsChebotarev.Artin
open scoped ComplexConjugate
open Finset
variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]

structure Table (G I : Type*) [Group G] [Fintype G] [DecidableEq I] where
  cl : G → I
  rep : I → G
  sectionRep : ∀ c, cl (rep c) = c
  classes : ∀ g h, cl g = cl h ↔ IsConj g h
  χ : I → G → ℂ
  classFun : ∀ i g, χ i (rep (cl g)) = χ i g
  dim : I → ℕ
  identity : ∀ i, χ i 1 = dim i
  bound : ∀ i g, ‖χ i g‖ ≤ dim i
  trivialRow : I
  trivialChar : ∀ g, χ trivialRow g = 1
  row : ∀ i j, (Fintype.card G : ℂ)⁻¹ * (∑ g, χ i g * conj (χ j g)) =
    if i = j then 1 else 0

namespace Table
variable (T : Table G I)

def size (c : I) := #{g : G | T.cl g = c}

omit [Fintype I] in
theorem size_pos (c : I) : 0 < T.size c :=
  card_pos.mpr ⟨T.rep c, mem_filter.mpr ⟨mem_univ _, T.sectionRep c⟩⟩

omit [Fintype I] in
theorem size_le (c : I) : T.size c ≤ Fintype.card G := card_filter_le _ _

omit [Fintype I] in
theorem size_one : T.size (T.cl 1) = 1 := by
  have h : ({g : G | T.cl g = T.cl 1} : Finset G) = ({1} : Finset G) := by
    ext g
    simp [T.classes]
  rw [size, h, card_singleton]

def weight (c i : I) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * (T.size c : ℂ) * conj (T.χ i (T.rep c))

theorem rows (i j : I) : (∑ c, T.χ i (T.rep c) * T.weight c j) =
    if i = j then 1 else 0 := by
  rw [← T.row, ← sum_fiberwise univ T.cl, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have e : (∑ g : G with T.cl g = c, T.χ i g * conj (T.χ j g)) =
      T.size c * (T.χ i (T.rep c) * conj (T.χ j (T.rep c))) := by
    rw [size, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun g hg => ?_
    rw [← (mem_filter.mp hg).2, T.classFun, T.classFun]
  rw [e,weight]
  ring

theorem column (c d : I) : (∑ i, T.weight c i * T.χ i (T.rep d)) =
    if c = d then 1 else 0 := by
  let A : Matrix I I ℂ := Matrix.of (fun i j => T.χ i (T.rep j))
  let B : Matrix I I ℂ := Matrix.of T.weight
  have h : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact T.rows i j
  have e := congrArg (fun X : Matrix I I ℂ => X c d) (mul_eq_one_comm.mp h)
  simpa only [Matrix.mul_apply, Matrix.one_apply, A, B, Matrix.of_apply] using e

theorem indicator (c : I) (g : G) : (∑ i, T.weight c i * T.χ i g) =
    if T.cl g = c then 1 else 0 := by
  simpa only [T.classFun, eq_comm] using T.column c (T.cl g)

theorem regular (g : G) : (∑ i, (T.dim i : ℂ) * T.χ i g) =
    if T.cl g = T.cl 1 then (Fintype.card G : ℂ) else 0 := by
  have h := T.indicator (T.cl 1) g
  have he : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [weight, size_one, Nat.cast_one, mul_one, classFun, identity,
    Complex.conj_natCast, mul_assoc, ← mul_sum] at h
  have e := congrArg ((Fintype.card G : ℂ) * ·) h
  rw [mul_inv_cancel_left₀ he] at e
  rw [e]
  split <;> simp

omit [Fintype I] in
theorem norm_weight (c i : I) : ‖T.weight c i‖ ≤ T.dim i := by
  rw [weight, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_conj]
  have he : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  exact mul_le_of_le_one_left (norm_nonneg _) ((inv_mul_le_iff₀ he).mpr
    (by rw [mul_one]; exact_mod_cast T.size_le c)) |>.trans (T.bound i _)

def project (c : I) (f : I → ℂ) := ∑ i, T.weight c i * f i

theorem project_sub (c : I) (f g : I → ℂ) :
    T.project c (fun i => f i - g i) = T.project c f - T.project c g := by
  simp [project, mul_sub, sum_sub_distrib]

theorem project_sum {J : Type*} (c : I) (s : Finset J) (f : J → I → ℂ) :
    T.project c (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, T.project c (f j) := by
  simp only [project, mul_sum]
  rw [sum_comm]

theorem project_mul (c : I) (a : ℂ) (f : I → ℂ) :
    T.project c (fun i => a * f i) = a * T.project c f := by
  unfold project
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem norm_project (c : I) (f : I → ℂ) :
    ‖T.project c f‖ ≤ ∑ i, (T.dim i : ℝ) * ‖f i‖ := by
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (T.norm_weight c i) (norm_nonneg _)

end Table
end LanglandsGaloisGeo.WeightsChebotarev.Artin
