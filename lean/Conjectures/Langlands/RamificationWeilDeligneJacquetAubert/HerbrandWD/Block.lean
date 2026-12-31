
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Nilpotent.Basic

/-! Coordinates on a chain are numbered from its bottom. We extend by zero
to include the last-row and last-column equations in the recurrence. -/


noncomputable section
namespace LFInfra.HerbrandWD
namespace WD

open scoped TensorProduct

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m n : ℕ}

def pad {U : Type*} [Zero U] (x : Fin m → U) (i : ℕ) : U :=
  if h : i < m then x ⟨i, h⟩ else 0

@[simp] theorem pad_at {U : Type*} [Zero U] (x : Fin m → U) (i : Fin m) :
    pad x i = x i := by simp [pad]

theorem pad_out {U : Type*} [Zero U] (x : Fin m → U) {i : ℕ} (h : m ≤ i) :
    pad x i = 0 := dite_eq_right (not_lt.mpr h)

def lower (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (m : ℕ) :
    Module.End K (Fin m → V) where
  toFun x i := pad x (i.val + 1)
  map_add' x y := by ext i; simp [pad]; split <;> simp
  map_smul' c x := by ext i; simp [pad]

theorem pad_lower (x : Fin m → V) (i : ℕ) :
    pad (lower K V m x) i = pad x (i + 1) := by
  by_cases h : i < m
  · rw [pad, dite_eq_left h]
    rfl
  rw [pad_out _ (by omega), pad_out _ (by omega)]

theorem lower_pow_apply (x : Fin m → V) (r i : ℕ) :
    pad ((lower K V m ^ r) x) i = pad x (i + r) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, pad_lower, ih, show i + 1 + r = i + (r+1) by omega]

theorem lower_nil (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (m : ℕ) :
    lower K V m ^ m = 0 := by
  apply LinearMap.ext
  intro x
  funext i
  rw [← pad_at ((lower K V m ^ m) x) i, lower_pow_apply, pad_out _ (by omega)]
  rfl

def frob (m : ℕ) (a c : Kˣ) : Module.End K (Fin m → K) where
  toFun x i := (a : K) * (c : K) ^ i.val * x i
  map_add' x y := by ext; simp [mul_add]
  map_smul' d x := by ext; simp; ring

theorem frob_inverse (m : ℕ) (a c : Kˣ) :
    frob m a⁻¹ c⁻¹ * frob m a c = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  change (↑(a⁻¹) : K) * (↑(c⁻¹) : K) ^ i.val * (↑a * (↑c : K) ^ i.val * x i) = x i
  simp only [← mul_assoc, mul_right_comm _ ((↑(c⁻¹) : K) ^ i.val) (a : K),
    Units.inv_mul, one_mul, ← mul_pow, one_pow]

abbrev Space (K : Type*) [Field K] (m n : ℕ) := (Fin m → K) ⊗[K] (Fin n → K)

def N (K : Type*) [Field K] (m n : ℕ) : Module.End K (Space K m n) :=
  TensorProduct.map (lower K K m) LinearMap.id + TensorProduct.map LinearMap.id (lower K K n)

def Phi (m n : ℕ) (a b c : Kˣ) : Module.End K (Space K m n) :=
  TensorProduct.map (frob m a c) (frob n b c)

theorem Phi_inverse (m n : ℕ) (a b c : Kˣ) :
    Phi m n a⁻¹ b⁻¹ c⁻¹ * Phi m n a b c = 1 := by
  rw [Phi, Phi, ← TensorProduct.map_mul, frob_inverse, frob_inverse]
  ext
  simp

theorem nilpotent_N (K : Type*) [Field K] (m n : ℕ) : IsNilpotent (N K m n) := by
  unfold N
  apply Commute.isNilpotent_add
  · unfold Commute SemiconjBy
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul]
    rfl
  · refine ⟨m, ?_⟩
    rw [TensorProduct.map_pow, lower_nil]
    ext
    simp
  · refine ⟨n, ?_⟩
    rw [TensorProduct.map_pow, lower_nil]
    ext
    simp

def grid (K : Type*) [Field K] (m n : ℕ) : Space K m n ≃ₗ[K] (Fin n → Fin m → K) :=
  TensorProduct.piScalarRight K K (Fin m → K) (Fin n)

def coeff (x : Space K m n) (i j : ℕ) : K := pad (pad (grid K m n x) j) i

@[simp] theorem coeff_at (x : Space K m n) (i : Fin m) (j : Fin n) :
    coeff x i j = grid K m n x j i := by simp [coeff]

theorem outside (x : Space K m n) {i j : ℕ} (h : m ≤ i ∨ n ≤ j) :
    coeff x i j = 0 := by
  rcases h with h | h
  · exact pad_out _ h
  simp [coeff, pad, not_lt.mpr h]

theorem coeff_ext {x y : Space K m n} (h : ∀ i j : ℕ, coeff x i j = coeff y i j) : x = y := by
  apply (grid K m n).injective
  funext j i
  simpa using h i j

@[simp] theorem coeff_zero (i j : ℕ) : coeff (0 : Space K m n) i j = 0 := by
  simp [coeff, pad]

theorem coeff_add (x y : Space K m n) (i j : ℕ) :
    coeff (x + y) i j = coeff x i j + coeff y i j := by
  simp only [coeff, pad, map_add]
  split_ifs <;> simp

theorem coeff_smul (d : K) (x : Space K m n) (i j : ℕ) :
    coeff (d • x) i j = d * coeff x i j := by
  simp only [coeff, pad, map_smul]
  split_ifs <;> simp

theorem coeff_tmul (x : Fin m → K) (y : Fin n → K) (i j : ℕ) :
    coeff (x ⊗ₜ[K] y) i j = pad x i * pad y j := by
  simp only [coeff, grid, pad, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  split_ifs <;> simp [mul_comm]

theorem coeff_N (x : Space K m n) (i j : ℕ) :
    coeff (N K m n x) i j = coeff x (i + 1) j + coeff x i (j + 1) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [N, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      coeff_add, coeff_tmul, pad_lower]
  | add x y hx hy => rw [map_add, coeff_add, hx, hy, coeff_add, coeff_add]; ring

theorem coeff_Phi (a b c : Kˣ) (x : Space K m n) (i j : ℕ) :
    coeff (Phi m n a b c x) i j = (a : K) * b * (c : K) ^ (i + j) * coeff x i j := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [Phi, TensorProduct.map_tmul, coeff_tmul, pad, frob, LinearMap.coe_mk,
      AddHom.coe_mk, pow_add]
    split_ifs <;> ring
  | add x y hx hy => rw [map_add, coeff_add, hx, hy, coeff_add, mul_add]

theorem monodromy (a b c : Kˣ) (x : Space K m n) :
    N K m n (Phi m n a b c x) = (c : K) • Phi m n a b c (N K m n x) := by
  apply coeff_ext
  intro i j
  rw [coeff_N, coeff_smul, coeff_Phi, coeff_Phi, coeff_Phi, coeff_N,
    show i + 1 + j = i + j + 1 by omega, Nat.add_assoc i j 1 |>.symm, pow_succ]
  ring

end WD
end LFInfra.HerbrandWD
