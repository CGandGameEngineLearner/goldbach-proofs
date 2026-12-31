
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Ring.Subring.Basic


/-!
# Whittaker support on the diagonal torus

Use the actual integral subgroup and upper unipotent matrices over a
field. Only the first negative layer of the conductor is required for
vanishing.
-/

noncomputable section
open Finset Matrix

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

abbrev GroupOf (n : ℕ) (F : Type*) [Field F] := GeneralLinearGroup (Fin n) F

/-- Integral entries. -/
def integral (O : Subring F) (g : GroupOf n F) : Prop :=
  ∀ i j, g.val i j ∈ O

theorem integral_mul {O : Subring F} {g h : GroupOf n F}
    (hg : integral O g) (hh : integral O h) : integral O (g * h) :=
  fun i j => O.sum_mem (t := univ) fun k _ => O.mul_mem (hg i k) (hh k j)

/-- Both the matrix and its inverse have integral entries. -/
def compact (O : Subring F) (n : ℕ) : Subgroup (GroupOf n F) where
  carrier := {g | integral O g ∧ integral O g⁻¹}
  mul_mem' := by
    intro g h hg hh
    refine ⟨integral_mul hg.1 hh.1, ?_⟩
    rw [DivisionMonoid.mul_inv_rev]
    exact integral_mul hh.2 hg.2
  one_mem' := by
    have h : integral O (1 : GroupOf n F) := by
      intro i j
      change (1 : Matrix (Fin n) (Fin n) F) i j ∈ O
      rw [Matrix.one_apply]
      split <;> simp
    exact ⟨h, by rwa [inv_one]⟩
  inv_mem' := by
    intro g hg
    exact ⟨hg.2, by rw [inv_inv]; exact hg.1⟩

/-- The upper unipotent subgroup, by its entry conditions. -/
def unipotent (u : GroupOf n F) : Prop :=
  (∀ i, u.val i i = 1) ∧ ∀ i j, j < i → u.val i j = 0

/-- Sum along the first superdiagonal, valid even at rank one. -/
def simpleSum (u : GroupOf n F) : F :=
  ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u.val i j else 0

/-- Equivariance on the group. No eigenrelation is needed for support. -/
structure Spherical (O : Subring F) (ψ : F → ℂ) (W : GroupOf n F → ℂ) : Prop where
  right : ∀ g k, k ∈ compact O n → W (g * k) = W g
  left : ∀ u g, unipotent u → W (u * g) = ψ (simpleSum u) * W g

/-- Uniformizer powers place the full lattice of integral coweights inside the torus. -/
def torus {π : F} (hπ : π ≠ 0) (μ : Fin n → ℤ) : GroupOf n F where
  val := diagonal fun i => π ^ μ i
  inv := diagonal fun i => (π ^ μ i)⁻¹
  val_inv := by
    rw [diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (zpow_ne_zero _ hπ)]
  inv_val := by
    rw [diagonal_mul_diagonal]
    simp [inv_mul_cancel₀ (zpow_ne_zero _ hπ)]

theorem torus_zero {π : F} (hπ : π ≠ 0) :
    torus hπ (0 : Fin n → ℤ) = 1 := by
  apply Units.ext
  change (diagonal fun i : Fin n => π ^ (0 : Fin n → ℤ) i) = 1
  simp

theorem torus_add {π : F} (hπ : π ≠ 0) (μ ν : Fin n → ℤ) :
    torus hπ μ * torus hπ ν = torus hπ (μ + ν) := by
  apply Units.ext
  change diagonal _ * diagonal _ = diagonal _
  simp [diagonal_mul_diagonal, zpow_add₀ hπ]

/-- Elementary unipotent element of the matrix group. -/
def root {i j : Fin n} (hne : i ≠ j) (x : F) : GroupOf n F where
  val := transvection i j x
  inv := transvection i j (-x)
  val_inv := by rw [transvection_mul_transvection_same i j hne]; simp
  inv_val := by rw [transvection_mul_transvection_same i j hne]; simp

theorem root_mem {O : Subring F} {i j : Fin n} (hne : i ≠ j)
    {x : F} (hx : x ∈ O) : root hne x ∈ compact O n := by
  have aux (y : F) (hy : y ∈ O) (a b : Fin n) : transvection i j y a b ∈ O := by
    rw [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    apply O.add_mem
    · split <;> simp
    · split <;> simp [hy]
  exact ⟨aux x hx, aux (-x) (O.neg_mem hx)⟩

theorem root_upper {i j : Fin n} (hij : i < j) (x : F) : unipotent (root hij.ne x) := by
  constructor
  · intro a
    change transvection i j x a a = _
    have h : ¬(i = a ∧ j = a) := by omega
    simp [transvection, h]
  · intro a b hba
    change transvection i j x a b = _
    have h : ¬(i = a ∧ j = b) := by omega
    simp [transvection, h, hba.ne']

theorem root_simple {i j : Fin n} (hij : i < j) (h : i.val + 1 = j.val) (x : F) :
    simpleSum (root hij.ne x) = x := by
  unfold simpleSum
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [sum_eq_single_of_mem j (mem_univ j)]
    · change (if _ then transvection i j x i j else 0) = x
      simp [h, transvection, hij.ne]
    · intro b _ hb
      change (if _ then transvection i j x i b else 0) = 0
      split
      · have h' : i ≠ b := by omega
        simp [transvection, h', hb.symm]
      · rfl
  · intro a _ ha
    apply sum_eq_zero
    intro b _
    change (if _ then transvection i j x a b else 0) = 0
    split
    · have h' : a ≠ b := by omega
      simp [transvection, h', ha.symm]
    · rfl

/-- Move a simple root subgroup through a torus element. -/
theorem root_torus {π : F} (hπ : π ≠ 0) (μ : Fin n → ℤ) {i j : Fin n}
    (hne : i ≠ j) (x : F) :
    root hne x * torus hπ μ =
      torus hπ μ * root hne (x * π ^ (μ j - μ i)) := by
  apply Units.ext
  change transvection i j x * diagonal _ = diagonal _ * transvection i j _
  rw [transvection, transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext a b
  rw [mul_diagonal, diagonal_mul, Matrix.single_apply, Matrix.single_apply]
  split
  · next h =>
      obtain ⟨rfl, rfl⟩ := h
      rw [mul_left_comm (π ^ μ i) x, ← zpow_add₀ hπ, add_sub_cancel]
  · rw [mul_zero, zero_mul]

theorem zpow_mem {π : F} {O : Subring F} (hO : π ∈ O) {k : ℤ} (hk : 0 ≤ k) :
    π ^ k ∈ O := by
  rw [← Int.toNat_of_nonneg hk, zpow_natCast]
  exact O.pow_mem hO _

/-- An increasing adjacent pair makes a nontrivial root translate
invisible on the right. -/
theorem vanish_ascent {π : F} {O : Subring F} {ψ : F → ℂ}
    (hπ : π ≠ 0) (hO : π ∈ O) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    {W : GroupOf n F → ℂ} (hW : Spherical O ψ W)
    {μ : Fin n → ℤ} {i j : Fin n} (hadj : i.val + 1 = j.val) (hbad : μ i < μ j) :
    W (torus hπ μ) = 0 := by
  obtain ⟨b, hb, hψ⟩ := detect
  have hij : i < j := by omega
  have hx : b * π⁻¹ * π ^ (μ j - μ i) ∈ O := by
    rw [mul_assoc, ← zpow_neg_one, ← zpow_add₀ hπ]
    exact O.mul_mem hb (zpow_mem hO (by omega))
  apply eq_zero_of_mul_eq_self_left hψ
  rw [← root_simple hij hadj (b * π⁻¹), ← hW.left _ _ (root_upper hij _),
    root_torus, hW.right _ _ (root_mem _ hx)]

/-- Spherical Whittaker support over the whole integral coweight lattice. -/
theorem support {π : F} {O : Subring F} {ψ : F → ℂ}
    (hπ : π ≠ 0) (hO : π ∈ O) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    {W : GroupOf n F → ℂ} (hW : Spherical O ψ W)
    (μ : Fin n → ℤ) (hbad : ¬Antitone μ) : W (torus hπ μ) = 0 := by
  cases n with
  | zero => exact (hbad fun i => Fin.elim0 i).elim
  | succ n =>
    rw [Fin.antitone_iff_succ_le] at hbad
    obtain ⟨i, hi⟩ := not_forall.mp hbad
    exact vanish_ascent hπ hO detect hW (i := i.castSucc) (j := i.succ) rfl (lt_of_not_ge hi)

theorem support_two {π : F} {O : Subring F} {ψ : F → ℂ}
    (hπ : π ≠ 0) (hO : π ∈ O) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    {W : GroupOf 2 F → ℂ} (hW : Spherical O ψ W) :
    W (torus hπ ![(0 : ℤ), 1]) = 0 :=
  vanish_ascent hπ hO detect hW (i := 0) (j := 1) rfl (by decide)

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
