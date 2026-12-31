
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerSupport
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.SchurHecke
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Pi


/-!
# Evaluation on minuscule cells

A residue entry can be chosen freely in row i, column j exactly when
i < j, i belongs to S and j does not. This makes the off-diagonal block
square-zero. Conjugating through a dominant diagonal preserves integrality,
so all character phases are one.
-/

noncomputable section
open Finset Matrix

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

abbrev Mat (n : ℕ) (F : Type*) := Matrix (Fin n) (Fin n) F

/-- The set of positions for the free residue entries. -/
def slots (S : Finset (Fin n)) : Finset (Σ _ : Fin n, Fin n) :=
  S.sigma fun i => univ.filter fun j => i < j ∧ j ∉ S

theorem slot_iff {S : Finset (Fin n)} {i j : Fin n} :
    (⟨i,j⟩ : Σ _ : Fin n, Fin n) ∈ slots S ↔ i ∈ S ∧ i < j ∧ j ∉ S := by
  simp [slots]

theorem card_slots (S : Finset (Fin n)) : (slots S).card = CS.free S :=
  card_sigma _ _

def sparse (S : Finset (Fin n)) (A : Mat n F) : Prop :=
  ∀ i j, A i j ≠ 0 → i ∈ S ∧ i < j ∧ j ∉ S

theorem sparse_mul {A B : Mat n F} {S : Finset (Fin n)}
    (ha : sparse S A) (hb : sparse S B) : A * B = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply sum_eq_zero
  intro k _
  by_cases h : A i k = 0
  · rw [h, zero_mul]
  have h' : B k j = 0 := by
    by_contra h'
    exact (ha _ _ h).2.2 (hb _ _ h').1
  rw [h', mul_zero]

def shear {S : Finset (Fin n)} {A : Mat n F} (h : sparse S A) : GroupOf n F where
  val := 1 + A
  inv := 1 - A
  val_inv := by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, sparse_mul h h]; simp
  inv_val := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, sparse_mul h h]; simp

theorem shear_upper {S : Finset (Fin n)} {A : Mat n F} (h : sparse S A) :
    unipotent (shear h) := by
  constructor
  · intro i
    have hi : A i i = 0 := by
      by_contra hi
      exact lt_irrefl _ (h i i hi).2.1
    change (1 + A) i i = _
    simp [hi]
  · intro i j hij
    have hi : A i j = 0 := by
      by_contra hi
      exact hij.asymm (h i j hi).2.1
    change (1 + A) i j = _
    simp [hi, hij.ne']

theorem shear_mem {S : Finset (Fin n)} {A : Mat n F} (h : sparse S A)
    (hint : ∀ i j, A i j ∈ O) : shear h ∈ compact O n := by
  have ho (i j : Fin n) : (1 : Mat n F) i j ∈ O := by rw [Matrix.one_apply]; split <;> simp
  exact ⟨fun i j => O.add_mem (ho i j) (hint i j), fun i j => O.sub_mem (ho i j) (hint i j)⟩

/-- Conjugate block, including negative weights. -/
def twist (π : F) (μ : Fin n → ℤ) (A : Mat n F) : Mat n F :=
  Matrix.of fun i j => π ^ (μ i - μ j) * A i j

theorem twist_sparse (π : F) (μ : Fin n → ℤ) {A : Mat n F} {S : Finset (Fin n)}
    (h : sparse S A) : sparse S (twist π μ A) := by
  intro i j hij
  exact h i j fun he => hij (by simp [twist, he])

theorem torus_shear (hπ : π ≠ 0) (μ : Fin n → ℤ) {A : Mat n F} {S : Finset (Fin n)}
    (h : sparse S A) :
    torus hπ μ * shear h = shear (twist_sparse π μ h) * torus hπ μ := by
  apply Units.ext
  change diagonal _ * (1 + A) = (1 + twist π μ A) * diagonal _
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  ext i j
  rw [diagonal_mul, mul_diagonal, twist, Matrix.of_apply, mul_right_comm,
    ← zpow_add₀ hπ, sub_add_cancel]

theorem twist_integral (hO : π ∈ O) {μ : Fin n → ℤ} (hm : Antitone μ)
    {A : Mat n F} {S : Finset (Fin n)} (h : sparse S A) (hint : ∀ i j, A i j ∈ O) :
    ∀ i j, twist π μ A i j ∈ O := by
  intro i j
  by_cases he : A i j = 0
  · simp [twist, he]
  exact O.mul_mem (zpow_mem hO (sub_nonneg.mpr (hm (h i j he).2.1.le))) (hint i j)

theorem simple_integral {u : GroupOf n F} (hu : u ∈ compact O n) : simpleSum u ∈ O := by
  apply O.sum_mem
  intro i _
  apply O.sum_mem
  intro j _
  split
  · exact hu.1 i j
  · exact O.zero_mem

/-- A matrix of residue representatives on a single cell. -/
def block (lift : Fin q → F) (S : Finset (Fin n)) (v : ↥(slots S) → Fin q) : Mat n F :=
  Matrix.of fun i j =>
    if h : (⟨i,j⟩ : Σ _ : Fin n, Fin n) ∈ slots S then lift (v ⟨_,h⟩) else 0

theorem block_sparse (lift : Fin q → F) (S : Finset (Fin n)) (v : ↥(slots S) → Fin q) :
    sparse S (block lift S v) := by
  intro i j hij
  by_contra h
  exact hij (by simp [block, slot_iff, h])

theorem block_integral {lift : Fin q → F} (hl : ∀ a, lift a ∈ O)
    (S : Finset (Fin n)) (v : ↥(slots S) → Fin q) : ∀ i j, block lift S v i j ∈ O := by
  intro i j
  rw [block, Matrix.of_apply]
  split
  · apply hl
  · exact O.zero_mem

def column (S : Finset (Fin n)) : Fin n → ℤ := fun i => if i ∈ S then 1 else 0

def rep (hπ : π ≠ 0) (lift : Fin q → F) (S : Finset (Fin n)) (v : ↥(slots S) → Fin q) :
    GroupOf n F :=
  shear (block_sparse lift S v) * torus hπ (column S)

theorem on_rep {ψ : F → ℂ} {W : GroupOf n F → ℂ}
    (hπ : π ≠ 0) (hO : π ∈ O) (triv : ∀ x ∈ O, ψ x = 1)
    (hW : Spherical O ψ W) {μ : Fin n → ℤ} (hm : Antitone μ)
    {lift : Fin q → F} (hl : ∀ a, lift a ∈ O)
    (S : Finset (Fin n)) (v : ↥(slots S) → Fin q) :
    W (torus hπ μ * rep hπ lift S v) = W (torus hπ (μ + column S)) := by
  have h := block_sparse lift S v
  have hu := shear_mem (twist_sparse π μ h) (twist_integral hO hm h (block_integral hl S v))
  rw [rep, ← mul_assoc, torus_shear, mul_assoc, torus_add, hW.left _ _ (shear_upper _),
    triv _ (simple_integral hu), one_mul]

/-- Group convolution written in echelon representatives. -/
def convolution (hπ : π ≠ 0) (lift : Fin q → F) (r : ℕ)
    (W : GroupOf n F → ℂ) (g : GroupOf n F) : ℂ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, ∑ v : ↥(slots S) → Fin q,
    W (g * rep hπ lift S v)

/-- Every multiplicity in the radial formula is obtained by counting
the entries of an actual matrix. -/
theorem radial {ψ : F → ℂ} {W : GroupOf n F → ℂ}
    (hπ : π ≠ 0) (hO : π ∈ O) (triv : ∀ x ∈ O, ψ x = 1)
    (hW : Spherical O ψ W) {μ : Fin n → ℤ} (hm : Antitone μ)
    {lift : Fin q → F} (hl : ∀ a, lift a ∈ O)
    {Q : ℂ} (hQ : Q ^ 2 = q) (r : ℕ) :
    convolution hπ lift r W (torus hπ μ) = CS.hecke Q r (fun ν => W (torus hπ ν)) μ := by
  unfold convolution CS.hecke
  refine sum_congr rfl fun S _ => ?_
  simp_rw [on_rep hπ hO triv hW hm hl]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    card_slots, nsmul_eq_mul, Nat.cast_pow, hQ]
  rfl

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
