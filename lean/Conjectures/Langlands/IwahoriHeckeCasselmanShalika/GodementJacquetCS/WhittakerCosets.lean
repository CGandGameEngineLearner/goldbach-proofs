
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerLattice
import Mathlib.LinearAlgebra.Matrix.Permutation


/-!
# The minuscule double coset

Prove injectivity of the echelon representatives, read off the number
of omitted pivots from the determinant and conjugate between two choices
of the diagonal by an integral permutation matrix.
-/

noncomputable section
open Finset Matrix

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

variable {lift : Fin q → F} {S T : Finset (Fin n)}

/-- Entries of a change of echelon basis. -/
theorem ratio_entry (hπ : π ≠ 0) (v : ↥(slots S) → Fin q) (w : ↥(slots T) → Fin q)
    (i j : Fin n) :
    ((rep hπ lift S v)⁻¹ * rep hπ lift T w).val i j =
    (π ^ column S i)⁻¹ * (((1 - block lift S v) * (1 + block lift T w)) i j * π ^ column T j) := by
  change ((diagonal (fun a => (π ^ column S a)⁻¹) * (1 - block lift S v)) * ((1 + block lift T w) * diagonal (fun a => π ^ column T a))) i j = _
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - block lift S v), diagonal_mul, mul_diagonal]

theorem sparse_diag {A B : Mat n F} (ha : sparse S A) (hb : sparse T B) (i : Fin n) :
    ((1 - A) * (1 + B)) i i = 1 := by
  have h₁ : A i i = 0 := by by_contra h; exact lt_irrefl _ (ha i i h).2.1
  have h₂ : B i i = 0 := by by_contra h; exact lt_irrefl _ (hb i i h).2.1
  rw [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ i)]
  · simp [h₁, h₂]
  intro j _ hji
  rcases lt_or_gt_of_ne hji with h|h
  · have he : A i j = 0 := by by_contra h'; exact h.asymm (ha i j h').2.1
    simp [he, hji.symm]
  · have he : B j i = 0 := by by_contra h'; exact h.asymm (hb j i h').2.1
    simp [he, hji]

theorem ratio_subset (hπ : π ≠ 0) (R : Residues O π lift)
    {v : ↥(slots S) → Fin q} {w : ↥(slots T) → Fin q}
    (h : integral O ((rep hπ lift S v)⁻¹ * rep hπ lift T w)) : S ⊆ T := by
  intro i hi
  by_contra ht
  have he := h i i
  rw [ratio_entry, sparse_diag (block_sparse _ _ _) (block_sparse _ _ _)] at he
  exact R.nonunit (by simpa [column, hi, ht] using he)

theorem ratio_digits (hπ : π ≠ 0) (R : Residues O π lift)
    {v w : ↥(slots S) → Fin q}
    (h : integral O ((rep hπ lift S v)⁻¹ * rep hπ lift S w)) : w = v := by
  funext s
  obtain ⟨⟨i,j⟩, hs⟩ := s
  obtain ⟨hi, hij, hj⟩ := slot_iff.mp hs
  have he := h i j
  rw [ratio_entry, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      sparse_mul (block_sparse _ _ _) (block_sparse _ _ _), add_zero] at he
  apply R.unique
  simpa [column, hi, hj, hij.ne, block, hs] using he

/-- Distinct choices give distinct right cosets. -/
theorem rep_injective (hπ : π ≠ 0) (R : Residues O π lift)
    {v : ↥(slots S) → Fin q} {w : ↥(slots T) → Fin q}
    (h : (rep hπ lift S v)⁻¹ * rep hπ lift T w ∈ compact O n) :
    (⟨S,v⟩ : Σ U : Finset (Fin n), ↥(slots U) → Fin q) = ⟨T,w⟩ := by
  have he : S = T := by
    apply Subset.antisymm (ratio_subset hπ R h.1)
    apply ratio_subset hπ R (v := w) (w := v)
    have hi := (compact O n).inv_mem h
    rw [DivisionMonoid.mul_inv_rev, inv_inv] at hi
    exact hi.1
  subst T
  rw [ratio_digits hπ R h.1]

theorem det_integral {g : GroupOf n F} (h : integral O g) : g.val.det ∈ O := by
  rw [det_apply']
  apply O.sum_mem
  intro σ _
  apply O.mul_mem
  · simp
  exact O.prod_mem fun i _ => h _ _

theorem det_column (hπ : π ≠ 0) (S : Finset (Fin n)) :
    (torus hπ (column S)).val.det = π ^ S.card := by
  change (diagonal _).det = _
  rw [Matrix.det_diagonal]
  simp only [column, apply_ite (fun k : ℤ => π ^ k), zpow_zero, zpow_one]
  rw [prod_ite_mem, univ_inter, prod_const]

theorem det_column_inv (hπ : π ≠ 0) (S : Finset (Fin n)) :
    ((torus hπ (column S))⁻¹).val.det = (π ^ S.card)⁻¹ := by
  change (diagonal _).det = _
  rw [Matrix.det_diagonal, prod_inv_distrib]
  exact congrArg Inv.inv (by simpa only [torus, det_diagonal] using det_column hπ S)

theorem ratio_le (hπ : π ≠ 0) (R : Residues O π lift) {k : GroupOf n F}
    (hk : k ∈ compact O n)
    (h : (torus hπ (column S))⁻¹ * k * torus hπ (column T) ∈ compact O n) :
    S.card ≤ T.card := by
  have a := O.mul_mem (det_integral h.1) (det_integral hk.2)
  rw [Units.val_mul, det_mul, Units.val_mul, det_mul, det_column, det_column_inv,
    mul_right_comm _ (π ^ T.card), mul_assoc _ k.val.det, ← det_mul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, det_one, mul_one] at a
  by_contra hbad
  have hs : S.card = T.card + (S.card - T.card - 1) + 1 := by omega
  let d := S.card - T.card - 1
  have he : S.card = T.card + d + 1 := hs
  have hb := O.mul_mem a (O.pow_mem R.uniformizer d)
  rw [mul_assoc, ← pow_add, he, pow_succ, DivisionMonoid.mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hπ), mul_one] at hb
  exact R.nonunit hb

theorem ratio_card (hπ : π ≠ 0) (R : Residues O π lift) {k : GroupOf n F}
    (hk : k ∈ compact O n)
    (h : (torus hπ (column S))⁻¹ * k * torus hπ (column T) ∈ compact O n) :
    S.card = T.card := by
  apply le_antisymm (ratio_le hπ R hk h)
  apply ratio_le hπ R ((compact O n).inv_mem hk)
  have hi := (compact O n).inv_mem h
  rw [DivisionMonoid.mul_inv_rev, DivisionMonoid.mul_inv_rev, inv_inv, ← mul_assoc] at hi
  exact hi

theorem perm_exists (h : S.card = T.card) : ∃ σ : Equiv.Perm (Fin n),
    ∀ i, i ∈ S ↔ σ i ∈ T := by
  have he : Fintype.card {i // i ∈ S} = Fintype.card {i // i ∈ T} := by
    simpa only [Fintype.card_coe] using h
  let a := Fintype.equivOfCardEq he
  let b : {i // i ∉ S} ≃ {i // i ∉ T} := Fintype.equivOfCardEq
    (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, he])
  let σ := (Equiv.sumCompl (· ∈ S)).symm.trans
    ((Equiv.sumCongr a b).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨σ, ?_⟩
  intro i
  by_cases hi : i ∈ S
  · have heq : σ i = (a ⟨i,hi⟩).val := by simp [σ, Equiv.sumCompl, hi]
    rw [heq]
    exact iff_of_true hi (a ⟨i,hi⟩).property
  · have heq : σ i = (b ⟨i,hi⟩).val := by simp [σ, Equiv.sumCompl, hi]
    rw [heq]
    exact iff_of_false hi (b ⟨i,hi⟩).property

def perm (F : Type*) [Field F] (σ : Equiv.Perm (Fin n)) : GroupOf n F where
  val := σ.permMatrix F
  inv := σ⁻¹.permMatrix F
  val_inv := by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  inv_val := by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem perm_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    σ.permMatrix F i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix]

theorem perm_mem (σ : Equiv.Perm (Fin n)) : perm F σ ∈ compact O n := by
  have aux (τ : Equiv.Perm (Fin n)) (i j : Fin n) : τ.permMatrix F i j ∈ O := by
    rw [perm_apply]
    split <;> simp
  exact ⟨aux σ, aux σ⁻¹⟩

theorem perm_conj (hπ : π ≠ 0) {σ : Equiv.Perm (Fin n)}
    (hs : ∀ i, i ∈ S ↔ σ i ∈ T) :
    torus hπ (column S) = perm F σ * torus hπ (column T) * (perm F σ)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  change diagonal _ * σ.permMatrix F = σ.permMatrix F * diagonal _
  ext i j
  rw [diagonal_mul, mul_diagonal, perm_apply]
  split
  · next h => subst j; simp [column, hs]
  · simp

/-- The actual double coset of a fixed diagonal element. -/
def doubleCoset (O : Subring F) (t : GroupOf n F) : Set (GroupOf n F) :=
  {g | ∃ a ∈ compact O n, ∃ b ∈ compact O n, g = a * t * b}

theorem rep_mem (hπ : π ≠ 0) (R : Residues O π lift) (h : S.card = T.card)
    (v : ↥(slots S) → Fin q) :
    rep hπ lift S v ∈ doubleCoset O (torus hπ (column T)) := by
  obtain ⟨σ, hσ⟩ := perm_exists h
  have hk := shear_mem (block_sparse lift S v) (block_integral R.integral S v)
  refine ⟨_, (compact O n).mul_mem hk (perm_mem σ), _, (compact O n).inv_mem (perm_mem σ), ?_⟩
  rw [rep, perm_conj hπ hσ, mul_assoc, mul_assoc, mul_assoc]

/-- Exhaustion of the double coset by the echelon representatives. -/
theorem rep_cover (hπ : π ≠ 0) (R : Residues O π lift)
    {g : GroupOf n F} (hg : g ∈ doubleCoset O (torus hπ (column T))) :
    ∃ S : Finset (Fin n), S.card = T.card ∧ ∃ v : ↥(slots S) → Fin q,
      (rep hπ lift S v)⁻¹ * g ∈ compact O n := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hg
  have h := ((between_diag hπ R.uniformizer T).change ha).basis hb
  obtain ⟨v, hv⟩ := exists_rep hπ R h
  refine ⟨_, ?_, v, hv⟩
  have hk := shear_mem (block_sparse lift _ v) (block_integral R.integral _ v)
  apply ratio_card hπ R ((compact O n).mul_mem ((compact O n).inv_mem hk) ha)
  have hc := (compact O n).mul_mem hv ((compact O n).inv_mem hb)
  rw [mul_assoc, mul_inv_cancel_right, rep, DivisionMonoid.mul_inv_rev] at hc
  simpa only [mul_assoc] using hc

/-- Exactly one indexed representative per right coset. -/
theorem rep_unique (hπ : π ≠ 0) (R : Residues O π lift)
    {g : GroupOf n F} (hg : g ∈ doubleCoset O (torus hπ (column T))) :
    ∃! p : Σ S : Finset (Fin n), ↥(slots S) → Fin q, p.1.card = T.card ∧
      (rep hπ lift p.1 p.2)⁻¹ * g ∈ compact O n := by
  obtain ⟨S, hS, v, hv⟩ := rep_cover hπ R hg
  refine ⟨⟨S, v⟩, ⟨hS, hv⟩, ?_⟩
  rintro ⟨U, w⟩ ⟨_, hw⟩
  apply rep_injective hπ R
  have h := (compact O n).mul_mem hw ((compact O n).inv_mem hv)
  simpa only [DivisionMonoid.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using h

/-- First r entries equal one, giving the standard minuscule coweight. -/
def front (n r : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < r

theorem card_front {r : ℕ} (hr : r ≤ n) : (front n r).card = r := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simp [front]
  · have he : front n r = Iio (⟨r,h⟩ : Fin n) := by
      ext i
      simp [front, Fin.lt_def]
    rw [he, Fin.card_Iio]

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
