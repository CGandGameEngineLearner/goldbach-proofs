
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerCells


/-!
# Integral lattices between π Oⁿ and Oⁿ

Membership is tested by applying the inverse matrix. Pivots are detected
by the last nonzero coordinate of a vector, using only ring operations
and a system of representatives modulo π.
-/

noncomputable section
open Finset Matrix

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

/-- Local ring data for reduction modulo the maximal ideal. -/
structure Residues (O : Subring F) (π : F) (lift : Fin q → F) : Prop where
  uniformizer : π ∈ O
  nonunit : π⁻¹ ∉ O
  unit : ∀ x ∈ O, π⁻¹ * x ∉ O → x⁻¹ ∈ O
  integral : ∀ a, lift a ∈ O
  exists_rep : ∀ x ∈ O, ∃ a, π⁻¹ * (x - lift a) ∈ O
  unique : ∀ a b, π⁻¹ * (lift a - lift b) ∈ O → a = b

/-- Membership in g Oⁿ. -/
def lattice (O : Subring F) (g : GroupOf n F) (x : Fin n → F) : Prop :=
  ∀ i, (g.inv *ᵥ x) i ∈ O

theorem lattice_mul (g : GroupOf n F) (x : Fin n → F) :
    lattice O g (g.val *ᵥ x) ↔ ∀ i, x i ∈ O := by
  simp [lattice, mulVec_mulVec]

theorem lattice_sub {g : GroupOf n F} {x y : Fin n → F}
    (hx : lattice O g x) (hy : lattice O g y) : lattice O g (x - y) := by
  intro i
  rw [mulVec_sub, Pi.sub_apply]
  exact O.sub_mem (hx i) (hy i)

theorem lattice_smul {g : GroupOf n F} {x : Fin n → F}
    {a : F} (ha : a ∈ O) (hx : lattice O g x) : lattice O g (a • x) := by
  intro i
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact O.mul_mem ha (hx i)

theorem lattice_column (g : GroupOf n F) (i : Fin n) :
    lattice O g (g.val.col i) := by
  rw [← mulVec_single_one, lattice_mul]
  intro k
  rw [Pi.single_apply]
  split <;> simp

theorem lattice_integral {g : GroupOf n F} (hg : integral O g)
    {x : Fin n → F} (hx : lattice O g x) : ∀ i, x i ∈ O := by
  intro i
  have h : (g.val *ᵥ g.inv *ᵥ x) i ∈ O :=
    O.sum_mem (t := univ) fun j _ => O.mul_mem (hg i j) (hx j)
  rwa [mulVec_mulVec, Units.val_inv, one_mulVec] at h

theorem lattice_inclusion {g h : GroupOf n F} :
    integral O (h⁻¹ * g) ↔ ∀ i, lattice O h (g.val.col i) :=
  ⟨fun x i j => x j i, fun x i j => x j i⟩

/-- The two containments characterizing minuscule lattice modifications. -/
structure Between (O : Subring F) (π : F) (g : GroupOf n F) : Prop where
  inside : integral O g
  contains : ∀ i j, π * g.inv i j ∈ O

theorem Between.lower {g : GroupOf n F} (hg : Between O π g)
    (hπ : π ≠ 0) {x : Fin n → F} (hx : ∀ i, π⁻¹ * x i ∈ O) :
    lattice O g x := by
  intro i
  change ∑ j, g.inv i j * x j ∈ O
  apply O.sum_mem
  intro j _
  have h := O.mul_mem (hg.contains i j) (hx j)
  rwa [mul_mul_mul_comm, mul_inv_cancel₀ hπ, one_mul] at h

theorem Between.change {g k : GroupOf n F} (hg : Between O π g)
    (hk : k ∈ compact O n) : Between O π (k * g) := by
  refine ⟨integral_mul hk.1 hg.inside, ?_⟩
  intro i j
  change π * (g.inv * k.inv) i j ∈ O
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply O.sum_mem
  intro a _
  rw [← mul_assoc]
  exact O.mul_mem (hg.contains i a) (hk.2 a j)

theorem Between.basis {g k : GroupOf n F} (hg : Between O π g)
    (hk : k ∈ compact O n) : Between O π (g * k) := by
  refine ⟨integral_mul hg.inside hk.1, ?_⟩
  intro i j
  change π * (k.inv * g.inv) i j ∈ O
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply O.sum_mem
  intro a _
  rw [mul_left_comm]
  exact O.mul_mem (hk.2 i a) (hg.contains a j)

theorem between_diag (hπ : π ≠ 0) (hO : π ∈ O) (S : Finset (Fin n)) :
    Between O π (torus hπ (column S)) := by
  constructor
  · intro i j
    change diagonal _ i j ∈ O
    rw [diagonal_apply]
    split
    · by_cases h : i ∈ S <;>
      simp [column, h, hO]
    · simp
  · intro i j
    change π * diagonal _ i j ∈ O
    rw [diagonal_apply]
    split
    · by_cases h : i ∈ S <;>
      simp [column, h, hO, mul_inv_cancel₀ hπ]
    · simp

/-- A pivot is the bottommost unit of a column with zero entries below. -/
def pivot (O : Subring F) (g : GroupOf n F) (j : Fin n) : Prop :=
  ∃ x, lattice O g x ∧ x j = 1 ∧ ∀ i, j < i → x i = 0

open Classical in
def omitted (O : Subring F) (g : GroupOf n F) : Finset (Fin n) :=
  univ.filter fun j => ¬pivot O g j

theorem omitted_iff {g : GroupOf n F} {i : Fin n} :
    i ∈ omitted O g ↔ ¬pivot O g i := by simp [omitted]

variable {g : GroupOf n F} {lift : Fin q → F}

/-- At a pivot we can eliminate the leading coordinate. At a nonpivot
we can reduce it to the chosen residue digit. -/
theorem reduce_one (hπ : π ≠ 0) (R : Residues O π lift) (hg : Between O π g)
    {x : Fin n → F} (hx : lattice O g x) (i : Fin n) :
    ∃ y, lattice O g y ∧ (∀ k, i < k → y k = x k) ∧
      (i ∈ omitted O g → ∃ a, y i = lift a) ∧ (i ∉ omitted O g → y i = 0) := by
  have hxi := lattice_integral hg.inside hx i
  by_cases hi : pivot O g i
  · have hp : i ∉ omitted O g := fun h => omitted_iff.mp h hi
    obtain ⟨z, hz, he, hl⟩ := hi
    refine ⟨x - x i • z, lattice_sub hx (lattice_smul hxi hz), ?_, fun h => (hp h).elim, ?_⟩
    · intro k hk
      simp [hl k hk]
    · simp [he]
  · obtain ⟨a, ha⟩ := R.exists_rep _ hxi
    have hz : lattice O g (Pi.single i (x i - lift a)) := by
      apply hg.lower hπ
      intro j
      by_cases h : j = i <;> simp [h, ha]
    refine ⟨x - Pi.single i (x i - lift a), lattice_sub hx hz, ?_, ?_, ?_⟩
    · intro k hk
      simp [hk.ne']
    · exact fun _ => ⟨a, by simp⟩
    · exact fun h => (h (omitted_iff.mpr hi)).elim

/-- Clean a pivot column from the bottom up. -/
theorem clean (hπ : π ≠ 0) (R : Residues O π lift) (hg : Between O π g)
    (j : Fin n) (hj : j ∉ omitted O g) :
    ∃ x, lattice O g x ∧ x j = 1 ∧ (∀ i, j < i → x i = 0) ∧
      ∀ i, i < j → (i ∈ omitted O g → ∃ a, x i = lift a) ∧ (i ∉ omitted O g → x i = 0) := by
  have aux (d : ℕ) (hd : d ≤ j.val) :
      ∃ x, lattice O g x ∧ x j = 1 ∧ (∀ i, j < i → x i = 0) ∧
        ∀ i : Fin n, d ≤ i.val → i < j →
        (i ∈ omitted O g → ∃ a, x i = lift a) ∧ (i ∉ omitted O g → x i = 0) := by
    induction hd using Nat.decreasingInduction with
    | self =>
      have hf : pivot O g j := not_not.mp (fun h => hj (omitted_iff.mpr h))
      obtain ⟨x, hx, he, hz⟩ := hf
      exact ⟨x, hx, he, hz, fun i hi hi' => by omega⟩
    | of_succ d hd ih =>
      obtain ⟨x, hx, he, hz, hc⟩ := ih
      let k : Fin n := ⟨d, by omega⟩
      obtain ⟨y, hy, hxy, h₁, h₂⟩ := reduce_one hπ R hg hx k
      have hkj : k < j := by exact hd
      refine ⟨y, hy, (hxy j hkj).trans he, fun i hi => (hxy i (hkj.trans hi)).trans (hz i hi), ?_⟩
      intro i hi hi'
      by_cases hik : i = k
      · subst i
        exact ⟨h₁, h₂⟩
      have hki : k < i := by have : k.val = d := rfl; omega
      rw [hxy i hki]
      exact hc i hki hi'
  obtain ⟨x, hx, he, hz, hc⟩ := aux 0 (Nat.zero_le _)
  exact ⟨x, hx, he, hz, fun i => hc i (Nat.zero_le _)⟩

/-- Left multiplication by an invertible matrix changes coordinates. -/
theorem change_coordinates (k g : GroupOf n F) (x : Fin n → F) :
    lattice O (k⁻¹ * g) x ↔ lattice O g (k.val *ᵥ x) := by
  change (∀ i, ((g.inv * k.val) *ᵥ x) i ∈ O) ↔ _
  simp only [lattice, mulVec_mulVec]

/-- A simultaneous system of normalized pivot columns. -/
theorem clean_shear (hπ : π ≠ 0) (R : Residues O π lift) (hg : Between O π g) :
    ∃ v : ↥(slots (omitted O g)) → Fin q,
      ∀ j ∉ omitted O g, lattice O g ((1 + block lift (omitted O g) v).col j) := by
  let S := omitted O g
  choose x hx he hz hc using fun j (hj : j ∉ S) => clean hπ R hg j hj
  have h (s : ↥(slots S)) :
      ∃ a, x s.val.snd (slot_iff.mp s.property).2.2 s.val.fst = lift a :=
    (hc s.val.snd (slot_iff.mp s.property).2.2 s.val.fst
      (slot_iff.mp s.property).2.1).1 (slot_iff.mp s.property).1
  choose v hv using h
  refine ⟨v, ?_⟩
  intro j hj
  have eq : (1 + block lift S v).col j = x j hj := by
    funext i
    rw [Matrix.col_apply, Matrix.add_apply, Matrix.one_apply, block, Matrix.of_apply]
    split
    · next hij =>
      subst i
      rw [dite_eq_right (fun h => (lt_irrefl j) (slot_iff.mp h).2.1), he, add_zero]
    · next hij =>
      rw [zero_add]
      split
      · next hs => exact (hv ⟨_, hs⟩).symm
      · next hs =>
        rcases lt_or_gt_of_ne hij with hlt|hgt
        · exact ((hc j hj i hlt).2 fun hi => hs (slot_iff.mpr ⟨hi, hlt, hj⟩)).symm
        · exact (hz j hj i hgt).symm
  rw [eq]
  exact hx j hj

theorem upper_fix {u : GroupOf n F} (hu : unipotent u) {j : Fin n}
    {x : Fin n → F} (hx : ∀ i, j < i → x i = 0)
    (i : Fin n) (hi : j ≤ i) : (u.val *ᵥ x) i = x i := by
  change (∑ k, u.val i k * x k) = _
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [hu.1, one_mul]
  intro k _ hki
  rcases hki.lt_or_gt with h|h
  · rw [hu.2 i k h, zero_mul]
  · rw [hx k (lt_of_le_of_lt hi h), mul_zero]

theorem pivot_move {u : GroupOf n F} (hu : unipotent u) {j : Fin n}
    (hj : pivot O (u⁻¹ * g) j) : pivot O g j := by
  obtain ⟨x, hx, he, hz⟩ := hj
  exact ⟨u.val *ᵥ x, (change_coordinates u g x).mp hx,
    (upper_fix hu hz j le_rfl).trans he, fun i hi => (upper_fix hu hz i hi.le).trans (hz i hi)⟩

/-- If every named pivot is already a standard basis vector, no vector
can have a unit in the remaining coordinates. -/
theorem residual (hπ : π ≠ 0) (R : Residues O π lift) (hg : Between O π g)
    {S : Finset (Fin n)} (hs : ∀ j ∈ S, ¬pivot O g j)
    (hb : ∀ j ∉ S, lattice O g (Pi.single j 1))
    {x : Fin n → F} (hx : lattice O g x) (i : Fin n) (hi : i ∈ S) :
    π⁻¹ * x i ∈ O := by
  classical
  by_contra hbad
  let T := univ.filter fun j => j ∈ S ∧ π⁻¹ * x j ∉ O
  have ht : T.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi, hbad⟩⟩
  let j := T.max' ht
  have hjn : j ∈ S ∧ π⁻¹ * x j ∉ O := (mem_filter.mp (max'_mem T ht)).2
  obtain ⟨hj, hn⟩ := hjn
  let y (k : Fin n) := if j < k then x k else 0
  have hy : lattice O g y := by
    have eq : y = ∑ k, Pi.single k (y k) := by
      funext a
      rw [Finset.sum_apply, sum_eq_single_of_mem a (mem_univ a)]
      · simp
      intro b _ hba
      simp [hba.symm]
    rw [eq]
    have hsingle (k : Fin n) : lattice O g (Pi.single k (y k)) := by
      by_cases hk : k ∈ S
      · apply hg.lower hπ
        intro a
        by_cases ha : a = k
        · subst a
          rw [Pi.single_eq_same]
          unfold y
          split
          · next h =>
            by_contra hn'
            have ht' : k ∈ T := mem_filter.mpr ⟨mem_univ _, hk, hn'⟩
            exact h.not_ge (le_max' T k ht')
          · simp
        · simp [ha]
      · have hyk : y k ∈ O := by
          unfold y
          split
          · exact lattice_integral hg.inside hx k
          · exact O.zero_mem
        have heq : Pi.single k (y k) = y k • Pi.single k (1 : F) := by
          funext a
          by_cases ha : a = k <;> simp [ha]
        rw [heq]
        exact lattice_smul hyk (hb k hk)
    intro a
    rw [mulVec_sum, Finset.sum_apply]
    exact O.sum_mem fun k _ => hsingle k a
  have hne : x j ≠ 0 := fun h => hn (by simp [h])
  apply hs j hj
  refine ⟨(x j)⁻¹ • (x - y), lattice_smul (R.unit _ (lattice_integral hg.inside hx j) hn)
    (lattice_sub hx hy), ?_, ?_⟩
  · simp [y, inv_mul_cancel₀ hne]
  · intro a ha
    simp [y, ha]

/-- Once reduced, a lattice with these pivots is the diagonal lattice. -/
theorem diagonal_basis (hπ : π ≠ 0) (R : Residues O π lift) (hg : Between O π g)
    {S : Finset (Fin n)} (hs : ∀ j ∈ S, ¬pivot O g j)
    (hb : ∀ j ∉ S, lattice O g (Pi.single j 1)) :
    (torus hπ (column S))⁻¹ * g ∈ compact O n := by
  constructor
  · rw [lattice_inclusion]
    intro j i
    change (diagonal _ *ᵥ g.val.col j) i ∈ O
    rw [mulVec_diagonal]
    by_cases hi : i ∈ S
    · simpa [column, hi] using residual hπ R hg hs hb (lattice_column g j) i hi
    · simpa [column, hi] using hg.inside i j
  · rw [DivisionMonoid.mul_inv_rev, inv_inv, lattice_inclusion]
    intro j
    rw [← mulVec_single_one]
    change lattice O g (diagonal _ *ᵥ Pi.single j 1)
    rw [diagonal_mulVec_single, mul_one]
    by_cases hj : j ∈ S
    · apply hg.lower hπ
      intro i
      by_cases h : i = j <;> simp [h, column, hj, inv_mul_cancel₀ hπ]
    · simpa [column, hj] using hb j hj

/-- Existence of a unique-shape echelon form modulo right K. -/
theorem exists_rep (hπ : π ≠ 0) (R : Residues O π lift) (hg : Between O π g) :
    ∃ v : ↥(slots (omitted O g)) → Fin q,
      (rep hπ lift (omitted O g) v)⁻¹ * g ∈ compact O n := by
  obtain ⟨v, hv⟩ := clean_shear hπ R hg
  let k := shear (block_sparse lift (omitted O g) v)
  have hk : k ∈ compact O n := shear_mem _ (block_integral R.integral _ _)
  refine ⟨v, ?_⟩
  rw [rep, DivisionMonoid.mul_inv_rev, mul_assoc]
  refine diagonal_basis hπ R (hg.change ((compact O n).inv_mem hk)) ?_ ?_
  · intro j hj hp
    exact omitted_iff.mp hj (pivot_move (shear_upper _) hp)
  · intro j hj
    rw [change_coordinates, mulVec_single_one]
    exact hv j hj

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
