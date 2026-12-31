
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Int.LeastGreatest
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerLattice


/-!
# Iwasawa decomposition by lattice elimination

The scalar assumption expresses discreteness of the valuation. In the
intersection of a lattice with a coordinate flag, choose an element
of least valuation on the last coordinate. These elements form a basis
over the ring of integers by descending column elimination.
-/

noncomputable section
open Finset Matrix

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

/-- Every nonzero scalar is a unit times a uniformizer power. -/
def discrete (O : Subring F) (π : F) : Prop :=
  ∀ x : F, x ≠ 0 → ∃ (k : ℤ) (a : F), x = a * π ^ k ∧ a ∈ O ∧ a⁻¹ ∈ O

theorem clear_denominators {ι : Type*} [Finite ι] (hπ : π ≠ 0) (hO : π ∈ O)
    (hd : discrete O π) (f : ι → F) : ∃ d : ℤ, ∀ i, π ^ d * f i ∈ O := by
  have aux (i : ι) : ∃ k : ℤ, π ^ k * f i ∈ O := by
    by_cases hi : f i = 0
    · exact ⟨0, by simp [hi]⟩
    obtain ⟨k,a,he,ha,_⟩ := hd _ hi
    exact ⟨-k, by rw [he, mul_left_comm, ← zpow_add₀ hπ, neg_add_cancel, zpow_zero, mul_one]; exact ha⟩
  choose k hk using aux
  obtain ⟨d, hd⟩ := Finite.bddAbove_range k
  refine ⟨d, fun i => ?_⟩
  have he := O.mul_mem (zpow_mem hO (sub_nonneg.mpr (hd (Set.mem_range_self i)))) (hk i)
  rwa [← mul_assoc, ← zpow_add₀ hπ, sub_add_cancel] at he

theorem nonnegative_power (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    {k : ℤ} (h : π ^ k ∈ O) : 0 ≤ k := by
  by_contra hneg
  have hc := O.mul_mem (zpow_mem hO (show 0 ≤ -1 - k by omega)) h
  rw [← zpow_add₀ hπ, sub_add_cancel, zpow_neg_one] at hc
  exact hn hc

def flag (O : Subring F) (g : GroupOf n F) (j : Fin n) (x : Fin n → F) : Prop :=
  lattice O g x ∧ ∀ i, j < i → x i = 0

theorem least_column (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    (hd : discrete O π) (g : GroupOf n F) (j : Fin n) :
    ∃ (m : ℤ) (x : Fin n → F), flag O g j x ∧ x j = π ^ m ∧
      ∀ y, flag O g j y → (π ^ m)⁻¹ * y j ∈ O := by
  let P (k : ℤ) := ∃ x, flag O g j x ∧ x j = π ^ k
  have hne : ∃ k, P k := by
    obtain ⟨d, h⟩ := clear_denominators hπ hO hd (fun i => g.inv i j)
    refine ⟨d, Pi.single j (π ^ d), ⟨?_, ?_⟩, by simp⟩
    · intro i
      change (∑ k, g.inv i k * (Pi.single j (π ^ d) : Fin n → F) k) ∈ O
      rw [sum_eq_single_of_mem j (mem_univ j)]
      · rw [Pi.single_eq_same, mul_comm]
        exact h i
      · intro k _ hk
        simp [hk]
    · intro i hi
      simp [hi.ne']
  have hb : ∃ b, ∀ k, P k → b ≤ k := by
    obtain ⟨d,h⟩ := clear_denominators hπ hO hd (fun i => g.val j i)
    refine ⟨-d, ?_⟩
    rintro k ⟨x, hx, he⟩
    have H : π ^ d * (g.val *ᵥ g.inv *ᵥ x) j ∈ O := by
      change π ^ d * (∑ i, g.val j i * (g.inv *ᵥ x) i) ∈ O
      rw [Finset.mul_sum]
      exact O.sum_mem fun i _ => by rw [← mul_assoc]; exact O.mul_mem (h i) (hx.1 i)
    rw [mulVec_mulVec, Units.val_inv, one_mulVec, he, ← zpow_add₀ hπ] at H
    have := nonnegative_power hπ hO hn H
    omega
  obtain ⟨m, ⟨x,hx,he⟩, hm⟩ := Int.exists_least_of_bdd hb hne
  refine ⟨m,x,hx,he,?_⟩
  intro y hy
  by_cases hz : y j = 0
  · simp [hz]
  obtain ⟨k,a,ha,hi,hu⟩ := hd _ hz
  have hane : a ≠ 0 := by intro h; exact hz (by simp [ha, h])
  have hmk : m ≤ k := by
    refine hm k ⟨a⁻¹ • y, ⟨lattice_smul hu hy.1, ?_⟩, ?_⟩
    · intro i hij
      simp [hy.2 i hij]
    · simp [ha, inv_mul_cancel_left₀ hane]
  rw [ha, mul_left_comm, ← zpow_neg, ← zpow_add₀ hπ]
  exact O.mul_mem hi (zpow_mem hO (by omega))

/-- A triangular collection of minimal columns spans integrally. -/
theorem span_columns (hπ : π ≠ 0) (g : GroupOf n F)
    (m : Fin n → ℤ) (A : Mat n F)
    (hA : ∀ j, flag O g j (A.col j)) (he : ∀ j, A j j = π ^ m j)
    (hmin : ∀ j y, flag O g j y → (π ^ m j)⁻¹ * y j ∈ O)
    (y : Fin n → F) (hy : lattice O g y) :
    ∃ x : Fin n → F, (∀ i, x i ∈ O) ∧ A *ᵥ x = y := by
  have aux (d : ℕ) (hd : d ≤ n) (v : Fin n → F) (hv : lattice O g v)
      (hvan : ∀ i : Fin n, d ≤ i.val → v i = 0) :
      ∃ x : Fin n → F, (∀ i, x i ∈ O) ∧ A *ᵥ x = v := by
    induction d generalizing v with
    | zero =>
      refine ⟨0, by simp, ?_⟩
      rw [mulVec_zero]
      exact funext fun i => (hvan i (Nat.zero_le _)).symm
    | succ d ih =>
      let j : Fin n := ⟨d, hd⟩
      let a := (π ^ m j)⁻¹ * v j
      have ha : a ∈ O := hmin j v ⟨hv, fun i hi => hvan i hi⟩
      have hz : ∀ i : Fin n, d ≤ i.val → (v - a • A.col j) i = 0 := by
        intro i hi
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, col_apply]
        by_cases h : i = j
        · subst i
          rw [he, show a = (π ^ m j)⁻¹ * v j from rfl, mul_right_comm, inv_mul_cancel₀ (zpow_ne_zero _ hπ),
            one_mul, sub_self]
        · have hij : j < i := by have : j.val = d := rfl; omega
          rw [hvan i hij, show A i j = 0 from (hA j).2 i hij, mul_zero, sub_self]
      obtain ⟨x,hx,heq⟩ := ih (by omega) (v - a • A.col j)
        (lattice_sub hv (lattice_smul ha (hA j).1)) hz
      refine ⟨x + a • Pi.single j 1, ?_, ?_⟩
      · intro i
        apply O.add_mem (hx i)
        by_cases h : i = j <;> simp [h, ha]
      · rw [mulVec_add, mulVec_smul, mulVec_single_one, heq, sub_add_cancel]
  exact aux n le_rfl y hy fun i hi => by omega

/-- Iwasawa decomposition in all ranks. -/
theorem iwasawa (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    (hd : discrete O π) (g : GroupOf n F) :
    ∃ u : GroupOf n F, unipotent u ∧ ∃ m : Fin n → ℤ, ∃ k ∈ compact O n,
      g = u * torus hπ m * k := by
  choose m x hx he hmin using least_column hπ hO hn hd g
  let A : Mat n F := Matrix.of fun i j => x j i
  have hspan := span_columns hπ g m A hx he hmin
  choose b hb hAb using fun j => hspan (g.val.col j) (lattice_column g j)
  let B : Mat n F := Matrix.of fun i j => b j i
  have hAB : A * B = g.val := Matrix.ext fun i j => congrFun (hAb j) i
  have hinv : (g.inv * A) * B = 1 := by
    rw [Matrix.mul_assoc, hAB, Units.inv_val]
  let k : GroupOf n F := ⟨B, g.inv * A, mul_eq_one_comm.mp hinv, hinv⟩
  have hk : k ∈ compact O n := ⟨fun i j => hb j i, fun i j => (hx j).1 i⟩
  have hgk : (g * k⁻¹).val = A := by
    change g.val * (g.inv * A) = A
    rw [← Matrix.mul_assoc, Units.val_inv, Matrix.one_mul]
  let u := g * k⁻¹ * (torus hπ m)⁻¹
  refine ⟨u, ?_, m, k, hk, ?_⟩
  · have huv (i j : Fin n) : u.val i j = A i j * (π ^ m j)⁻¹ := by
      change ((g * k⁻¹).val * diagonal (fun a => (π ^ m a)⁻¹)) i j = _
      rw [hgk, mul_diagonal]
    constructor
    · intro i
      rw [huv, show A i i = π ^ m i from he i, mul_inv_cancel₀ (zpow_ne_zero _ hπ)]
    · intro i j h
      rw [huv, show A i j = 0 from (hx j).2 i h, zero_mul]
  · simp [u]

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
