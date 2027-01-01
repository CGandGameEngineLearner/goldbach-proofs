import Mathlib

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Cube with its original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace EngineV

open scoped Topology


variable {I : Type} [Fintype I] [DecidableEq I]

def cells (T M : ℕ) := (range T).filter fun i => M ∣ i

def grid (I : Type) [Fintype I] (T M : ℕ) := Fintype.piFinset (fun _ : I => cells T M)

omit [DecidableEq I] in
theorem inGrid {T M : ℕ} {z : I → ℕ} : z ∈ grid I T M ↔ ∀ i, z i < T ∧ M ∣ z i := by
  simp [grid, cells, Fintype.mem_piFinset]

theorem card_grid (I : Type) [Fintype I] (T M : ℕ) :
    (grid I T M).card = (cells T M).card ^ Fintype.card I := by
  simp [grid, Fintype.card_piFinset]

variable {T M : ℕ}
def repl (a : I) (z : I → ℕ) (i : ℕ) := Function.update z a i

theorem repl_grid {z : I → ℕ} (hz : z ∈ grid I T M) (a : I) {i : ℕ}
    (hi : i ∈ cells T M) : repl a z i ∈ grid I T M := by
  rw [inGrid] at *
  intro b
  by_cases h : b = a
  · simpa [repl,h,cells,mem_filter] using hi
  simpa [repl,h] using hz b

theorem swap_grid (a : I) (T M : ℕ) (f : (I → ℕ) → ℝ) :
    (∑ z ∈ grid I T M, ∑ i ∈ cells T M, f (repl a z i)) =
      ((cells T M).card : ℝ) * ∑ z ∈ grid I T M, f z := by
  let g := fun x : (I → ℕ) × ℕ => (repl a x.1 x.2, x.1 a)
  have hg : Function.Involutive g := by
    intro x
    simp [g,repl]
  have hi (x : (I → ℕ) × ℕ) (hx : x ∈ grid I T M ×ˢ cells T M) :
      g x ∈ grid I T M ×ˢ cells T M := by
    obtain ⟨u,v⟩ := mem_product.mp hx
    exact mem_product.mpr ⟨repl_grid u a v,by simpa [cells] using (inGrid.mp u a)⟩
  rw [← sum_product', show ((cells T M).card : ℝ) * ∑ z ∈ grid I T M, f z =
     ∑ x ∈ grid I T M ×ˢ cells T M, f x.1 by rw [sum_product];simp [mul_sum]]
  exact sum_bij' (fun x _ => g x) (fun x _ => g x) hi hi (fun x _ => hg x) (fun x _ => hg x)
    (fun _ _ => rfl)

theorem cells_size (T M : ℕ) (hm : 0 < M) (ht : M ≤ T) :
    0 < (cells T M).card ∧ (cells T M).card ≤ T ∧ T ≤ 2*M*(cells T M).card := by
  have h1 : (range (T / M)).image (fun i => M*i) ⊆ cells T M := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hm).trans_le
      (Nat.mul_div_le T M)),dvd_mul_right _ _⟩
  have h2 := card_le_card h1
  rw [card_image_of_injective _ (fun i j e => Nat.eq_of_mul_eq_mul_left hm e), card_range] at h2
  refine ⟨(Nat.div_pos ht hm).trans_le h2, (card_filter_le _ _).trans_eq (card_range _), ?_⟩
  have hh := Nat.mul_le_mul_left M h2
  have hl := Nat.div_add_mod T M
  have hu := Nat.mod_lt T hm
  have hd := Nat.mul_le_mul_left M (Nat.div_pos ht hm)
  rw [mul_assoc]
  omega


theorem swap_two (a b : I) (T M : ℕ) (f : (I → ℕ) → ℝ) :
    (∑ z ∈ grid I T M, ∑ i ∈ cells T M, ∑ j ∈ cells T M, f (repl b (repl a z i) j)) =
       ((cells T M).card : ℝ)^2 * ∑ z ∈ grid I T M, f z := by
  rw [swap_grid a T M (fun y => ∑ j ∈ cells T M, f (repl b y j)),swap_grid,
    sq, mul_assoc]

def Aff {ι : Type} (f : ι → (I → ℕ) → ℤ) (s : ι → I → ℤ) :=
  ∀ (j : ι) (z : I → ℕ) (a : I) (i : ℕ),
    f j (repl a z i) = f j z + s j a * ((i:ℤ)-z a)

omit [Fintype I] in
theorem stab {ι : Type} {f : ι → (I → ℕ) → ℤ} {s : ι → I → ℤ}
    (h : Aff f s) (j : ι) (a b : I) (hab : a ≠ b) (z : I → ℕ) (i k : ℕ) :
    f j (repl b (repl a z i) k) =
     f j z - s j a * z a - s j b * z b + s j a * i + s j b * k := by
  rw [h j,h j,show repl a z i b = z b by simp [repl,hab.symm]]
  ring

def Dir {ι : Type} (P : Finset ι) (s : ι → I → ℤ) :=
 ∀ i ∈ P, ∃ a b : I, a ≠ b ∧ s i a ≠ 0 ∧ s i b ≠ 0 ∧ |s i a| ≤ 20 ∧ |s i b| ≤ 20 ∧
    ∀ j ∈ P, j ≠ i → s j a = 0 ∨ s j b = 0
end EngineV
