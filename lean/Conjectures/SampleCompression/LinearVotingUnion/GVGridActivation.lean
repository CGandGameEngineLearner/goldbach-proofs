import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion.GVGridCell

namespace GV.Grid

open Finset
open scoped Classical

variable {I A : Type} [Fintype I] [TopologicalSpace A]

/-- A continuous choice of a sparse collection of representatives.
Every point has a fully activated representative within distance one fourth. -/
lemma activation (M : ℕ) (t : A → I → ℝ)
    (ht : ∀ i, Continuous fun a => t a i)
    (hinj : ∀ a, Function.Injective (t a))
    (hlo : ∀ a i, 0 ≤ t a i)
    (hhi : ∀ a i, t a i ≤ M) :
    ∃ G : A → I → ℝ, Continuous G ∧
      (∀ a i, G a i ∈ Set.Icc 0 1) ∧
      (∀ a, (univ.filter fun i => 0 < G a i).card ≤ 2 * (8 * M + 1)) ∧
      ∀ a i, ∃ j, G a j = 1 ∧ |t a i - t a j| ≤ 1 / 4 := by
  let Z := range (8 * M + 1)
  let G (a : A) (i : I) := min 1 (∑ n ∈ Z, cell (t a) ((n : ℝ) / 8) i)
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    apply Continuous.min continuous_const
    apply continuous_finsetSum
    intro n _
    exact continuous_cell t ht hinj _ i
  · intro a i
    exact ⟨le_min zero_le_one (sum_nonneg fun _ _ => cell_nonneg _ _ _), min_le_left _ _⟩
  · intro a
    let W (n : ℕ) := univ.filter fun i => 0 < cell (t a) ((n : ℝ) / 8) i
    have hsub : (univ.filter fun i => 0 < G a i) ⊆ Z.biUnion W := by
      intro i hi
      obtain ⟨_, hi⟩ := mem_filter.mp hi
      have hsum : (∑ _n ∈ Z, (0 : ℝ)) < ∑ n ∈ Z, cell (t a) ((n : ℝ) / 8) i := by
        rw [sum_const_zero]
        exact lt_of_lt_of_le hi (min_le_right _ _)
      obtain ⟨n, hn, hp⟩ := exists_lt_of_sum_lt hsum
      exact mem_biUnion.mpr ⟨n, hn, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
    calc
      _ ≤ (Z.biUnion W).card := card_le_card hsub
      _ ≤ ∑ n ∈ Z, (W n).card := card_biUnion_le
      _ ≤ ∑ _n ∈ Z, 2 := sum_le_sum fun _ _ => cell_card _ _
      _ = 2 * (8 * M + 1) := by simp [Z, mul_comm]
  · intro a i
    let n := ⌊8 * t a i⌋₊
    have hfloor : (n : ℝ) ≤ 8 * t a i := Nat.floor_le (mul_nonneg (by norm_num) (hlo a i))
    have hn : n ∈ Z := by
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      have hbound : (n : ℝ) ≤ 8 * (M : ℝ) := by linarith [hhi a i]
      exact_mod_cast hbound
    let z := (n : ℝ) / 8
    have hdist : |z - t a i| ≤ 1 / 8 := by
      have hstep : 8 * t a i < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      unfold z
      apply abs_le.mpr
      constructor <;> linarith
    obtain ⟨j, _, hj⟩ := exists_min_image univ (fun j => |z - t a j|) ⟨i, mem_univ _⟩
    refine ⟨j, ?_, ?_⟩
    · apply min_eq_left
      have hval := cell_one (hinj a) z j (fun q => hj q (mem_univ q))
      rw [← hval]
      exact single_le_sum (f := fun n : ℕ => cell (t a) ((n : ℝ) / 8) j)
        (fun _ _ => cell_nonneg _ _ _) hn
    · have hji : |z - t a j| ≤ |z - t a i| := hj i (mem_univ _)
      have htri := abs_sub_le (t a i) z (t a j)
      rw [abs_sub_comm (t a i) z] at htri
      linarith

end GV.Grid
