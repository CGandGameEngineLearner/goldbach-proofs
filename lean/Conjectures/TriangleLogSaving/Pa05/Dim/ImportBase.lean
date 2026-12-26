import Conjectures.TriangleLogSaving.Pa05.Dim.Data
import Conjectures.TriangleLogSaving.Ou02.Classification

/- SPDX-License-Identifier: Apache-2.0
   Compare the compact indices with the 42 repairs in wcwishson's OU02,
   goldbach-proofs commit 0d54efb11be5ef5f41dd744a71f34ebe766ff08a.
   The row comparison uses the same tape and deletion set. -/
namespace CollisionSpan
open XFour Finset
open scoped Classical

lemma row_eq_ou02 : tapeRow = OU02.r := by
  funext i
  ext x
  simp only [tapeRow, OU02.r, K.given, mem_filter]
  rfl

lemma M_eq_ou02 : M = OU02.M₀ := by
  rw [M, ← tableEq]
  ext U
  simp only [OU02.M₀, OU02.B, row_eq_ou02, mem_union, mem_image, kept,
    OU02.I, OU02.L, K.L, omitRows, mem_sdiff, supplement, OU02.H₀, mem_insert,
    mem_singleton, Finset.ext_iff]

lemma sc_eq_ou02 (m : ℕ → ℝ) (U : Finset ℕ) : sc m U = OU02.lin U m := by
  unfold sc OU02.lin K.lin
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ U <;> simp only [h,ite_true,ite_false]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma fix_eq_ou02 : ∀ k ∈ range 42, fix k = OU02.winner k := by decide +kernel

lemma fix_image : (range 42).image fix = OU02.winners :=
  image_congr fix_eq_ou02

theorem fix_inj : Set.InjOn fix (↑(range 42) : Set ℕ) := by
  apply card_image_iff.mp
  rw [fix_image,card_range]
  exact OU02.census.1

lemma fix_mem_ou02 (k : ℕ) (hk : k ∈ range 42) : fix k ∈ OU02.fixes := by
  apply OU02.admitted
  rw [← fix_image]
  exact mem_image_of_mem fix hk

theorem fix_out (k : ℕ) (hk : k ∈ range 42) : fix k ∉ M := by
  rw [M_eq_ou02]
  exact (mem_filter.mp (fix_mem_ou02 k hk)).2.2.2.1

theorem fix_free (k : ℕ) (hk : k ∈ range 42) :
    ∀ F ∈ (insert (fix k) M).powersetCard 4,
      ¬ ∃ m, pos m ∧ ∀ U ∈ F, sc m U = 0 := by
  rw [M_eq_ou02]
  have freeC : OU02.free (insert (fix k) OU02.M₀) :=
    (mem_filter.mp (fix_mem_ou02 k hk)).2.2.2.2.1
  intro F hF witness
  obtain ⟨m,pm,zero⟩ := witness
  have member : F ∈ OU02.quads (insert (fix k) OU02.M₀) := by
    refine mem_filter.mpr ⟨hF,m,pm,?_⟩
    intro U hu
    rw [← sc_eq_ou02]
    exact zero U hu
  rw [freeC] at member
  exact notMem_empty _ member

end CollisionSpan
