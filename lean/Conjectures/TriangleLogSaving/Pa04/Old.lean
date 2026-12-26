import Conjectures.TriangleLogSaving.Pa04.OldSupport
import Conjectures.TriangleLogSaving.Pa04.Rank

namespace PA4
open PairErasure Finset OV2
open scoped Classical
noncomputable section

-- These four readings, all outside the possible differences, determine
-- twice the total mass since the first three rows partition the fourth.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma partitionRows :
    row 177 = row 1 ∪ row 6 ∪ row 8 ∧
    row 1 ∩ row 6 = ∅ ∧ (row 1 ∪ row 6) ∩ row 8 = ∅ := by decide +kernel

private lemma reading {S : Finset ℕ} (hs : S ⊆ D) (m : ℕ → ℝ) :
    obs S m = (∑ x ∈ D, m x) - 2 * ∑ x ∈ S, m x := by
  have e (x : ℕ) : (if x ∈ S then -m x else m x) =
      m x - 2 * (if x ∈ S then m x else 0) := by split <;> ring
  simp only [obs,e,sum_sub_distrib,← mul_sum,sum_ite_mem,inter_eq_right.mpr hs]

set_option maxRecDepth 8192 in
private lemma total_reading (m : ℕ → ℝ) :
    obs (row 1) m + obs (row 6) m + obs (row 8) m - obs (row 177) m =
    2 * (∑ x ∈ D, m x) := by
  obtain ⟨hr,h16,h8⟩ := partitionRows
  rw [reading (row_sub 1 (by decide)), reading (row_sub 6 (by decide)),
      reading (row_sub 8 (by decide)), reading (row_sub 177 (by decide)),
      hr, sum_union (disjoint_iff_inter_eq_empty.mpr h8),
      sum_union (disjoint_iff_inter_eq_empty.mpr h16)]
  ring

set_option maxRecDepth 16384 in
theorem equal_mass {x y : ℕ → ℝ} (hx : Pos x) (hy : Pos y) (h : OV2.same M x y) :
    (∑ i ∈ D, x i) = ∑ i ∈ D, y i := by
  have hd : dv x y ∈ space M := Submodule.subset_span ⟨x,y,hx,hy,h,fun _ => rfl⟩
  have sameAt (i : ℕ) (hi : i ∈ I) (ho : i ∉ oldPoints) :
      obs (row i) x = obs (row i) y := by
    have hh := old_zero hd hi ho
    rw [ev,read_dv,sub_eq_zero] at hh
    exact hh
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [← total_reading x,← total_reading y, sameAt 1 (by decide) (by decide +kernel),
      sameAt 6 (by decide) (by decide +kernel), sameAt 8 (by decide) (by decide +kernel),
      sameAt 177 (by decide) (by decide +kernel)]

private def kept : Finset ℕ := oldPoints \ {25,180}

set_option maxRecDepth 16384 in
private lemma keep_count : kept.card = 119 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private lemma steps_ok : good olds oldSteps ∧ oldSteps.length = 119 := by decide +kernel

set_option maxRecDepth 8192 in
private lemma pivots_ok : z 172 25 ≠ 0 ∧ z 172 180 = 0 ∧ z 171 180 ≠ 0 := by decide +kernel

-- The two remaining coordinates are forced successively by checks 172 and 171.
set_option maxRecDepth 16384 in
private lemma old_injective : ∀ d ∈ space M, (∀ i ∈ kept, ev i d = 0) → d = 0 := by
  intro d hd he
  have hz (i : ℕ) (hi : i ∈ I) (ho : i ∉ ({25,180} : Finset ℕ)) : ev i d = 0 := by
    by_cases h : i ∈ oldPoints
    · exact he i (mem_sdiff.mpr ⟨h,ho⟩)
    exact old_zero hd hi h
  have pairRel (a : ℕ) (ha : a ∈ checks) :
      (z a 25 : ℝ) * ev 25 d + (z a 180 : ℝ) * ev 180 d = 0 := by
    have eqn := rel d ha
    have sub : ({25,180} : Finset ℕ) ⊆ I := by decide
    rw [← sum_subset sub (by
      intro q hq hnot
      rw [hz q hq hnot,mul_zero]),sum_pair (by decide : (25 : ℕ) ≠ 180)] at eqn
    exact eqn
  obtain ⟨p1,p2,p3⟩ := pivots_ok
  have he1 := pairRel 172 (by decide)
  rw [p2,Int.cast_zero,zero_mul,add_zero] at he1
  have h25 : ev 25 d = 0 := (mul_eq_zero.mp he1).resolve_left (Int.cast_ne_zero.mpr p1)
  have he2 := pairRel 171 (by decide)
  rw [h25,mul_zero,zero_add] at he2
  have h180 : ev 180 d = 0 := (mul_eq_zero.mp he2).resolve_left (Int.cast_ne_zero.mpr p3)
  apply ext_zero
  intro i hi
  by_cases ho : i ∈ ({25,180} : Finset ℕ)
  · rcases mem_insert.mp ho with rfl | hs
    · exact h25
    · rw [mem_singleton.mp hs]
      exact h180
  exact hz i hi ho

theorem old_dim : Module.finrank ℝ (space M) = 119 := by
  refine le_antisymm ((upper old_injective).trans_eq keep_count) ?_
  have h := lower old_has steps_ok.1
  rw [steps_ok.2] at h
  exact h

end
end PA4
