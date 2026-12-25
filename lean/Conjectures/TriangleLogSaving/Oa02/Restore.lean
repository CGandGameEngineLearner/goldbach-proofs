import Conjectures.TriangleLogSaving.Oa02.Decode

open Finset
namespace WOa02

def vecGet (v : List ℤ) (i : ℕ) : ℤ := v.getD i 0
lemma list_sum_eq_finset_range (v : List ℤ) (hlen : v.length = 179) :
    (∑ i ∈ I, vecGet v i) = v.sum := by
  have h : ∀ (l : List ℤ), (∑ i ∈ range l.length, l.getD i 0) = l.sum := by
    intro l; induction l with
    | nil => simp
    | cons a rest ih =>
      rw [List.length_cons, List.sum_cons, sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]
  unfold I vecGet
  rw [← hlen, h v]


def co (v : List ℤ) (x : ℕ) : ℤ := v.sum - 2 * ((col0 x).map (vecGet v)).sum

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 32768 in
lemma restoreCert : ∀ j ∈ range 3,
    let v := restoreMasks.getD j []
    v.length = 179 ∧ restoreFactors.getD j 0 ≠ 0 ∧
    vecGet v 94 = vecGet v 95 ∧ vecGet v 138 = vecGet v 140 ∧ vecGet v 175 = vecGet v 176 ∧
    ∀ x ∈ D, co v x = restoreFactors.getD j 0 * atU (r0 (restoredRows.getD j 0)) x := by decide +kernel

set_option maxHeartbeats 80000000 in
lemma colNodup : ∀ x ∈ D, (col0 x).Nodup := by decide +kernel

lemma dual (v : List ℤ) (hv : v.length = 179) (w : ℕ → ℝ) :
    (∑ i ∈ I, (vecGet v i : ℝ) * lin (r0 i) w) = ∑ x ∈ D, (co v x : ℝ) * w x := by
  simp_rw [lin_eval, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have h : (∑ i ∈ I, vecGet v i * atU (r0 i) x) = co v x := by
    unfold co
    rw [← list_sum_eq_finset_range v hv, ← List.sum_toFinset _ (colNodup x hx),
        ← index0_ok x hx, sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_; unfold atU; split <;> ring
  rw [← h, Int.cast_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_; rw [Int.cast_mul, mul_assoc]

def sumsZero (w : ℕ → ℝ) : Prop :=
  lin (r0 94) w + lin (r0 95) w = 0 ∧ lin (r0 138) w + lin (r0 140) w = 0 ∧
  lin (r0 175) w + lin (r0 176) w = 0

set_option maxHeartbeats 4000000 in
lemma recover (w : ℕ → ℝ) (hfix : ∀ i ∈ Ifix, lin (r0 i) w = 0) (hs : sumsZero w) :
    ∀ x ∈ D, w x = 0 := by
  obtain ⟨s1,s2,s3⟩ := hs
  have hrest (j : ℕ) (hj : j ∈ range 3) : lin (r0 (restoredRows.getD j 0)) w = 0 := by
    obtain ⟨hlen,hfac,e1,e2,e3,hco⟩ := restoreCert j hj
    let v := restoreMasks.getD j []
    have hz : (∑ i ∈ I, (vecGet v i : ℝ) * lin (r0 i) w) = 0 := by
      have hpart : I = Ifix ∪ ({94, 95} ∪ ({138, 140} ∪ {175, 176})) := by decide +kernel
      have hd1 : Disjoint Ifix ({94, 95} ∪ ({138, 140} ∪ {175, 176})) := by decide +kernel
      have hd2 : Disjoint ({94, 95} : Finset ℕ) ({138, 140} ∪ {175, 176}) := by decide +kernel
      have hd3 : Disjoint ({138, 140} : Finset ℕ) {175, 176} := by decide +kernel
      rw [hpart, sum_union hd1, sum_union hd2, sum_union hd3, sum_eq_zero (s := Ifix)
        (fun i hi => by rw [hfix i hi, mul_zero]), sum_pair (by decide), sum_pair (by decide), sum_pair (by decide)]
      unfold v
      rw [e1,e2,e3, ← mul_add, ← mul_add, ← mul_add, s1,s2,s3]; simp
    rw [dual v hlen] at hz
    have hm : (restoreFactors.getD j 0 : ℝ) * lin (r0 (restoredRows.getD j 0)) w = 0 := by
      rw [lin_eval, mul_sum, ← hz]
      refine sum_congr rfl fun x hx => ?_
      unfold v; rw [hco x hx, Int.cast_mul, mul_assoc]
    exact (mul_eq_zero.mp hm).resolve_left (by exact_mod_cast hfac)
  have ha : lin (r0 94) w = 0 := hrest 0 (by decide)
  have hb : lin (r0 138) w = 0 := hrest 1 (by decide)
  have hc : lin (r0 175) w = 0 := hrest 2 (by decide)
  rw [ha,zero_add] at s1; rw [hb,zero_add] at s2; rw [hc,zero_add] at s3
  apply KAO.linearOK w
  intro i hi
  change lin (r0 i) w = 0
  by_cases hm : i ∈ modRows
  · simp only [modRows, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact s1
    · exact hb
    · exact s2
    · exact hc
    · exact s3
  · exact hfix i (mem_sdiff.mpr ⟨hi,hm⟩)

end WOa02
