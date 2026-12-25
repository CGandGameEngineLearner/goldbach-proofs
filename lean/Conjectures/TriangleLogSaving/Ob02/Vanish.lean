import Conjectures.TriangleLogSaving.Ob02.ProofTree
import Conjectures.TriangleLogSaving.Ob02.Annihilate
namespace OBTwo
open Finset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma totalRel (z : ZV) (hz : relation z) (w : ℕ → ℝ) :
    ∑ i ∈ J, (z i : ℝ) * lin (U i) w = 0 := by
  unfold lin
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro x hx
  have e : (∑ i ∈ J, if x ∈ U i then - (z i : ℝ) else (z i : ℝ)) = 0 := by
    have h := hz ⟨x,mem_range.mp hx⟩
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    exact h'
  rw [← zero_mul (w x),← e, sum_mul]
  apply sum_congr rfl
  intro i _
  split <;> ring
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma relDiff (z : ZV) (hz : relation z) (w v : ℕ → ℝ) :
    orth (support w v) (diff w v) z := by
  rw [orth,support,sum_filter]
  apply Eq.trans _ (show (∑ i ∈ J, (z i : ℝ) * lin (U i) w) -
      (∑ i ∈ J, (z i : ℝ) * lin (U i) v) = 0 by rw [totalRel z hz,totalRel z hz,sub_zero])
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←mul_sub]
  change (if diff w v i ≠ 0 then _ else _) = (z i : ℝ) * diff w v i
  split
  · rfl
  next e => rw [not_ne_iff.mp e,mul_zero]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma vanish (chk : ∀ i : Fin 177, pass i.val)
    {w v : ℕ → ℝ} (pw : pos w) (pv : pos v)
    (a : ∀ i ∈ J, (lin (U i) w)^2 = (lin (U i) v)^2) :
    ∀ i ∈ I, lin (R i) w = lin (R i) v := by
  have g := geometry pw pv a
  have z := relDiff za rela w v
  intro x hx
  by_contra bad
  have hx' : x ∈ support w v := by
    have sm : x < 175 := mem_range.mp hx
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega : x < 177),?_⟩
    rw [diff,oldU hx]
    exact sub_ne_zero.mpr bad
  have ht : (support w v).Nonempty := ⟨x,hx'⟩
  let i := (support w v).min' ht
  have hi : i ∈ support w v := min'_mem _ ht
  obtain ⟨ji,dn⟩ := mem_filter.mp hi
  have ok : pass i := chk ⟨i,mem_range.mp ji⟩
  apply pivot z i hi ok.1 dn
  refine eliminateAll _ _ _ ok.2 _ _ (inheritLink g i) (upper g ht)
    (fun _ h => (mem_filter.mp (mem_of_mem_erase h)).2) ?_
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  apply nextOrth z _ i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact relDiff _ relb _ _
  · exact relDiff _ relc _ _
  · exact relDiff _ reld _ _
end OBTwo
