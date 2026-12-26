import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankFast

namespace OA09Rank

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma gridOK : (List.range 179).all grid = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma tail_mem : (List.range 179).all (fun i =>
    (more i).all fun j => leftover.contains (i,j)) = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma lookup : selected = (List.range 179).map (fun i => (i, candidates i)) := by
  decide +kernel

lemma tail_complete {a : ℕ} (h : tailOK a = true) : extraOK a = true := by
  refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun j hj => ?_
  have m := List.all_eq_true.mp (List.all_eq_true.mp tail_mem i hi) j hj
  exact List.all_eq_true.mp h (i,j) (List.contains_iff_mem.mp m)

lemma batch_complete {a u : ℕ} (h : batch a u = true) : valid a u = true := by
  rw [batch,lookup,List.map_map] at h
  exact h

lemma board_mem {i : ℕ} (hi : i ∈ I) : board i ∈ net := by
  have e : net.length = 179 := by decide +kernel
  have h : i < net.length := by rw [e]; exact Finset.mem_range.mp hi
  rw [board,List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

lemma sieve {a : ℕ} {g : Pack} (h : quick a g = true)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ nb i) :
    poly2 (col g i) (col g j) = true ∧
      ∀ k ∈ common i j, poly3 (col g i) (col g j) (col g k) = true ∨ clear a i j k = true := by
  have z := List.all_eq_true.mp gridOK i (List.mem_range.mpr (Finset.mem_range.mp hi))
  simp only [grid,Bool.and_eq_true,beq_iff_eq] at z
  obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp z.2 j hj)
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  have done := List.all_eq_true.mp (List.all_eq_true.mp h _ (board_mem hi)) b hb
  simp only [z.1,eq.1,Bool.and_eq_true] at done
  refine ⟨done.1,fun k hk => ?_⟩
  simpa only [Bool.or_eq_true] using (List.all_eq_true.mp done.2 k
    (List.contains_iff_mem.mp (List.all_eq_true.mp eq.2 _ hk)))

end OA09Rank
