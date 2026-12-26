import Conjectures.TriangleLogSaving.Ov01.Rules

namespace OV01
open PairErasure Finset

lemma split2 {F : Finset (Finset ℕ)} (h : F ⊆ M) (c : F.card = 2) :
    ∃ i ∈ I, ∃ j ∈ I, i < j ∧ F = {row i,row j} := by
  obtain ⟨A,B,ne,rfl⟩ := card_eq_two.mp c
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (h (show A ∈ ({A,B} : Finset (Finset ℕ)) by simp))
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (h (show B ∈ ({row i,B} : Finset (Finset ℕ)) by simp))
  have hij : i ≠ j := fun he => ne (congrArg row he)
  rcases lt_or_gt_of_ne hij with ij|ji
  · exact ⟨i,hi,j,hj,ij,rfl⟩
  exact ⟨j,hj,i,hi,ji,pair_comm _ _⟩

lemma split3 {F : Finset (Finset ℕ)} (h : F ⊆ M) (c : F.card = 3) :
    ∃ i ∈ I, ∃ j ∈ I, ∃ k ∈ I, i < j ∧ j < k ∧ F = {row i,row j,row k} := by
  obtain ⟨A,T,ha,rfl,ct⟩ := card_eq_succ.mp c
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (h (mem_insert_self A T))
  obtain ⟨j,hj,k,hk,jk,rfl⟩ := split2 (Subset.trans (subset_insert _ _) h) ct
  have ij : i ≠ j := by
    intro e
    apply ha
    rw [e]
    exact mem_insert_self _ _
  have ik : i ≠ k := by
    intro e
    apply ha
    rw [e]
    exact mem_insert_of_mem (mem_singleton_self _)
  rcases lt_or_gt_of_ne ij with ij|ji
  · exact ⟨i,hi,j,hj,k,hk,ij,jk,rfl⟩
  rcases lt_or_gt_of_ne ik with ik|ki
  · exact ⟨j,hj,i,hi,k,hk,ji,ik,insert_comm _ _ _⟩
  refine ⟨j,hj,k,hk,i,hi,jk,ki,?_⟩
  rw [insert_comm (row i) (row j),pair_comm (row i) (row k)]

private lemma ahead_unique (i : ℕ) : (ahead i).Nodup :=
  List.nodup_range.filter _

private lemma pairs_unique : pairs.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => (ahead_unique i).map (fun _ _ e => congrArg Prod.snd e), ?_⟩
  refine List.nodup_range.imp fun {i j} ne x hx hy => ?_
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨l,_,e⟩ := List.mem_map.mp hy
  exact ne (congrArg Prod.fst e.symm)

private lemma tris_unique : tris.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun p _ => ((ahead_unique p.2).filter _).map
    (fun _ _ e => congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) e), ?_⟩
  refine pairs_unique.imp fun {i j} ne x hx hy => ?_
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨l,_,e⟩ := List.mem_map.mp hy
  exact ne (congrArg (fun t : ℕ × ℕ × ℕ => (t.1,t.2.1)) e.symm)

theorem distinct2 : doublets.Nodup := pairs_unique.filter _

theorem distinct3 : triplets.Nodup := tris_unique.filter _

end OV01
