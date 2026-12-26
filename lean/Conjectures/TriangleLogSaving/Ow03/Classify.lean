import Conjectures.TriangleLogSaving.Ow03.Lists

namespace OW03
open PairErasure Finset OV01

private def less (a b : Trio) : Bool :=
  decide (65536*a.1 + 192*a.2.1 + a.2.2 ≤ 65536*b.1 + 192*b.2.1 + b.2.2)

private def weave : ℕ → List Trio → List Trio → List Trio
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, a::xs, b::ys =>
    if less a b then a :: weave n xs (b::ys) else b :: weave n (a::xs) ys

private lemma weave_mem (n : ℕ) (as bs : List Trio) (t : Trio) :
    t ∈ weave n as bs ↔ t ∈ as ∨ t ∈ bs := by
  induction n generalizing as bs with
  | zero => simp [weave]
  | succ n ih =>
    cases as with
    | nil => simp [weave]
    | cons a xs =>
      cases bs with
      | nil => simp [weave]
      | cons b ys =>
        rw [weave]
        split <;> simp only [List.mem_cons, ih] <;> tauto

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private lemma merge_lists :
    OV01.tris = weave 4171 low (weave 4171 mid high) := by
  decide +kernel

lemma classify {t : ℕ × ℕ × ℕ} (ht : t ∈ OV01.tris) :
    t ∈ low ∨ t ∈ mid ∨ t ∈ high := by
  rw [merge_lists, weave_mem, weave_mem] at ht
  exact ht

lemma index_tris {i j k : ℕ} :
    (i,j,k) ∈ OV01.tris ↔ i ∈ I ∧ j ∈ I ∧ k ∈ I ∧ i < j ∧ j < k ∧
      edge i j = true ∧ edge i k = true ∧ edge j k = true := by
  have spec (i j : ℕ) : (i,j) ∈ OV01.pairs ↔
      i ∈ I ∧ j ∈ I ∧ i < j ∧ edge i j = true := by
    simp [OV01.pairs,OV01.ahead,I, and_assoc, and_comm, and_left_comm]
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,h,m⟩ := List.mem_flatMap.mp h
    obtain ⟨c,hc,e⟩ := List.mem_map.mp m
    change (a,b,c) = (i,j,k) at e
    cases e
    obtain ⟨hi,hj,ij,ab⟩ := (spec _ _).mp h
    obtain ⟨hk,f⟩ := List.mem_filter.mp hc
    obtain ⟨hk,g⟩ := List.mem_filter.mp hk
    obtain ⟨jk,l⟩ := Bool.and_eq_true_iff.mp g
    exact ⟨hi,hj,mem_range.mpr (List.mem_range.mp hk),ij,of_decide_eq_true jk,ab,f,l⟩
  · rintro ⟨hi,hj,hk,ij,jk,a,b,c⟩
    exact List.mem_flatMap.mpr ⟨(i,j),(spec _ _).mpr ⟨hi,hj,ij,a⟩,
      List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨List.mem_range.mpr (mem_range.mp hk),Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true jk,c⟩⟩,b⟩,rfl⟩⟩

private def third : List ℕ :=
  [177,9,21,18,11,20,0,12,10,2,19,1,3,16,17,22,4,5,7,15,23,24,25]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma extended : OV01.pairs.all (fun a =>
    third.any fun k => decide (k < 181) && edge a.1 k && edge a.2 k) = true := by
  decide +kernel

private lemma reverse {i j : ℕ} (h : edge i j = true) : edge j i = true := by
  unfold edge at *
  rw [Nat.and_comm]
  simp only [Bool.and_eq_true_iff] at *
  exact ⟨⟨h.1.1,h.2⟩,h.1.2⟩

private lemma bigger {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ij : i < j)
    (ed : edge i j = true) :
    ∃ t ∈ OV01.tris, i ∈ ({t.1,t.2.1,t.2.2} : Finset ℕ) ∧
      j ∈ ({t.1,t.2.1,t.2.2} : Finset ℕ) := by
  have pair : (i,j) ∈ OV01.pairs :=
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (mem_range.mp hi),
      List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj),
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true ij,ed⟩⟩,rfl⟩⟩
  obtain ⟨k,_,hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp extended (i,j) pair)
  obtain ⟨h,e⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨u,g⟩ := Bool.and_eq_true_iff.mp h
  have hk : k ∈ I := mem_range.mpr (of_decide_eq_true u)
  have ik : i ≠ k := by
    rintro rfl
    simp [edge] at g
  have jk : j ≠ k := by
    rintro rfl
    simp [edge] at e
  rcases lt_or_gt_of_ne ik with a | a
  · rcases lt_or_gt_of_ne jk with b | b
    · exact ⟨(i,j,k), index_tris.mpr ⟨hi,hj,hk,ij,b,ed,g,e⟩,by simp⟩
    · exact ⟨(i,k,j), index_tris.mpr ⟨hi,hk,hj,a,b,g,ed,reverse e⟩,by simp⟩
  · exact ⟨(k,i,j), index_tris.mpr ⟨hk,hi,hj,a,ij,reverse g,reverse e,ed⟩,by simp⟩

lemma extend {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j) (ed : edge i j = true) :
    ∃ t ∈ OV01.tris, i ∈ ({t.1,t.2.1,t.2.2} : Finset ℕ) ∧
      j ∈ ({t.1,t.2.1,t.2.2} : Finset ℕ) := by
  rcases lt_or_gt_of_ne ij with a | a
  · exact bigger hi hj a ed
  obtain ⟨t,ht,hj',hi'⟩ := bigger hj hi a (reverse ed)
  exact ⟨t,ht,hi',hj'⟩

end OW03
