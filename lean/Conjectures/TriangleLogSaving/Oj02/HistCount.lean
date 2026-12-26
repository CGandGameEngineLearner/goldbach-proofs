import Conjectures.TriangleLogSaving.Oj02.HistDef

namespace OJ.Pack
open Finset Alg

private theorem slots_set : slots.toFinset = L := by decide +kernel
private theorem slots_nodup : slots.Nodup := by decide +kernel

private theorem permit_iff {m i : ℕ} : i ∈ permit m ↔ i ∈ L ∧ keep i m = true := by
  rw [permit,List.mem_filter,← slots_set,List.mem_toFinset]

private theorem hist_rep {n v d : ℕ} (hd : d ∈ hist n v) :
    ∃ l : List ℕ, (∀ j ∈ l, j ∈ L) ∧ l.length = n ∧ (l.map weight).sum = d := by
  induction n generalizing v d with
  | zero =>
    simp only [hist,List.mem_singleton] at hd
    exact ⟨[],by simp,rfl,hd.symm⟩
  | succ n ih =>
    rw [hist,List.mem_flatMap] at hd
    obtain ⟨m,_,hm⟩ := hd
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hm
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨l,hl,hn,he⟩ := ih hu
    refine ⟨i :: l,?_,by rw [List.length_cons,hn],by rw [List.map_cons,List.sum_cons,he]⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact (permit_iff.mp hi).1
    · exact hl _ hj

private theorem flat_count (J : List ℕ) (f : ℕ → List ℕ) (u : ℕ) :
    (J.flatMap f).count u = (J.map fun i => (f i).count u).sum := by
  induction J with
  | nil => simp
  | cons i is ih => rw [List.flatMap_cons,List.count_append,ih,List.map_cons,List.sum_cons]

private theorem count_shift (J : List ℕ) (a b : ℕ) :
    (J.map fun d => a + d).count (a+b) = J.count b := by
  induction J with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,ih]
    simp only [beq_iff_eq, Nat.add_left_cancel_iff]

private theorem count_step (n v m : ℕ) (A : Finset ℕ) (ha : A ⊆ L) (hn : A.card = n+1) :
    ((permit m).flatMap fun i => (hist n v).map (fun d => weight i + d)).count (target A) =
      ∑ i ∈ A, if keep i m then (hist n v).count (target (A.erase i)) else 0 := by
  have nodup : (permit m).Nodup := slots_nodup.filter _
  have sub : (A.filter fun i => keep i m) ⊆ (permit m).toFinset := by
    intro i hi
    obtain ⟨h,hk⟩ := mem_filter.mp hi
    exact List.mem_toFinset.mpr (permit_iff.mpr ⟨ha h,hk⟩)
  rw [flat_count,← List.sum_toFinset _ nodup,← sum_filter]
  let c := fun i => ((hist n v).map fun d => weight i + d).count (target A)
  have eq : ∑ i ∈ (permit m).toFinset, c i = ∑ i ∈ A.filter (fun i => keep i m), c i := by
    symm
    apply sum_subset sub
    intro i hi h
    obtain ⟨hi',hk⟩ := permit_iff.mp (List.mem_toFinset.mp hi)
    apply List.count_eq_zero_of_not_mem
    intro hm
    obtain ⟨d,hd,he⟩ := List.mem_map.mp hm
    obtain ⟨l,hl,hln,rfl⟩ := hist_rep hd
    exact h (mem_filter.mpr ⟨must_use ha hi' hl (by omega) he,hk⟩)
  refine eq.trans (sum_congr rfl ?_)
  intro i hi
  have h : target A = weight i + target (A.erase i) :=
    (add_sum_erase A weight (mem_filter.mp hi).1).symm
  dsimp only [c]
  rw [h,count_shift]

theorem hist_count (n v : ℕ) (A : Finset ℕ) (ha : A ⊆ L) (hn : A.card = n+1) :
    (hist (n+1) v).count (target A) =
      ∑ i ∈ A, (((starting (pivot v)).filter (fun m => fits m v && keep i m)).map
        (fun m => (hist n (v ^^^ m)).count (target (A.erase i)))).sum := by
  rw [hist]
  generalize starting (pivot v) = J
  induction J with
  | nil => simp
  | cons m ms ih =>
    cases hf : fits m v with
    | false => simpa only [List.filter_cons,hf,Bool.false_and,Bool.false_eq_true,ite_false] using ih
    | true =>
      simp only [List.filter_cons,hf,Bool.true_and,ite_true,List.flatMap_cons,List.count_append]
      rw [count_step n _ m A ha hn,ih,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      cases hk : keep i m <;> simp

end OJ.Pack
