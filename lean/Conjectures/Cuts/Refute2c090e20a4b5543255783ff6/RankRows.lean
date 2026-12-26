import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankStatic

open Finset
namespace OA09Rank

lemma node {i : ℕ} (hi : i ∈ I) :
    ((candidates i).all altOK = true ∧ (List.range 179).all (cover i) = true) ∧ noFour i = true := by
  have h := List.all_eq_true.mp network i (List.mem_range.mpr (mem_range.mp hi))
  simpa only [static,Bool.and_eq_true] using h

lemma slot_mem (a i : ℕ) : slot a i ∈ candidates i ∨ slot a i = (0,[]) := by
  unfold slot
  by_cases h : (a >>> (6*i)) % 64 < (candidates i).length
  · exact .inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  · exact .inr (List.getD_eq_default _ _ (le_of_not_gt h))

lemma slot_ok (a : ℕ) {i : ℕ} (hi : i ∈ I) :
    (chosen a i).Nodup ∧ (row a i).card ≤ 26 ∧ row a i ⊆ D ∧
      key a i = mask (chosen a i) := by
  have h : altOK (slot a i) = true := by
    rcases slot_mem a i with h | h
    · exact List.all_eq_true.mp (node hi).1.1 _ h
    · rw [h]
      decide
  simp only [altOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨h.1.1.1, ?_, ?_, h.2⟩
  · unfold row
    rw [List.toFinset_card_of_nodup (show (chosen a i).Nodup from h.1.1.1)]
    exact h.1.1.2
  · intro x hx
    exact mem_range.mpr (of_decide_eq_true
      (List.all_eq_true.mp h.1.2 x (List.mem_toFinset.mp hx)))

lemma mem_mask (l : List ℕ) (x : ℕ) : (mask l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons y l ih =>
    change ((1 <<< y) ||| mask l).testBit x = true ↔ x ∈ y :: l
    rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
    simp only [Bool.or_eq_true,ih,decide_eq_true_eq,List.mem_cons]
    simp [eq_comm]

lemma bit (a : ℕ) {i : ℕ} (hi : i ∈ I) (x : ℕ) :
    (key a i).testBit x = true ↔ x ∈ row a i := by
  rw [(slot_ok a hi).2.2.2,mem_mask]
  simp [row]

lemma decode_family (k : ℕ) :
    decode (family k) = I.image (row (selector (tableCode k))) := by
  let a := selector (tableCode k)
  have eq (i : ℕ) (hi : i ∈ I) :
      D.filter (fun x => (key a i).testBit x) = row a i := by
    ext x
    rw [mem_filter,bit a hi]
    exact ⟨And.right,fun h => ⟨(slot_ok a hi).2.2.1 h,h⟩⟩
  have e : (family k).toFinset = I.image (key a) := by
    ext x
    simp [family,I,a]
  unfold decode
  rw [e,image_image]
  exact image_congr eq

lemma edge_blocks (a : ℕ) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (h : Edge (row a) i j) : safe (key a i) (key a j) ≠ true := by
  intro e
  simp only [safe,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at e
  rcases e with z | ⟨different,sub⟩
  · obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h.1
    have b := congrArg (fun n : ℕ => n.testBit x) z
    simp only [Nat.testBit_and,(bit a hi x).mpr hx,(bit a hj x).mpr hy,Nat.zero_testBit] at b
    contradiction
  have ne : row a i ≠ row a j := by
    intro q
    apply different
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Bool.eq_iff_iff,bit a hi,bit a hj,q]
  rcases sub with e | e
  · apply (h.2 ne).1
    intro x hx
    have b := (bit a hi x).mpr hx
    rw [← e,Nat.testBit_and,Bool.and_eq_true] at b
    exact (bit a hj x).mp b.2
  · apply (h.2 ne).2
    intro x hx
    have b := (bit a hj x).mpr hx
    rw [← e,Nat.testBit_and,Bool.and_eq_true] at b
    exact (bit a hi x).mp b.1

lemma forward_of {a : ℕ} (ok : extraOK a = true)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (lt : i < j)
    (h : Edge (row a) i j) : j ∈ nb i := by
  have t := List.all_eq_true.mp (node hi).1.2 _ (List.mem_range.mpr (mem_range.mp hj))
  simp only [cover,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at t
  rcases t with ((e|e)|e)|e
  · exact False.elim ((not_le_of_gt lt) e)
  · exact e
  · exact False.elim (edge_blocks a hi hj h (List.all_eq_true.mp
      (List.all_eq_true.mp ok _ (List.mem_range.mpr (mem_range.mp hi))) _ e))
  apply False.elim
  apply edge_blocks a hi hj h
  rcases slot_mem a i with f | f
  · rcases slot_mem a j with g | g
    · exact List.all_eq_true.mp (List.all_eq_true.mp e _ f) _ g
    · simp [key,g,safe]
  · simp [key,f,safe]

lemma pair_mem {i j k : ℕ} (ik : k ∈ nb i) (jk : k ∈ nb j) : k ∈ common i j :=
  List.mem_filter.mpr ⟨jk,List.contains_iff_mem.mpr ik⟩

lemma k4 {i j k l : ℕ} (hi : i ∈ I) (ij : j ∈ nb i) (ik : k ∈ nb i) (il : l ∈ nb i)
    (jk : k ∈ nb j) (jl : l ∈ nb j) (kl : l ∈ nb k) : False := by
  have a := List.all_eq_true.mp (node hi).2 _ ij
  have b := List.all_eq_true.mp a _ (pair_mem ik jk)
  have c := List.all_eq_true.mp b _ (pair_mem il jl)
  simp [kl] at c

lemma peel (S : Finset ℕ) (hn : S.Nonempty) : ∃ i T, S = insert i T ∧ ∀ j ∈ T, i < j := by
  refine ⟨S.min' hn,S.erase (S.min' hn),(insert_erase (min'_mem S hn)).symm,?_⟩
  intro j hj
  exact lt_of_le_of_ne (min'_le S j (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm

lemma bounded {a : ℕ} (ok : extraOK a = true)
    (S : Finset ℕ) (hs : S ⊆ I)
    (adj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Edge (row a) i j) : S.card ≤ 3 := by
  have bind : ∀ i ∈ S, ∀ j ∈ S, i < j → j ∈ nb i :=
    fun i hi j hj lt => forward_of ok (hs hi) (hs hj) lt (adj i hi j hj lt.ne)
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  obtain ⟨i,T,rfl,hi⟩ := peel S h
  rcases T.eq_empty_or_nonempty with rfl | ht
  · simp
  obtain ⟨j,U,rfl,hj⟩ := peel T ht
  have hij := hi j (mem_insert_self ..)
  rcases U.eq_empty_or_nonempty with rfl | hu
  · exact card_le_two.trans (by decide)
  obtain ⟨k,V,rfl,hk⟩ := peel U hu
  have hjk := hj k (mem_insert_self ..)
  rcases V.eq_empty_or_nonempty with rfl | ⟨l,hl⟩
  · exact card_le_three
  have hkl := hk l hl
  have mi : i ∈ insert i (insert j (insert k V)) := by simp
  have mj : j ∈ insert i (insert j (insert k V)) := by simp
  have mk : k ∈ insert i (insert j (insert k V)) := by simp
  have ml : l ∈ insert i (insert j (insert k V)) := by simp [hl]
  exact False.elim (k4 (hs mi) (bind i mi j mj hij) (bind i mi k mk (hij.trans hjk))
    (bind i mi l ml ((hij.trans hjk).trans hkl)) (bind j mj k mk hjk)
    (bind j mj l ml (hjk.trans hkl)) (bind k mk l ml hkl))

end OA09Rank
