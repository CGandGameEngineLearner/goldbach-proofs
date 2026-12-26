import Conjectures.TriangleLogSaving.Pa02.Defs

section
namespace PA2
open PairErasure Finset OV2
open scoped Classical

namespace FiberAux

lemma transfer {u v w : ℕ → ℝ} (uv : same M u v) (uw : same M u w) : same M v w :=
  fun A ha => (uv A ha).symm.trans (uw A ha)

lemma distance {u v : ℕ → ℝ} (hu : Pos u) (hv : Pos v) (uv : same M u v)
    (nuv : ¬eqD u v) : (diff M u v).card = 2 ∨ (diff M u v).card = 3 :=
  OV01.bound hu hv nuv uv (fun _ => mem_filter)

-- At a fixed row there are at most two possible observations. A change
-- for both comparisons with u therefore means agreement between v and w.
private lemma binary {a b c : ℝ} (hb : a^2 = b^2) (hc : a^2 = c^2) :
    b ≠ c ↔ (a ≠ b ∨ a ≠ c) ∧ ¬(a ≠ b ∧ a ≠ c) := by
  constructor
  · intro ne
    constructor
    · by_cases he : a = b
      · exact Or.inr (he.symm ▸ ne)
      · exact Or.inl he
    · rintro ⟨nb,nc⟩
      exact ne (neg_injective (((sq_eq_sq_iff_eq_or_eq_neg.mp hb).resolve_left nb).symm.trans
        ((sq_eq_sq_iff_eq_or_eq_neg.mp hc).resolve_left nc)))
  · rintro ⟨h,hn⟩ rfl
    exact hn ⟨h.elim id id,h.elim id id⟩

lemma diff_xor {u v w : ℕ → ℝ} (uv : same M u v) (uw : same M u w) :
    diff M v w = (diff M u v ∪ diff M u w) \ (diff M u v ∩ diff M u w) := by
  ext A
  by_cases ha : A ∈ M
  · simp only [diff,mem_filter,mem_sdiff,mem_union,mem_inter,ha,true_and]
    exact binary (uv A ha) (uw A ha)
  · simp [diff,ha]

private lemma meet_on {u v : ℕ → ℝ} (hu : Pos u) (hv : Pos v) (uv : same M u v)
    {A B : Finset ℕ} (ha : A ∈ diff M u v) (hb : B ∈ diff M u v) (ne : A ≠ B) :
    meet A B := by
  obtain ⟨ma,na⟩ := mem_filter.mp ha
  obtain ⟨mb,nb⟩ := mem_filter.mp hb
  obtain ⟨sa,ba⟩ := size_bound ma
  obtain ⟨sb,bb⟩ := size_bound mb
  obtain ⟨x,hx,xa,xb,_⟩ := exists_out (A := A) (B := B) (C := ∅) (by rw [card_empty]; omega)
  apply (pair_iff sa sb ne ⟨x,hx,xa,xb⟩).mp
  refine ⟨fun i => u i + v i,fun i hi => add_pos (hu i hi) (hv i hi),?_,?_⟩
  · rw [obs_plus,(sq_eq_sq_iff_eq_or_eq_neg.mp (uv A ma)).resolve_left na,neg_add_cancel]
  · rw [obs_plus,(sq_eq_sq_iff_eq_or_eq_neg.mp (uv B mb)).resolve_left nb,neg_add_cancel]

-- Two varying rows change together in at least one of the three comparisons.
lemma cross {u v w : ℕ → ℝ} (hu : Pos u) (hv : Pos v) (hw : Pos w)
    (uv : same M u v) (uw : same M u w) {A B : Finset ℕ}
    (ha : A ∈ diff M u v) (hb : B ∈ diff M u w) (ne : A ≠ B) : meet A B := by
  by_cases hb' : B ∈ diff M u v
  · exact meet_on hu hv uv ha hb' ne
  by_cases ha' : A ∈ diff M u w
  · exact meet_on hu hw uw ha' hb ne
  apply meet_on hv hw (transfer uv uw) _ _ ne
  · rw [diff_xor uv uw]
    exact mem_sdiff.mpr ⟨mem_union_left _ ha,fun h => ha' (mem_inter.mp h).2⟩
  · rw [diff_xor uv uw]
    exact mem_sdiff.mpr ⟨mem_union_right _ hb,fun h => hb' (mem_inter.mp h).1⟩

lemma pair_family {u v : ℕ → ℝ} (hu : Pos u) (hv : Pos v) (uv : same M u v)
    (nuv : ¬eqD u v) {A B : Finset ℕ} (ne : A ≠ B) (hd : diff M u v = {A,B}) :
    A ∈ family ∧ B ∈ family := by
  have ha : A ∈ diff M u v := by rw [hd]; simp
  have hb : B ∈ diff M u v := by rw [hd]; simp
  have h := (old_iff (mem_filter.mp ha).1 (mem_filter.mp hb).1 ne).mp
    ⟨u,v,hu,hv,nuv,uv,hd⟩
  exact ⟨h.1,h.2.1⟩

private lemma family_in_set {u v : ℕ → ℝ} (hu : Pos u) (hv : Pos v) (uv : same M u v)
    (nuv : ¬eqD u v) {S : Finset (Finset ℕ)} (hs : diff M u v ⊆ S)
    (h : (diff M u v).card = 2) :
    ∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧ A ∈ family ∧ B ∈ family := by
  obtain ⟨A,B,ne,hd⟩ := card_eq_two.mp h
  rw [hd] at hs
  exact ⟨A,hs (mem_insert_self _ _),B,hs (mem_insert_of_mem (mem_singleton_self _)),
    ne,pair_family hu hv uv nuv ne hd⟩

private lemma pair_of_card {S : Finset (Finset ℕ)} {A B : Finset ℕ} (ha : A ∈ S)
    (hb : B ∈ S) (ne : A ≠ B) (h : S.card = 2) : S = {A,B} := by
  symm
  exact eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    (by rw [h,card_pair ne])

end FiberAux
open FiberAux

-- Each varying row contributes two to the sum of the three distances.
-- A distance-two comparison supplies two family rows in their clique.
-- Excluding a fourth row then forces all three distances to be two.
set_option maxHeartbeats 1500000 in
theorem triangle
    (no4 : ∀ {A B C E : Finset ℕ}, A ∈ family → B ∈ family → C ∈ M → E ∈ M →
      meet A B → meet A C → meet A E → meet B C → meet B E → meet C E → False)
    {u v w : ℕ → ℝ} (hu : Pos u) (hv : Pos v) (hw : Pos w)
    (uv : same M u v) (uw : same M u w)
    (nuv : ¬eqD u v) (nuw : ¬eqD u w) (nvw : ¬eqD v w) :
    ∃ A B C : Finset ℕ, A ∈ M ∧ B ∈ M ∧ C ∈ M ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      diff M u v = {A,B} ∧ diff M u w = {C,B} ∧ diff M v w = {A,C} := by
  let P := diff M u v
  let Q := diff M u w
  let R := diff M v w
  have vw := transfer uv uw
  have hp : P.card = 2 ∨ P.card = 3 := distance hu hv uv nuv
  have hq : Q.card = 2 ∨ Q.card = 3 := distance hu hw uw nuw
  have hr : R.card = 2 ∨ R.card = 3 := distance hv hw vw nvw
  have he : R = (P ∪ Q) \ (P ∩ Q) := diff_xor uv uw
  have hs : R.card + (P ∩ Q).card = (P ∪ Q).card := by
    rw [he]
    exact card_sdiff_add_card_eq_card (inter_subset_left.trans subset_union_left)
  have hsum := card_union_add_card_inter P Q
  have hpair : ∃ A ∈ P ∪ Q, ∃ B ∈ P ∪ Q, A ≠ B ∧ A ∈ family ∧ B ∈ family := by
    have h : P.card = 2 ∨ Q.card = 2 ∨ R.card = 2 := by omega
    rcases h with h | h | h
    · exact family_in_set hu hv uv nuv subset_union_left h
    · exact family_in_set hu hw uw nuw subset_union_right h
    · have hsub : R ⊆ P ∪ Q := by rw [he]; exact sdiff_subset
      exact family_in_set hv hw vw nvw hsub h
  have small : (P ∪ Q).card ≤ 3 := by
    have ins : P ∪ Q ⊆ M := union_subset (filter_subset _ _) (filter_subset _ _)
    have cl {A B : Finset ℕ} (ha : A ∈ P ∪ Q) (hb : B ∈ P ∪ Q) (ne : A ≠ B) :
        meet A B := by
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact cross hu hv hv uv uv ha hb ne
      · exact cross hu hv hw uv uw ha hb ne
      · exact cross hu hw hv uw uv ha hb ne
      · exact cross hu hw hw uw uw ha hb ne
    by_contra! large
    obtain ⟨A,ha,B,hb,ne,fa,fb⟩ := hpair
    obtain ⟨C,hc,nc⟩ := exists_mem_notMem_of_card_lt_card
      (show ({A,B} : Finset (Finset ℕ)).card < (P ∪ Q).card by rw [card_pair ne]; omega)
    obtain ⟨E,hm,nm⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert C ({A,B} : Finset (Finset ℕ))).card < (P ∪ Q).card by
        rw [card_insert_of_notMem nc,card_pair ne]; omega)
    simp only [mem_insert,mem_singleton,not_or] at nc nm
    exact no4 fa fb (ins hc) (ins hm) (cl ha hb ne) (cl ha hc (Ne.symm nc.1))
      (cl ha hm (Ne.symm nm.2.1)) (cl hb hc (Ne.symm nc.2))
      (cl hb hm (Ne.symm nm.2.2)) (cl hc hm (Ne.symm nm.1))
  have sizes : P.card = 2 ∧ Q.card = 2 ∧ R.card = 2 := by omega
  have ha0 := card_sdiff_add_card P Q
  have hc0 := card_sdiff_add_card Q P
  rw [union_comm Q P] at hc0
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < (P \ Q).card by omega)
  obtain ⟨B,hb⟩ := card_pos.mp (show 0 < (P ∩ Q).card by omega)
  obtain ⟨C,hc⟩ := card_pos.mp (show 0 < (Q \ P).card by omega)
  obtain ⟨ap,aq⟩ := mem_sdiff.mp ha
  obtain ⟨bp,bq⟩ := mem_inter.mp hb
  obtain ⟨cq,cp⟩ := mem_sdiff.mp hc
  have ab : A ≠ B := fun h => aq (h.symm ▸ bq)
  have ac : A ≠ C := fun h => aq (h.symm ▸ cq)
  have bc : B ≠ C := fun h => cp (h ▸ bp)
  have ar : A ∈ R := by
    rw [he]
    exact mem_sdiff.mpr ⟨mem_union_left _ ap,fun h => aq (mem_inter.mp h).2⟩
  have cr : C ∈ R := by
    rw [he]
    exact mem_sdiff.mpr ⟨mem_union_right _ cq,fun h => cp (mem_inter.mp h).1⟩
  exact ⟨A,B,C,(mem_filter.mp ap).1,(mem_filter.mp bp).1,(mem_filter.mp cq).1,ab,ac,bc,
    pair_of_card ap bp ab sizes.1,pair_of_card cq bq bc.symm sizes.2.1,
    pair_of_card ar cr ac sizes.2.2⟩

end PA2
end

section
namespace PA2
open Finset PairErasure OV2

-- Common neighbours range over all old rows, not only the family.
private def common (p : ℕ × ℕ) : Finset ℕ :=
  I.filter fun i => crosses (code p.1) (code i) && crosses (code p.2) (code i)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
private theorem independent :
    ∀ p ∈ edges, ∀ i ∈ common p, ∀ j ∈ common p, crosses (code i) (code j) = false := by
  decide +kernel

private lemma cross_rows {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (h : meet (row i) (row j)) : crosses (code i) (code j) = true := by
  rw [← (sizeMasks.1 _ hi).2,← (sizeMasks.1 _ hj).2,crosses_iff]
  exact h

private lemma common_mem {i j k : ℕ} (hi : i ∈ fam) (hj : j ∈ fam) (hk : k ∈ I)
    (a : meet (row i) (row k)) (b : meet (row j) (row k)) : k ∈ common (i,j) :=
  mem_filter.mpr ⟨hk,Bool.and_eq_true_iff.mpr
    ⟨cross_rows (fam_sub hi) hk a,cross_rows (fam_sub hj) hk b⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem no4 {A B C E : Finset ℕ} (ha : A ∈ family) (hb : B ∈ family)
    (hc : C ∈ M) (he : E ∈ M) (ab : meet A B) (ac : meet A C) (ae : meet A E)
    (bc : meet B C) (be : meet B E) (ce : meet C E) : False := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  obtain ⟨l,hl,rfl⟩ := mem_image.mp he
  have hne : i ≠ j := by
    rintro rfl
    obtain ⟨x,hx⟩ := ab.2.1
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hx).1
  have hkl : crosses (code k) (code l) = false := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact independent (i,j) ((edge_iff (i := i) (j := j)).mpr ⟨hi,hj,h,ab⟩)
        k (common_mem hi hj hk ac bc) l (common_mem hi hj hl ae be)
    · exact independent (j,i) ((edge_iff (i := j) (j := i)).mpr ⟨hj,hi,h,meets_comm ab⟩)
        k (common_mem hj hi hk bc ac) l (common_mem hj hi hl be ae)
  exact Bool.noConfusion ((cross_rows hk hl ce).symm.trans hkl)

end PA2
end
namespace PA2
open PairErasure Finset OV2
open scoped Classical

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma charged {A B : Finset ℕ} {u v : ℕ → ℝ} {a : ℕ}
    (ha : A ∈ M) (hb : B ∈ M) (ne : A ≠ B)
    (hu : Pos u) (hv : Pos v) (uv : same M u v) (nu : ¬eqD u v)
    (d : diff M u v = {A,B}) (hk : a ∈ range 42)
    (hc : (obs (OU02.winner a) u)^2 = (obs (OU02.winner a) v)^2) :
    A ∈ family ∧ B ∈ family ∧ meet A B ∧
    (meet A (OU02.winner a) ∧ meet B (OU02.winner a)) ∧
    obs (OU02.winner a) u ≠ obs (OU02.winner a) v := by
  have e : {A,B} ∈ oldflip := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,card_pair ne⟩,u,v,hu,hv,nu,uv,d⟩
    exact insert_subset ha (singleton_subset_iff.mpr hb)
  obtain ⟨fa,fb,ab⟩ := (flip_pair ha hb ne).mp e
  let C := OU02.winner a
  have hf : C ∈ OU02.fixes := by
    rw [fix_list]
    exact mem_image_of_mem _ hk
  have hm : C ∈ missed {A,B} := by
    refine mem_filter.mpr ⟨hf,u,v,hu,hv,nu,?_,d⟩
    intro U hU
    rcases mem_insert.mp hU with rfl | hU
    · exact hc
    · exact uv U hU
  refine ⟨fa,fb,ab,(repaired fa fb ne ab hk).mp hm,?_⟩
  intro ho
  have hd : OU02.double (insert C OU02.M₀) := (mem_filter.mp hf).2.2.2.2.2
  rw [OU02.original] at hd
  have hs : ({A,B} : Finset (Finset ℕ)) ⊆ insert C M :=
    (insert_subset ha (singleton_subset_iff.mpr hb)).trans (subset_insert C M)
  have full : Full (insert C M \ {A,B}) :=
    hd _ (mem_powersetCard.mpr ⟨hs,card_pair ne⟩)
  apply nu
  have zero := full (fun x => u x - v x) (by
    intro U hU
    rw [obs_minus,sub_eq_zero]
    obtain ⟨hm',hn⟩ := mem_sdiff.mp hU
    rcases mem_insert.mp hm' with rfl | hh
    · exact ho
    · by_contra h
      exact hn (d ▸ (show U ∈ diff M u v from mem_filter.mpr ⟨hh,h⟩)))
  exact fun x hx => sub_eq_zero.mp (zero x hx)
end PA2
