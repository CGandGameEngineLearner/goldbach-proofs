import Conjectures.TriangleLogSaving.WeightedRowLoss

/-!
The reserve argument below adapts the clear_triple and independent lemmas
in WeightedRowLoss by carl-joseph-lee, on the JR06 design of alkaid910.
This version keeps a second fresh row among the rows on which the
perturbation vanishes. Thus two clean pivots cannot use the same blank
point as their other entry.
-/

open Finset BalancedCuts
open scoped Classical

namespace TapeRigidity.OG2

variable {H : Family} {L U V : Block} {i j t : ℕ}

private lemma clearBoth (budget : L.card ≤ 27)
    (retained : ∀ i ∈ rows, i ∉ L → row i ∈ H) {J : Block} (jk : J ⊆ kids) (cap : ReserveOK J)
    (new : Fresh L U) (other : Fresh L V) :
    ∃ F : Family, F ⊆ H ∧ F.card = 3 ∧ U ∉ F ∧ V ∉ F ∧ Disjoint F (reserve J) ∧
      (∀ T ∈ F, T ≠ ∅ ∧ T ≠ pts) ∧ ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Cross pts S T := by
  obtain ⟨x,xd,ex,ok⟩ := safePoint budget cap
  obtain ⟨hp,hq,hr,pq,pr,qr,a,b,c⟩ := indices x xd
  obtain ⟨i,hi,xi⟩ := child_at hp a (ex _ hp)
  obtain ⟨j,hj,xj⟩ := child_at hq b (ex _ hq)
  obtain ⟨k,hk,xk⟩ := child_at hr c (ex _ hr)
  obtain ⟨ic,io⟩ := unchild hi
  obtain ⟨jc,jo⟩ := unchild hj
  obtain ⟨kc,ko⟩ := unchild hk
  have ab := cross_child ic jc (fun e => pq (io.symm.trans (e.trans jo))) xi xj
  have ac := cross_child ic kc (fun e => pr (io.symm.trans (e.trans ko))) xi xk
  have bc := cross_child jc kc (fun e => qr (jo.symm.trans (e.trans ko))) xj xk
  let F : Family := {row i,row j,row k}
  have exrow : ∀ S ∈ F, ∃ v ∈ kids, x ∈ row v ∧ S = row v := by
    intro S hs
    simp only [F,mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · exact ⟨i,ic,xi,rfl⟩
    · exact ⟨j,jc,xj,rfl⟩
    · exact ⟨k,kc,xk,rfl⟩
  refine ⟨F,?_,?_,?_,?_,?_,?_,?_⟩
  · intro S hs
    obtain ⟨v,hv,xv,rfl⟩ := exrow S hs
    exact retained _ (kids_rows hv) (fun h => ok _ hv xv (mem_union_left _ h))
  · simp [F,cross_ne ab,cross_ne ac,cross_ne bc]
  · intro t
    obtain ⟨v,hv,xv,e⟩ := exrow U t
    exact new _ (kids_rows hv) (fun h => ok _ hv xv (mem_union_left _ h)) e.symm
  · intro t
    obtain ⟨v,hv,xv,e⟩ := exrow V t
    exact other _ (kids_rows hv) (fun h => ok _ hv xv (mem_union_left _ h)) e.symm
  · apply disjoint_left.mpr
    intro S hs sub
    obtain ⟨v,hv,xv,rfl⟩ := exrow S hs
    rcases mem_union.mp sub with pp|jj
    · obtain ⟨p,hp',e⟩ := mem_image.mp pp
      have l := (sizes.1 p hp').1
      rw [e] at l
      have := (sizes.2.1 v hv).2
      omega
    · obtain ⟨t,ht,e⟩ := mem_image.mp jj
      exact ok _ (jk ht) (e.symm ▸ xv) (mem_union_right _ ht)
  · intro S hs
    obtain ⟨v,hv,xv,rfl⟩ := exrow S hs
    refine ⟨nonempty_iff_ne_empty.mp ⟨x,xv⟩,fun e => ?_⟩
    have := (sizes.2.1 v hv).2
    rw [e,pcard] at this
    omega
  · simp [F,ab,ac,bc,reverse_cross ab,reverse_cross ac,reverse_cross bc]

private lemma separateBoth (g : Live H L) (mem : U ∈ H) (new : Fresh L U)
    (hv : V ∈ H) (nv : Fresh L V) (ne : V ≠ U)
    {J : Block} (jk : J ⊆ kids) (cap : ReserveOK J) :
    ∃ d : Signal, (∀ p ∈ par, ∑ x ∈ row p, d x = 0) ∧
      (∀ i ∈ J, i ∉ L → ∑ x ∈ row i, d x = 0) ∧ (∑ x ∈ V, d x) = 0 ∧ ∑ x ∈ U, d x ≠ 0 := by
  obtain ⟨F,sub,nf,out,vo,dis,proper,cross⟩ := clearBoth g.budget g.retained jk cap new nv
  let skip := insert V (insert U (F ∪ reserve J))
  have k : skip.card < H.card := by
    have := (card_image_le (s := J) (f := row)).trans cap.1
    have := (card_image_le (s := par) (f := row)).trans npar.le
    have r : (reserve J).card ≤ 41 := by
      unfold reserve
      have := card_union_le (par.image row) (J.image row)
      omega
    have := card_union_le F (reserve J)
    have t := card_insert_le U (F ∪ reserve J)
    have s := card_insert_le V (insert U (F ∪ reserve J))
    rw [g.count]
    unfold skip
    omega
  obtain ⟨E,e,o⟩ := outside_card k
  simp only [skip,mem_insert,mem_union,not_or] at o
  have sub' : F ⊆ H.erase E :=
    fun S hS => mem_erase.mpr ⟨fun he => o.2.2.1 (he ▸ hS),sub hS⟩
  have size : H.card ≤ pts.card + 4 := by rw [g.count,pcard]
  have pos : 3 ≤ pts.card := by rw [pcard];decide
  have f := ((criterion (card_pos.mp (by omega)) g.dom size).mp
    (g.recov.strict pos)).2 E e F (mem_powerset.mpr sub') nf.le proper
      (fun _ hi _ hj n => Or.inl (cross _ hi _ hj n))
  let M := H.erase E \ F
  have hu : U ∈ M := mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm o.2.1,mem⟩,out⟩
  have short : (M.erase U).card < pts.card := by
    have t := card_sdiff_add_card_eq_card sub'
    rw [card_erase_of_mem e,g.count,nf] at t
    rw [card_erase_of_mem hu,pcard]
    change M.card + 3 = 174 at t
    omega
  obtain ⟨d,⟨i,hi,di⟩,zero⟩ := null_read short
  have forces {S} (a : S ∈ H) (b : S ∈ reserve J) (ne : S ≠ U) :
      read pts S d = 0 := by
    apply zero
    exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨fun u => o.2.2.2 (u ▸ b),a⟩,disjoint_right.mp dis b⟩⟩
  have pa (p : ℕ) (hp : p ∈ par) : read pts (row p) d = 0 :=
    forces (g.parent p hp) (mem_union_left _ (mem_image_of_mem row hp))
      (new _ (par_rows hp) (g.kept p hp))
  have z := from_reads pa
  have test {S} (a : S ∈ H) : read pts S d = 0 ↔ ∑ x ∈ S, d x = 0 := by
    rw [zero_iff,inter_eq_right.mpr (mem_powerset.mp (g.dom a)),z]
    norm_num
  refine ⟨d,fun p hp => (test (g.parent _ hp)).mp (pa _ hp),?_,?_,?_⟩
  · intro j hj jn
    have a := g.retained j (kids_rows (jk hj)) jn
    exact (test a).mp (forces a (mem_union_right _ (mem_image_of_mem row hj))
      (new _ (kids_rows (jk hj)) jn))
  · apply (test hv).mp
    exact zero V (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨Ne.symm o.1,hv⟩,vo⟩⟩)
  · intro bad
    apply di
    apply f d _ i hi
    intro S hS
    by_cases h : S = U
    · rw [h]
      exact (test mem).mpr bad
    · exact zero S (mem_erase.mpr ⟨h,hS⟩)


/-- Only an actual new two-point set can charge an overlap. -/
noncomputable def active (H : Family) (L : Block) (t : ℕ) : Block :=
  (charged L t).filter fun i => {pivot i,t} ∈ H ∧ Fresh L {pivot i,t}

lemma active_card (g : Live H L) (t : ℕ) : (active H L t).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ci,u,nu⟩ := mem_filter.mp hi
  obtain ⟨cj,v,nv⟩ := mem_filter.mp hj
  obtain ⟨bi,mi,ti,_⟩ := mem_filter.mp ci
  obtain ⟨bj,_,tj,_⟩ := mem_filter.mp cj
  have pi := broken_pair bi
  have pj := broken_pair bj
  have cp := broken_base bi
  have cq := broken_base bj
  by_contra ne
  have different : base j ≠ base i := by
    intro he
    rcases armOptions pi pj he with e|e
    · exact ne e.symm
    · exact mi (e ▸ broken_lost bj)
  have off : ({pivot j,t} : Block) ≠ {pivot i,t} := by
    intro e
    have h : pivot j ∈ ({pivot i,t} : Block) := e ▸ mem_insert_self _ _
    rw [mem_insert,mem_singleton] at h
    exact different (armUnique.1 _ (baseP pj) _ (baseP pi) (h.resolve_right tj.symm))
  have cap : ReserveOK (below (base i) ∪ below (base j)) := by
    refine ⟨(card_union_le _ _).trans ?_,(toll_union _ _).trans ?_⟩
    · have := sizes.2.2 _ (baseP pi)
      have := sizes.2.2 _ (baseP pj)
      omega
    · have := toll_below (baseP pi)
      have := toll_below (baseP pj)
      omega
  obtain ⟨d,pa,ki,dv,du⟩ := separateBoth g u nu v nv off
    (union_subset (filter_subset _ _) (filter_subset _ _)) cap
  have zi : d (pivot i) = 0 :=
    cancel_gap (baseP pi) (pa _ (baseP pi)) fun k hk =>
      ki k (mem_union_left _ hk) (untouched cp (unchild hk).2)
  have zj : d (pivot j) = 0 :=
    cancel_gap (baseP pj) (pa _ (baseP pj)) fun k hk =>
      ki k (mem_union_right _ hk) (untouched cq (unchild hk).2)
  rw [sum_pair tj.symm,zj,zero_add] at dv
  apply du
  rw [sum_pair ti.symm,zi,zero_add,dv]

end TapeRigidity.OG2
