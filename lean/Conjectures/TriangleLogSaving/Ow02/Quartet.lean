import Conjectures.TriangleLogSaving.Ow02.Base

namespace OW02
open PairErasure Finset OV01 OV03

/- Adapt the inclusion and column argument of OV03.New to simultaneous
   bisection by two new cuts and two old rows. -/
/- Positive mass makes the observation strictly decrease along any
   proper inclusion of subsets of D. -/
set_option maxRecDepth 8192 in
private lemma balanced_subset {A B : Finset ℕ} {m : ℕ → ℝ} (hm : Pos m)
    (ha : obs A m = 0) (hb : obs B m = 0) (hd : B ⊆ D) (ab : A ⊆ B) : A = B := by
  apply Subset.antisymm ab
  intro x hx
  by_contra hn
  have lt : obs B m < obs A m := by
    unfold obs
    apply sum_lt_sum
    · intro y hy
      by_cases a : y ∈ A
      · simp only [a,ab a,ite_true,le_refl]
      · rw [ite_eq_right a]
        split
        · exact neg_le_self (hm y hy).le
        · exact le_rfl
    · exact ⟨x,hd hx,by rw [ite_eq_left hx,ite_eq_right hn]; exact neg_lt_self (hm x (hd hx))⟩
  exact lt.ne (hb.trans ha.symm)

/- Columns 0, 1 and 10 provide a direct certificate that no new cut
   is the complement of an old one. -/
set_option maxRecDepth 8192 in
private lemma sparse_new : ∀ b ∈ range 42, 10 ∉ OU02.winner b ∧
    (0 ∉ OU02.winner b ∨ 1 ∉ OU02.winner b) := by
  decide +kernel

set_option maxRecDepth 8192 in
private lemma sparse_old : ∀ i ∈ I, (code i).testBit 10 = true →
    (code i).testBit 0 = false ∧ (code i).testBit 1 = false := by
  decide +kernel

set_option maxRecDepth 8192 in
private lemma not_complement {C : Finset ℕ} (hc : C ∈ OU02.fixes)
    {i : ℕ} (hi : i ∈ I) : C ≠ D \ row i := by
  rw [fix_eq] at hc
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  obtain ⟨no,absent⟩ := sparse_new b hb
  intro eq
  have at10 : 10 ∈ row i :=
    by_contra fun neg => no (eq.symm ▸ mem_sdiff.mpr ⟨by decide,neg⟩)
  obtain ⟨a,c⟩ := sparse_old i hi (mem_row.mp at10).2
  rw [eq] at absent
  simp only [mem_sdiff,mem_row,a,c,Bool.false_eq_true,and_false,not_false_eq_true,and_true] at absent
  exact absent.elim (fun h => h (by decide)) (fun h => h (by decide))

set_option maxRecDepth 8192 in
private lemma crosses {C A : Finset ℕ} (hc : C ∈ OU02.fixes) (ha : A ⊆ D)
    (ne : C ≠ A) (nc : C ≠ D \ A) {b : ℕ} (bits : ∀ x ∈ D, b.testBit x = true ↔ x ∈ A)
    {m : ℕ → ℝ} (hm : Pos m) (c : obs C m = 0) (a : obs A m = 0) :
    (((OU02.mark C &&& b) != 0) && ((OU02.mark C &&& b) != OU02.mark C) &&
      ((OU02.mark C &&& b) != b)) = true := by
  have mem (x : ℕ) (hx : x ∈ D) :
      (OU02.mark C &&& b).testBit x = true ↔ x ∈ C ∧ x ∈ A := by
    rw [Nat.testBit_and,Bool.and_eq_true,OU02.mem_mark,bits x hx]
  simp only [Bool.and_eq_true,bne_iff_ne]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro eq
    apply nc
    have oa : obs (D \ A) m = 0 := by
      rw [← neg_zero,← a]
      unfold obs
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro x hx
      by_cases h : x ∈ A <;> simp [mem_sdiff,hx,h]
    apply balanced_subset hm c oa sdiff_subset
    intro x hx
    have xd := fix_sub hc hx
    refine mem_sdiff.mpr ⟨xd,fun h => ?_⟩
    have contradiction := (mem x xd).mpr ⟨hx,h⟩
    simp [eq] at contradiction
  · intro eq
    apply ne
    apply balanced_subset hm c a ha
    intro x hx
    exact ((mem x (fix_sub hc hx)).mp (by rw [eq,OU02.mem_mark]; exact hx)).2
  · intro eq
    apply ne.symm
    apply balanced_subset hm a c (fix_sub hc)
    intro x hx
    exact ((mem x (ha hx)).mp (by rw [eq,bits x (ha hx)]; exact hx)).1

set_option maxRecDepth 8192 in
private lemma old_cross {C : Finset ℕ} {i : ℕ} (hc : C ∈ OU02.fixes) (hi : i ∈ I)
    {m : ℕ → ℝ} (hm : Pos m) (c : obs C m = 0) (a : obs (row i) m = 0) :
    joins C i = true := by
  have ne : C ≠ row i := fun e => fix_out hc (e.symm ▸ mem_image_of_mem _ hi)
  exact crosses hc (row_sub i hi) ne (not_complement hc hi) (b := code i)
    (fun x hx => by rw [mem_row,and_iff_right hx]) hm c a

private lemma omit_ten {C : Finset ℕ} (hc : C ∈ OU02.fixes) : 10 ∉ C := by
  rw [fix_eq] at hc
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  exact (sparse_new b hb).1

set_option maxRecDepth 8192 in
private lemma make_clique {C E : Finset ℕ} (hc : C ∈ OU02.fixes)
    (he : E ∈ OU02.fixes) (hne : C ≠ E) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (ij : i < j) {m : ℕ → ℝ} (hm : Pos m)
    (c : obs C m = 0) (e : obs E m = 0) (a : obs (row i) m = 0) (b : obs (row j) m = 0) :
    clique C E i j = true := by
  have nc : C ≠ D \ E := by
    intro eq
    exact omit_ten hc (eq.symm ▸ mem_sdiff.mpr ⟨by decide,omit_ten he⟩)
  have ce : cross C E = true := crosses hc (fix_sub he) hne nc (b := OU02.mark E)
    (fun x _ => OU02.mem_mark _ x) hm c e
  simp only [clique,OV03.hit,Bool.and_eq_true]
  exact ⟨⟨⟨ce,old_cross hc hi hm c a,old_cross hc hj hm c b⟩,
    old_cross he hi hm e a,old_cross he hj hm e b⟩,edge_of_zero hi hj ij.ne hm a b⟩

set_option maxRecDepth 8192 in
theorem quad_only {C E : Finset ℕ} (hc : C ∈ OU02.fixes) (he : E ∈ OU02.fixes)
    (hne : C ≠ E) (h : ¬ safe {C,E}) : Quartet C E := by
  classical
  obtain ⟨F,hF⟩ := nonempty_iff_ne_empty.mpr
    (show OU02.quads (M ∪ {C,E}) ≠ ∅ from h)
  obtain ⟨ht,m,hm,hz⟩ := mem_filter.mp hF
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
  have z : ∀ U ∈ F, obs U m = 0 := hz
  have both_needed (U : Finset ℕ) (hu : U ∈ OU02.fixes) : ¬ F ⊆ insert U M := by
    intro le
    have good : OU02.quads (insert U OU02.M₀) = ∅ := (mem_filter.mp hu).2.2.2.2.1
    rw [OU02.original] at good
    have bad : F ∈ OU02.quads (insert U M) :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨le,sz⟩,m,hm,hz⟩
    rw [good] at bad
    exact notMem_empty _ bad
  have cf : C ∈ F := by
    by_contra no
    apply both_needed E he
    intro U hu
    have v := sub hu
    rw [mem_union,mem_insert,mem_singleton] at v
    rw [mem_insert]
    exact v.elim Or.inr (fun a => Or.inl (a.resolve_left (fun e => no (e ▸ hu))))
  have ef : E ∈ F := by
    by_contra no
    apply both_needed C hc
    intro U hu
    have v := sub hu
    rw [mem_union,mem_insert,mem_singleton] at v
    rw [mem_insert]
    exact v.elim Or.inr (fun a => Or.inl (a.resolve_right (fun e => no (e ▸ hu))))
  have inF : ({C,E} : Rows) ⊆ F := insert_subset_iff.mpr ⟨cf,singleton_subset_iff.mpr ef⟩
  have old : F \ {C,E} ⊆ M := by
    intro U hu
    obtain ⟨mem,n⟩ := mem_sdiff.mp hu
    exact (mem_union.mp (sub mem)).resolve_right n
  have card : (F \ {C,E}).card = 2 := by rw [card_sdiff_of_subset inF,sz,card_pair hne]
  obtain ⟨i,hi,j,hj,ij,eq⟩ := split2 old card
  have inside : ({row i,row j} : Rows) ⊆ F := by rw [← eq]; exact sdiff_subset
  exact ⟨i,hi,j,hj,ij,make_clique hc he hne hi hj ij hm (z _ cf) (z _ ef)
    (z _ (inside (mem_insert_self _ _))) (z _ (inside (mem_insert_of_mem (mem_singleton_self _))))⟩

/- With exactly two old readings changed, either repair on its own
   forces an additional change by recovering the two erased readings. -/
set_option maxRecDepth 8192 in
theorem clash_only {C E : Finset ℕ} (hc : C ∈ OU02.fixes) (he : E ∈ OU02.fixes)
    (hne : C ≠ E) {w v : ℕ → ℝ} (hw : Pos w) (hv : Pos v)
    (hn : ¬ ∀ x ∈ D, w x = v x)
    (hs : ∀ U ∈ M ∪ {C,E}, (obs U w)^2 = (obs U v)^2)
    {F : Rows} (hf : ∀ U, U ∈ F ↔ U ∈ M ∧ obs U w ≠ obs U v)
    (sz : F.card = 2) : Clash C E := by
  have sub : F ⊆ M := fun U hu => ((hf U).mp hu).1
  have pair : Exact F := ⟨w,v,hw,hv,hn,fun U hu => hs U (mem_union_left _ hu),hf⟩
  have forced (A : Finset ℕ) (ha : A ∈ OU02.fixes) : obs A w ≠ obs A v := by
    intro same
    have keep : F ∈ (insert A M).powersetCard 2 :=
      mem_powersetCard.mpr ⟨Subset.trans sub (subset_insert _ _),sz⟩
    have van : ∀ x ∈ D, w x - v x = 0 := by
      apply fix_double ha F keep (fun x => w x - v x)
      intro U hu
      obtain ⟨mem,no⟩ := mem_sdiff.mp hu
      rw [obs_minus,sub_eq_zero]
      rcases mem_insert.mp mem with rfl|u
      · exact same
      · exact by_contra fun diff => no ((hf U).mpr ⟨u,diff⟩)
    exact hn (fun x hx => sub_eq_zero.mp (van x hx))
  let m := fun x => w x + v x
  have pm : Pos m := fun x hx => add_pos (hw x hx) (hv x hx)
  have zero (U : Finset ℕ) (hu : U ∈ M ∪ {C,E}) (ne : obs U w ≠ obs U v) :
      obs U m = 0 := by
    unfold m
    rw [obs_plus,(sq_eq_sq_iff_eq_or_eq_neg.mp (hs U hu)).resolve_left ne]
    exact neg_add_cancel _
  have z (U : Finset ℕ) (hu : U ∈ F) : obs U m = 0 :=
    zero U (mem_union_left _ (sub hu)) ((hf U).mp hu).2
  have c := zero C (mem_union_right _ (mem_insert_self _ _)) (forced C hc)
  have e := zero E (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) (forced E he)
  obtain ⟨i,hi,j,hj,ij,eq⟩ := split2 sub sz
  have valid : (i,j) ∈ doublets := only2 hi hj ij (by rw [eq] at pair; exact pair)
  have zi : obs (row i) m = 0 := z _ (by rw [eq]; exact mem_insert_self _ _)
  have zj : obs (row j) m = 0 :=
    z _ (by rw [eq]; exact mem_insert_of_mem (mem_singleton_self _))
  exact ⟨(i,j),mem_p.mpr valid,make_clique hc he hne hi hj ij pm c e zi zj⟩

end OW02
