import Conjectures.TriangleLogSaving.Ow02.Result

namespace OW03
open PairErasure Finset OV01 OV03 OW02
open scoped Classical

/- The bisection lemmas here adapt the private arguments in OW02.Quartet
   to allow any mixture of new cuts and old rows. -/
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
lemma old_cross {C : Finset ℕ} {i : ℕ} (hc : C ∈ OU02.fixes) (hi : i ∈ I)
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
lemma new_cross {C E : Finset ℕ} (hc : C ∈ OU02.fixes)
    (he : E ∈ OU02.fixes) (hne : C ≠ E) {m : ℕ → ℝ} (hm : Pos m)
    (c : obs C m = 0) (e : obs E m = 0) : cross C E = true := by
  have nc : C ≠ D \ E := by
    intro eq
    exact omit_ten hc (eq.symm ▸ mem_sdiff.mpr ⟨by decide,omit_ten he⟩)
  exact crosses hc (fix_sub he) hne nc (b := OU02.mark E)
    (fun x _ => OU02.mem_mark _ x) hm c e

set_option maxRecDepth 8192 in
theorem joined_edge {C : Finset ℕ} {i j : ℕ} (hc : C ∈ OU02.fixes)
    (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j) {m : ℕ → ℝ} (hm : Pos m)
    (c : obs C m = 0) (a : obs (row i) m = 0) (b : obs (row j) m = 0) :
    hit C (i,j) = true ∧ edge i j = true := by
  exact ⟨Bool.and_eq_true_iff.mpr ⟨old_cross hc hi hm c a,old_cross hc hj hm c b⟩,
    edge_of_zero hi hj ij hm a b⟩

/- Restrict to pairwise safe crossing pairs before enumerating the third
   repair. Only the triple 11,12,19 needs the final old-row check. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem no_join :
    ∀ d ∈ range 42, ∀ c ∈ range d, quadBit c d = false → cross (w c) (w d) = true →
    ∀ b ∈ range c, quadBit b c = false → quadBit b d = false →
    cross (w b) (w c) = true → cross (w b) (w d) = true →
    ∀ i ∈ I, joins (w b) i = true → joins (w c) i = true → joins (w d) i = false := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem safe_pair {b c : ℕ} (bc : b < c) (hc : c < 42) :
    safe {w b,w c} ↔ quadBit b c = false := by
  have h : (b,c) ∈ indices := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr (bc.trans hc),mem_range.mpr hc⟩,bc⟩
  have eq := quartets (b,c) h
  change ¬safe {w b,w c} ↔ quadBit b c = true at eq
  exact ⟨fun good => Bool.eq_false_iff.mpr (fun bad => eq.mpr bad good),
    fun zero => by_contra fun bad => Bool.eq_false_iff.mp zero (eq.mp bad)⟩

lemma safe_down {H J : Rows} (sub : H ⊆ J) (h : safe J) : safe H := by
  change OU02.quads (M ∪ J) = ∅ at h
  apply eq_empty_of_forall_notMem
  intro F hf
  obtain ⟨hF,hz⟩ := mem_filter.mp hf
  obtain ⟨le,sz⟩ := mem_powersetCard.mp hF
  have bad : F ∈ OU02.quads (M ∪ J) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨le.trans (union_subset_union (Subset.refl M) sub),sz⟩,hz⟩
  rw [h] at bad
  exact notMem_empty _ bad

private lemma must_contain {F H J : Rows} {U : Finset ℕ} (good : safe J)
    (sub : H ⊆ insert U J) (bad : F ∈ OU02.quads (M ∪ H)) : U ∈ F := by
  by_contra no
  obtain ⟨hF,hz⟩ := mem_filter.mp bad
  obtain ⟨le,sz⟩ := mem_powersetCard.mp hF
  have le' : F ⊆ M ∪ J := by
    intro V hv
    rcases mem_union.mp (le hv) with v|v
    · exact mem_union_left _ v
    · exact mem_union_right _ ((mem_insert.mp (sub v)).resolve_left (fun e => no (e ▸ hv)))
  have absurd : F ∈ OU02.quads (M ∪ J) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨le',sz⟩,hz⟩
  change OU02.quads (M ∪ J) = ∅ at good
  rw [good] at absurd
  exact notMem_empty _ absurd

/- If all three pairs are safe, an offending quartet must contain the
   three repairs and an old row. Its six crossings violate no_join. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem safe_three {b c d : ℕ} (bc : b < c) (cd : c < d) (hd : d < 42) :
    safe {w b,w c,w d} ↔ quadBit b c = false ∧ quadBit b d = false ∧ quadBit c d = false := by
  have bd := bc.trans cd
  have hc := cd.trans hd
  constructor
  · intro good
    refine ⟨(safe_pair bc hc).mp (safe_down ?_ good),
      (safe_pair bd hd).mp (safe_down ?_ good), (safe_pair cd hd).mp (safe_down ?_ good)⟩
    all_goals simp
  rintro ⟨sbc,sbd,scd⟩
  by_contra hasQuartet
  obtain ⟨F,hF⟩ := nonempty_iff_ne_empty.mpr
    (show OU02.quads (M ∪ {w b,w c,w d}) ≠ ∅ from hasQuartet)
  have fb : w b ∈ F := must_contain (H := {w b,w c,w d}) ((safe_pair cd hd).mpr scd) (Subset.refl _) hF
  have fc : w c ∈ F := must_contain (H := {w b,w c,w d}) (U := w c)
    ((safe_pair bd hd).mpr sbd) (by rw [insert_comm (w b) (w c)]) hF
  have fd : w d ∈ F := must_contain (H := {w b,w c,w d}) (U := w d)
    ((safe_pair bc hc).mpr sbc) (by rw [pair_comm (w c) (w d),insert_comm (w b) (w d)]) hF
  obtain ⟨ht,m,hm,hz⟩ := mem_filter.mp hF
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
  have card : ({w b,w c,w d} : Rows).card < F.card := by
    rw [sz]
    exact card_le_three.trans_lt (by decide : 3 < 4)
  obtain ⟨U,fu,out⟩ := exists_mem_notMem_of_card_lt_card card
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ((mem_union.mp (sub fu)).resolve_right out)
  have z : ∀ U ∈ F, obs U m = 0 := hz
  have mb := mem_range.mpr (bd.trans hd)
  have mc := mem_range.mpr hc
  have md := mem_range.mpr hd
  have rb := fix_mem mb
  have rc := fix_mem mc
  have rd := fix_mem md
  have nebc : w b ≠ w c := fun e => bc.ne (win_inj mb mc e)
  have nebd : w b ≠ w d := fun e => bd.ne (win_inj mb md e)
  have necd : w c ≠ w d := fun e => cd.ne (win_inj mc md e)
  have never := no_join d md c (mem_range.mpr cd) scd
    (new_cross rc rd necd hm (z _ fc) (z _ fd)) b (mem_range.mpr bc) sbc sbd
    (new_cross rb rc nebc hm (z _ fb) (z _ fc)) (new_cross rb rd nebd hm (z _ fb) (z _ fd))
    i hi (old_cross rb hi hm (z _ fb) (z _ fu)) (old_cross rc hi hm (z _ fc) (z _ fu))
  exact Bool.false_ne_true (never.symm.trans (old_cross rd hi hm (z _ fd) (z _ fu)))

end OW03
