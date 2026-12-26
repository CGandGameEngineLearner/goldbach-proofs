import Conjectures.TriangleLogSaving.Ow03.Intact
import Conjectures.TriangleLogSaving.Ow03.Free

namespace OW03
open PairErasure Finset OV01 OV03 OW02

/- Separate changed old rows from changed repairs. At most three rows
   in total bisect the positive center. If fewer than two are old,
   the one-row or two-row erasure property already suffices. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem split_changes {S : Rows} (sub : S ⊆ OU02.fixes) (sz : S.card = 3)
    (safe : OW02.safe S) {e : ℕ} (he : e ∈ I) {m v : ℕ → ℝ} (pm : Pos m)
    (nz : ¬∀ x ∈ D, v x = 0)
    (bal : ∀ U ∈ (M ∪ S).erase (row e), obs U v ≠ 0 → obs U m = 0) :
    ∃ F G : Rows, (∀ U, U ∈ F ↔ U ∈ M.erase (row e) ∧ obs U v ≠ 0) ∧
      (∀ U, U ∈ G ↔ U ∈ S ∧ obs U v ≠ 0) ∧
      2 ≤ F.card ∧ F.card + G.card ≤ 3 := by
  classical
  let F := (M.erase (row e)).filter fun U => obs U v ≠ 0
  let G := S.filter fun U => obs U v ≠ 0
  have hf (U) : U ∈ F ↔ U ∈ M.erase (row e) ∧ obs U v ≠ 0 := mem_filter
  have hg (U) : U ∈ G ↔ U ∈ S ∧ obs U v ≠ 0 := mem_filter
  have em : row e ∈ M := mem_image_of_mem _ he
  have contain (U) (hu : U ∈ F ∪ G) :
      U ∈ (M ∪ S).erase (row e) ∧ obs U v ≠ 0 := by
    rcases mem_union.mp hu with l|r
    · obtain ⟨a,b⟩ := (hf _).mp l
      obtain ⟨ne,old⟩ := mem_erase.mp a
      exact ⟨mem_erase.mpr ⟨ne,mem_union_left _ old⟩,b⟩
    · obtain ⟨a,b⟩ := (hg _).mp r
      exact ⟨mem_erase.mpr ⟨fun h => fix_out (sub a) (h.symm ▸ em),mem_union_right _ a⟩,b⟩
  have dis : Disjoint F G := disjoint_left.mpr fun U a b =>
    fix_out (sub ((hg _).mp b).1) (mem_of_mem_erase ((hf _).mp a).1)
  have total : F.card + G.card ≤ 3 := by
    rw [← card_union_of_disjoint dis]
    by_contra! large
    obtain ⟨T,t,n⟩ := exists_subset_card_eq (show 4 ≤ (F ∪ G).card from large)
    have bad : T ∈ OU02.quads (M ∪ S) := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,n⟩,m,pm,?_⟩
      · exact fun U h => mem_of_mem_erase (contain U (t h)).1
      · exact fun U h => bal U (contain U (t h)).1 (contain U (t h)).2
    change OU02.quads (M ∪ S) = ∅ at safe
    rw [safe] at bad
    exact notMem_empty _ bad
  have nonempty : F.Nonempty := by
    by_contra no
    exact nz (single _ em v fun U hu => by_contra fun d => no ⟨U,(hf _).mpr ⟨hu,d⟩⟩)
  have pos := card_pos.mpr nonempty
  obtain ⟨C,hc,no⟩ := exists_mem_notMem_of_card_lt_card (show G.card < S.card by omega)
  have zero : obs C v = 0 := by_contra fun d => no ((hg _).mpr ⟨hc,d⟩)
  have n1 : F.card ≠ 1 := by
    intro h
    obtain ⟨A,hA⟩ := card_eq_one.mp h
    have ha := (hf A).mp (hA.symm ▸ mem_singleton_self A)
    obtain ⟨ne,am⟩ := mem_erase.mp ha.1
    have cut : ({A,row e} : Rows) ∈ (insert C M).powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset_iff.mpr
        ⟨mem_insert_of_mem am,singleton_subset_iff.mpr (mem_insert_of_mem em)⟩,card_pair ne⟩
    apply nz
    apply fix_double (sub hc) _ cut v
    intro U hu
    obtain ⟨mem,no⟩ := mem_sdiff.mp hu
    rcases mem_insert.mp mem with rfl|old
    · exact zero
    simp only [mem_insert,mem_singleton,not_or] at no
    by_contra diff
    have uf := (hf U).mpr ⟨mem_erase.mpr ⟨no.2,old⟩,diff⟩
    rw [hA,mem_singleton] at uf
    exact no.1 uf
  exact ⟨F,G,hf,hg,by omega,total⟩

private lemma in_rows {q : ℕ} {t : Trio} (hq : q ∈ ({t.1,t.2.1,t.2.2} : Finset ℕ)) :
    row q ∈ three t := by
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl <;> simp [three]

set_option maxRecDepth 8192 in
private lemma triangle_cover {F : Rows} (sub : F ⊆ M) (sz : F.card = 2 ∨ F.card = 3)
    {m : ℕ → ℝ} (pm : Pos m) (bal : ∀ U ∈ F, obs U m = 0) :
    ∃ t ∈ OV01.tris, F ⊆ three t := by
  rcases sz with two|three
  · obtain ⟨i,hi,j,hj,ij,rfl⟩ := split2 sub two
    have ed := edge_of_zero hi hj ij.ne pm (bal _ (mem_insert_self _ _))
      (bal _ (mem_insert_of_mem (mem_singleton_self _)))
    obtain ⟨t,ht,u,v⟩ := extend hi hj ij.ne ed
    exact ⟨t,ht,insert_subset_iff.mpr ⟨in_rows u,singleton_subset_iff.mpr (in_rows v)⟩⟩
  · obtain ⟨i,hi,j,hj,k,hk,ij,jk,rfl⟩ := split3 sub three
    have zi := bal (row i) (by simp)
    have zj := bal (row j) (by simp)
    have zk := bal (row k) (by simp)
    exact ⟨(i,j,k),index_tris.mpr ⟨hi,hj,hk,ij,jk,edge_of_zero hi hj ij.ne pm zi zj,
      edge_of_zero hi hk (ij.trans jk).ne pm zi zk,edge_of_zero hj hk jk.ne pm zj zk⟩,Subset.refl _⟩

private lemma moves {F : Rows} {v : ℕ → ℝ} {e : ℕ}
    (hf : ∀ U, U ∈ F ↔ U ∈ M.erase (row e) ∧ obs U v ≠ 0)
    {q : ℕ} (hq : q ∈ I) (ne : q ≠ e) (he : e ∈ I)
    (nz : lin v q ≠ 0) : row q ∈ F :=
  (hf _).mpr ⟨mem_erase.mpr ⟨fun eq => ne (inj hq he eq),mem_image_of_mem _ hq⟩,nz⟩

private lemma intact {F : Rows} {m v : ℕ → ℝ} {e : ℕ} (he : e ∈ I)
    (hf : ∀ U, U ∈ F ↔ U ∈ M.erase (row e) ∧ obs U v ≠ 0)
    (sz : F.card = 2 ∨ F.card = 3) (pm : Pos m) (bal : ∀ U ∈ F, obs U m = 0)
    (chk : ∀ t ∈ OV01.tris, ∀ a ∈ I,
      a ∉ ({t.1,t.2.1,t.2.2} : Finset ℕ) → HasMinor v t a) :
    ∀ q ∈ I, lin v q = 0 := by
  have sub : F ⊆ M := fun U hu => mem_of_mem_erase ((hf U).mp hu).1
  obtain ⟨⟨i,j,k⟩,ht,cover⟩ := triangle_cover sub sz pm bal
  obtain ⟨hi,hj,hk,_⟩ := index_tris.mp ht
  apply no_flips ht he v _ (chk _ ht)
  intro q hq qi qj qk qe
  by_contra nz
  have mem : row q ∈ ({row i,row j,row k} : Rows) := cover (moves hf hq qe he nz)
  rw [mem_insert,mem_insert,mem_singleton] at mem
  exact mem.elim (fun h => qi (inj hq hi h))
    (fun h => h.elim (fun z => qj (inj hq hj z)) (fun z => qk (inj hq hk z)))

abbrev OneRule (b c d : ℕ) : Prop :=
  ∀ {i j e : ℕ}, b < c → c < d → d < 42 → good b c d = true →
    i ∈ I → j ∈ I → e ∈ I → i ≠ j → edge i j = true → ∀ u : ℕ → ℝ,
    (∀ q ∈ I, q ≠ i → q ≠ j → q ≠ e → lin u q = 0) →
    ((hit (w b) (i,j) = true ∧ obs (w c) u = 0 ∧ obs (w d) u = 0) ∨
      (hit (w c) (i,j) = true ∧ obs (w b) u = 0 ∧ obs (w d) u = 0) ∨
      (hit (w d) (i,j) = true ∧ obs (w b) u = 0 ∧ obs (w c) u = 0)) →
    ∀ q ∈ I, lin u q = 0

abbrev MinorRule (b c d : ℕ) : Prop :=
  ∀ t ∈ OV01.tris, ∀ e ∈ I, e ∉ ({t.1,t.2.1,t.2.2} : Finset ℕ) →
    ∀ v : ℕ → ℝ, obs (w b) v = 0 → obs (w c) v = 0 → obs (w d) v = 0 → HasMinor v t e

/- An old erasure leaves at most one changed repair. If it changes,
   its balanced triple consists of that repair and two old rows. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private lemma old_erasure {b c d e : ℕ} (bc : b < c) (cd : c < d) (hd : d < 42)
    (g : good b c d = true) (safe : OW02.safe (stock b c d))
    (has : MinorRule b c d) (one : OneRule b c d)
    (sub : stock b c d ⊆ OU02.fixes) (sz : (stock b c d).card = 3)
    (he : e ∈ I) {m v : ℕ → ℝ} (pm : Pos m)
    (bal : ∀ U ∈ (M ∪ stock b c d).erase (row e), obs U v ≠ 0 → obs U m = 0) :
    ∀ x ∈ D, v x = 0 := by
  by_contra nz
  obtain ⟨F,G,hf,hg,lo,hi⟩ := split_changes sub sz safe he pm nz bal
  have old : F ⊆ M := fun U hu => mem_of_mem_erase ((hf _).mp hu).1
  have centered (U) (hu : U ∈ F) : obs U m = 0 := by
    obtain ⟨mem,diff⟩ := (hf _).mp hu
    exact bal U (mem_erase.mpr ⟨(mem_erase.mp mem).1,mem_union_left _ (old hu)⟩) diff
  have mb : w b ∈ stock b c d := mem_insert_self _ _
  have mc : w c ∈ stock b c d := mem_insert_of_mem (mem_insert_self _ _)
  have md : w d ∈ stock b c d := mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have zero (U) (hu : U ∈ stock b c d) (no : U ∉ G) : obs U v = 0 :=
    by_contra fun h => no ((hg _).mpr ⟨hu,h⟩)
  apply nz
  apply full_rank
  by_cases empty : G.card = 0
  · have none (U) : U ∉ G := by rw [card_eq_zero.mp empty]; exact notMem_empty _
    apply intact he hf (by omega) pm centered
    intro t ht a ha no
    exact has t ht a ha no v (zero _ mb (none _)) (zero _ mc (none _)) (zero _ md (none _))
  obtain ⟨C,eq⟩ := card_eq_one.mp (show G.card = 1 by omega)
  obtain ⟨mem,diff⟩ := (hg C).mp (eq.symm ▸ mem_singleton_self C)
  have cm := sub mem
  have zm := bal C (mem_erase.mpr ⟨fun h => fix_out cm
    (h.symm ▸ mem_image_of_mem _ he),mem_union_right _ mem⟩) diff
  obtain ⟨i,pi,j,pj,ij,ef⟩ := split2 old (by omega)
  have zi := centered (row i) (by rw [ef]; exact mem_insert_self _ _)
  have zj := centered (row j) (by rw [ef]; exact mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨hitC,ed⟩ := joined_edge cm pi pj ij.ne pm zm zi zj
  apply one bc cd hd g pi pj he ij.ne ed v
  · intro q hq qi qj qe
    by_contra ng
    have memq := moves hf hq qe he ng
    rw [ef,mem_insert,mem_singleton] at memq
    exact memq.elim (fun h => qi (inj hq pi h)) (fun h => qj (inj hq pj h))
  have rest (U) (hu : U ∈ stock b c d) (ne : U ≠ C) : obs U v = 0 :=
    zero U hu (by rwa [eq,mem_singleton])
  obtain ⟨nbc,nbd,ncd⟩ := card_triple_eq_three_iff.mp
    (show ({w b,w c,w d} : Rows).card = 3 from sz)
  rw [stock,mem_insert,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact Or.inl ⟨hitC,rest _ mc nbc.symm,rest _ md nbd.symm⟩
  · exact Or.inr (Or.inl ⟨hitC,rest _ mb nbc,rest _ md ncd.symm⟩)
  · exact Or.inr (Or.inr ⟨hitC,rest _ mb nbd,rest _ mc ncd⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem recovery {b c d : ℕ} (bc : b < c) (cd : c < d) (hd : d < 42)
    (g : good b c d = true) (safe : OW02.safe (stock b c d))
    (ubc : OW02.unique {w b,w c}) (ubd : OW02.unique {w b,w d})
    (ucd : OW02.unique {w c,w d}) (has : MinorRule b c d) (one : OneRule b c d) :
    Robust (stock b c d) := by
  have mb := mem_range.mpr (bc.trans (cd.trans hd))
  have mc := mem_range.mpr (cd.trans hd)
  have md := mem_range.mpr hd
  have nbc : w b ≠ w c := fun h => bc.ne (win_inj mb mc h)
  have nbd : w b ≠ w d := fun h => (bc.trans cd).ne (win_inj mb md h)
  have ncd : w c ≠ w d := fun h => cd.ne (win_inj mc md h)
  have sub : stock b c d ⊆ OU02.fixes :=
    insert_subset_iff.mpr ⟨fix_mem mb,insert_subset_iff.mpr
      ⟨fix_mem mc,singleton_subset_iff.mpr (fix_mem md)⟩⟩
  have sz : (stock b c d).card = 3 := card_triple_eq_three_iff.mpr ⟨nbc,nbd,ncd⟩
  intro C hC u v pu pv same
  rcases mem_union.mp hC with old|new
  · obtain ⟨e,he,rfl⟩ := mem_image.mp old
    have pm : Pos (fun x => u x + v x) := fun x hx => add_pos (pu x hx) (pv x hx)
    have bal : ∀ U ∈ (M ∪ stock b c d).erase (row e), obs U (fun x => u x - v x) ≠ 0 →
        obs U (fun x => u x + v x) = 0 := by
      intro U hu ne
      rw [obs_minus,sub_ne_zero] at ne
      rw [obs_plus,(sq_eq_sq_iff_eq_or_eq_neg.mp (same _ hu)).resolve_left ne,neg_add_cancel]
    have zero := old_erasure bc cd hd g safe has one sub sz he pm bal
    exact fun x hx => sub_eq_zero.mp (zero x hx)
  have out := fix_out (sub new)
  have pair {T : Rows} (un : OW02.unique T) (le : T ⊆ stock b c d) (no : C ∉ T) :
      ∀ x ∈ D, u x = v x := by
    apply un u v pu pv
    intro U hu
    apply same U
    refine mem_erase.mpr ⟨?_,union_subset_union (Subset.refl M) le hu⟩
    rintro rfl
    exact (mem_union.mp hu).elim out no
  rw [stock,mem_insert,mem_insert,mem_singleton] at new
  rcases new with rfl|rfl|rfl
  · exact pair ucd (by simp [stock]) (by simp [nbc,nbd])
  · exact pair ubd (by simp [stock]) (by simp [nbc.symm,ncd])
  · exact pair ubc (by simp [stock]) (by simp [nbd.symm,ncd.symm])

end OW03
