import Conjectures.TriangleLogSaving.Ov03.Result

namespace OV04
open PairErasure Finset OV01 OV03

/- If the added measurement cannot distinguish these two points, then it
   changes sign. Otherwise the difference would vanish after two erasures
   from the repaired family. Thus OV03 applies to precisely three changes. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem missed {C : Finset ℕ} (hc : C ∈ OU02.fixes) {i j : ℕ}
    (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    {X Y : ℕ → ℝ} (px : Pos X) (py : Pos Y)
    (hs : ∀ U ∈ M, (obs U X)^2 = (obs U Y)^2)
    (hxy : ∀ q ∈ I, lin X q ≠ lin Y q ↔ q = i ∨ q = j)
    (hc2 : (obs C X)^2 = (obs C Y)^2) :
    obs C X = -obs C Y ∧ ((i,j) ∈ fresh C ∨ (j,i) ∈ fresh C) := by
  classical
  let P : Rows := {row i,row j}
  have sub : P ⊆ M :=
    insert_subset_iff.mpr ⟨mem_image_of_mem _ hi,singleton_subset_iff.mpr (mem_image_of_mem _ hj)⟩
  have card : P.card = 2 := card_pair (fun h => ne (inj hi hj h))
  have neq : ¬ ∀ x ∈ D, X x = Y x := by
    intro eq
    apply (hxy i hi).mpr (Or.inl rfl)
    unfold lin
    exact sum_congr rfl fun x hx => by rw [eq x hx]
  have diff (U : Finset ℕ) (hu : U ∈ M) : U ∈ P ↔ obs U X ≠ obs U Y := by
    obtain ⟨u,hui,rfl⟩ := mem_image.mp hu
    have same {l : ℕ} (hl : l ∈ I) : row u = row l ↔ u = l := ⟨inj hui hl,congrArg row⟩
    change row u ∈ P ↔ lin X u ≠ lin Y u
    unfold P
    rw [hxy u hui,mem_insert,mem_singleton,same hi,same hj]
  have c : obs C X ≠ obs C Y := by
    intro eq
    have keep : P ∈ (insert C M).powersetCard 2 :=
      mem_powersetCard.mpr ⟨Subset.trans sub (subset_insert _ _),card⟩
    have van : ∀ x ∈ D, X x - Y x = 0 := by
      apply fix_double hc P keep (fun x => X x - Y x)
      intro U hu
      obtain ⟨mem,no⟩ := mem_sdiff.mp hu
      rw [obs_minus,sub_eq_zero]
      rcases mem_insert.mp mem with rfl|u
      · exact eq
      · exact not_ne_iff.mp (mt (diff U u).mpr no)
    exact neq (fun x hx => sub_eq_zero.mp (van x hx))
  refine ⟨(sq_eq_sq_iff_eq_or_eq_neg.mp hc2).resolve_left c,?_⟩
  have count : (insert C P).card = 3 := by
    rw [card_insert_of_notMem (fun h => fix_out hc (sub h)),card]
  have valid : insert C P ∈ modes C := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_insert C sub,count⟩,
      X,Y,px,py,neq,?_,?_⟩
    · intro U hu
      rcases mem_insert.mp hu with rfl|u
      · exact hc2
      · exact hs _ u
    · intro U
      constructor
      · intro mem
        rcases mem_insert.mp mem with rfl|hu
        · exact ⟨mem_insert_self _ _,c⟩
        · exact ⟨mem_insert_of_mem (sub hu),(diff _ (sub hu)).mp hu⟩
      · rintro ⟨mem,n⟩
        rcases mem_insert.mp mem with rfl|hu
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem ((diff U hu).mpr n)
  obtain ⟨⟨a,b⟩,hp,hg,eq⟩ := new_only hc valid (mem_insert_self _ _)
  have good : (a,b) ∈ fresh C := List.mem_filter.mpr ⟨mem_p.mpr hp,hg⟩
  obtain ⟨fa,fb,ab,_⟩ := mem2.mp hp
  have restrict (u : ℕ) (hu : u ∈ I) (r : row u ∈ two (a,b)) : u = i ∨ u = j := by
    have inF : row u ∈ insert C P := by rw [eq]; exact mem_insert_of_mem r
    have no : row u ≠ C := fun e => fix_out hc (e ▸ mem_image_of_mem _ hu)
    have pu := (mem_insert.mp inF).resolve_left no
    exact (hxy u hu).mp ((diff _ (mem_image_of_mem _ hu)).mp pu)
  have al := restrict _ (fam_sub fa) (mem_insert_self _ _)
  have bl := restrict _ (fam_sub fb) (mem_insert_of_mem (mem_singleton_self _))
  rcases al with ai|aj
  · left
    have bj : b = j := by omega
    rwa [← ai,← bj]
  · right
    have bi : b = i := by omega
    rwa [← aj,← bi]

end OV04
