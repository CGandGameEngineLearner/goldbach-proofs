import Conjectures.TriangleLogSaving.Ow02.Base

namespace OW02
open PairErasure Finset OV01 OV03

/- A positive common center already contradicts the requirement that
   no four cuts bisect the same positive mass. -/
set_option maxRecDepth 8192 in
theorem quad_bad {C E : Finset ℕ} (hc : C ∈ OU02.fixes) (he : E ∈ OU02.fixes)
    (hne : C ≠ E) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ij : i < j)
    (h : Balanced C E i j) : ¬ safe {C,E} := by
  classical
  intro ok
  obtain ⟨m,dom,a,b,c,e⟩ := h (fun _ => 0)
  have pm : Pos m := fun x hx => by simpa using dom x hx
  have old : ({row i,row j} : Rows) ⊆ M :=
    insert_subset_iff.mpr ⟨mem_image_of_mem _ hi,singleton_subset_iff.mpr (mem_image_of_mem _ hj)⟩
  have noE : E ∉ ({row i,row j} : Rows) := fun mem => fix_out he (old mem)
  have noC : C ∉ ({E,row i,row j} : Rows) := fun mem =>
    fix_out hc (old ((mem_insert.mp mem).resolve_left hne))
  have card : ({C,E,row i,row j} : Rows).card = 4 := by
    rw [card_insert_of_notMem noC,card_insert_of_notMem noE,
      card_pair (fun eq => ij.ne (inj hi hj eq))]
  have sub : ({C,E,row i,row j} : Rows) ⊆ M ∪ {C,E} := by
    rw [insert_subset_iff,insert_subset_iff]
    exact ⟨mem_union_right _ (mem_insert_self _ _),
      mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)),
      fun _ hu => mem_union_left _ (old hu)⟩
  have bad : ({C,E,row i,row j} : Rows) ∈ OU02.quads (M ∪ {C,E}) := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,card⟩,m,pm,?_⟩
    intro U hu
    rw [mem_insert,mem_insert,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact c
    · exact e
    · exact a
    · exact b
  unfold safe OU02.free at ok
  rw [ok] at bad
  exact notMem_empty _ bad

/- The old pair supplies a nonzero direction. Each of the four relevant
   observations vanishes at the center, and every other observation is
   unchanged along the direction. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
theorem clash_bad {C E : Finset ℕ} (hc : C ∈ OU02.fixes) (he : E ∈ OU02.fixes)
    {i j : ℕ} (hij : (i,j) ∈ doublets) (h : Balanced C E i j) : ¬ unique {C,E} := by
  have _ := hc
  have _ := he
  intro un
  obtain ⟨fi,fj,ij,_⟩ := mem2.mp hij
  obtain ⟨d,hd⟩ := dir2 fi fj ij
  obtain ⟨m,dom,a,b,c,e⟩ := h d
  have hw : Pos (fun x => m x + d x) :=
    fun x hx => neg_lt_iff_pos_add'.mp (abs_lt.mp (dom x hx)).1
  have hv : Pos (fun x => m x - d x) :=
    fun x hx => sub_pos.mpr (abs_lt.mp (dom x hx)).2
  have zero (U : Finset ℕ) (hu : U ∈ M ∪ {C,E}) : obs U m = 0 ∨ obs U d = 0 := by
    rcases mem_union.mp hu with old|added
    · obtain ⟨u,hu,eq⟩ := mem_image.mp old
      rw [← eq]
      by_cases nu : u = i ∨ u = j
      · rcases nu with hi | hj
        · rw [hi]
          exact Or.inl a
        · rw [hj]
          exact Or.inl b
      · exact Or.inr (not_ne_iff.mp (mt (hd u hu).mp nu))
    · rw [mem_insert,mem_singleton] at added
      rcases added with rfl|rfl
      · exact Or.inl c
      · exact Or.inl e
  have eq : ∀ x ∈ D, m x + d x = m x - d x := by
    apply un _ _ hw hv
    intro U hu
    rw [obs_plus,obs_minus]
    rcases zero U hu with z|z <;> rw [z] <;> ring
  apply (hd i (fam_sub fi)).mpr (Or.inl rfl)
  unfold lin
  apply sum_eq_zero
  intro x hx
  rw [show d x = 0 by linarith only [eq x hx]]
  simp

end OW02
