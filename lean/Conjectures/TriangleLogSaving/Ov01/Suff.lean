import Conjectures.TriangleLogSaving.Ov01.Model

namespace OV01
open PairErasure Finset

/- Move in opposite directions from a positive center. The support of
   the direction gives precisely the observations which change sign. -/
set_option maxRecDepth 8192 in
private lemma from_direction {F : Finset (Finset ℕ)} (sub : F ⊆ M)
    (ne : F.Nonempty) {m d : ℕ → ℝ}
    (dom : ∀ x ∈ D, |d x| < m x) (zero : ∀ C ∈ F, obs C m = 0)
    (dir : ∀ i ∈ I, lin d i ≠ 0 ↔ row i ∈ F) : Exact F := by
  let w (x : ℕ) := m x + d x
  let v (x : ℕ) := m x - d x
  have support (C : Finset ℕ) (hc : C ∈ M) : obs C d ≠ 0 ↔ C ∈ F := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    exact dir i hi
  have changed (C : Finset ℕ) (hc : C ∈ M) : obs C w ≠ obs C v ↔ C ∈ F := by
    rw [← support C hc]
    unfold w v
    rw [obs_plus,obs_minus]
    constructor
    · intro ne eq
      apply ne
      rw [eq,add_zero,sub_zero]
    · intro ne eq
      exact ne (by linarith only [eq])
  refine ⟨w,v,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact neg_lt_iff_pos_add'.mp (abs_lt.mp (dom x hx)).1
  · intro x hx
    exact sub_pos.mpr (abs_lt.mp (dom x hx)).2
  · intro he
    obtain ⟨C,hc⟩ := ne
    apply (changed C (sub hc)).mpr hc
    unfold obs
    exact sum_congr rfl fun x hx => by rw [he x hx]
  · intro C hc
    by_cases h : C ∈ F
    · unfold w v
      rw [obs_plus,obs_minus,zero C h]
      ring
    · rw [not_ne_iff.mp (mt (changed C hc).mp h)]
  · intro C
    exact ⟨fun hc => ⟨sub hc,(changed C (sub hc)).mpr hc⟩,
      fun h => (changed C h.1).mp h.2⟩

private lemma row_iff {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) : row i = row j ↔ i = j :=
  ⟨inj hi hj,congrArg row⟩

set_option maxRecDepth 8192 in
theorem gives2 {i j : ℕ} (h : (i,j) ∈ doublets) :
    two (i,j) ⊆ M ∧ (two (i,j)).card = 2 ∧ Exact (two (i,j)) := by
  obtain ⟨fi,fj,ij,e⟩ := mem2.mp h
  have hi := fam_sub fi
  have hj := fam_sub fj
  obtain ⟨d,hd⟩ := dir2 fi fj ij
  obtain ⟨m,dom,a,b⟩ := center_two (center2_bits hi hj e) d
  have sub : ({row i,row j} : Finset (Finset ℕ)) ⊆ M := by
    intro C hc
    rcases mem_insert.mp hc with rfl|h
    · exact mem_image_of_mem _ hi
    · rw [mem_singleton] at h
      exact h.symm ▸ mem_image_of_mem _ hj
  refine ⟨sub,card_pair (fun eq => ij.ne (inj hi hj eq)),?_⟩
  apply from_direction sub ⟨row i,mem_insert_self _ _⟩ dom (m := m)
  · intro C hc
    rw [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl
    · exact a
    · exact b
  · intro u hu
    rw [hd u hu,mem_insert,mem_singleton,row_iff hu hi,row_iff hu hj]

set_option maxRecDepth 8192 in
theorem gives3 {i j k : ℕ} (h : (i,j,k) ∈ triplets) (hc : certified i j k) :
    three (i,j,k) ⊆ M ∧ (three (i,j,k)).card = 3 ∧ Exact (three (i,j,k)) := by
  obtain ⟨hi,hj,hk,ij,jk,_⟩ := mem3.mp h
  obtain ⟨he,ht,hn,par⟩ := hc
  obtain ⟨d,hd⟩ := dir3 hi hj hk ij jk he ht hn
  obtain ⟨m,dom,a,b,c⟩ := center_three (center3_bits hi hj hk par) d
  have sub : ({row i,row j,row k} : Finset (Finset ℕ)) ⊆ M := by
    intro C hC
    rw [mem_insert,mem_insert,mem_singleton] at hC
    rcases hC with rfl|rfl|rfl
    · exact mem_image_of_mem _ hi
    · exact mem_image_of_mem _ hj
    · exact mem_image_of_mem _ hk
  refine ⟨sub,card_triple_eq_three_iff.mpr ⟨fun eq => ij.ne (inj hi hj eq),
    fun eq => (ij.trans jk).ne (inj hi hk eq),fun eq => jk.ne (inj hj hk eq)⟩,?_⟩
  apply from_direction sub ⟨row i,mem_insert_self _ _⟩ dom (m := m)
  · intro C hC
    rw [mem_insert,mem_insert,mem_singleton] at hC
    rcases hC with rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
  · intro u hu
    rw [hd u hu,mem_insert,mem_insert,mem_singleton,row_iff hu hi,row_iff hu hj,row_iff hu hk]

end OV01
