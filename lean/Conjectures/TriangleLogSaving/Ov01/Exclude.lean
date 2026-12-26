import Conjectures.TriangleLogSaving.Ov01.Model
import Conjectures.TriangleLogSaving.Ov01.Necessary

namespace OV01
open PairErasure Finset

set_option maxRecDepth 8192 in
private theorem exact_edge {F : Finset (Finset ℕ)} (h : Exact F)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ij : i < j)
    (fi : row i ∈ F) (fj : row j ∈ F) : edge i j = true := by
  obtain ⟨w,v,hw,hv,_,hs,hf⟩ := h
  have z0 (C : Finset ℕ) (hc : C ∈ F) : obs C (fun x => w x + v x) = 0 := by
    obtain ⟨hm,ne⟩ := (hf C).mp hc
    rw [obs_plus, (sq_eq_sq_iff_eq_or_eq_neg.mp (hs C hm)).resolve_left ne]
    exact neg_add_cancel _
  exact edge_of_zero hi hj ij.ne (fun x hx => add_pos (hw x hx) (hv x hx)) (z0 _ fi) (z0 _ fj)

set_option maxRecDepth 8192 in
private theorem exact_dir {F : Finset (Finset ℕ)} (h : Exact F) :
    ∃ d : ℕ → ℝ, ∀ i ∈ I, lin d i ≠ 0 ↔ row i ∈ F := by
  obtain ⟨w,v,_,_,_,_,hf⟩ := h
  refine ⟨fun x => w x - v x, ?_⟩
  intro i hi
  change obs (row i) (fun x => w x - v x) ≠ 0 ↔ _
  rw [obs_minus,ne_eq,sub_eq_zero,hf]
  exact (and_iff_right (show row i ∈ M from mem_image_of_mem _ hi)).symm

set_option maxRecDepth 8192 in
theorem only2 {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hij : i < j) (h : Exact (two (i,j))) :
    (i,j) ∈ doublets := by
  have fi : row i ∈ two (i,j) := mem_insert_self _ _
  have fj : row j ∈ two (i,j) := mem_insert_of_mem (mem_singleton_self _)
  have left : row i ∈ M := mem_image_of_mem _ hi
  have right : row j ∈ M := mem_image_of_mem _ hj
  have ne : row i ≠ row j := fun e => hij.ne (inj hi hj e)
  have bad : ¬ Full (M \ {row i,row j}) := by
    obtain ⟨w,v,_,_,hne,_,hf⟩ := h
    intro full
    apply hne
    have hd : ∀ x ∈ D, w x - v x = 0 := by
      apply full (fun x => w x - v x)
      intro C hc
      obtain ⟨hm,no⟩ := mem_sdiff.mp hc
      rw [obs_minus,sub_eq_zero]
      exact by_contra fun diff => no ((hf C).mpr ⟨hm,diff⟩)
    exact fun x hx => sub_eq_zero.mp (hd x hx)
  obtain ⟨a,b⟩ := (criterion left right ne).mp bad
  exact mem2.mpr ⟨(mem_family hi).mp a,(mem_family hj).mp b,hij,exact_edge h hi hj hij fi fj⟩

set_option maxRecDepth 8192 in
theorem only3 {i j k : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hij : i < j) (hjk : j < k) (h : Exact (three (i,j,k))) : (i,j,k) ∈ triplets := by
  have fi : row i ∈ three (i,j,k) := mem_insert_self _ _
  have fj : row j ∈ three (i,j,k) := mem_insert_of_mem (mem_insert_self _ _)
  have fk : row k ∈ three (i,j,k) := mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  refine mem3.mpr ⟨hi,hj,hk,hij,hjk,exact_edge h hi hj hij fi fj,
    exact_edge h hi hk (hij.trans hjk) fi fk,exact_edge h hj hk hjk fj fk,?_⟩
  obtain ⟨d,hd⟩ := exact_dir h
  apply must_pass hi hj hk hij hjk d
  intro u hu
  have same {a : ℕ} (ha : a ∈ I) : row u = row a ↔ u = a := ⟨inj hu ha,congrArg row⟩
  rw [hd u hu,three,mem_insert,mem_insert,mem_singleton,same hi,same hj,same hk]

end OV01
