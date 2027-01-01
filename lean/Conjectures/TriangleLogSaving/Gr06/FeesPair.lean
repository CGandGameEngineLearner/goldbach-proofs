import Conjectures.TriangleLogSaving.Gr06.Fees
import Conjectures.TriangleLogSaving.Gr06.Board

-- Paired version of our GQ05 Fees, based on our GL06 Fees.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV

private theorem armSize {N : ℕ} {v : V} (h : RangeData N v) (j : Fin 4) :
    (arms v).card = 7 := by
  have hc := (fees h j).2.2.1
  have hb := h.big
  have hh := h.hh
  have hs := h.ss
  have hd := h.ds
  have far : -H v ∉ rest v := by
    simp [rest,arms,Fin.exists_fin_succ,show D v 0 = 0 from rfl]
    omega
  have left : S v ∉ insert (-S v) (arms v) := by
    simp [arms,Fin.exists_fin_succ,show D v 0 = 0 from rfl]
    omega
  have right : -S v ∉ arms v := by
    simp [arms,Fin.exists_fin_succ,show D v 0 = 0 from rfl]
    omega
  rw [(fees h j).2.1,card_insert_of_notMem far,rest,card_insert_of_notMem left,
    card_insert_of_notMem right] at hc
  omega

theorem fees2 {N : ℕ} {v w : V} (h : RangeData N v) (h' : RangeData N w)
   (hs : H v + S v = H w + S w) (hd : D v = D w) (hne : S v ≠ S w) (j : Fin 4) :
   let F := fs v (idx j) ∪ fs w (idx j)
   let G := gs v (idx j) ∪ gs w (idx j)
   F ⊆ G ∧ G = insert (-H v) (insert (-H w) (more v (S w))) ∧
   G.card = 13 ∧ F.card = 7 ∧ (∀ a ∈ G, |a| ≤ 30*(N:ℤ)) ∧
   (∀ a ∈ arms v, a ∈ F ↔ a = D v j) := by
  intro F G
  obtain ⟨subV,gv,cgv,cfv,bv,av⟩ := fees h j
  obtain ⟨subW,gw,cgw,cfw,bw,aw⟩ := fees h' j
  have ha : arms w = arms v := by unfold arms; rw [hd]
  rw [ha,← hd] at aw
  have ig : gs v (idx j) ∩ gs w (idx j) = arms v := by
    ext a
    simp only [gv,gw,rest,mem_inter,mem_insert,ha]
    have := h.big
    have := h.hh
    have := h'.hh
    have := h.ss
    have := h'.ss
    by_cases hx : a ∈ arms v
    · simp [hx]
    refine ⟨fun hh => ?_, fun ha0 => (hx ha0).elim⟩
    rcases hh with ⟨h₁ | h₁ | h₁ | h₁, h₂ | h₂ | h₂ | h₂⟩ <;> first | contradiction | omega
  have ifs : fs v (idx j) ∩ fs w (idx j) = {D v j} := by
    ext a
    rw [mem_singleton]
    by_cases hx : a ∈ arms v
    · rw [mem_inter,av a hx,aw a hx,and_self]
    constructor
    · intro hm
      exact (hx (ig ▸ inter_subset_inter subV subW hm)).elim
    · rintro rfl
      exact (hx (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))).elim
  refine ⟨union_subset_union subV subW,?_,?_,?_,?_,?_⟩
  · ext a
    simp only [G,gv,gw,more,rest,ha,mem_union,mem_insert]
    tauto
  · have hh := card_union_add_card_inter (gs v (idx j)) (gs w (idx j))
    rw [ig,armSize h j,cgv,cgw] at hh
    unfold G
    omega
  · have hh := card_union_add_card_inter (fs v (idx j)) (fs w (idx j))
    rw [ifs,card_singleton,cfv,cfw] at hh
    unfold F
    omega
  · intro a hm
    exact (mem_union.mp hm).elim (bv a) (bw a)
  · intro a hx
    unfold F
    rw [mem_union,av a hx,aw a hx,or_self]

end PairV
