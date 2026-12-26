import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Geometry

namespace F
open Finset
open scoped Classical

namespace RF

def nodes : List ℕ := (List.range 175).filter fun i => decide (i ∉ L)

def four : Bool :=
  nodes.any fun a =>
    let nb := nodes.filter (Shield.adj a)
    nb.any fun b =>
      let nc := nb.filter (Shield.adj b)
      nc.any fun c => nc.any fun d => Shield.adj c d

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem missing : four = false := by decide +kernel

theorem in_nodes {i : ℕ} (hi : i ∈ I \ L) : i ∈ nodes :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hi).1),
    decide_eq_true (mem_sdiff.mp hi).2⟩

theorem no_four {a b c d : ℕ} (ha : a ∈ I \ L) (hb : b ∈ I \ L)
    (hc : c ∈ I \ L) (hd : d ∈ I \ L)
    (ab : Shield.adj a b = true) (ac : Shield.adj a c = true)
    (ad : Shield.adj a d = true) (bc : Shield.adj b c = true)
    (bd : Shield.adj b d = true) (cd : Shield.adj c d = true) : False := by
  suffices he : four = true by simp [missing] at he
  exact List.any_eq_true.mpr ⟨a,in_nodes ha,List.any_eq_true.mpr ⟨b,
    List.mem_filter.mpr ⟨in_nodes hb,ab⟩,List.any_eq_true.mpr ⟨c,
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨in_nodes hc,ac⟩,bc⟩,
    List.any_eq_true.mpr ⟨d,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨in_nodes hd,ad⟩,bd⟩,
    cd⟩⟩⟩⟩

theorem base_empty : free B := by
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  obtain ⟨hS,m,pos,hz⟩ := mem_filter.mp hs
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
  obtain ⟨X,hX⟩ := card_pos.mp (show 0 < S.card by omega)
  have he : (S.erase X).card = 3 := by rw [card_erase_of_mem hX,hcard]
  obtain ⟨Y,Z,W,hyz,hyw,hzw,hrest⟩ := card_eq_three.mp he
  have hY : Y ∈ S.erase X := by rw [hrest]; simp
  have hZ : Z ∈ S.erase X := by rw [hrest]; simp
  have hW : W ∈ S.erase X := by rw [hrest]; simp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (hsub hX)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (hsub (mem_erase.mp hY).2)
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (hsub (mem_erase.mp hZ).2)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp (hsub (mem_erase.mp hW).2)
  have za := hz _ hX
  have zb := hz _ (mem_erase.mp hY).2
  have zc := hz _ (mem_erase.mp hZ).2
  have zd := hz _ (mem_erase.mp hW).2
  exact no_four ha hb hc hd (Shield.adj_ok pos za zb (mem_erase.mp hY).1.symm)
    (Shield.adj_ok pos za zc (mem_erase.mp hZ).1.symm)
    (Shield.adj_ok pos za zd (mem_erase.mp hW).1.symm)
    (Shield.adj_ok pos zb zc hyz) (Shield.adj_ok pos zb zd hyw)
    (Shield.adj_ok pos zc zd hzw)

end RF

theorem free_iff {V : Finset ℕ} (hv : small V) : free (insert V B) ↔ ¬ risk V := by
  constructor
  · rintro h ⟨S,hS,m,pos,ev,hz⟩
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    have hn : V ∉ S := fun he => hv.2.1 (hs he)
    have he : insert V S ∈ quads (insert V B) := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_insert V hs, ?_⟩,m,pos,?_⟩
      · rw [card_insert_of_notMem hn,hc]
      · intro C hC
        rcases mem_insert.mp hC with rfl | hm
        · exact ev
        · exact hz C hm
    exact (eq_empty_iff_forall_notMem.mp h) _ he
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨hS,m,pos,hz⟩ := mem_filter.mp hs
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hS
    by_cases e : V ∈ S
    · apply h
      refine ⟨S.erase V,mem_powersetCard.mpr ⟨?_,?_⟩,m,pos,hz _ e,
        fun C hC => hz C (mem_erase.mp hC).2⟩
      · intro C hC
        obtain ⟨hne,hin⟩ := mem_erase.mp hC
        exact (mem_insert.mp (hsub hin)).resolve_left hne
      · rw [card_erase_of_mem e,hc]
    · apply (eq_empty_iff_forall_notMem.mp RF.base_empty) S
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,hc⟩,m,pos,hz⟩
      intro C hC
      exact (mem_insert.mp (hsub hC)).resolve_left (fun he => e (he ▸ hC))

end F
