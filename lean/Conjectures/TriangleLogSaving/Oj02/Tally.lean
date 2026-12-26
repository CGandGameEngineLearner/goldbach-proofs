import Conjectures.TriangleLogSaving.Oj02.Bridge
import Conjectures.TriangleLogSaving.Oj02.Nec
import Conjectures.TriangleLogSaving.Oj02.Sep
import Conjectures.TriangleLogSaving.Oj02.Packed
import Conjectures.TriangleLogSaving.Oj02.Split

namespace OJ
open Finset
open scoped Classical

private theorem tally_sum (b : Bool) (c : ℕ → ℕ) (hl : (last.map bitsView).Nodup)
    (hr : rules b 175 = (last.map bitsView).toFinset) (hs : ∀ m ∈ last, bitsView m ⊆ X)
    (hc : ∀ m ∈ last, (Cover.fam (rules b) (G.erase 175) (X \ bitsView m)).card = c m) :
    (Cover.fam (rules b) G X).card = (last.map c).sum := by
  have hi : 175 ∈ G := mem_insert_self _ _
  rw [Cover.slot hi,hr,List.sum_toFinset _ hl,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  dsimp only [Function.comp]
  rw [ite_eq_left (hs m hm)]
  exact hc m hm

private theorem tally_last (hr : rules true 175 = (last.map bitsView).toFinset)
    (hs : ∀ m ∈ last, bitsView m ⊆ X)
    (hd : ∀ m ∈ last,
      (Cover.fam (rules true) (G.erase 175) (X \ bitsView m)).card = Pack.result m) :
    (X.powerset.filter fun t => ∃ g ∈ Cover.fam (rules true) G X, (175,t) ∈ g) =
      ((last.filter fun m => Pack.result m != 0).map bitsView).toFinset := by
  have hi : 175 ∈ G := mem_insert_self _ _
  have hp : ∀ m ∈ last, (Pack.result m != 0) = true ↔
      ∃ g ∈ Cover.fam (rules true) G X, (175,bitsView m) ∈ g := by
    intro m hm
    have he : bitsView m ∈ rules true 175 := by
      rw [hr,List.mem_toFinset]
      exact List.mem_map_of_mem hm
    rw [bne_iff_ne, ← hd m hm, ← Cover.fixed_card hi (hs m hm) he,
      ← Nat.pos_iff_ne_zero,card_pos]
    exact ⟨fun ⟨g,hg⟩ => ⟨g,mem_filter.mp hg⟩,fun ⟨g,hg,h⟩ => ⟨g,mem_filter.mpr ⟨hg,h⟩⟩⟩
  ext t
  rw [mem_filter,mem_powerset,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨_,g,hg,ht⟩
    have he : t ∈ rules true 175 := ((Cover.fam_iff.mp hg).1 (175,t) ht).2.2
    rw [hr,List.mem_toFinset,List.mem_map] at he
    obtain ⟨m,hm,rfl⟩ := he
    exact ⟨m,List.mem_filter.mpr ⟨hm,(hp m hm).mpr ⟨g,hg,ht⟩⟩,rfl⟩
  · rintro ⟨m,hm,rfl⟩
    obtain ⟨h,hn⟩ := List.mem_filter.mp hm
    exact ⟨hs m h,(hp m h).mp hn⟩

theorem tally (h0 : (last.map Alg.fullCount).sum = 15707520)
    (h1 : (last.map Pack.result).sum = 34924)
    (h2 : (last.filter (fun m => Pack.result m != 0)).length = 68)
    (hl : (last.map bitsView).Nodup)
    (hr : ∀ b, rules b 175 = (last.map bitsView).toFinset)
    (hs : ∀ m ∈ last, bitsView m ⊆ X)
    (hc : ∀ m ∈ last, (Cover.fam (rules false) (G.erase 175) (X \ bitsView m)).card =
      Alg.fullCount m)
    (hd : ∀ m ∈ last, (Cover.fam (rules true) (G.erase 175) (X \ bitsView m)).card =
      Pack.result m) :
    allG.card = 15707520 ∧ survivors.card = 34924 ∧
      (X.powerset.filter fun t => ∃ g ∈ survivors, (175,t) ∈ g).card = 68 := by
  have he : survivors = Cover.fam (rules true) G X :=
    surv_eq fun f hv => ⟨nec f hv,suff f hv⟩
  rw [all_eq,he]
  refine ⟨(tally_sum false _ hl (hr false) hs hc).trans h0,
    (tally_sum true _ hl (hr true) hs hd).trans h1,?_⟩
  have hn : ((last.filter fun m => Pack.result m != 0).map bitsView).Nodup :=
    hl.sublist (List.filter_sublist.map _)
  rw [tally_last (hr true) hs hd,List.toFinset_card_of_nodup hn,List.length_map]
  exact h2
end OJ
