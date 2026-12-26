import Conjectures.TriangleLogSaving.Pb04.SwLift
import Conjectures.TriangleLogSaving.Pb04.SwSet4
import Conjectures.TriangleLogSaving.Pb04.SwSet2
import Conjectures.TriangleLogSaving.Pb04.SwSet8
import Conjectures.TriangleLogSaving.Pb04.SwSet9
import Conjectures.TriangleLogSaving.Pb04.SwScan
import Conjectures.TriangleLogSaving.Pb04.SwDeny

namespace F.Switch
open Finset Cup Cup.PB06

set_option maxRecDepth 65536 in
set_option maxHeartbeats 45000000 in
theorem enoughCases : ∀ p ∈ winners, p.1 ∈ tailIds →
    (p.1 = 4 ∧ p.2 ∈ Dual.S4.plan.group) ∨ (p.1 = 2 ∧ p.2 ∈ Dual.S2.plan.group) ∨
    (p.1 = 8 ∧ p.2 ∈ Dual.S8.plan.group) ∨ (p.1 = 9 ∧ p.2 ∈ Dual.S9.plan.group) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem ready {p : Move} (hp : p ∈ winners) : safe pos (B ∪ F.Switch.realize p) := by
  by_cases hi : p.1 ∈ tailIds
  · rcases enoughCases p hp hi with ⟨e,h⟩ | ⟨e,h⟩ | ⟨e,h⟩ | ⟨e,h⟩
    · exact restore hp (Dual.S4.valid h) (by decide +kernel) (by rw [e]; decide +kernel)
    · exact restore hp (Dual.S2.valid h) (by decide +kernel) (by rw [e]; decide +kernel)
    · exact restore hp (Dual.S8.valid h) (by decide +kernel) (by rw [e]; decide +kernel)
    · exact restore hp (Dual.S9.valid h) (by decide +kernel) (by rw [e]; decide +kernel)
  exact F.Switch.first hp (mem_sdiff.mpr ⟨(alphabet_test.2.2.2.2.1 p hp).1, hi⟩)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 45000000 in
theorem edits : ∀ p ∈ winners, (pick p).card = 15 ∧ masterIx \ pick p = {p.1} ∧
    pick p \ masterIx = {p.2} ∧ ((nz (pick p)).card = 6 ∨ (nz (pick p)).card = 7) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem distinctMoves : Set.InjOn F.Switch.realize (↑winners : Set Move) := by
  intro p hp q hq h
  have incl {p q : Move} (hp : p ∈ winners) (hq : q ∈ winners) (h : F.Switch.realize p = F.Switch.realize q) :
      pick p ⊆ pick q := by
    intro i hi
    have hi' : normRow i ∈ F.Switch.realize q := h ▸ (show normRow i ∈ F.Switch.realize p from mem_image_of_mem _ hi)
    obtain ⟨j,hj,e⟩ := mem_image.mp hi'
    exact (distinct (cover hq hj) (cover hp hi) e) ▸ hj
  have e := Subset.antisymm (incl hp hq h) (incl hq hp h.symm)
  apply Prod.ext
  · apply Finset.singleton_inj.mp
    rw [← (edits p hp).2.1,e,(edits q hq).2.1]
  · apply Finset.singleton_inj.mp
    rw [← (edits p hp).2.2.1,e,(edits q hq).2.2.1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem activeCheck : ∀ i ∈ alphabet, tag i ≠ 0 →
    Cup.coeff (side i) 0 ≠ 0 ∨ Cup.coeff (side i) 1 ≠ 0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem act_iff {i : ℕ} (hi : i ∈ alphabet) : F.Nine.live (normRow i) ↔ tag i ≠ 0 := by
  constructor
  · rintro ⟨f,hf,hne⟩ ht
    exact hne ((flip_at (ax hi) f).mpr (F.Nine.vanish f hf _ (F.Nine.quietAll (alphabet_test.1 _ hi) ht)))
  intro h
  rw [← normalized_side]
  rcases activeCheck i hi h with h|h
  · exact F.Nine.alive _ (j := 0) (by decide) h
  · exact F.Nine.alive _ (j := 1) (by decide) h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem counts {p : Move} (hp : p ∈ winners) : (F.Nine.act (F.Switch.realize p)).card = (nz (pick p)).card := by
  classical
  have e : F.Nine.act (F.Switch.realize p) = (nz (pick p)).image normRow := by
    ext C
    constructor
    · intro h
      obtain ⟨hu,hl⟩ := mem_filter.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(act_iff (cover hp hi)).mp hl⟩,rfl⟩
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hm,ht⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image_of_mem _ hm,(act_iff (cover hp hm)).mpr ht⟩
  rw [e]
  exact card_image_of_injOn (distinct.mono (fun _ hi => cover hp (mem_filter.mp hi).1))

def V : Finset ℕ := {12,80,83,86,90,119,132,142}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 45000000 in
theorem unusual : (winners.filter fun p => (nz (pick p)).card ≠ 7) = {(630,667),(441,667)} := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem special : F.Switch.realize (630,667) = insert V ((inserted ∪ fixedThree).erase {12,142}) ∧
    F.Switch.realize (441,667) = insert V ((inserted ∪ fixedThree).erase {83,119,132}) := by decide +kernel

open scoped Classical
noncomputable def adj := ((E.powersetCard 15).filter F.Nine.admiss).filter fun H =>
  ((inserted ∪ fixedThree) \ H).card = 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem result : adj = winners.image F.Switch.realize := by
  ext H
  constructor
  · intro h
    obtain ⟨hu,hd⟩ := mem_filter.mp h
    obtain ⟨hC,hg⟩ := mem_filter.mp hu
    obtain ⟨he,hsize⟩ := mem_powersetCard.mp hC
    obtain ⟨z,hz⟩ := encode_of_subset he
    obtain ⟨i,a,hi,ha,e⟩ := edit ((card_image_of_injOn hz.1).trans hsize) ((difference_card he hz).trans hd)
    have er : F.Switch.realize (i,a) = H := by rw [F.Switch.realize,← e,normalized he hz]
    have had : F.admissible H :=
      ⟨fun C hc => ⟨(mem_filter.mp (he hc)).2.1,(mem_filter.mp (he hc)).2.2.1⟩, hg.2⟩
    rcases options had hz he hi ha e with h|h
    · exact mem_image.mpr ⟨(i,a),h,er⟩
    exact (Neg.obstruction _ h (by rw [er]; exact hg.2.2.2)).elim
  intro h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  obtain ⟨z,hz,ez⟩ := encode hp
  have he := eligible hp
  have hd := difference_card he hz
  rw [ez,(edits p hp).2.1,card_singleton] at hd
  have hc := card_image_of_injOn hz.1
  rw [ez,(edits p hp).1] at hc
  have sepH := (sep_iff he hz).mpr (by rw [ez]; exact enough hp)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨he,hc.symm⟩,he,clean hp,sepH,ready hp⟩,hd.symm⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem conclusion : adj.card = 193 ∧ (adj.filter fun H => (F.Nine.act H).card ≠ 7) =
    {insert V ((inserted ∪ fixedThree).erase {12,142}),insert V ((inserted ∪ fixedThree).erase {83,119,132})} ∧
    ∀ H ∈ adj, (F.Nine.act H).card = 6 ∨ (F.Nine.act H).card = 7 := by
  rw [result,card_image_of_injOn distinctMoves]
  refine ⟨alphabet_test.2.2.2.2.2,?_,?_⟩
  · have eq : (winners.filter fun p => (F.Nine.act (F.Switch.realize p)).card ≠ 7) =
        (winners.filter fun p => (nz (pick p)).card ≠ 7) := by
      apply filter_congr
      intro p hp
      rw [counts hp]
    rw [filter_image,eq,unusual,image_insert,image_singleton,special.1,special.2]
  intro H h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  rw [counts hp]
  exact (edits p hp).2.2.2

end F.Switch
