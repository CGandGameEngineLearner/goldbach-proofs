import Conjectures.Cuts.Refute49d428871f026481babf6370.HiIndex
import Conjectures.TriangleLogSaving.Oe03.HiLine
import Conjectures.TriangleLogSaving.Oe02.HiPlane

namespace RH.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S : Finset ℕ}


def Checked : Prop := ∀ a ∈ zs, directory a ∧ testLine a = true

lemma link_obj (h : O3.Model U Y S) {a b c : ℕ}
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (hne : Y b ≠ Y c) :
    link (obj U Y a) (obj U Y b) (obj U Y c) = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨bne_iff_ne.mpr hne,O3.Hi.agrees_obj h hb hc⟩,O3.Hi.neighbor_obj h ha hb hc⟩

lemma clear_obj (h : O3.Model U Y S) {a b c d : ℕ}
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16)
    (ht : clear (obj U Y a) (obj U Y b) (obj U Y c) (obj U Y d) = true) :
    Y d = Y c ∨ Y d = Y b ∨ Y d = Y b ^^^ Y c := by
  have hl : count (Y b ||| Y c ||| Y d) ≤ 6 := by
    apply le_trans _ h.small
    apply card_le_card
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    rw [Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at ht
    rcases ht with (ht|ht)|ht
    · exact h.sub b hb (mem_filter.mpr ⟨hx,ht⟩)
    · exact h.sub c hc (mem_filter.mpr ⟨hx,ht⟩)
    · exact h.sub d hd (mem_filter.mpr ⟨hx,ht⟩)
  rw [clear,O3.Hi.enters_obj h ha hb hc hd] at ht
  simpa only [obj,not_lt.mpr hl,decide_false,Bool.not_true,Bool.or_false,
    Bool.or_eq_true,beq_iff_eq,or_assoc] using ht

lemma anchor (h : O3.Model U Y S) (hz : (Z Y).card = 2) :
    ∃ a ∈ Z Y, a ≠ 0 := by
  have hm : 0 ∈ Z Y := mem_filter.mpr ⟨mem_range.mpr (by decide),O3.Hi.yi0 h⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((Z Y).erase 0).card by
    rw [card_erase_of_mem hm,hz]; decide)
  exact ⟨a,(mem_erase.mp ha).2,(mem_erase.mp ha).1⟩

lemma lift_cloud (h : O3.Model U Y S) (ready : Checked) {a i : ℕ}
    (ha : a ∈ Z Y) (ha0 : a ≠ 0) (hi : i ∈ few Y 3) :
    ∃ b ∈ few Y 3, ∃ l : List ℕ,
      Y b = Y i ∧ l.length = count (Y b) ∧ mask l = Y b ∧
        (l,obj U Y b) ∈ rowsAt (obj U Y a) := by
  obtain ⟨b,hb,eb,ht⟩ := O3.Hi.rep h ha ha0 hi
  have ha1 := mem_range.mp (mem_filter.mp ha).1
  have hb1 := (O3.Hi.few_elem h hb).1
  obtain ⟨l,hl,hm,hc⟩ := O3.Hi.triple_mem h hb
  refine ⟨b,hb,l,eb,hc,mask_cell hm,?_⟩
  rw [← (ready _ (O3.Hi.zs_mem h ha ha0)).1.1]
  apply List.mem_flatMap.mpr
  refine ⟨l,hl,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hm,?_⟩,rfl⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ht,O3.Hi.agrees_obj h ha1 hb1⟩

lemma point_present {a b : Atom} (hu : directory a) {l : List ℕ}
    (hm : (l,b) ∈ rowsAt a) {x : ℕ} (hx : x ∈ l) : b ∈ aroundPt a x := by
  obtain ⟨k,hk,he⟩ := List.mem_map.mp hm
  have ht := List.all_eq_true.mp hu.2 k hk
  rw [occurs,he] at ht
  exact List.mem_map.mpr ⟨k,List.contains_iff_mem.mp (List.all_eq_true.mp ht x hx),
    congrArg Prod.snd he⟩

lemma nearby (h : O3.Model U Y S) (hz : (Z Y).card = 2)
    {a b c : ℕ} {l r : List ℕ} (ha : a < 16) (hb : b ∈ few Y 3) (hc : c ∈ few Y 3)
    (hdir : directory (obj U Y a)) (hlen : l.length = count (Y b))
    (hml : mask l = Y b) (hmr : mask r = Y c)
    (hmc : (r,obj U Y c) ∈ rowsAt (obj U Y a)) (hne : Y b ≠ Y c)
    (hx : count (Y b) ≤ 2 ∨ ¬(few Y 2).Nonempty) :
    obj U Y c ∈ touches (obj U Y a) (l,obj U Y b) := by
  refine List.mem_filter.mpr ⟨?_,link_obj h ha
    (O3.Hi.few_elem h hb).1 (O3.Hi.few_elem h hc).1 hne⟩
  simp only [aroundRow,hlen]
  split
  · exact List.mem_map.mpr ⟨_,hmc,rfl⟩
  next hh =>
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (O3.Hi.collide h hz (hx.resolve_left hh) hb hc)
    apply List.mem_flatMap.mpr
    refine ⟨x,(mask_bit l _).mp ?_,point_present hdir hmc ((mask_bit r _).mp ?_)⟩
    · rw [hml];exact (mem_filter.mp hx).2
    · rw [hmr];exact (mem_filter.mp hx').2

lemma no_third (h : O3.Model U Y S) (ready : Checked) (hz : (Z Y).card = 2)
    {i j : ℕ} (hi : i ∈ few Y 3) (hj : j ∈ few Y 3) (hne : Y i ≠ Y j)
    (hx : count (Y i) ≤ 2 ∨ ¬(few Y 2).Nonempty) :
    ∀ k ∈ few Y 3, Y k = Y j ∨ Y k = Y i ∨ Y k = Y i ^^^ Y j := by
  intro k hk
  by_cases hek : Y i = Y k
  · exact .inr (.inl hek.symm)
  obtain ⟨a,ha,ha0⟩ := anchor h hz
  have ha1 := mem_range.mp (mem_filter.mp ha).1
  obtain ⟨ha',hu⟩ := ready _ (O3.Hi.zs_mem h ha ha0)
  obtain ⟨b,hb,l,eb,hl,hml,ml⟩ := lift_cloud h ready ha ha0 hi
  obtain ⟨c,hc,r,ec,_,hmr,mr⟩ := lift_cloud h ready ha ha0 hj
  obtain ⟨d,hd,s,ed,_,hms,ms⟩ := lift_cloud h ready ha ha0 hk
  have hx' : count (Y b) ≤ 2 ∨ ¬(few Y 2).Nonempty := by rwa [eb]
  have mc := nearby h hz ha1 hb hc ha' hl hml hmr mr (by rwa [eb,ec]) hx'
  have md := nearby h hz ha1 hb hd ha' hl hml hms ms (by rwa [eb,ed]) hx'
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hu _ ml) _ mc) _ md
  rw [←eb,←ec,←ed]
  exact clear_obj h ha1 (O3.Hi.few_elem h hb).1 (O3.Hi.few_elem h hc).1
    (O3.Hi.few_elem h hd).1 hh

end RH.Hi

