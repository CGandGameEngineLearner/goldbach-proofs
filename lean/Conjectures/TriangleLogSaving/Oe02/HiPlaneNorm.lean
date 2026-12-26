import Conjectures.TriangleLogSaving.Oe02.HiPlaneDefs

namespace OE.Hi
open Finset
variable {U Y : ℕ → ℕ} {S : Finset ℕ}

lemma anchors (h : Model U Y S) (hz : 3 ≤ (Z Y).card) :
    ∃ a b : ℕ, a ∈ Z Y ∧ b ∈ Z Y ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      (obj U Y a, obj U Y b) ∈ bases := by
  let A := (Z Y).erase 0
  have hm : 0 ∈ Z Y := mem_filter.mpr ⟨mem_range.mpr (by decide),yi0 h⟩
  have hc : 2 ≤ A.card := by unfold A; rw [card_erase_of_mem hm]; omega
  have hn : A.Nonempty := card_pos.mp (by omega)
  let a := A.min' hn
  have ha : a ∈ A := A.min'_mem hn
  let B := A.erase a
  have hn' : B.Nonempty := card_pos.mp (by unfold B; rw [card_erase_of_mem ha]; omega)
  let b := B.min' hn'
  have hb : b ∈ B := B.min'_mem hn'
  obtain ⟨ha0, haZ⟩ := mem_erase.mp ha
  obtain ⟨hbne, hbA⟩ := mem_erase.mp hb
  obtain ⟨hb0, hbZ⟩ := mem_erase.mp hbA
  have ha1 := mem_range.mp (mem_filter.mp haZ).1
  have hb1 := mem_range.mp (mem_filter.mp hbZ).1
  have hzab : a ^^^ b ∈ Z Y := by
    refine mem_filter.mpr ⟨mem_range.mpr (lim ha1 hb1),?_⟩
    rw [h.yxor _ ha1 _ hb1,(mem_filter.mp haZ).2,(mem_filter.mp hbZ).2,Nat.xor_self]
  have hne1 : a ^^^ b ≠ a := by
    intro hh
    have hh' := congrArg (fun i => a ^^^ i) hh
    exact hb0 (by simpa using hh')
  have hne2 : a ^^^ b ≠ b := by
    intro hh
    have hh' := congrArg (fun i => i ^^^ b) hh
    exact ha0 (by simpa using hh')
  have hmem : a ^^^ b ∈ B := mem_erase.mpr ⟨hne1,mem_erase.mpr
    ⟨fun he => hbne (Nat.xor_eq_zero_iff.mp he).symm,hzab⟩⟩
  have hab : a < b := lt_of_le_of_ne (A.min'_le b hbA) (Ne.symm hbne)
  have hab' : b < a ^^^ b := lt_of_le_of_ne (B.min'_le _ hmem) (Ne.symm hne2)
  refine ⟨a,b,haZ,hbZ,ha0,hb0,Ne.symm hbne,?_⟩
  unfold bases
  refine List.mem_flatMap.mpr ⟨obj U Y a, zs_mem h haZ ha0, ?_⟩
  refine List.mem_map.mpr ⟨obj U Y b, List.mem_filter.mpr ⟨zs_mem h hbZ hb0,?_⟩,rfl⟩
  rw [ordered, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨decide_eq_true hab,decide_eq_true hab'⟩,agrees_obj h ha1 hb1⟩

lemma preferred (h : Model U Y S) {a b e : ℕ} (ha : a ∈ Z Y) (hb : b ∈ Z Y)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) (he : e ∈ few Y 3) :
    ∃ r ∈ few Y 3, Y r = Y e ∧ pref (obj U Y a) (obj U Y b) r = true ∧
      fits (obj U Y a) (obj U Y b) (obj U Y r) = true := by
  let W := L.filter fun t => Y t = Y e
  have hn : W.Nonempty := ⟨e,mem_filter.mpr ⟨(mem_filter.mp he).1,rfl⟩⟩
  let r := W.min' hn
  have hr : r ∈ W := W.min'_mem hn
  obtain ⟨hrL,hre⟩ := mem_filter.mp hr
  have hr16 := mem_range.mp hrL
  have ha1 := mem_range.mp (mem_filter.mp ha).1
  have hb1 := mem_range.mp (mem_filter.mp hb).1
  have heq : r ∈ few Y 3 := mem_filter.mpr ⟨hrL,by rw [hre]; exact (mem_filter.mp he).2⟩
  have least (x : ℕ) (hl : x < 16) (hy : Y x = 0) (hx : x ≠ 0) : r < r ^^^ x := by
    have hW : r ^^^ x ∈ W := by
      refine mem_filter.mpr ⟨mem_range.mpr (lim hr16 hl),?_⟩
      rw [h.yxor _ hr16 _ hl,hy,Nat.xor_zero,hre]
    refine lt_of_le_of_ne (W.min'_le _ hW) ?_
    intro hh
    have hh' := congrArg (fun t => r ^^^ t) hh.symm
    exact hx (by simpa using hh')
  refine ⟨r,heq,hre,?_,?_⟩
  · rw [pref,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨decide_eq_true (least a ha1 (mem_filter.mp ha).2 ha0),
      decide_eq_true (least b hb1 (mem_filter.mp hb).2 hb0)⟩,decide_eq_true ?_⟩
    refine least (a ^^^ b) (lim ha1 hb1) ?_ (fun h => hab (Nat.xor_eq_zero_iff.mp h))
    rw [h.yxor _ ha1 _ hb1,(mem_filter.mp ha).2,(mem_filter.mp hb).2,Nat.xor_self]
  · rw [fits,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨agrees_obj h ha1 hr16, agrees_obj h hb1 hr16⟩,neighbor_obj h ha1 hb1 hr16⟩

end OE.Hi
