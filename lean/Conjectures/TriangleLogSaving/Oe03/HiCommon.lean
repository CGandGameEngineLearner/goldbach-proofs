import Conjectures.TriangleLogSaving.Oe03.HiGeom

namespace O3.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S M : Finset ℕ}

lemma cell_mem (h : Model U Y S) {i : ℕ} (hi : i < 16) (hi0 : i ≠ 0)
    {l : List ℕ} (hn : l.Nodup) (he : l.toFinset = support (Y i)) :
    obj U Y i ∈ cells l := by
  have hb (t : ℕ) (ht : t ∈ l) : t < 175 := by
    have hl := List.mem_toFinset.mpr ht
    rw [he] at hl
    exact mem_range.mp (h.ssub (h.sub i hi hl))
  obtain ⟨⟨j,hj,hz⟩,_⟩ := h.lift i hi l hn he
  obtain ⟨hw,ht⟩ := w_spec i (mem_range.mpr hi)
  have hpop : pop (U i) = w i := by rw [hw, pop_eq, pop_eq, h.weight i hi]
  unfold cells atomsAt
  refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,?_⟩
  dsimp only
  rw [g_fold l hb,c_spec j (mem_range.mpr hj),← hz,hpop, mask_eq (h.ybound i hi) he]
  exact List.mem_map.mpr ⟨i,ht hi0,rfl⟩

lemma zs_mem (h : Model U Y S) {i : ℕ} (hi : i ∈ Z Y) (hi0 : i ≠ 0) :
    obj U Y i ∈ zs := by
  obtain ⟨hi,hz⟩ := mem_filter.mp hi
  apply cell_mem h (mem_range.mp hi) hi0 (List.nodup_nil)
  simp [hz,support]

lemma few_elem (h : Model U Y S) {i n : ℕ} (hi : i ∈ few Y n) :
    i < 16 ∧ i ≠ 0 ∧ Y i ≠ 0 ∧ count (Y i) ≤ n := by
  obtain ⟨hi,hn,hc⟩ := mem_filter.mp hi
  exact ⟨mem_range.mp hi, by rintro rfl; exact hn (yi0 h), hn, hc⟩

lemma triple_mem (h : Model U Y S) {i : ℕ} (hi : i ∈ few Y 3) :
    ∃ l ∈ triples 0, obj U Y i ∈ cells l ∧ l.length = count (Y i) := by
  obtain ⟨hi,hi0,hn,hc⟩ := few_elem h hi
  let l := (support (Y i)).sort (· ≤ ·)
  have he : l.toFinset = support (Y i) := by simp [l]
  have hp : l.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hnd : l.Nodup := hp.imp (fun h => ne_of_lt h)
  have hl : l.length = count (Y i) := by simp [l,count]
  refine ⟨l, mem_triples 0 l hp ?_ (by rw [hl]; exact count_pos h hi hn) (hl.trans_le hc)
    (h.lift i hi l hnd he).2, cell_mem h hi hi0 hnd he, hl⟩
  intro j hj
  have hmem := List.mem_toFinset.mpr hj
  rw [he] at hmem
  exact mem_range.mp (h.ssub (h.sub i hi hmem))

lemma ss_mem (h : Model U Y S) {i : ℕ} (hi : i ∈ few Y 2) :
    obj U Y i ∈ ss := by
  obtain ⟨hi,hi0,hn,hc⟩ := few_elem h hi
  let l := (support (Y i)).sort (· ≤ ·)
  have he : l.toFinset = support (Y i) := by simp [l]
  have hp : l.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hnd : l.Nodup := hp.imp (fun h => ne_of_lt h)
  have hl : l.length = count (Y i) := by simp [l,count]
  refine List.mem_flatMap.mpr ⟨l, short_spec hp ?_ (by rw [hl]; exact count_pos h hi hn)
      (hl.trans_le hc) (h.lift i hi l hnd he).2, cell_mem h hi hi0 hnd he⟩
  intro j hj
  have hmem := List.mem_toFinset.mpr hj
  rw [he] at hmem
  exact h.ssub (h.sub i hi hmem)

lemma agrees_obj (h : Model U Y S) {i j : ℕ} (hi : i < 16) (hj : j < 16) :
    agrees (obj U Y i) (obj U Y j) = true := by
  unfold agrees obj
  dsimp only
  rw [beq_iff_eq, ← h.xor _ hi _ hj, (w_spec _ (mem_range.mpr (lim hi hj))).1,
      pop_eq, pop_eq, h.weight _ (lim hi hj)]

lemma plus_obj (h : Model U Y S) {a b : ℕ} (ha : a < 16) (hb : b < 16) :
    plus (obj U Y a) (obj U Y b) = obj U Y (a ^^^ b) := by
  simp only [plus,obj,h.xor a ha b hb,h.yxor a ha b hb]

lemma enters_obj (h : Model U Y S) {a b c d : ℕ}
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) :
    enters (obj U Y a) (obj U Y b) (obj U Y c) (obj U Y d) = true := by
  unfold enters
  rw [plus_obj h ha hb, plus_obj h ha hc, plus_obj h hb hc, plus_obj h (lim ha hb) hc]
  simp only [agrees_obj h ha hd, agrees_obj h hb hd, agrees_obj h hc hd,
    agrees_obj h (lim ha hb) hd, agrees_obj h (lim ha hc) hd, agrees_obj h (lim hb hc) hd,
    agrees_obj h (lim (lim ha hb) hc) hd, Bool.and_self]

lemma neighbor_obj (h : Model U Y S) {a b c : ℕ}
    (ha : a < 16) (hb : b < 16) (hc : c < 16) :
    agrees (plus (obj U Y a) (obj U Y b)) (obj U Y c) = true := by
  rw [plus_obj h ha hb]
  exact agrees_obj h (lim ha hb) hc

lemma rep (h : Model U Y S) {a b : ℕ} (ha : a ∈ Z Y) (ha' : a ≠ 0)
    {n : ℕ} (hb : b ∈ few Y n) : ∃ i ∈ few Y n, Y i = Y b ∧ i < a ^^^ i := by
  obtain ⟨ha, hy⟩ := mem_filter.mp ha
  obtain ⟨hb₁,_,h₀,h₂⟩ := few_elem h hb
  have hne : b ≠ a ^^^ b := by
    intro he
    have h0 := congrArg (fun t => t ^^^ b) he
    exact ha' (by simpa using h0.symm)
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact ⟨b,hb,rfl,hh⟩
  have heq : Y (a ^^^ b) = Y b := by rw [h.yxor _ (mem_range.mp ha) _ hb₁, hy, Nat.zero_xor]
  refine ⟨a ^^^ b, mem_filter.mpr ⟨mem_range.mpr (lim (mem_range.mp ha) hb₁),?_⟩,
    heq, by rwa [Nat.xor_xor_cancel_left]⟩
  rw [heq]
  exact ⟨h₀,h₂⟩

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
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) {n : ℕ} (he : e ∈ few Y n) :
    ∃ r ∈ few Y n, Y r = Y e ∧ pref (obj U Y a) (obj U Y b) r = true ∧
      fits (obj U Y a) (obj U Y b) (obj U Y r) = true := by
  let W := L.filter fun t => Y t = Y e
  have hn : W.Nonempty := ⟨e,mem_filter.mpr ⟨(mem_filter.mp he).1,rfl⟩⟩
  let r := W.min' hn
  have hr : r ∈ W := W.min'_mem hn
  obtain ⟨hrL,hre⟩ := mem_filter.mp hr
  have hr16 := mem_range.mp hrL
  have ha1 := mem_range.mp (mem_filter.mp ha).1
  have hb1 := mem_range.mp (mem_filter.mp hb).1
  have heq : r ∈ few Y n := mem_filter.mpr ⟨hrL,by rw [hre]; exact (mem_filter.mp he).2⟩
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

end O3.Hi
