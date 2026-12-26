import Conjectures.TriangleLogSaving.Pb04.SwBase

/- Only a quadruple using the new row can be new. Check triangles
   in its neighborhood, within the old graph after the deletion. -/
namespace F.Switch
open Finset Cup Cup.PB06 TQuad
open scoped Classical

def older (i : ℕ) := B ∪ (masterIx.erase i).image normRow
def nodes (i : ℕ) := WQ.extRows.filter fun b => b != side i
def hasTriangle (p : Move) : Bool :=
  let n := (nodes p.1).filter (TQuad.adj (side p.2))
  n.any fun b =>
    let c := n.filter (TQuad.adj b)
    c.any fun x => c.any fun y => TQuad.adj x y

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32768 in
theorem inspect : ∀ p ∈ winners, hasTriangle p = false := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 32768 in
theorem inspectLetters : ∀ j ∈ alphabet,
    lawWt (side j) ≤ 85 ∧ (∀ m ∈ lawMasks, lawWt (side j &&& m) % 2 = 0) ∧
      (∀ i ∈ I \ L, code i % 2^171 ≠ side j % 2^171) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem validLetter {j : ℕ} (hj : j ∈ alphabet) :
    small (normRow j) ∧ ok (normRow j) := by
  rw [← normalized_side]
  obtain ⟨hs,ho,hb⟩ := inspectLetters j hj
  refine ⟨⟨filter_subset _ _,?_,?_⟩,?_⟩
  · intro he
    obtain ⟨i,hi,hi'⟩ := mem_image.mp he
    exact hb i hi (Upper15.paint_eq (x := code i) hi')
  · rwa [lawWt_eq]
  rw [ok_iff_masks]
  intro m hm
  rw [lawMeet,Nat.even_iff]
  exact ho m hm

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem subOld (i : ℕ) : older i ⊆ M0 ∪ fixedThree := by
  rw [M0,union_assoc,← master_rows]
  exact union_subset_union (Subset.refl _) (image_mono _ (erase_subset _ _))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem listOld {i : ℕ} (hi : i ∈ masterIx) {C : Finset ℕ} (hc : C ∈ older i) :
    ∃ v ∈ nodes i, paint v = C := by
  have hi' := alphabet_test.2.2.1 hi
  have hn : C ≠ normRow i := by
    rintro rfl
    rcases mem_union.mp hc with hb|ho
    · exact (validLetter hi').1.2.1 hb
    obtain ⟨j,hj,h⟩ := mem_image.mp ho
    exact (mem_erase.mp hj).1 (distinct (alphabet_test.2.2.1 (mem_erase.mp hj).2) hi' h)
  obtain ⟨v,hv,rfl⟩ := WQ.ext_rep C (subOld _ hc)
  exact ⟨v,List.mem_filter.mpr ⟨hv,bne_iff_ne.mpr (fun e => hn (by rw [e,normalized_side]))⟩,rfl⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem layout (p : Move) : B ∪ F.Switch.realize p = insert (paint (side p.2)) (older p.1) := by
  rw [normalized_side,F.Switch.realize,pick,image_insert,older]
  ext C
  simp only [mem_insert,mem_union]
  tauto

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem clean {p : Move} (hp : p ∈ winners) : free (B ∪ F.Switch.realize p) := by
  rw [layout]
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  obtain ⟨hS,m,pm,hz⟩ := mem_filter.mp hs
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
  let a := side p.2
  have hi := (alphabet_test.2.2.2.2.1 p hp).1
  have hx : paint a ∈ S := by
    by_contra hn
    have sub : S ⊆ older p.1 := by
      intro C hc
      exact (mem_insert.mp (hsub hc)).resolve_left (fun e => hn (e ▸ hc))
    apply eq_empty_iff_forall_notMem.mp (free_dec (subOld p.1) newfree) S
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,hcard⟩,m,pm,hz⟩
  let n := (nodes p.1).filter (TQuad.adj a)
  have step (C : Finset ℕ) (hc : C ∈ S.erase (paint a)) : ∃ b ∈ n, paint b = C := by
    obtain ⟨hne,hc'⟩ := mem_erase.mp hc
    obtain ⟨b,hb,rfl⟩ := listOld hi ((mem_insert.mp (hsub hc')).resolve_left hne)
    exact ⟨b,List.mem_filter.mpr ⟨hb,adj_ok pm (hz _ hx) (hz _ hc') hne.symm⟩,rfl⟩
  have he : (S.erase (paint a)).card = 3 := by rw [card_erase_of_mem hx,hcard]
  obtain ⟨Y,Z,W,hyz,hyw,hzw,hrest⟩ := card_eq_three.mp he
  have hY : Y ∈ S.erase (paint a) := by rw [hrest]; simp
  have hZ : Z ∈ S.erase (paint a) := by rw [hrest]; simp
  have hW : W ∈ S.erase (paint a) := by rw [hrest]; simp
  obtain ⟨b,hb,rfl⟩ := step _ hY
  obtain ⟨c,hc,rfl⟩ := step _ hZ
  obtain ⟨d,hd,rfl⟩ := step _ hW
  have zb := hz _ (mem_erase.mp hY).2
  have zc := hz _ (mem_erase.mp hZ).2
  have zd := hz _ (mem_erase.mp hW).2
  suffices hh : hasTriangle p = true from Bool.false_ne_true ((inspect p hp).symm.trans hh)
  exact List.any_eq_true.mpr ⟨b,hb,List.any_eq_true.mpr
    ⟨c,List.mem_filter.mpr ⟨hc,adj_ok pm zb zc hyz⟩,List.any_eq_true.mpr
      ⟨d,List.mem_filter.mpr ⟨hd,adj_ok pm zb zd hyw⟩,adj_ok pm zc zd hzw⟩⟩⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem eligible {p : Move} (hp : p ∈ winners) : F.Switch.realize p ⊆ E := by
  intro C hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨hs,ho⟩ := validLetter (cover hp hi)
  exact mem_filter.mpr ⟨mem_powerset.mpr hs.1,hs,ho,free_dec
    (insert_subset (mem_union_right _ (mem_image_of_mem normRow hi)) subset_union_left) (clean hp)⟩
end F.Switch
