import Conjectures.TriangleLogSaving.Ox04.Base
import Conjectures.TriangleLogSaving.Ox04.Data
import Conjectures.TriangleLogSaving.Ou01
namespace OX4
open F Finset
open scoped Classical

private def oldIx := PairErasure.core.filter fun i => PairErasure.label i ∈ sharedIx

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private lemma mapInfo :
    (∀ i ∈ PairErasure.core, F.code (PairErasure.label i) = PairErasure.code i) ∧
    oldIx.image PairErasure.label = sharedIx ∧ (oldIx ∩ PairErasure.fam).card = 102 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma rowImage {s : Finset ℕ} (h : s ⊆ PairErasure.core) :
    (s.image PairErasure.label).image r = s.image PairErasure.row := by
  rw [image_image]
  apply image_congr
  intro i hi
  change F.r (PairErasure.label i) = PairErasure.row i
  unfold F.r PairErasure.row
  rw [mapInfo.1 i (h hi)] <;> rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma tableOld : M₀ = PairErasure.M := by
  change PairErasure.old.image F.r ∪ PairErasure.H = PairErasure.I.image PairErasure.row
  rw [← PairErasure.relabel.1,rowImage (Subset.refl PairErasure.core),← PairErasure.extra_rows,
    ← image_union,PairErasure.cover]

private lemma doubleErase (M : Cuts) (C U : Finset ℕ) :
    (M.erase C).erase U = M \ {C,U} := by
  ext V
  simp only [mem_erase,mem_sdiff,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hu,hc,hv⟩
    exact ⟨hv,fun h => h.elim hc hu⟩
  · rintro ⟨hv,h⟩
    exact ⟨fun hu => h (.inr hu),fun hc => h (.inl hc),hv⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma oldFamily : oldfrag = PairErasure.family := by
  ext C
  rw [oldfrag,@mem_filter,tableOld]
  constructor
  · rintro ⟨hc,U,hu,ne,h⟩
    rw [doubleErase] at h
    exact ((PairErasure.criterion hc hu ne.symm).mp h).1
  · intro hc
    obtain ⟨U,hu,ne⟩ := exists_mem_ne
      (show 1 < PairErasure.family.card by rw [PairErasure.count]; decide) C
    have cm := PairErasure.family_in hc
    have um := PairErasure.family_in hu
    refine ⟨cm,U,um,ne,?_⟩
    rw [doubleErase]
    exact (PairErasure.criterion cm um ne.symm).mpr ⟨hc,hu⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma old_count : (sharedIx.image r ∩ oldfrag).card = 102 := by
  have hs : oldIx ⊆ PairErasure.core := filter_subset _ _
  have ho : oldIx ⊆ PairErasure.I := hs.trans (by
    rw [← PairErasure.cover]
    exact subset_union_left)
  have hu : (↑oldIx ∪ ↑PairErasure.fam : Set ℕ) ⊆ ↑PairErasure.I := by
    intro i hi
    rcases hi with h | h
    · exact ho h
    · exact PairErasure.fam_sub h
  have hx : oldIx ∩ PairErasure.fam ⊆ PairErasure.I :=
    fun _ h => ho (mem_inter.mp h).1
  have he : sharedIx.image r = oldIx.image PairErasure.row := by
    rw [← mapInfo.2.1]
    exact rowImage hs
  rw [he,oldFamily,PairErasure.family,
    ← image_inter_of_injOn oldIx PairErasure.fam (PairErasure.inj.mono hu),
    card_image_of_injOn (PairErasure.inj.mono (show
      (↑(oldIx ∩ PairErasure.fam) : Set ℕ) ⊆ ↑PairErasure.I from fun _ h => hx h))]
  exact mapInfo.2.2
end OX4
