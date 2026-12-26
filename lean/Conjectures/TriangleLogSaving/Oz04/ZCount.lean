import Conjectures.TriangleLogSaving.Oz04.ZMasks

/- Collapse the distinct erasure sets to six singletons and two pairs.
   Their disjointness gives the lower bound, and saturation of that
   bound leaves exactly one choice from each pair. -/

namespace Z4
open PairErasure Finset OW02 OV03
open scoped Classical

private def keys := (range 3).biUnion fun b => (pool b).image fun k => (b,k)
private def table (z : ℕ × ℕ) : Rows := pack z.1 z.2
private def failures (z : ℕ × ℕ) : Rows :=
  ((range 181).filter fun e => (failMask z.1 z.2).testBit e).image row
private def faulty := keys.filter fun z => (failures z).Nonempty

private def blocks : Finset Rows :=
  {{row 72}, {row 100}, {row 105}, {row 120}, {row 121}, {row 152},
    {row 44,row 104}, {row 108,row 123}}

private def fixed : Rows := {row 72, row 100, row 105, row 120, row 121, row 152}

private def picks : Finset Rows :=
  {fixed ∪ {row 44, row 108}, fixed ∪ {row 44, row 123},
   fixed ∪ {row 104, row 108}, fixed ∪ {row 104, row 123}}

set_option maxRecDepth 32768 in
set_option maxHeartbeats 35000000 in
private theorem census :
    (faulty.image table).card = 25 ∧ faulty.image failures = blocks := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sizes :
    ∀ P ∈ picks, P.card = 8 ∧ ∀ S ∈ blocks, (S ∩ P).Nonempty := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem relabel_picks :
    picks =
      {req ∪ {OU02.r 46,OU02.r 112},req ∪ {OU02.r 46,OU02.r 128},
       req ∪ {OU02.r 108,OU02.r 112},req ∪ {OU02.r 108,OU02.r 128}} := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem inside (P : Rows) (hp : P ∈ picks) : P ⊆ M := by
  have sub : ∀ P ∈ picks, P ⊆ ({72,100,105,120,121,152,44,104,108,123} : Finset ℕ).image row :=
    by decide +kernel
  exact (sub P hp).trans (image_mono _ (by decide : ({72,100,105,120,121,152,44,104,108,123} : Finset ℕ) ⊆ I))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem domain (b k : ℕ) : (b,k) ∈ keys ↔ b < 3 ∧ k ∈ pool b := by
  simp [keys]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem rebuild (hre : ready3 = combos)
    (loss : ∀ b < 3, ∀ k ∈ pool b, lost (pack b k) =
      ((range 181).filter fun e => (failMask b k).testBit e).image row) :
    bad = faulty.image table ∧ bad.image lost = blocks := by
  have hl (z : ℕ × ℕ) (hz : z ∈ keys) : lost (table z) = failures z := by
    obtain ⟨hb,hk⟩ := (domain z.1 z.2).mp hz
    exact loss _ hb _ hk
  have eq : bad = faulty.image table := by
    ext H
    constructor
    · intro h
      obtain ⟨hr,ne⟩ := mem_filter.mp h
      rw [hre] at hr
      obtain ⟨b,hb,h⟩ := mem_biUnion.mp hr
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      have key := (domain b k).mpr ⟨mem_range.mp hb,hk⟩
      rw [loss _ (mem_range.mp hb) _ hk] at ne
      exact mem_image.mpr ⟨(b,k),mem_filter.mpr ⟨key,ne⟩,rfl⟩
    · intro h
      obtain ⟨⟨b,k⟩,hh,rfl⟩ := mem_image.mp h
      obtain ⟨key,ne⟩ := mem_filter.mp hh
      obtain ⟨hb,hk⟩ := (domain b k).mp key
      refine mem_filter.mpr ⟨?_,?_⟩
      · rw [hre]
        exact mem_biUnion.mpr ⟨b,mem_range.mpr hb,mem_image_of_mem (pack b) hk⟩
      · rwa [hl _ key]
  refine ⟨eq,?_⟩
  rw [eq,image_image,← census.2]
  exact image_congr fun z hz => hl _ (mem_filter.mp hz).1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem cover_iff (hb : bad.image lost = blocks) (A : Rows) :
    A ∈ covers ↔ A ⊆ M ∧ ∀ S ∈ blocks, (S ∩ A).Nonempty := by
  rw [covers,mem_filter,mem_powerset,← hb,forall_mem_image]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem extract (A : Rows) (ha : ∀ S ∈ blocks, (S ∩ A).Nonempty) :
    ∃ P ∈ picks, P ⊆ A := by
  have core : fixed ⊆ A := by
    intro x hx
    have single : {x} ∈ blocks := by
      simp only [fixed,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [blocks]
    obtain ⟨y,hy⟩ := ha _ single
    obtain ⟨hxy,hA⟩ := mem_inter.mp hy
    exact (mem_singleton.mp hxy) ▸ hA
  obtain ⟨x,hx⟩ := ha {row 44,row 104} (by simp [blocks])
  obtain ⟨y,hy⟩ := ha {row 108,row 123} (by simp [blocks])
  obtain ⟨hx,hxa⟩ := mem_inter.mp hx
  obtain ⟨hy,hya⟩ := mem_inter.mp hy
  refine ⟨fixed ∪ {x,y},?_,union_subset core
    (insert_subset_iff.mpr ⟨hxa,singleton_subset_iff.mpr hya⟩)⟩
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [picks]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem answer (hre : ready3 = combos)
    (loss : ∀ b < 3, ∀ k ∈ pool b, lost (pack b k) =
      ((range 181).filter fun e => (failMask b k).testBit e).image row) :
    verdict := by
  obtain ⟨hf,hb⟩ := rebuild hre loss
  refine ⟨(congrArg Finset.card hf).trans census.1, ?_, ?_⟩
  · intro A hA
    obtain ⟨P,hp,sub⟩ := extract A ((cover_iff hb A).mp hA).2
    exact (sizes P hp).1.symm.le.trans (card_le_card sub)
  · rw [← relabel_picks]
    ext A
    rw [mem_filter]
    constructor
    · rintro ⟨ha,sz⟩
      obtain ⟨P,hp,sub⟩ := extract A ((cover_iff hb A).mp ha).2
      have e := eq_of_subset_of_card_le sub (sz.trans (sizes P hp).1.symm).le
      exact e ▸ hp
    · intro hp
      exact ⟨(cover_iff hb A).mpr ⟨inside _ hp,(sizes _ hp).2⟩,(sizes _ hp).1⟩

end Z4
