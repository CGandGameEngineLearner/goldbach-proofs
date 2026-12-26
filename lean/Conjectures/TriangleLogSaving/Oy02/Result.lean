import Conjectures.TriangleLogSaving.Oy02.Classes
import Conjectures.TriangleLogSaving.Oy02.Transfer
import Conjectures.TriangleLogSaving.Oy02.Count
import Conjectures.TriangleLogSaving.Oy02.Quad
import Conjectures.TriangleLogSaving.Oy02.Sep
import Conjectures.TriangleLogSaving.Oy02.Pairs

namespace F.OX
open Finset
open scoped Classical

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem tenSmall {H : Rows} (h : ten H) : ∀ U ∈ H, small U :=
  fun _ hu => (mem_filter.mp (h.1 hu)).2.1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem retained {k : ℕ} (hk : k = 7 ∨ k = 11) :
    k ∈ range 12 ∧ Probe.keep k = true := by
  rcases hk with rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem memberFamily {k i j u v : ℕ} (hk : k = 7 ∨ k = 11) (hp : Params i j u v) :
    deck k i j u v ∈ family := by
  have ht := converse hk hp
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht.1,ht.2.1⟩,ht,?_⟩
  intro d h
  have hr := (Probe.rank_sample k (retained hk).1).mpr (retained hk).2
  apply hr d
  intro C hc
  exact h C (union_subset_union (Subset.refl B)
    (show couple k ⊆ deck k i j u v from subset_union_left) hc)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem memberList {k i j u v : ℕ} (hk : k = 7 ∨ k = 11) (hp : Params i j u v) :
    deck k i j u v ∈ listH := by
  have m := modesAt (retained hk).1 (retained hk).2 hp (tenSmall (converse hk hp))
  exact mem_filter.mpr ⟨memberFamily hk hp,m.1.mpr hk⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem criterion (H : Rows) : H ∈ listH ↔ ∃ k i j u v : ℕ,
    (k = 7 ∨ k = 11) ∧ Params i j u v ∧ H = deck k i j u v := by
  constructor
  · intro h
    obtain ⟨hf,ne⟩ := mem_filter.mp h
    obtain ⟨_,ht,hr⟩ := mem_filter.mp hf
    obtain ⟨k,i,j,u,v,hk,keep,hp,rfl⟩ := classified ht hr
    exact ⟨k,i,j,u,v,(modesAt hk keep hp (tenSmall ht)).1.mp ne,hp,rfl⟩
  rintro ⟨k,i,j,u,v,hk,hp,rfl⟩
  exact memberList hk hp

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem baseMode (H : Rows) (h : H ∈ family) :
    exactSet (B ∪ H) {r 28,r 29} ∧ ({r 28,r 29} ∈ together H ↔ H ∈ listH) := by
  obtain ⟨_,ht,hr⟩ := mem_filter.mp h
  obtain ⟨k,i,j,u,v,hk,keep,hp,rfl⟩ := classified ht hr
  have old := modesAt (show 7 ∈ range 12 by decide) (by decide) hp
    (tenSmall (converse (Or.inl rfl) hp))
  have m := modesAt hk keep hp (tenSmall ht)
  constructor
  · exact transfer hk ht hr (insert_nonempty _ _) (old.2.1.mpr (Or.inl rfl))
  rw [listH,mem_filter,and_iff_right h,m.1,m.2.1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem sizeResult :
    (listH.image fun H => (together H).card) = {168,169,175,176,177,183,184} := by
  ext n
  rw [mem_image,← sizeSet n]
  constructor
  · rintro ⟨H,hH,e⟩
    obtain ⟨k,i,j,u,v,hk,hp,rfl⟩ := (criterion _).mp hH
    have m := modesAt (retained hk).1 (retained hk).2 hp (tenSmall (converse hk hp))
    exact ⟨i,j,u,v,hp,(m.2.2 hk).symm.trans e⟩
  rintro ⟨i,j,u,v,hp,e⟩
  have hk : (7:ℕ) = 7 ∨ (7:ℕ) = 11 := .inl rfl
  have m := modesAt (retained hk).1 (retained hk).2 hp (tenSmall (converse hk hp))
  exact ⟨deck 7 i j u v,memberList hk hp,(m.2.2 hk).trans e⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem solution :
    (∀ H ∈ family, exactSet (B ∪ H) {r 28,r 29} ∧
      ({r 28,r 29} ∈ together H ↔ H ∈ listH)) ∧
    listH.card = 26400 ∧
    (listH.image fun H => (together H).card) = {168,169,175,176,177,183,184} ∧
    (∀ H ∈ listH, 24 ≤ (quads (B ∪ H)).card) ∧
    (∃ H ∈ listH, (quads (B ∪ H)).card = 24) := by
  refine ⟨baseMode,countAll criterion,sizeResult,?_,?_⟩
  · intro H h
    obtain ⟨k,i,j,u,v,hk,hp,rfl⟩ := (criterion _).mp h
    exact quadBound hk hp
  exact ⟨deck 7 1848 2294 3090 4221,memberList (.inl rfl) (by decide),quadExample⟩

end F.OX
