import Conjectures.Cuts.Refuteb9f3d7ff1b9035fa0321a085.Base

noncomputable section
namespace KCSix.Design
open Finset

/-- A single intersecting pair can cost at most two of the 51 slots. -/
lemma countEnd {F : Design} (g : F.Rules) (tag : ∀ i ∈ I, JNine.clear (F.r i))
    (large : ∀ p ∈ F.singles, (F.cluster p).card = 3)
    (step : ∀ p ∈ F.singles, ∀ q ∈ F.singles, p ≠ q →
      ¬ Disjoint (F.cluster p) (F.cluster q) →
      ∀ u ∈ F.singles, ∀ v ∈ F.singles, u ≠ v →
      ¬ Disjoint (F.cluster u) (F.cluster v) → ({p,q} : PtSet) = {u,v})
    (pairSize : ∀ p ∈ F.singles, ∀ q ∈ F.singles, p ≠ q →
      4 ≤ (F.cluster p ∪ F.cluster q).card) : False := by
  have inside {S : PtSet} (h : S ⊆ F.singles) : S.biUnion F.cluster ⊆ JNine.Z := by
    intro x hx
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp hx
    exact g.zeroTags tag (h hi) m
  have count {S : PtSet} (hs : S ⊆ F.singles)
      (hd : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (F.cluster u) (F.cluster v)) :
      (S.biUnion F.cluster).card = S.card * 3 := by
    rw [card_biUnion (fun u hu v hv ne => hd u hu v hv ne)]
    calc
      _ = ∑ _u ∈ S, 3 := sum_congr rfl fun _ hu => large _ (hs hu)
      _ = _ := by rw [sum_const, smul_eq_mul]
  have many := g.many
  have few := JNine.sizeZ
  by_cases hd : ∀ u ∈ F.singles, ∀ v ∈ F.singles, u ≠ v →
      Disjoint (F.cluster u) (F.cluster v)
  · have h := card_le_card (inside (Subset.refl F.singles))
    rw [count (Subset.refl F.singles) hd] at h
    omega
  push Not at hd
  obtain ⟨p,hp,q,hq,ne,ov⟩ := hd
  let S : PtSet := F.singles \ {p,q}
  have sub : S ⊆ F.singles := sdiff_subset
  have away (u) (hu : u ∈ S) (v) (hv : v ∈ F.singles) (n : u ≠ v) :
      Disjoint (F.cluster u) (F.cluster v) := by
    by_contra bad
    have eq := step p hp q hq ne ov u (sub hu) v hv n bad
    exact (mem_sdiff.mp hu).2 (by rw [eq]; simp)
  have sc := count sub (fun u hu v hv n => away u hu v (sub hv) n)
  have ap : ({p,q} : PtSet) ⊆ F.singles := by simp only [insert_subset_iff,singleton_subset_iff,hp,hq,and_self]
  have sz : S.card + 2 = F.singles.card := by
    simpa [S,ne] using card_sdiff_add_card_eq_card ap
  have ds : Disjoint (S.biUnion F.cluster) (F.cluster p ∪ F.cluster q) := by
    refine disjoint_left.mpr ?_
    intro x hx hw
    obtain ⟨u,hu,xu⟩ := mem_biUnion.mp hx
    have no := (mem_sdiff.mp hu).2
    simp only [mem_insert,mem_singleton,not_or] at no
    rcases mem_union.mp hw with xp|xq
    · exact disjoint_left.mp (away u hu p hp no.1) xu xp
    · exact disjoint_left.mp (away u hu q hq no.2) xu xq
  have bound := card_le_card (union_subset (inside sub)
    (union_subset (g.zeroTags tag hp) (g.zeroTags tag hq)))
  rw [card_union_of_disjoint ds, sc] at bound
  have := pairSize p hp q hq ne
  omega

end KCSix.Design
end
