import Conjectures.TriangleLogSaving.Lc02.ColBase
import Conjectures.TriangleLogSaving.Lc02.Perm

open Finset
namespace LC02

structure Batch where
  left : List Col
  right : List Col
  fill : List Col

namespace Batch

def keys (t : Batch) : List ℕ :=
  (t.left.map Prod.fst ++ t.right.map Prod.fst) ++ t.fill.map Prod.fst

def first (t : Batch) := t.left ++ t.fill
def second (t : Batch) := t.right ++ t.fill

def gold (S : List Col) :=
  ((S.flatMap items).filter fun r => r.2 == 0).length

def rough (S : List Col) :=
  ((S.flatMap items).filter fun r => r.2 != 0 && decide (r.2 ^ 5 ≤ N^2)).length

def counts (t : Batch) : Bool :=
  (t.first.length == 420) && (t.second.length == 420) &&
  (gold t.first == 831) && (gold t.second == 830) &&
  (rough t.first == 101) && (rough t.second == 101)

def complete (t : Batch) : Prop :=
  Valid t.left ∧ Valid t.right ∧ Valid t.fill ∧ t.counts = true ∧
    (seen t.left).Perm (seen t.right)

private lemma project {t : Batch} (h : t.keys.Nodup) :
    (t.first.map Prod.fst).Nodup ∧ (t.second.map Prod.fst).Nodup := by
  rw [first,second,List.map_append,List.map_append]
  exact ⟨h.sublist ((List.sublist_append_left _ _).append_right _),
    h.sublist ((List.sublist_append_right _ _).append_right _)⟩

private lemma subset_keys (t : Batch) {i : ℕ}
    (h : i ∈ inputs t.first ∪ inputs t.second) : i ∈ t.keys := by
  simp only [inputs,first,second,mem_union,List.mem_toFinset,List.map_append,List.mem_append] at h
  simp only [keys,List.mem_append]
  rcases h with (l|f)|(r|f)
  · exact .inl (.inl l)
  · exact .inr f
  · exact .inl (.inr r)
  · exact .inr f

structure Rules : Prop where
  admissible : ∀ {L : List Col}, Valid L → inputs L ⊆ A
  gold_count : ∀ {L : List Col}, Valid L → (L.map Prod.fst).Nodup → G (inputs L) = gold L
  rough_count : ∀ {L : List Col}, Valid L → (L.map Prod.fst).Nodup → H (inputs L) = rough L
  reads : ∀ {L R : List Col}, Valid L → Valid R → (L.map Prod.fst).Nodup →
    (R.map Prod.fst).Nodup → L.length = R.length → (seen L).Perm (seen R) →
    same (inputs L) (inputs R)

private theorem sound (rules : Rules) {t : Batch} (h : t.complete) (nd : t.keys.Nodup) :
    let S := inputs t.first
    let T := inputs t.second
    S ⊆ A ∧ T ⊆ A ∧ same S T ∧ S.card = 420 ∧ H S = 101 ∧ H T = 101 ∧ M S = 0 ∧ M T = -10 := by
  obtain ⟨hl,hr,hf,he,hp⟩ := h
  simp only [counts,Bool.and_eq_true,beq_iff_eq] at he
  obtain ⟨⟨⟨⟨⟨n₁,n₂⟩,g₁⟩,g₂⟩,h₁⟩,h₂⟩ := he
  obtain ⟨nd₁,nd₂⟩ := project nd
  have v₁ : Valid t.first := hl.append hf
  have v₂ : Valid t.second := hr.append hf
  have card₁ : (inputs t.first).card = 420 := by
    rw [inputs,List.toFinset_card_of_nodup nd₁,List.length_map,n₁]
  have card₂ : (inputs t.second).card = 420 := by
    rw [inputs,List.toFinset_card_of_nodup nd₂,List.length_map,n₂]
  have seen_eq : (seen t.first).Perm (seen t.second) := by
    simp only [first,second,seen,List.flatMap_append]
    exact hp.append_right _
  have a₁ := (rules.rough_count v₁ nd₁).trans h₁
  have a₂ := (rules.rough_count v₂ nd₂).trans h₂
  refine ⟨rules.admissible v₁,rules.admissible v₂,
    rules.reads v₁ v₂ nd₁ nd₂ (n₁.trans n₂.symm) seen_eq,card₁,a₁,a₂,?_,?_⟩
  · rw [M,a₁,rules.gold_count v₁ nd₁,g₁,card₁]
    decide
  · rw [M,a₂,rules.gold_count v₂ nd₂,g₂,card₂]
    decide

theorem assemble (rules : Rules) (B : List Batch) (good : ∀ t ∈ B, t.complete)
    (hn : (B.flatMap keys).Nodup) :
    ∃ S T, valid B.length S T := by
  obtain ⟨each,pairs⟩ := List.nodup_flatMap.mp hn
  refine ⟨fun i => inputs (B.get i).first,fun i => inputs (B.get i).second,
    fun i => sound rules (good _ (B.get_mem i)) (each _ (B.get_mem i)),?_⟩
  intro i j hij
  have d : (B.get i).keys.Disjoint (B.get j).keys := by
    rcases lt_or_gt_of_ne hij with e|e
    · exact List.pairwise_iff_get.mp pairs i j e
    · exact List.Disjoint.symm (List.pairwise_iff_get.mp pairs j i e)
  exact disjoint_left.mpr fun _ hx hy =>
    List.disjoint_left.mp d (subset_keys _ hx) (subset_keys _ hy)

end Batch
end LC02
