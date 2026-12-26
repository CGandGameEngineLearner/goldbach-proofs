import Conjectures.TriangleLogSaving.Om01.Theory
import Conjectures.TriangleLogSaving.Om01.Values

namespace OM01
open Finset OA07Frame OF02Frame OF05 OF04 OF03
open scoped Classical
noncomputable section

def four : Family := {pairSet a,pairSet b,pairSet c,pairSet d}
def shared (X : Cut) (T : Family) := T.image (fun Y => ({X,Y} : Family))

lemma two_fixed {X Y : Cut} {H : Family} (hn : X ≠ Y) (hx : H ∈ star X) (hy : Y ∈ H) :
    H = {X,Y} := by
  have hs : ({X,Y} : Family) ⊆ H := by exact insert_subset (mem_filter.mp hx).2 (singleton_subset_iff.mpr hy)
  exact (eq_of_subset_of_card_le hs (by rw [large (mem_filter.mp hx).1,card_pair hn])).symm

lemma force {T : Family} (hT : T.card ≤ 4) (hit : ∀ H ∈ lost, ¬ Disjoint H T)
    {X : Cut} (hx : 4 < (star X).card) : X ∈ T := by
  by_contra hn
  have hs : star X ⊆ shared X T := by
    intro H h
    obtain ⟨Y,hy,ht⟩ := not_disjoint_iff.mp (hit H (mem_filter.mp h).1)
    exact mem_image.mpr ⟨Y,ht,(two_fixed (fun he : X = Y => hn (he.symm ▸ ht)) h hy).symm⟩
  have h := (card_le_card hs).trans (card_image_le.trans hT)
  exact hx.not_ge h


lemma candidates_four :
    a ∈ candidates true ∧ b ∈ candidates true ∧ c ∈ candidates true ∧ d ∈ candidates true := by
  have h := values.2.1
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at h
  refine ⟨in_list.mpr ⟨?_,?_,h.1⟩,in_list.mpr ⟨?_,?_,h.2.1⟩,
    in_list.mpr ⟨?_,?_,h.2.2.1⟩,in_list.mpr ⟨?_,?_,h.2.2.2⟩⟩ <;> decide

lemma exceptional_mem {x : Edge} (h : exceptional x = true) : pairSet x ∈ four := by
  simp only [exceptional,Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl|rfl)|rfl)|rfl <;> simp [four]

lemma stable {x : Edge} (hx : x ∈ candidates true) (h : pairSet x ∉ four) :
    x ≠ a ∧ ∀ s, profile true s x = profile false s x := by
  have hh := List.all_eq_true.mp values.1 x hx
  have ex : exceptional x ≠ true := fun h' => h (exceptional_mem h')
  have eq := beq_iff_eq.mp ((Bool.or_eq_true_iff.mp hh).resolve_left ex)
  simp only [fastProfile, preProfBoth_eq] at eq
  refine ⟨fun he => h (he.symm ▸ (show pairSet a ∈ four by simp [four])),?_⟩
  intro s
  cases s
  · exact congrArg Prod.snd eq
  · exact congrArg Prod.fst eq

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
lemma hit_all : ∀ H ∈ lost, ¬ Disjoint H four := by
  intro H hh hd
  obtain ⟨hcard,hw,hg⟩ := lost_iff.mp hh
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hcard
  obtain ⟨X,Y,hn,rfl⟩ := card_eq_two.mp hc
  have hx := hs (mem_insert_self X {Y})
  have hy := hs (mem_insert_of_mem (mem_singleton_self Y))
  obtain ⟨x,hx',rfl⟩ := from_cut (must_one hx hy hn hw)
  obtain ⟨y,hy',rfl⟩ := from_cut (must_one (t := true) hy hx hn.symm (by rw [pair_comm]; exact hw))
  obtain ⟨ha,hu⟩ := stable hx' (disjoint_left.mp hd (mem_insert_self _ _))
  obtain ⟨hb,hv⟩ := stable hy' (disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _)))
  have ht := necessary hx' hy' hn hw
  unfold test at ht
  rw [hu,hv] at ht
  exact hg (sufficient ((cand_false hx').mpr ha) ((cand_false hy').mpr hb) hn ht)

lemma degrees : (star (pairSet a)).card = 489 ∧ (star (pairSet b)).card = 741 ∧
    (star (pairSet c)).card = 1073 ∧ (star (pairSet d)).card = 1073 := by
  obtain ⟨ha,hb,hc,hd⟩ := candidates_four
  rw [star_card ha,star_card hb,star_card hc,star_card hd]
  exact values.2.2

lemma cover (T : Family) (hT : T.card ≤ 4) :
    (∀ H ∈ lost, ¬ Disjoint H T) ↔ T = four := by
  have hfour : four.card = 4 := by decide +kernel
  obtain ⟨ha,hb,hc,hd⟩ := degrees
  constructor
  · intro hit
    have h1 := force hT hit (X := pairSet a) (by omega)
    have h2 := force hT hit (X := pairSet b) (by omega)
    have h3 := force hT hit (X := pairSet c) (by omega)
    have h4 := force hT hit (X := pairSet d) (by omega)
    have hsub : four ⊆ T := insert_subset h1 (insert_subset h2
      (insert_subset h3 (singleton_subset_iff.mpr h4)))
    exact (eq_of_subset_of_card_le hsub (by rw [hfour]; exact hT)).symm
  · rintro rfl
    exact hit_all
end
end OM01
