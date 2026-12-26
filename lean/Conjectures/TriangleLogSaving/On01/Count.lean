import Conjectures.TriangleLogSaving.On01.Numeric
import Conjectures.TriangleLogSaving.Of03.Total

/-!
The enumeration by unordered pairs below adapts OF03.allTrue_card in
Of03.Total. The compatibility test is instead disjointness of sets of
failures. This suffices for robustness even if the two cuts meet.
-/

namespace ON01
open OA07Frame OF02Frame OF05 OF04 OF03 Finset
open scoped Classical

private lemma sufficient_disjoint {same : Bool} {c d : Edge}
    (hc : c ∈ candidates false) (hd : d ∈ candidates false)
    (hne : pairSet c ≠ pairSet d) (ok : ¬ Clash same c d) :
    works false {pairSet c,pairSet d} := by
  apply sufficient hc hd hne
  have risk_miss {p : Pattern} {x : Edge} (h : risk false (apart c d) p x = true) :
      miss false p x = true := by
    unfold risk at h
    split at h
    · exact flat_miss _ h
    · exact (Bool.and_eq_true_iff.mp h).1
  apply test_iff.mpr
  exact ⟨fun p hp a b => ok ⟨p,hp,p,hp,by simp,risk_miss a,b⟩,
    fun p hp a b => ok ⟨p,hp,p,hp,by simp,b,risk_miss a⟩⟩

private lemma pair_order {c d x y : Edge}
    (hc : c ∈ candidates false) (hd : d ∈ candidates false)
    (hx : x ∈ candidates false) (hy : y ∈ candidates false)
    (eq : ({pairSet c,pairSet d} : Finset (Finset ℕ)) = {pairSet x,pairSet y}) :
    c = x ∧ d = y ∨ c = y ∧ d = x := by
  have e := congrArg (fun H : Finset (Finset ℕ) => (↑H : Set (Finset ℕ))) eq
  simp only [coe_insert,coe_singleton,Set.pair_eq_pair_iff] at e
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨edge_inj (basic hc) (basic hx) a,edge_inj (basic hd) (basic hy) b⟩
  · exact Or.inr ⟨edge_inj (basic hc) (basic hy) a,edge_inj (basic hd) (basic hx) b⟩

private lemma disjoint_not_common {same : Bool} {c d : Edge}
    (hc : c ∈ candidates false) (hd : d ∈ candidates false)
    (ok : compatible (failureProfile same c) (failureProfile same d) = true) :
    ¬ Common same {pairSet c,pairSet d} := by
  rintro ⟨x,hx,y,hy,_,eq,cl⟩
  rcases pair_order hc hd hx hy eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (compatible_iff same _ _).mp ok cl
  · rw [compatible_comm] at ok
    exact (compatible_iff same _ _).mp ok cl

theorem no_common_count (same : Bool) :
    ((solutions false).filter fun H => ¬ Common same H).card =
      (if same then 1181386 else 1165130) := by
  let ps := compatPairs (failureProfile same) (candidates false)
  have nd := candidates_nodup false
  have himg : ps.toFinset.image pairCut =
      (solutions false).filter fun H => ¬ Common same H := by
    ext H
    rw [mem_image, mem_filter, solutions, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨c,d⟩,hmem,rfl⟩
      have hm := List.mem_toFinset.mp hmem
      obtain ⟨hc,hd,hcomp⟩ := compatPairs_mem hm
      have ne : c ≠ d := fun e => by
        subst e
        exact compatPairs_asymm nd hm hm
      have neq : pairSet c ≠ pairSet d := fun e => ne (edge_inj (basic hc) (basic hd) e)
      exact ⟨⟨⟨insert_subset (one hc).1 (singleton_subset_iff.mpr (one hd).1),card_pair neq⟩,
        sufficient_disjoint hc hd neq ((compatible_iff same _ _).mp hcomp)⟩,
        disjoint_not_common hc hd hcomp⟩
    · rintro ⟨⟨⟨sub,size⟩,hw⟩,no⟩
      obtain ⟨C,E,ne,rfl⟩ := card_eq_two.mp size
      have hC := sub (mem_insert_self C {E})
      have hE := sub (mem_insert_of_mem (mem_singleton_self E))
      have ho1 := must_one hC hE ne hw
      have ho2 := must_one hE hC ne.symm (Finset.pair_comm C E ▸ hw)
      obtain ⟨c,hc,rfl⟩ := from_cut ho1
      obtain ⟨d,hd,rfl⟩ := from_cut ho2
      have hcd : c ≠ d := fun h => ne (h ▸ rfl)
      have ht := (compatible_iff same c d).mpr fun clash =>
        no ⟨c,hc,d,hd,hcd,rfl,clash⟩
      rcases compatPairs_either hc hd hcd ht with h|h
      · exact ⟨(c,d),List.mem_toFinset.mpr h,rfl⟩
      · exact ⟨(d,c),List.mem_toFinset.mpr h,Finset.pair_comm _ _⟩
  have hinj : Set.InjOn pairCut (↑ps.toFinset : Set (Edge × Edge)) := by
    rintro ⟨c₁, d₁⟩ h₁ ⟨c₂, d₂⟩ h₂ heq
    have hm₁ := List.mem_toFinset.mp h₁
    have hm₂ := List.mem_toFinset.mp h₂
    obtain ⟨hc₁, hd₁, _⟩ := compatPairs_mem hm₁
    obtain ⟨hc₂, hd₂, _⟩ := compatPairs_mem hm₂
    rcases pair_order hc₁ hd₁ hc₂ hd₂ heq with ⟨a,b⟩|⟨rfl,rfl⟩
    · exact Prod.ext a b
    · exact (compatPairs_asymm nd hm₁ hm₂).elim
  unfold ps at himg hinj
  rw [← himg, card_image_of_injOn hinj, List.toFinset_card_of_nodup (compatPairs_nodup _ nd),
    compatPairs_length,counts]

end ON01
