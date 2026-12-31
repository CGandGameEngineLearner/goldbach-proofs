import Conjectures.TriangleLogSaving.Lp08.Spectrum
import Conjectures.TriangleLogSaving.Lc02.Columns

namespace LP08
open LC02 Finset

def audit (l : List Col) : Bool :=
  let ps := (l.flatMap items).flatMap facs
  l.all (fun t => decide (t.1 < k)) &&
    (l.flatMap items).all chk &&
    ps.all (fun p => decide (2 ≤ p ∧ p ≤ 250000^2)) &&
    decide (Nat.Coprime ((ps.filter fun p => p ≤ 250000).prod) lowPrimes) &&
    decide (Nat.Coprime ((ps.filter fun p => 250000 < p).prod) highPrimes)

lemma audited {l : List Col} (hc : Covered) (h : audit l = true) : Valid l := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨fun t ht => of_decide_eq_true (List.all_eq_true.mp h.1.1.1.1 t ht),?_⟩
  intro r hr
  refine ⟨List.all_eq_true.mp h.1.1.1.2 _ hr,?_⟩
  intro p hp
  have hm : p ∈ (l.flatMap items).flatMap facs := List.mem_flatMap.mpr ⟨r,hr,hp⟩
  obtain ⟨hl,hu⟩ := of_decide_eq_true (List.all_eq_true.mp h.1.1.2 p hm)
  by_cases hsmall : p ≤ 250000
  · have hd := List.dvd_prod (List.mem_filter.mpr ⟨hm,decide_eq_true hsmall⟩ :
      p ∈ ((l.flatMap items).flatMap facs).filter (fun n => n ≤ 250000))
    have hr := rough_of_batch hl hd h.1.2
    by_contra hn
    have hs := (Nat.minFac_sq_le_self (by omega : 0 < p) hn).trans hsmall
    have hb : p.minFac ≤ 500 := by
      by_contra! h
      exact (not_lt_of_ge hs) (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0))
    exact hr.not_ge ((Nat.pow_le_pow_left hb 3).trans (by decide))
  exact prime_of_batch hc hl hu (List.dvd_prod (List.mem_filter.mpr
    ⟨hm,decide_eq_true (Nat.lt_of_not_ge hsmall)⟩)) h.2

def testPair (l r : List Col) (v : List ℕ) :=
  (v == l.map Prod.fst ++ r.map Prod.fst) && (l.length == r.length) &&
    audit l && audit r && permCheck (seen l) (seen r) &&
    (((l.flatMap items).filter fun x => x.2 == 0).length ==
      ((r.flatMap items).filter fun x => x.2 == 0).length + 1)

lemma pair {l r : List Col} {v : List ℕ}
    (hc : Covered) (hn : v.Nodup) (hp : testPair l r v = true) :
    v.toFinset = inputs l ∪ inputs r ∧ inputs l ∪ inputs r ⊆ A ∧ Disjoint (inputs l) (inputs r)
      ∧ same (inputs l) (inputs r) ∧ G (inputs l) = G (inputs r) + 1 := by
  simp only [testPair,Bool.and_eq_true,beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨he,hl⟩,h1⟩,h2⟩,hr⟩,hg⟩ := hp
  rw [he,List.nodup_append'] at hn
  obtain ⟨hn1,hn2,hd⟩ := hn
  have hl' := audited hc h1
  have hr' := audited hc h2
  refine ⟨by rw [he,List.toFinset_append]; rfl,union_subset (sub hl') (sub hr'),
    List.disjoint_toFinset_iff_disjoint.mpr hd,
    equal_reads hl' hr' hn1 hn2 hl (perm_ok hr),?_⟩
  rw [gc hl' hn1,gc hr' hn2]
  exact hg

def inventory (l : Bags) := (List.finRange 12).flatMap l

def unique (l : Bags) := nodupCheck (inventory l) && (inventory l).length == 2910

def Family (S T : Switches) : Prop :=
  (∀ i, S i ∪ T i ⊆ LP01.A ∧ Disjoint (S i) (T i) ∧ LP01.same (S i) (T i) ∧
    LP01.G (S i) = LP01.G (T i) + 1) ∧
  (∀ i j, i ≠ j → Disjoint (S i ∪ T i) (S j ∪ T j)) ∧
  (univ.biUnion fun i => S i ∪ T i).card = 2910

theorem families {l : Bags} {L R : Fin 12 → List Col}
    (hc : Covered) (hn : unique l = true)
    (hp : ∀ i, testPair (L i) (R i) (l i) = true) :
    Compatible l (inputs ∘ L) (inputs ∘ R) ∧ Family (inputs ∘ L) (inputs ∘ R) := by
  simp only [unique,Bool.and_eq_true,beq_iff_eq] at hn
  have nd := nodup_ok hn.1
  obtain ⟨per,cross⟩ := List.nodup_flatMap.mp nd
  have single (i : Fin 12) : (l i).Nodup := per i (List.mem_finRange i)
  have cert (i : Fin 12) := pair hc (single i) (hp i)
  have dist (i j : Fin 12) (h : i < j) : (l i).Disjoint (l j) := by
    have hi : i.val < (List.finRange 12).length := by simp
    have hj : j.val < (List.finRange 12).length := by simp
    have he := List.pairwise_iff_getElem.mp cross i.val j.val hi hj h
    rw [List.getElem_finRange,List.getElem_finRange] at he
    exact he
  refine ⟨fun i => ⟨single i,(cert i).1,(cert i).2.1,(cert i).2.2.1⟩,
    fun i => (cert i).2,?_,?_⟩
  · intro i j ne
    change Disjoint (inputs (L i) ∪ inputs (R i)) (inputs (L j) ∪ inputs (R j))
    rw [← (cert i).1,← (cert j).1,List.disjoint_toFinset_iff_disjoint]
    rcases lt_or_gt_of_ne ne with h|h
    · exact dist i j h
    exact (dist j i h).symm
  · have he : (univ.biUnion fun i => inputs (L i) ∪ inputs (R i)) = (inventory l).toFinset := by
      ext x
      simp only [mem_biUnion,mem_univ,true_and,List.mem_toFinset,inventory,List.mem_flatMap,
        List.mem_finRange]
      exact ⟨fun ⟨i,hi⟩ => ⟨i,List.mem_toFinset.mp ((cert i).1.symm ▸ hi)⟩,
        fun ⟨i,hi⟩ => ⟨i,(cert i).1 ▸ List.mem_toFinset.mpr hi⟩⟩
    change (univ.biUnion fun i => inputs (L i) ∪ inputs (R i)).card = 2910
    rw [he,List.toFinset_card_of_nodup nd,hn.2]

end LP08
