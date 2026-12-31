import Conjectures.TriangleLogSaving.Lc02.ColBase

namespace LC02
open Finset

-- Adapted from the checked module Conjectures.TriangleLogSaving.Dn05.Core,
-- namespace DC1429, in particular dv, sqne, rowFacts, and cardD.
lemma dv {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : 1 < d) (hle : d < p*q) :
    d ∣ p*q ↔ d = p ∨ d = q := by
  constructor
  · intro h
    by_cases hpd : p ∣ d
    · obtain ⟨j,hj⟩ := hpd
      rw [hj] at h
      rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mul_dvd_mul_left hp.pos h) with rfl|rfl
      · exact Or.inl (by simpa using hj)
      · omega
    exact Or.inr (((Nat.dvd_prime hq).mp ((hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left h)).resolve_left (by omega))
  rintro (rfl|rfl)
  · exact dvd_mul_right _ _
  exact dvd_mul_left _ _

lemma sqne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    ¬∃ r : ℕ, r^2 = p*q := by
  rintro ⟨r,hr⟩
  have hr' : p ∣ r := hp.dvd_of_dvd_pow (n:=2) (hr ▸ dvd_mul_right _ _)
  have hpp : p^2 ∣ p*q := hr ▸ pow_dvd_pow_of_dvd hr' 2
  rw [sq] at hpp
  have := ((Nat.dvd_prime hq).mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hpp)).resolve_left hp.ne_one
  omega

set_option maxHeartbeats 900000 in
lemma rowFacts (r : Row) (ho : ok r) :
    (1 ≤ r.1 ∧ r.1 ≤ N ∧ N ≤ 4*r.1 ∧ r.1 < N/2 ∧ (N-r.1).Prime ∧
      N < r.1.minFac^3 ∧ ¬∃ t : ℕ, t^2 = r.1) ∧
    (r.1.Prime ↔ r.2 = 0) ∧
    ∀ d : ℕ, 1 < d → d ≤ D → (vis r).count d = if d ∣ r.1 then 1 else 0 := by
  rcases r with ⟨x,p⟩
  obtain ⟨hc,hp⟩ := ho
  simp only [chk,decide_eq_true_eq] at hc
  simp only [facs,List.mem_cons] at hp
  obtain ⟨hx,hy,hc⟩ := hc
  have hn := hp (N-x) (Or.inl rfl)
  have nlo : 4*D < N := by decide
  have llo : 4363 ≤ D := by decide
  refine ⟨⟨by omega,by omega,hx,hy,hn,?_⟩,?_⟩
  · rcases hc with rfl|⟨hlt,_,hb,he⟩
    · have pr := hp x (Or.inr (by simp))
      constructor
      · rw [pr.minFac_eq]
        exact lt_of_lt_of_le (by decide : N < 4363^3) (Nat.pow_le_pow_left (by omega) 3)
      rintro ⟨t,ht⟩
      rw [sq] at ht
      by_cases ht' : t = 1
      · rw [ht',one_mul] at ht
        omega
      exact Nat.not_prime_mul ht' ht' (ht ▸ pr)
    · have pn : p ≠ 0 := by intro h; rw [h,zero_mul] at he; omega
      have pp := hp p (Or.inr (by simp [pn]))
      have pq := hp (x/p) (Or.inr (by simp [pn]))
      have fac : x.minFac = p ∨ x.minFac = x/p := by
        apply ((Nat.minFac_prime (show x ≠ 1 by omega)).dvd_mul.mp (he ▸ Nat.minFac_dvd x : x.minFac ∣ p*(x/p))).imp
        · intro h
          exact ((Nat.dvd_prime pp).mp h).resolve_left (Nat.minFac_prime (by omega : x ≠ 1)).ne_one
        · intro h
          exact ((Nat.dvd_prime pq).mp h).resolve_left (Nat.minFac_prime (by omega : x ≠ 1)).ne_one
      exact ⟨hb.trans_le (Nat.pow_le_pow_left (by omega : p ≤ x.minFac) _), he.symm ▸ sqne pp pq hlt⟩
  rcases hc with rfl|⟨hlt,_,_,he⟩
  · have pr := hp x (Or.inr (by simp))
    refine ⟨iff_of_true pr rfl,?_⟩
    intro d hd hD
    have nd : ¬d ∣ x := by rw [Nat.dvd_prime pr]; omega
    simp [vis,nd]
  · have pn : p ≠ 0 := by intro h; rw [h,zero_mul] at he; omega
    have pp := hp p (Or.inr (by simp [pn]))
    have pq := hp (x/p) (Or.inr (by simp [pn]))
    have np : ¬Nat.Prime x := fun h => Nat.not_prime_mul pp.ne_one pq.ne_one (he ▸ h)
    refine ⟨iff_of_false np pn,?_⟩
    intro d hd hD
    have hv : d ∣ x ↔ d = p ∨ d = x/p := by
      exact (Iff.of_eq (congrArg (d ∣ ·) he)).trans (dv pp pq hd (by omega))
    simp only [vis,pn,ite_false,hv]
    split_ifs <;> simp only [List.count_cons,List.count_nil,beq_iff_eq] <;> split_ifs <;> omega

private def cloud (L : List Row) := (L.map Prod.fst).toFinset

lemma cardD (L : List Row) (okL : ∀ r ∈ L, ok r) (nod : (L.map Prod.fst).Nodup)
    (d : ℕ) (hd : 1 < d) (hD : d ≤ D) :
    ((cloud L).filter (d ∣ ·)).card = (L.flatMap vis).count d := by
  rw [cloud,List.filter_toFinset,List.toFinset_card_of_nodup (nod.filter _)]
  clear nod
  induction L with
  | nil => simp
  | cons r l ih =>
    have eq := (rowFacts _ (okL r (by simp))).2.2 d hd hD
    have rec' := ih fun a ha => okL a (by simp [ha])
    rw [List.map_cons,List.flatMap_cons,List.count_append,eq,List.filter_cons]
    split <;> simp_all [Nat.add_comm]



private lemma at_col (j : ℕ) : col j = {cell j 0,cell j 1,cell j 2} := by
  rw [col,show range 3 = {0,1,2} by decide]
  simp only [image_insert,image_singleton]

private lemma col_items (c : Col) (x : ℕ) :
    x ∈ col c.1 ↔ ∃ r ∈ items c, r.1 = x := by
  simp only [at_col,mem_insert,mem_singleton,items,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨_,.inl rfl,rfl⟩
    · exact ⟨_,.inr (.inl rfl),rfl⟩
    · exact ⟨_,.inr (.inr rfl),rfl⟩
  · rintro ⟨r,rfl|rfl|rfl,rfl⟩ <;> simp

lemma sub {L : List Col} (h : Valid L) : inputs L ⊆ A := by
  intro j hj
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
  refine mem_filter.mpr ⟨mem_range.mpr (h.1 c hc),?_⟩
  intro x hx
  obtain ⟨r,hr,rfl⟩ := (col_items c x).mp hx
  have data := h.2 r (List.mem_flatMap.mpr ⟨c,hc,hr⟩)
  obtain ⟨_,_,lo,hi,pr,b,ns⟩ := (rowFacts r data).1
  exact ⟨lo,by omega,pr,b,fun e => ns ⟨_,e⟩⟩

private lemma cols_cloud (L : List Col) : rows (inputs L) = cloud (L.flatMap items) := by
  ext x
  simp only [rows,inputs,cloud,mem_biUnion,List.mem_toFinset,List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨j,⟨c,hc,rfl⟩,hx⟩
    obtain ⟨r,hr,rfl⟩ := (col_items c x).mp hx
    exact ⟨r,⟨c,hc,hr⟩,rfl⟩
  · rintro ⟨r,⟨c,hc,hr⟩,rfl⟩
    exact ⟨_,⟨c,hc,rfl⟩,(col_items c _).mpr ⟨_,hr,rfl⟩⟩

private lemma col_rows_nd {L : List Col} (h : Valid L) (nd : (L.map Prod.fst).Nodup) :
    ((L.flatMap items).map Prod.fst).Nodup := by
  rw [List.map_flatMap,List.nodup_flatMap]
  constructor
  · intro c _
    simp [items,cell,k]
  · rw [List.Nodup,List.pairwise_map] at nd
    refine nd.imp_of_mem ?_
    intro c b hc hb e
    apply List.disjoint_iff_ne.mpr
    intro x hx y hy
    have lc := h.1 c hc
    have lb := h.1 b hb
    simp only [items,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
      cell] at hx hy
    unfold k at lc lb hx hy
    omega

lemma gc {L : List Col} (h : Valid L) (nd : (L.map Prod.fst).Nodup) :
    G (inputs L) = ((L.flatMap items).filter fun r => r.2 == 0).length := by
  rw [G,cols_cloud,cloud,List.filter_toFinset,
    List.toFinset_card_of_nodup ((col_rows_nd h nd).filter _),List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro r hr
  rw [Bool.eq_iff_iff]
  simp [(rowFacts _ (h.2 _ hr)).2.1]

private lemma rowH (r : Row) (hr : ok r) :
    r.1.minFac^5 ≤ N^2 ↔ r.2 ≠ 0 ∧ r.2 ^ 5 ≤ N^2 := by
  obtain ⟨facts,pr,_⟩ := rowFacts r hr
  by_cases pn : r.2 = 0
  · have lb := facts.2.2.1
    have bound : 20747636910 ≤ r.1 := by unfold N at lb; omega
    have big := Nat.pow_le_pow_left bound 5
    have ex : N^2 < 20747636910^5 := by decide
    rw [(pr.mpr pn).minFac_eq]
    exact iff_of_false (Nat.not_le.mpr (ex.trans_le big)) (fun e => e.1 pn)
  · obtain ⟨c,ps⟩ := hr
    simp only [chk,decide_eq_true_eq] at c
    obtain ⟨lt,_,_,eq⟩ := c.2.2.resolve_left pn
    have p := ps r.2 (by simp [facs,pn])
    have q := ps (r.1/r.2) (by simp [facs,pn])
    have lp := Nat.minFac_le_of_dvd p.two_le (show r.2 ∣ r.1 from ⟨_,eq⟩)
    have pm := Nat.minFac_prime (show r.1 ≠ 1 by
      have lo := facts.2.2.1
      unfold N at lo
      omega)
    have dd : r.1.minFac ∣ r.2 * (r.1/r.2) := by rw [← eq]; exact Nat.minFac_dvd _
    have fac : r.1.minFac = r.2 := by
      rcases pm.dvd_mul.mp dd with dv|dv
      · exact ((Nat.dvd_prime p).mp dv).resolve_left pm.ne_one
      · have := ((Nat.dvd_prime q).mp dv).resolve_left pm.ne_one
        omega
    rw [fac,and_iff_right pn]

lemma hc {L : List Col} (h : Valid L) (nd : (L.map Prod.fst).Nodup) :
    H (inputs L) = ((L.flatMap items).filter fun r => r.2 != 0 && r.2 ^ 5 ≤ N^2).length := by
  rw [H,cols_cloud,cloud,List.filter_toFinset,
    List.toFinset_card_of_nodup ((col_rows_nd h nd).filter _),List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro r hr
  rw [Bool.eq_iff_iff]
  simp [rowH _ (h.2 _ hr)]

private lemma items_length (L : List Col) : (L.flatMap items).length = 3 * L.length := by
  induction L with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,show (items c).length=3 from rfl]
    omega

lemma equal_reads {L M : List Col} (hl : Valid L) (hm : Valid M)
    (nl : (L.map Prod.fst).Nodup) (nm : (M.map Prod.fst).Nodup)
    (len : L.length = M.length) (eq : (seen L).Perm (seen M)) :
    same (inputs L) (inputs M) := by
  intro d hd
  obtain ⟨lo,hi⟩ := mem_Icc.mp hd
  rw [cols_cloud,cols_cloud]
  rcases lo.eq_or_lt with rfl | lo
  · simp only [one_dvd,filter_true,cloud,List.toFinset_card_of_nodup (col_rows_nd hl nl),
      List.toFinset_card_of_nodup (col_rows_nd hm nm),List.length_map,items_length,len]
  · rw [cardD _ hl.2 (col_rows_nd hl nl) d lo hi,cardD _ hm.2 (col_rows_nd hm nm) d lo hi]
    exact eq.count_eq d

end LC02
