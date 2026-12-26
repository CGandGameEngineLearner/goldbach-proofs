import Conjectures.TriangleLogSaving.Of04.Count
import Conjectures.TriangleLogSaving.Of03.Fast

namespace OF03
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

def apartS (H : Finset (Finset ℕ)) : Prop :=
  ∀ C ∈ H, ∀ E ∈ H, C ≠ E → Disjoint C E

def compatTrue (t : Bool) (H : Finset (Finset ℕ)) : Prop :=
  ∃ c ∈ candidates t, ∃ d ∈ candidates t, c ≠ d ∧ H = {pairSet c, pairSet d} ∧
    test t true c d = true

def allTrue (t : Bool) : Finset (Finset (Finset ℕ)) :=
  (cutsS.powersetCard 2).filter (compatTrue t)

def hubsTrue (t : Bool) (x : ℕ) : Finset (Finset (Finset ℕ)) :=
  (allTrue t).filter fun H => ∀ C ∈ H, x ∈ C

lemma test_comm (t s : Bool) (c d : Edge) : test t s c d = test t s d c :=
  compatible_comm (profile t s c) (profile t s d)

lemma cut_sub_card {C : Finset ℕ} (hC : C ∈ cutsS) : C ⊆ D ∧ C.card = 2 :=
  mem_powersetCard.mp (mem_filter.mp hC).1

lemma not_apartS_iff {H : Finset (Finset ℕ)} (hH : H ∈ cutsS.powersetCard 2) :
    ¬ apartS H ↔ ∃ x ∈ D, ∀ C ∈ H, x ∈ C := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hH
  obtain ⟨C, E, hne, rfl⟩ := card_eq_two.mp hcard
  have hCD := (cut_sub_card (hsub (mem_insert_self C {E}))).1
  constructor
  · intro hna
    unfold apartS at hna
    push Not at hna
    obtain ⟨U, hU, V, hV, hUV, hnd⟩ := hna
    have hndCE : ¬ Disjoint C E := by
      simp only [mem_insert, mem_singleton] at hU hV
      rcases hU with rfl | rfl <;> rcases hV with rfl | rfl
      · exact (hUV rfl).elim
      · exact hnd
      · exact fun h => hnd h.symm
      · exact (hUV rfl).elim
    obtain ⟨x, hxC, hxE⟩ := Finset.not_disjoint_iff.mp hndCE
    refine ⟨x, hCD hxC, ?_⟩
    intro U hU
    simp only [mem_insert, mem_singleton] at hU
    rcases hU with rfl | rfl <;> assumption
  · rintro ⟨x, _, hx⟩ hap
    have hdisj := hap C (by simp) E (by simp) hne
    exact Finset.disjoint_left.mp hdisj (hx C (by simp)) (hx E (by simp))

lemma unique_hub {H : Finset (Finset ℕ)} (hH : H ∈ cutsS.powersetCard 2) {x y : ℕ}
    (hx : ∀ C ∈ H, x ∈ C) (hy : ∀ C ∈ H, y ∈ C) : x = y := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hH
  obtain ⟨C, E, hne, rfl⟩ := card_eq_two.mp hcard
  have hCcard := (cut_sub_card (hsub (mem_insert_self C {E}))).2
  have hEcard := (cut_sub_card (hsub (mem_insert_of_mem (mem_singleton_self E)))).2
  by_contra hxy
  have hCeq : ({x, y} : Finset ℕ) = C :=
    Finset.eq_of_subset_of_card_le
      (insert_subset (hx C (by simp)) (singleton_subset_iff.mpr (hy C (by simp))))
      (by rw [card_pair hxy, hCcard])
  have hEeq : ({x, y} : Finset ℕ) = E :=
    Finset.eq_of_subset_of_card_le
      (insert_subset (hx E (by simp)) (singleton_subset_iff.mpr (hy E (by simp))))
      (by rw [card_pair hxy, hEcard])
  exact hne (hCeq.symm.trans hEeq)

lemma nonApart_card (t : Bool) :
    ((solutions t).filter fun H => ¬ apartS H).card =
    ((List.range 171).map fun x => (fan t x).length).sum := by
  have hbi : ((solutions t).filter fun H => ¬ apartS H) = D.biUnion (hubs t) := by
    ext H
    simp only [mem_filter, mem_biUnion, hubs]
    constructor
    · rintro ⟨hsol, hna⟩
      have hpow := (mem_filter.mp hsol).1
      obtain ⟨x, hxD, hxH⟩ := (not_apartS_iff hpow).mp hna
      exact ⟨x, hxD, hsol, hxH⟩
    · rintro ⟨x, hxD, hsol, hxH⟩
      have hpow := (mem_filter.mp hsol).1
      exact ⟨hsol, (not_apartS_iff hpow).mpr ⟨x, hxD, hxH⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑D : Set ℕ) (hubs t) := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro H hHx hHy
    simp only [hubs, mem_filter] at hHx hHy
    exact hxy (unique_hub (mem_filter.mp hHx.1).1 hHx.2 hHy.2)
  rw [hbi, card_biUnion hdisj]
  have hsum : ∑ x ∈ D, (hubs t x).card = ∑ x ∈ D, (fan t x).length :=
    Finset.sum_congr rfl fun x hx => hub_count t hx
  rw [hsum]
  have hD : D = (List.range 171).toFinset := by
    ext x; simp [D]
  rw [hD, List.sum_toFinset _ List.nodup_range]

lemma fanTrue_mem {t : Bool} {x y z : ℕ} :
    (y, z) ∈ fanTrue t x ↔ y ∈ neighbours t x ∧ z ∈ neighbours t x ∧
      y < z ∧ test t true (edge x y) (edge x z) = true := by
  simp [fanTrue, partnersTrue, and_assoc]

lemma fanTrue_nodup (t : Bool) (x : ℕ) : (fanTrue t x).Nodup := by
  unfold fanTrue
  rw [List.nodup_flatMap]
  refine ⟨fun y _ => List.Nodup.map (fun _ _ h => congrArg Prod.snd h)
    ((List.nodup_range.filter _).filter _), ?_⟩
  apply ((List.nodup_range (n := 171)).filter _).imp
  intro a b h
  apply List.disjoint_left.mpr
  intro p ha hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, he⟩ := List.mem_map.mp hb
  exact h (congrArg Prod.fst he.symm)

lemma fanTrue_image {t : Bool} {x : ℕ} (hx : x ∈ D) :
    (fanTrue t x).toFinset.image (double x) = hubsTrue t x := by
  ext H
  have hhub : H ∈ hubsTrue t x ↔ ((H ⊆ cutsS ∧ H.card = 2) ∧ compatTrue t H) ∧ ∀ C ∈ H, x ∈ C := by
    simp only [hubsTrue, allTrue, mem_filter, mem_powersetCard]
  rw [mem_image, hhub]
  constructor
  · rintro ⟨⟨y, z⟩, hm, rfl⟩
    obtain ⟨hy, hz, hl, ht⟩ := fanTrue_mem.mp (List.mem_toFinset.mp hm)
    have cy := (neighbour hx).mp hy
    have cz := (neighbour hx).mp hz
    have hn := common_ne (end_ne cy) (end_ne cz) hl.ne
    have h1 := (one cy).1
    have h2 := (one cz).1
    rw [edge_set] at h1 h2
    dsimp only [double]
    refine ⟨⟨⟨insert_subset h1 (singleton_subset_iff.mpr h2), card_pair hn⟩, ?_⟩, ?_⟩
    · refine ⟨edge x y, cy, edge x z, cz, fun heq => hn (by rw [← edge_set x y, ← edge_set x z, heq]),
        by rw [edge_set, edge_set], ht⟩
    · simp
  · rintro ⟨⟨⟨_, _⟩, ⟨c, hc, d, hd, hne, rfl, ht⟩⟩, hh⟩
    obtain ⟨y, hy, hyEq⟩ := other_end hx (hh (pairSet c) (by simp)) (one hc)
    obtain ⟨z, hz, hzEq⟩ := other_end hx (hh (pairSet d) (by simp)) (one hd)
    have hcEq : c = edge x y :=
      edge_inj (basic hc) (basic ((neighbour hx).mp hy)) (hyEq.trans (edge_set x y).symm)
    have hdEq : d = edge x z :=
      edge_inj (basic hd) (basic ((neighbour hx).mp hz)) (hzEq.trans (edge_set x z).symm)
    subst hcEq; subst hdEq
    have hyz : y ≠ z := fun h => hne (h ▸ rfl)
    rcases lt_or_gt_of_ne hyz with hl | hl
    · exact ⟨(y, z), List.mem_toFinset.mpr (fanTrue_mem.mpr ⟨hy, hz, hl, ht⟩),
        by simp [double, edge_set]⟩
    · exact ⟨(z, y), List.mem_toFinset.mpr (fanTrue_mem.mpr ⟨hz, hy, hl,
        by rw [test_comm]; exact ht⟩),
        by simp [double, edge_set, Finset.pair_comm]⟩

lemma hubTrue_count (t : Bool) {x : ℕ} (hx : x ∈ D) :
    (hubsTrue t x).card = (fanTrue t x).length := by
  have hinj : Set.InjOn (double x) (↑(fanTrue t x).toFinset : Set Edge) := by
    rintro ⟨a, b⟩ h ⟨u, v⟩ h' he
    obtain ⟨ha, hb, hab, _⟩ := fanTrue_mem.mp (List.mem_toFinset.mp h)
    obtain ⟨hu, hv, huv, _⟩ := fanTrue_mem.mp (List.mem_toFinset.mp h')
    have hxa := end_ne ((neighbour hx).mp ha)
    have hxb := end_ne ((neighbour hx).mp hb)
    have hxu := end_ne ((neighbour hx).mp hu)
    have hxv := end_ne ((neighbour hx).mp hv)
    have h1 : ({x, a} : Finset ℕ) ∈ double x (u, v) := by rw [← he]; simp [double]
    have h2 : ({x, b} : Finset ℕ) ∈ double x (u, v) := by rw [← he]; simp [double]
    simp only [double, mem_insert, mem_singleton] at h1 h2
    have h3 := fun h => common_ne hxa hxu h
    have h4 := fun h => common_ne hxa hxv h
    have h5 := fun h => common_ne hxb hxu h
    have h6 := fun h => common_ne hxb hxv h
    grind
  rw [← fanTrue_image hx, card_image_of_injOn hinj, List.toFinset_card_of_nodup (fanTrue_nodup t x)]

lemma allTrue_nonApart_card (t : Bool) :
    ((allTrue t).filter fun H => ¬ apartS H).card =
    ((List.range 171).map fun x => (fanTrue t x).length).sum := by
  have hbi : ((allTrue t).filter fun H => ¬ apartS H) = D.biUnion (hubsTrue t) := by
    ext H
    simp only [mem_filter, mem_biUnion, hubsTrue]
    constructor
    · rintro ⟨ha, hna⟩
      have hpow := (mem_filter.mp ha).1
      obtain ⟨x, hxD, hxH⟩ := (not_apartS_iff hpow).mp hna
      exact ⟨x, hxD, ha, hxH⟩
    · rintro ⟨x, hxD, ha, hxH⟩
      have hpow := (mem_filter.mp ha).1
      exact ⟨ha, (not_apartS_iff hpow).mpr ⟨x, hxD, hxH⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑D : Set ℕ) (hubsTrue t) := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro H hHx hHy
    simp only [hubsTrue, mem_filter] at hHx hHy
    exact hxy (unique_hub (mem_filter.mp hHx.1).1 hHx.2 hHy.2)
  rw [hbi, card_biUnion hdisj]
  have hsum : ∑ x ∈ D, (hubsTrue t x).card = ∑ x ∈ D, (fanTrue t x).length :=
    Finset.sum_congr rfl fun x hx => hubTrue_count t hx
  rw [hsum]
  have hD : D = (List.range 171).toFinset := by ext x; simp [D]
  rw [hD, List.sum_toFinset _ List.nodup_range]

lemma allTrue_filter_apart (t : Bool) :
    (allTrue t).filter apartS = (solutions t).filter apartS := by
  ext H
  have h1 : H ∈ (allTrue t).filter apartS ↔ (H ∈ cutsS.powersetCard 2 ∧ compatTrue t H) ∧ apartS H := by
    simp only [allTrue, mem_filter]
  have h2 : H ∈ (solutions t).filter apartS ↔ (H ∈ cutsS.powersetCard 2 ∧ works t H) ∧ apartS H := by
    simp only [solutions, mem_filter]
  rw [h1, h2]
  constructor
  · rintro ⟨⟨hpow, ⟨c, hc, d, hd, hne, rfl, ht⟩⟩, hap⟩
    have hpsne : pairSet c ≠ pairSet d := fun h => hne (edge_inj (basic hc) (basic hd) h)
    have hdisj : apart c d = true := sep_iff.mpr (hap (pairSet c) (by simp) (pairSet d) (by simp) hpsne)
    exact ⟨⟨hpow, sufficient hc hd hpsne (by rwa [hdisj])⟩, hap⟩
  · rintro ⟨⟨hpow, hw⟩, hap⟩
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hpow
    obtain ⟨C, E, hne, rfl⟩ := card_eq_two.mp hcard
    have hC := hsub (mem_insert_self C {E})
    have hE := hsub (mem_insert_of_mem (mem_singleton_self E))
    have ho1 := must_one hC hE hne hw
    have ho2 := must_one hE hC hne.symm (Finset.pair_comm C E ▸ hw)
    obtain ⟨c, hc, rfl⟩ := from_cut ho1
    obtain ⟨d, hd, rfl⟩ := from_cut ho2
    have hcd : c ≠ d := fun h => hne (h ▸ rfl)
    have hdisj : apart c d = true := sep_iff.mpr (hap (pairSet c) (by simp) (pairSet d) (by simp) hne)
    have ht := necessary hc hd hne hw
    rw [hdisj] at ht
    exact ⟨⟨hpow, ⟨c, hc, d, hd, hcd, rfl, ht⟩⟩, hap⟩

def compatPairs (f : Edge → ℕ × ℕ) : List Edge → List (Edge × Edge)
  | [] => []
  | c :: rest => (rest.filter fun d => compatible (f c) (f d)).map (fun d => (c, d)) ++ compatPairs f rest

lemma compatPairs_length (f : Edge → ℕ × ℕ) (l : List Edge) :
    (compatPairs f l).length = countPairs (l.map f) := by
  induction l with
  | nil => rfl
  | cons c rest ih =>
    simp only [compatPairs, List.length_append, List.length_map, List.map_cons, countPairs, ih]
    rw [List.countP_map, List.countP_eq_length_filter]
    rfl

lemma compatPairs_mem {f : Edge → ℕ × ℕ} {l : List Edge} {c d : Edge}
    (h : (c, d) ∈ compatPairs f l) : c ∈ l ∧ d ∈ l ∧ compatible (f c) (f d) = true := by
  induction l with
  | nil => simp [compatPairs] at h
  | cons a rest ih =>
    simp only [compatPairs, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq] at h
    rcases h with ⟨_, ⟨hd, hc⟩, rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hd, hc⟩
    · obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3⟩

lemma compatPairs_nodup (f : Edge → ℕ × ℕ) {l : List Edge} (hl : l.Nodup) :
    (compatPairs f l).Nodup := by
  induction l with
  | nil => simp [compatPairs]
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
    simp only [compatPairs, List.nodup_append]
    refine ⟨List.Nodup.map (fun _ _ h => congrArg Prod.snd h) (hrest.filter _), ih hrest, ?_⟩
    intro p hp1 q hp2 heq
    subst heq
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp1
    exact ha (compatPairs_mem hp2).1

lemma compatPairs_asymm {f : Edge → ℕ × ℕ} {l : List Edge} (hl : l.Nodup) {c d : Edge}
    (h1 : (c, d) ∈ compatPairs f l) (h2 : (d, c) ∈ compatPairs f l) : False := by
  induction l with
  | nil => simp [compatPairs] at h1
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
    simp only [compatPairs, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, ⟨hd, _⟩, rfl, rfl⟩ | h1
    · rcases h2 with ⟨_, ⟨_, _⟩, heq, _⟩ | h2
      · exact ha (heq ▸ hd)
      · exact ha (compatPairs_mem h2).2.1
    · rcases h2 with ⟨_, ⟨_, _⟩, rfl, rfl⟩ | h2
      · exact ha (compatPairs_mem h1).2.1
      · exact ih hrest h1 h2

lemma compatPairs_either {f : Edge → ℕ × ℕ} {l : List Edge} {c d : Edge}
    (hc : c ∈ l) (hd : d ∈ l) (hne : c ≠ d) (hcomp : compatible (f c) (f d) = true) :
    (c, d) ∈ compatPairs f l ∨ (d, c) ∈ compatPairs f l := by
  induction l with
  | nil => simp at hc
  | cons a rest ih =>
    simp only [List.mem_cons] at hc hd
    simp only [compatPairs, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq]
    rcases hc with rfl | hc <;> rcases hd with rfl | hd
    · exact (hne rfl).elim
    · left; left; exact ⟨d, ⟨hd, hcomp⟩, rfl, rfl⟩
    · right; left; exact ⟨c, ⟨hc, by rw [compatible_comm]; exact hcomp⟩, rfl, rfl⟩
    · rcases ih hc hd with h | h
      · left; right; exact h
      · right; right; exact h

def pairCut (p : Edge × Edge) : Finset (Finset ℕ) := {pairSet p.1, pairSet p.2}

lemma allTrue_card (t : Bool) :
    (allTrue t).card = countPairs ((candidates t).map (profile t true)) := by
  let ps := compatPairs (profile t true) (candidates t)
  have himg : ps.toFinset.image pairCut = allTrue t := by
    ext H
    have ha : H ∈ allTrue t ↔ (H ⊆ cutsS ∧ H.card = 2) ∧ compatTrue t H := by
      simp only [allTrue, mem_filter, mem_powersetCard]
    rw [mem_image, ha]
    constructor
    · rintro ⟨⟨c, d⟩, hmem, rfl⟩
      have hm := List.mem_toFinset.mp hmem
      obtain ⟨hc, hd, hcomp⟩ := compatPairs_mem hm
      have hne : c ≠ d := fun h => by
        subst h
        exact compatPairs_asymm (candidates_nodup t) hm hm
      have hpsne : pairSet c ≠ pairSet d := fun h => hne (edge_inj (basic hc) (basic hd) h)
      dsimp only [pairCut]
      exact ⟨⟨insert_subset (one hc).1 (singleton_subset_iff.mpr (one hd).1), card_pair hpsne⟩,
        ⟨c, hc, d, hd, hne, rfl, hcomp⟩⟩
    · rintro ⟨_, ⟨c, hc, d, hd, hne, rfl, ht⟩⟩
      rcases compatPairs_either hc hd hne ht with h | h
      · exact ⟨(c, d), List.mem_toFinset.mpr h, rfl⟩
      · exact ⟨(d, c), List.mem_toFinset.mpr h, Finset.pair_comm _ _⟩
  have hinj : Set.InjOn pairCut (↑ps.toFinset : Set (Edge × Edge)) := by
    rintro ⟨c₁, d₁⟩ h₁ ⟨c₂, d₂⟩ h₂ heq
    have hm₁ := List.mem_toFinset.mp h₁
    have hm₂ := List.mem_toFinset.mp h₂
    obtain ⟨hc₁, hd₁, _⟩ := compatPairs_mem hm₁
    obtain ⟨hc₂, hd₂, _⟩ := compatPairs_mem hm₂
    have h1 : pairSet c₁ ∈ ({pairSet c₂, pairSet d₂} : Finset (Finset ℕ)) := by
      change _ ∈ pairCut (c₂,d₂)
      rw [← heq]; simp [pairCut]
    have h2 : pairSet d₁ ∈ ({pairSet c₂, pairSet d₂} : Finset (Finset ℕ)) := by
      change _ ∈ pairCut (c₂,d₂)
      rw [← heq]; simp [pairCut]
    simp only [mem_insert, mem_singleton] at h1 h2
    have hne₁ : c₁ ≠ d₁ := fun h => compatPairs_asymm (candidates_nodup t) hm₁ (h ▸ hm₁)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Prod.ext (edge_inj (basic hc₁) (basic hc₂) h1) (edge_inj (basic hd₁) (basic hc₂) h2 |> fun he => (hne₁ ((edge_inj (basic hc₁) (basic hc₂) h1).trans he.symm)).elim)
    · exact Prod.ext (edge_inj (basic hc₁) (basic hc₂) h1) (edge_inj (basic hd₁) (basic hd₂) h2)
    · have hcd1 := edge_inj (basic hc₁) (basic hd₂) h1
      have hcd2 := edge_inj (basic hd₁) (basic hc₂) h2
      subst hcd1; subst hcd2
      exact (compatPairs_asymm (candidates_nodup t) hm₁ hm₂).elim
    · exact (hne₁ ((edge_inj (basic hc₁) (basic hd₂) h1).trans (edge_inj (basic hd₁) (basic hd₂) h2).symm)).elim
  unfold ps at himg hinj
  rw [← himg, card_image_of_injOn hinj, List.toFinset_card_of_nodup (compatPairs_nodup _ (candidates_nodup t)),
    compatPairs_length]

lemma from_counts (summaryPos_ok : summaryFrom (edgeBoth true) = (1188970, 38997, 36375))
    (summaryGood_ok : summaryFrom (edgeBoth false) = (1185713, 38861, 36123)) :
    (solutions true).card = 1186348 ∧
    (solutions false).card = 1182975 ∧
    ((solutions false).filter apartS).card = 1146852 := by
  have hpos := summary_values true summaryPos_ok
  have hgood := summary_values false summaryGood_ok
  have hsplit (t : Bool) :
      ((solutions t).filter apartS).card + ((List.range 171).map fun x => (fanTrue t x).length).sum =
      countPairs ((candidates t).map (profile t true)) := by
    have h := Finset.card_filter_add_card_filter_not (s := allTrue t) apartS
    rw [allTrue_filter_apart, allTrue_nonApart_card, allTrue_card] at h
    exact h
  have hsol (t : Bool) :
      (solutions t).card =
      ((solutions t).filter apartS).card + ((List.range 171).map fun x => (fan t x).length).sum := by
    have h := Finset.card_filter_add_card_filter_not (s := solutions t) apartS
    rw [nonApart_card] at h
    exact h.symm
  have hp1 := hsplit true
  have hp2 := hsol true
  have hg1 := hsplit false
  have hg2 := hsol false
  omega

end
end OF03
