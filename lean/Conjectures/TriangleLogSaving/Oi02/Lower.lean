import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Ledger

namespace Orchard
open Finset
namespace Good

def tag (i : ℕ) : ℕ :=
  (2805405814158813599479656146588009064694639721000591030831140086590568587575944257657612582076856489813228899143369939800370867147016479214628350275106074399378268472871600667642086115925280172404547297141129216 >>> (4 * i)) &&& 15

def nbr (i : ℕ) : ℕ :=
  ([15864,13804,14738,13187,13189,4803,8995,3647,3679,504,387,389,63,95] : List ℕ)[i]?.getD 0

def adj (i j : ℕ) : Bool := (nbr i).testBit j

def entries := (List.range 175).map (fun i => (rowCode i, tag i))

def pass (p q : ℕ × ℕ) : Bool :=
  (p.1 &&& q.1 == 0) || (p.1 &&& q.1 == p.1) || (p.1 &&& q.1 == q.1) ||
  (adj p.2 q.2 && adj q.2 p.2)

def sized (x : ℕ) : Bool :=
  decide ((List.range 171).countP x.testBit ≤ 85)

def colors : List ℕ := [9,10,11,12,13]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem triangles :
    (List.range 14).all (fun i => (List.range 14).all (fun j =>
      !adj i j || (List.range 14).all fun k =>
        !(adj i k && adj j k) || (nbr i &&& nbr j &&& nbr k == 0))) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem baseCheck :
    entries.all (fun p => decide (p.2 < 14) && sized p.1 && entries.all (pass p)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem extraCheck :
    candidates.all (fun x => decide (x < 2 ^ 171) && sized x &&
      colors.any fun c => entries.all fun p => (x &&& p.1 != x) && pass (x,c) p) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem childCheck :
    (List.range 26).all (fun h => (List.range 175).all fun i =>
      !Book.below (rowCode i) (rowCode h) || decide (i ∈ lost) || (i == h) ||
      decide (i ∈ children h)) = true := by
  decide +kernel

theorem noClique {i j k l : ℕ} (hi : i < 14) (hj : j < 14) (hk : k < 14)
    (a : adj i j) (b : adj i k) (c : adj i l) (d : adj j k) (e : adj j l) (f : adj k l) : False := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp triangles i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  simp only [a, Bool.not_true, Bool.false_or] at h
  have ht := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp [b, d] at ht
  have h0 := congrArg (fun n : ℕ => n.testBit l) ht
  simp [adj] at c e f
  simp [Nat.testBit_and, c, e, f] at h0

theorem card {x : ℕ} (h : sized x) : (cells x).card ≤ 85 := by
  unfold sized at h
  rw [decide_eq_true_eq, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter x.testBit),
    List.toFinset_filter, List.toFinset_range] at h
  exact h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem comparable {A B : Finset ℕ} {m : ℕ → ℝ} (hm : ∀ x ∈ D, 0 < m x)
    (hB : B ⊆ D) (ha : lin A m = 0) (hb : lin B m = 0)
    (hne : A ≠ B) (h : A ⊆ B) : False := by
  have hlt : lin B m < lin A m := by
    apply sum_lt_sum
    · intro x hx
      have hp := hm x hx
      by_cases hA : x ∈ A
      · simp [hA, h hA]
      by_cases hy : x ∈ B <;> simp [hA, hy]
      linarith
    obtain ⟨x, hxb, hxa⟩ := exists_of_ssubset (show A ⊂ B from ⟨h, fun h' => hne (Subset.antisymm h h')⟩)
    refine ⟨x, hB hxb, ?_⟩
    have := hm x (hB hxb)
    simp [hxa, hxb]
    linarith
  rw [ha, hb] at hlt
  exact (lt_irrefl _ hlt)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem apart {A B : Finset ℕ} {m : ℕ → ℝ} (hm : ∀ x ∈ D, 0 < m x)
    (sca : A.card ≤ 85) (scb : B.card ≤ 85)
    (ha : lin A m = 0) (hb : lin B m = 0)
    (h : Disjoint A B) : False := by
  have hlt : -lin A m < lin B m := by
    unfold lin
    rw [← sum_neg_distrib]
    apply sum_lt_sum
    · intro x hx
      have hp := hm x hx
      by_cases hA : x ∈ A
      · simp [hA, disjoint_left.mp h hA]
      by_cases hy : x ∈ B <;> simp [hA, hy]
      linarith
    have hcard : (A ∪ B).card < D.card := by
      have := card_union_le A B
      rw [D, card_range]
      omega
    obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card hcard
    simp only [mem_union, not_or] at hx'
    refine ⟨x, hx, ?_⟩
    have := hm x hx
    simp [hx'.1, hx'.2]
    linarith
  simp [ha, hb] at hlt

theorem codeSubset {x y : ℕ} (hx : x < 2 ^ 171) (h : cells x ⊆ cells y) : x &&& y = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 171
  · by_cases hb : x.testBit i = true
    · have hy := (mem_cells.mp (h (mem_cells.mpr ⟨mem_range.mpr hi, hb⟩))).2
      simp [hb, hy]
    simp [hb]
  have h' := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)))
  simp [h']

def link (V W : Finset ℕ) (i j : ℕ) := aligned V W ∨ adj i j ∧ adj j i

theorem fromPass {p q : ℕ × ℕ} (h : pass p q) :
    link (cells p.1) (cells q.1) p.2 q.2 := by
  simp only [pass, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (Or.inr (Or.inr ((Book.apart_iff _ _).mp (by simp [Book.apart,h]))))
  · exact Or.inl (Or.inl ((Book.below_iff _ _).mp (by simp [Book.below,h])))
  · rw [Nat.and_comm] at h
    exact Or.inl (Or.inr (Or.inl ((Book.below_iff _ _).mp (by simp [Book.below,h]))))
  · exact Or.inr h

theorem entry {i : ℕ} (hi : i ∈ I) : (rowCode i, tag i) ∈ entries :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr (mem_range.mp hi), rfl⟩

theorem basics {i : ℕ} (hi : i ∈ I) :
    tag i < 14 ∧ sized (rowCode i) ∧ ∀ q ∈ entries, pass (rowCode i, tag i) q := by
  simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using
    List.all_eq_true.mp baseCheck _ (entry hi)

set_option maxHeartbeats 6000000 in
theorem rowRel (rows : ∀ i ∈ I, r i = cells (rowCode i)) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) :
    link (r i) (r j) (tag i) (tag j) := by
  rw [rows i hi, rows j hj]
  exact fromPass (p := (rowCode i, tag i)) (q := (rowCode j, tag j))
    ((basics hi).2.2 (rowCode j, tag j) (entry hj))

theorem smaller (rows : ∀ i ∈ I, r i = cells (rowCode i)) {i : ℕ} (hi : i ∈ I) :
    (r i).card ≤ 85 := by
  rw [rows i hi]
  exact Good.card (basics hi).2.1

theorem nestedRel (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    {h : ℕ} (hp : h ∈ P) (sub : nested h U) {j : ℕ} (hj : j ∈ keep) :
    link U (r j) (tag h) (tag j) := by
  obtain ⟨hj', hnot⟩ := mem_sdiff.mp hj
  have hh := Book.par_sub hp
  rcases rowRel rows hh hj' with (h1 | h2 | h3) | h4
  · exact Or.inl (Or.inl (sub.1.trans h1))
  · have hs : Book.below (rowCode j) (rowCode h) :=
      (Book.below_iff _ _).mpr (by rw [← rows h hh, ← rows j hj']; exact h2)
    have hc := List.all_eq_true.mp (List.all_eq_true.mp childCheck h
      (List.mem_range.mpr (mem_range.mp hp))) j (List.mem_range.mpr (mem_range.mp hj'))
    simp [hs, hnot] at hc
    rcases hc with rfl | hc
    · exact Or.inl (Or.inl sub.1)
    · exact Or.inl (sub.2 _ hc)
  · exact Or.inl (Or.inr (Or.inr (Disjoint.mono_left sub.1 h3)))
  · exact Or.inr h4

def tagged (U : Finset ℕ) (c : ℕ) (V : Finset ℕ) (i : ℕ) :=
  V = U ∧ i = c ∨ ∃ j ∈ keep, V = r j ∧ i = tag j

theorem noFour {U : Finset ℕ} {c : ℕ} (hc : c < 14) (hu : U ⊆ D) (hs : U.card ≤ 85)
    (hr : ∀ j ∈ keep, link U (r j) c (tag j))
    (rows : ∀ i ∈ I, r i = cells (rowCode i)) :
    ¬ ∃ F ∈ (insert U B).powersetCard 4, ∃ m : ℕ → ℝ,
      (∀ i ∈ D, 0 < m i) ∧ ∀ V ∈ F, lin V m = 0 := by
  rintro ⟨F, hF, m, hm, hw⟩
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hF
  have cover : ∀ V ∈ F, ∃ i, i < 14 ∧ V ⊆ D ∧ V.card ≤ 85 ∧ tagged U c V i := by
    intro V hV
    rcases mem_insert.mp (hsub hV) with rfl | h
    · exact ⟨c,hc,hu,hs,Or.inl ⟨rfl,rfl⟩⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    have hi' := (mem_sdiff.mp hi).1
    exact ⟨tag i,(basics hi').1,row_sub i,smaller rows hi',Or.inr ⟨i,hi,rfl,rfl⟩⟩
  have join : ∀ V ∈ F, ∀ W ∈ F, ∀ {i j : ℕ}, V ⊆ D → W ⊆ D → V.card ≤ 85 → W.card ≤ 85 →
      tagged U c V i → tagged U c W j → V ≠ W → adj i j := by
    intro V hv W hw' i j sv sw av aw tv tw neq
    have hr' : link V W i j := by
      rcases tv with ⟨rfl,rfl⟩ | ⟨a,ha,rfl,rfl⟩ <;>
        rcases tw with ⟨rfl,rfl⟩ | ⟨b,hb,rfl,rfl⟩
      · exact (neq rfl).elim
      · exact hr b hb
      · rcases hr a ha with (s | t | d) | ⟨x,y⟩
        · exact Or.inl (Or.inr (Or.inl s))
        · exact Or.inl (Or.inl t)
        · exact Or.inl (Or.inr (Or.inr d.symm))
        · exact Or.inr ⟨y,x⟩
      · exact rowRel rows (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1
    rcases hr' with (s | t | d) | e
    · exact (comparable hm sw (hw _ hv) (hw _ hw') neq s).elim
    · exact (comparable hm sv (hw _ hw') (hw _ hv) neq.symm t).elim
    · exact (apart hm av aw (hw _ hv) (hw _ hw') d).elim
    · exact e.1
  obtain ⟨a, ha, b, hb, d, hd, e, he, ab, ad, ae, bd, be, de⟩ :=
    three_lt_card.mp (show 3 < F.card by omega)
  obtain ⟨i, hi, si, ai, ti⟩ := cover _ ha
  obtain ⟨j, hj, sj, aj, tj⟩ := cover _ hb
  obtain ⟨k, hk, sk, ak, tk⟩ := cover _ hd
  obtain ⟨l, _, sl, al, tl⟩ := cover _ he
  exact noClique hi hj hk (join _ ha _ hb si sj ai aj ti tj ab)
    (join _ ha _ hd si sk ai ak ti tk ad) (join _ ha _ he si sl ai al ti tl ae)
    (join _ hb _ hd sj sk aj ak tj tk bd) (join _ hb _ he sj sl aj al tj tl be)
    (join _ hd _ he sk sl ak al tk tl de)
end Good

open Good in
theorem nested_pool (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    (h : ℕ) (hp : h ∈ P) (sub : nested h U) (ne : U.Nonempty) (nb : U ∉ B) : U ∈ pool := by
  classical
  have hh := Book.par_sub hp
  have hu := sub.1.trans (row_sub h)
  have hs := le_trans (card_le_card sub.1) (smaller rows hh)
  exact mem_filter.mpr ⟨mem_powerset.mpr hu, ne, hs, nb,
    noFour (basics hh).1 hu hs (fun _ hj => nestedRel rows hp sub hj) rows⟩

open Good in
theorem family_wide (rows : ∀ i ∈ I, r i = cells (rowCode i)) : family ⊆ wide := by
  classical
  intro U hu
  obtain ⟨x, hxc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  have hc := List.all_eq_true.mp extraCheck x hxc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
    bne_iff_ne] at hc
  obtain ⟨⟨hx, sx⟩, c, hcol, hv⟩ := hc
  have hn : ∀ i ∈ I, ¬ cells x ⊆ r i := by
    intro i hi hsub
    rw [rows i hi] at hsub
    exact (hv _ (entry hi)).1 (codeSubset hx hsub)
  have hr : ∀ j ∈ keep, link (cells x) (r j) c (tag j) := by
    intro j hj
    have hj' := (mem_sdiff.mp hj).1
    rw [rows j hj']
    exact fromPass (hv _ (entry hj')).2
  apply mem_filter.mpr
  have hc' := (show ∀ z ∈ colors, z < 14 by simp [colors]) _ hcol
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr (small _), ?_, Good.card sx, ?_,
    noFour hc' (small _) (Good.card sx) hr rows⟩, ?_⟩
  · exact (not_subset.mp (hn 0 (mem_range.mpr (by decide)))).imp (fun _ h => h.1)
  · intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    exact hn i (mem_sdiff.mp hi).1 (le_of_eq he.symm)
  · intro i hi
    exact hn i (Book.par_sub hi)
end Orchard
