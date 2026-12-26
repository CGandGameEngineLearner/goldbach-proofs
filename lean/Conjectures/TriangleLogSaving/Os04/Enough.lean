import Mathlib
import Conjectures.TriangleLogSaving.Os04.Witness

namespace F
open Finset
open scoped Classical
namespace EdgeBound

def adj (x y : ℕ) : Bool :=
  let c := x &&& y
  c != x && c != y && (c != 0 || ((x ||| y) &&& full) == full)

section
variable {a b i j : ℕ} {m : ℕ → ℝ}

theorem rev {S : Finset ℕ} (h : lin S m = 0) : lin (D \ S) m = 0 := by
  rw [← neg_zero, ← h]
  unfold lin
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun x hx => by by_cases e : x ∈ S <;> simp [e,hx]

set_option maxRecDepth 4096 in
theorem rigid {S T : Finset ℕ} (pos : ∀ x ∈ D, 0 < m x)
    (hs : lin S m = 0) (ht : lin T m = 0) (hd : T ⊆ D) (h : S ⊆ T) : S = T := by
  apply Subset.antisymm h
  intro x hx
  by_contra hn
  have lt : lin T m < lin S m := by
    unfold lin
    refine sum_lt_sum ?_ ?_
    · intro y hy
      by_cases e : y ∈ S
      · simp [e,h e]
      by_cases f : y ∈ T
      · rw [ite_eq_left f,ite_eq_right e]
        linarith [pos y hy]
      simp [e,f]
    · refine ⟨x,hd hx,?_⟩
      rw [ite_eq_left hx,ite_eq_right hn]
      linarith [pos x (hd hx)]
  exact (ne_of_lt lt) (ht.trans hs.symm)

theorem inc (h : a &&& b = a) : paint a ⊆ paint b := by
  intro x hx
  obtain ⟨hd,hx⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hd,?_⟩
  have t := congrArg (fun n : ℕ => n.testBit x) h
  simpa [Nat.testBit_and,hx] using t

theorem dis (h : a &&& b = 0) : paint a ⊆ D \ paint b := by
  intro x hx
  obtain ⟨hd,hx⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨hd,fun y => ?_⟩
  have t := congrArg (fun n : ℕ => n.testBit x) h
  simp [Nat.testBit_and,hx,(mem_filter.mp y).2] at t

theorem adj_ok (pos : ∀ x ∈ D, 0 < m x) (ha : lin (paint i) m = 0)
    (hb : lin (paint j) m = 0) (ne : paint i ≠ paint j) : adj i j = true := by
  simp only [adj,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  refine ⟨⟨fun h => ne (rigid pos ha hb (filter_subset _ _) (inc h)),
    fun h => ne (rigid pos hb ha (filter_subset _ _) (inc (by rwa [Nat.and_comm]))).symm⟩,?_⟩
  by_cases h : i &&& j = 0
  · right
    have e := rigid pos ha (rev hb) sdiff_subset (dis h)
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_and,Nat.testBit_or,full,Nat.testBit_two_pow_sub_one]
    by_cases hd : x < 171
    · have g : x ∈ paint i ↔ x ∈ D \ paint j := by rw [e]
      simp [paint,show x ∈ D from mem_range.mpr hd] at g
      cases u : (i).testBit x <;> cases w : (j).testBit x <;>
        simp [u,w,hd] at g ⊢
    simp [hd]
  exact Or.inl h

end

def rows : List ℕ :=
  ((List.range 175).filter fun i => decide (i ∉ L)).map code ++
    (List.range 10).map (word 5)

theorem rep : ∀ C ∈ B ∪ sample 5, ∃ x ∈ rows, paint x = C := by
  intro C hC
  rcases mem_union.mp hC with hb | hi
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    obtain ⟨hd,hl⟩ := mem_sdiff.mp hi
    exact ⟨code i,List.mem_append.mpr (Or.inl (List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hd),decide_eq_true hl⟩,rfl⟩)),rfl⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨word 5 j,List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨j,List.mem_range.mpr (mem_range.mp hj),rfl⟩)),rfl⟩

def blocks (nodes : List ℕ) : List (Finset ℕ) :=
  nodes.flatMap fun a =>
    let nb := nodes.filter (adj a)
    nb.flatMap fun b =>
      let nc := nb.filter (adj b)
      nc.flatMap fun c => (nc.filter (adj c)).map fun d => {a,b,c,d}

theorem present {nodes : List ℕ} {a b c d : ℕ} (ha : a ∈ nodes) (hb : b ∈ nodes)
    (hc : c ∈ nodes) (hd : d ∈ nodes)
    (ab : adj a b = true) (ac : adj a c = true)
    (ad : adj a d = true) (bc : adj b c = true)
    (bd : adj b d = true) (cd : adj c d = true) :
    ({a,b,c,d} : Finset ℕ) ∈ blocks nodes := by
  unfold blocks
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,
    List.mem_filter.mpr ⟨hb,ab⟩,List.mem_flatMap.mpr ⟨c,
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hc,ac⟩,bc⟩,
    List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨hd,ad⟩,bd⟩,cd⟩,rfl⟩⟩⟩⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 16384 in
theorem bound : (blocks rows).toFinset.card ≤ 4 := by decide +kernel

theorem inside : quads (B ∪ sample 5) ⊆ (blocks rows).toFinset.image (fun U => U.image paint) := by
  intro S hs
  obtain ⟨hS,m,pos,hz⟩ := mem_filter.mp hs
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
  obtain ⟨X,hX⟩ := card_pos.mp (show 0 < S.card by omega)
  have he : (S.erase X).card = 3 := by rw [card_erase_of_mem hX,hcard]
  obtain ⟨Y,Z,W,hyz,hyw,hzw,hrest⟩ := card_eq_three.mp he
  have hY : Y ∈ S.erase X := by rw [hrest]; simp
  have hZ : Z ∈ S.erase X := by rw [hrest]; simp
  have hW : W ∈ S.erase X := by rw [hrest]; simp
  obtain ⟨a,ha,rfl⟩ := rep _ (hsub hX)
  obtain ⟨b,hb,rfl⟩ := rep _ (hsub (mem_erase.mp hY).2)
  obtain ⟨c,hc,rfl⟩ := rep _ (hsub (mem_erase.mp hZ).2)
  obtain ⟨d,hd,rfl⟩ := rep _ (hsub (mem_erase.mp hW).2)
  have za := hz _ hX
  have zb := hz _ (mem_erase.mp hY).2
  have zc := hz _ (mem_erase.mp hZ).2
  have zd := hz _ (mem_erase.mp hW).2

  have hd0 := present ha hb hc hd (adj_ok pos za zb (mem_erase.mp hY).1.symm)
    (adj_ok pos za zc (mem_erase.mp hZ).1.symm)
    (adj_ok pos za zd (mem_erase.mp hW).1.symm)
    (adj_ok pos zb zc hyz) (adj_ok pos zb zd hyw)
    (adj_ok pos zc zd hzw)
  refine mem_image.mpr ⟨{a,b,c,d},List.mem_toFinset.mpr hd0,?_⟩
  rw [image_insert,image_insert,image_insert,image_singleton,← hrest,insert_erase hX]

end EdgeBound

theorem four_suffice : (quads (B ∪ sample 5)).card ≤ 4 :=
  (card_le_card EdgeBound.inside).trans (card_image_le.trans EdgeBound.bound)

end F
