import Mathlib
import Conjectures.TriangleLogSaving.Oi03.Data

namespace Orchard
open Finset
namespace Nine

def tag (i : ℕ) : ℕ :=
  (2805405814158813599479656146588009064694639721000591030831140086590568587575944257657612582076856489813228899143369939800370867147016479214628350275106074399378268472871600667642086115925280172404547297141129216 >>> (4 * i)) &&& 15

def nbr (i : ℕ) : ℕ :=
  ([504,492,402,387,389,195,291,63,95] : List ℕ)[i]?.getD 0

def adj (i j : ℕ) : Bool := (nbr i).testBit j

def entries := (List.range 175).map (fun i => (rowCode i, tag i))

def pass (p q : ℕ × ℕ) : Bool :=
  (p.1 &&& q.1 == 0) || (p.1 &&& q.1 == p.1) || (p.1 &&& q.1 == q.1) ||
  (adj p.2 q.2 && adj q.2 p.2)

def sized (x : ℕ) : Bool :=
  decide ((List.range 171).countP x.testBit ≤ 85)

def colors : List ℕ := [5,3,4]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem triangles :
    (List.range 9).all (fun i => (List.range 9).all (fun j =>
      !adj i j || (List.range 9).all fun k =>
        !(adj i k && adj j k) || (nbr i &&& nbr j &&& nbr k == 0))) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem baseCheck :
    entries.all (fun p => decide (p.2 < 9) && sized p.1 && entries.all (pass p)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem extraCheck :
    (thin ++ broad).all (fun x => (x.testBit 164 || x.testBit 99) && sized x &&
      colors.any fun c => entries.all fun p => (x % 2^171 != p.1 % 2^171) && pass (x,c) p) = true := by
  decide +kernel

theorem noClique {i j k l : ℕ} (hi : i < 9) (hj : j < 9) (hk : k < 9)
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

theorem subsetCode {x y : ℕ} (h : x &&& y = x) : cells x ⊆ cells y := by
  intro i hi
  obtain ⟨hi, hx⟩ := mem_cells.mp hi
  refine mem_cells.mpr ⟨hi, ?_⟩
  have := congrArg (fun n : ℕ => n.testBit i) h
  simpa [Nat.testBit_and, hx] using this

theorem residue {x y : ℕ} (h : cells x = cells y) : x % 2^171 = y % 2^171 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 171
  · have ht : i ∈ D := mem_range.mpr hi
    have he : i ∈ cells x ↔ i ∈ cells y := by rw [h]
    rw [mem_cells, mem_cells, and_iff_right ht, and_iff_right ht] at he
    rw [decide_eq_true hi, Bool.true_and, Bool.true_and, Bool.eq_iff_iff]
    exact he
  simp [hi]

theorem disjointCode {x y : ℕ} (h : x &&& y = 0) : Disjoint (cells x) (cells y) := by
  rw [disjoint_left]
  intro i hi hj
  have := congrArg (fun n : ℕ => n.testBit i) h
  simp [Nat.testBit_and, (mem_cells.mp hi).2, (mem_cells.mp hj).2] at this

theorem edge {p q : ℕ × ℕ} {m : ℕ → ℝ} (hm : ∀ x ∈ D, 0 < m x)
    (hp : sized p.1) (hq : sized q.1) (h : pass p q)
    (ha : lin (cells p.1) m = 0) (hb : lin (cells q.1) m = 0)
    (hne : cells p.1 ≠ cells q.1) : adj p.2 q.2 ∧ adj q.2 p.2 := by
  simp only [pass, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h
  · exact (apart hm (card hp) (card hq) ha hb (disjointCode h)).elim
  · exact (comparable hm (small _) ha hb hne (subsetCode h)).elim
  · rw [Nat.and_comm] at h
    exact (comparable hm (small _) hb ha (Ne.symm hne) (subsetCode h)).elim
  · exact h

theorem noFour {x c : ℕ} (hc : c ∈ colors) (hx : sized x)
    (hpass : ∀ p ∈ entries, pass (x,c) p)
    (rows : ∀ i ∈ I, r i = cells (rowCode i)) :
    ¬ ∃ F ∈ (insert (cells x) B).powersetCard 4, ∃ m : ℕ → ℝ,
      (∀ i ∈ D, 0 < m i) ∧ ∀ V ∈ F, lin V m = 0 := by
  rintro ⟨F, hF, m, hm, hw⟩
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hF
  have hab : ∀ p ∈ entries, (p : ℕ × ℕ).2 < 9 ∧ sized p.1 ∧ ∀ q ∈ entries, pass p q := by
    simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using baseCheck
  have cover : ∀ V ∈ F, ∃ p ∈ ((x,c) :: entries), V = cells p.1 ∧
      p.2 < 9 ∧ sized p.1 ∧ lin (cells p.1) m = 0 := by
    intro V hV
    rcases mem_insert.mp (hsub hV) with rfl | h
    · refine ⟨(x,c), List.mem_cons_self, rfl, ?_, hx, hw _ hV⟩
      exact (show ∀ z ∈ colors, z < 9 by simp [colors]) _ hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    have hi' := (mem_sdiff.mp hi).1
    have hp : (rowCode i, tag i) ∈ entries :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr (mem_range.mp hi'), rfl⟩
    have t := hab _ hp
    refine ⟨_, List.mem_cons_of_mem _ hp, rows i hi', t.1, t.2.1, ?_⟩
    rw [← rows i hi']
    exact hw _ hV
  have join : ∀ p ∈ ((x,c) :: entries), ∀ q ∈ ((x,c) :: entries), sized p.1 → sized q.1 →
      lin (cells p.1) m = 0 → lin (cells q.1) m = 0 →
      cells p.1 ≠ cells q.1 → adj p.2 q.2 := by
    intro p hp q hq sp sq hp0 hq0 hne
    rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
    · exact (hne rfl).elim
    · exact (edge hm sp sq (hpass _ hq) hp0 hq0 hne).1
    · exact (edge hm sq sp (hpass _ hp) hq0 hp0 hne.symm).2
    · exact (edge hm sp sq ((hab _ hp).2.2 _ hq) hp0 hq0 hne).1
  obtain ⟨a, ha, b, hb, d, hd, e, he, ab, ad, ae, bd, be, de⟩ :=
    three_lt_card.mp (show 3 < F.card by omega)
  obtain ⟨i, hi, rfl, hi', si, wi⟩ := cover _ ha
  obtain ⟨j, hj, rfl, hj', sj, wj⟩ := cover _ hb
  obtain ⟨k, hk, rfl, hk', sk, wk⟩ := cover _ hd
  obtain ⟨l, hl, rfl, _, sl, wl⟩ := cover _ he
  exact noClique hi' hj' hk' (join i hi j hj si sj wi wj ab)
    (join i hi k hk si sk wi wk ad) (join i hi l hl si sl wi wl ae)
    (join j hj k hk sj sk wj wk bd) (join j hj l hl sj sl wj wl be)
    (join k hk l hl sk sl wk wl de)
end Nine

open Nine in
theorem solutions_pool (rows : ∀ i ∈ I, r i = cells (rowCode i)) : solutions ⊆ pool := by
  classical
  intro U hu
  have hm : U ∈ (thin ++ broad).map cells := by
    rw [List.map_append, List.mem_append]
    simpa only [solutions, core, wing, mem_union, List.mem_toFinset] using hu
  obtain ⟨x, hxc, rfl⟩ := List.mem_map.mp hm
  have hc := List.all_eq_true.mp extraCheck x hxc
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, bne_iff_ne] at hc
  obtain ⟨⟨hx, sx⟩, c, hcol, hv⟩ := hc
  refine mem_filter.mpr ⟨mem_powerset.mpr (small _), ?_, Nine.card sx, ?_,
    noFour hcol sx (fun p hp => (hv p hp).2) rows⟩
  · rcases hx with hx | hx
    · exact ⟨164, mem_cells.mpr ⟨mem_range.mpr (by decide), hx⟩⟩
    · exact ⟨99, mem_cells.mpr ⟨mem_range.mpr (by decide), hx⟩⟩
  · intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    have hi' := (mem_sdiff.mp hi).1
    have hp : (rowCode i, tag i) ∈ entries :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr (mem_range.mp hi'), rfl⟩
    rw [rows i hi'] at he
    exact (hv _ hp).1 (residue he.symm)
end Orchard
