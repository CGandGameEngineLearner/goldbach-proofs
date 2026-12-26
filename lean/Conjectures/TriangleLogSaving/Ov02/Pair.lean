import Conjectures.TriangleLogSaving.Ov02.Defs

namespace OV2
open PairErasure Finset

theorem exists_out {A B C : Finset ℕ} (h : A.card + B.card + C.card < 171) :
    ∃ x ∈ D, x ∉ A ∧ x ∉ B ∧ x ∉ C := by
  have hn : ¬ D ⊆ A ∪ B ∪ C := by
    intro hs
    have h1 := card_le_card hs
    have h2 := card_union_le A B
    have h3 := card_union_le (A ∪ B) C
    rw [D,card_range] at h1
    omega
  obtain ⟨x,hx,hnx⟩ := not_subset.mp hn
  simp only [mem_union,not_or] at hnx
  exact ⟨x,hx,hnx.1.1,hnx.1.2,hnx.2⟩

-- Splitting the reading into the four cells makes the two balance
-- conditions equivalent to equal masses in opposite cells.
private lemma split_obs {A B : Finset ℕ} (ha : A ⊆ D) (hb : B ⊆ D) (m : ℕ → ℝ) :
    obs A m = (∑ x ∈ D \ (A ∪ B), m x) + (∑ x ∈ B \ A, m x) -
      (∑ x ∈ A \ B, m x) - (∑ x ∈ A ∩ B, m x) := by
  have hba : B \ A ⊆ D \ A := by
    intro x hx
    exact mem_sdiff.mpr ⟨hb (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hd : (D \ A) \ (B \ A) = D \ (A ∪ B) := by
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  have hi : A \ (A ∩ B) = A \ B := by
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  have ho := sum_sdiff hba (f := m)
  have hu := sum_sdiff (inter_subset_left (s₁ := A) (s₂ := B)) (f := m)
  rw [hd] at ho
  rw [hi] at hu
  unfold obs
  rw [← sum_sdiff ha]
  rw [sum_congr (s₂ := D \ A) rfl (fun x hx =>
        show (if x ∈ A then -m x else m x) = m x from ite_eq_right (mem_sdiff.mp hx).2),
      sum_congr (s₂ := A) rfl (fun x hx =>
        show (if x ∈ A then -m x else m x) = -m x from ite_eq_left hx),
      sum_neg_distrib,← ho,← hu]
  ring

private lemma has_mass {m : ℕ → ℝ} (hm : Pos m) {S : Finset ℕ} (hs : S ⊆ D) :
    S.Nonempty ↔ 0 < ∑ x ∈ S, m x := by
  constructor
  · exact fun h => sum_pos (fun x hx => hm x (hs hx)) h
  · intro h
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at h
    exact (lt_irrefl _ h)

theorem pair_iff {A B : Finset ℕ} (ha : A ⊆ D) (hb : B ⊆ D) (hne : A ≠ B)
    (hout : ∃ x ∈ D, x ∉ A ∧ x ∉ B) :
    (∃ m, Pos m ∧ obs A m = 0 ∧ obs B m = 0) ↔ meet A B := by
  obtain ⟨x,hx,hxa,hxb⟩ := hout
  have ho : (D \ (A ∪ B)).Nonempty :=
    ⟨x,mem_sdiff.mpr ⟨hx,fun h => (mem_union.mp h).elim hxa hxb⟩⟩
  constructor
  · rintro ⟨m,hm,h1,h2⟩
    rw [split_obs ha hb] at h1
    rw [split_obs hb ha,union_comm B A,inter_comm B A] at h2
    have he : (∑ x ∈ A \ B, m x) = ∑ x ∈ B \ A, m x := by linarith only [h1,h2]
    have hp := (has_mass hm (sdiff_subset (s := D) (t := A ∪ B))).mp ho
    have hl : A \ B ⊆ D := sdiff_subset.trans ha
    have hr : B \ A ⊆ D := sdiff_subset.trans hb
    have hi : 0 < ∑ x ∈ A ∩ B, m x := by linarith only [h1,h2,hp]
    have hd : 0 < ∑ x ∈ A \ B, m x := by
      by_cases h : A ⊆ B
      · have hn : ¬ B ⊆ A := fun h' => hne (Subset.antisymm h h')
        rw [he]
        exact (has_mass hm hr).mp (sdiff_nonempty.mpr hn)
      · exact (has_mass hm hl).mp (sdiff_nonempty.mpr h)
    exact ⟨(has_mass hm (inter_subset_left.trans ha)).mpr hi,
      (has_mass hm hl).mpr hd, (has_mass hm hr).mpr (he ▸ hd)⟩
  · rintro ⟨hi,hl,hr⟩
    -- Give each cell total mass one, distributed uniformly.
    let u (S : Finset ℕ) : ℝ := (S.card : ℝ)⁻¹
    have up (S : Finset ℕ) (hs : S.Nonempty) : 0 < u S :=
      inv_pos.mpr (by exact_mod_cast card_pos.mpr hs)
    have unit (S : Finset ℕ) (hs : S.Nonempty) : (∑ _x ∈ S, u S) = 1 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_inv_cancel₀ (by exact_mod_cast (card_pos.mpr hs).ne')
    let m (x : ℕ) : ℝ :=
      if x ∈ A then (if x ∈ B then u (A ∩ B) else u (A \ B))
      else (if x ∈ B then u (B \ A) else u (D \ (A ∪ B)))
    have hm : Pos m := by
      intro y _
      unfold m
      split <;> split
      · exact up _ hi
      · exact up _ hl
      · exact up _ hr
      · exact up _ ho
    have hI : (∑ y ∈ A ∩ B, m y) = 1 := by
      refine (sum_congr rfl ?_).trans (unit _ hi)
      intro y hy
      simp [m,(mem_inter.mp hy).1,(mem_inter.mp hy).2]
    have hL : (∑ y ∈ A \ B, m y) = 1 := by
      refine (sum_congr rfl ?_).trans (unit _ hl)
      intro y hy
      simp [m,(mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2]
    have hR : (∑ y ∈ B \ A, m y) = 1 := by
      refine (sum_congr rfl ?_).trans (unit _ hr)
      intro y hy
      simp [m,(mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2]
    have hO : (∑ y ∈ D \ (A ∪ B), m y) = 1 := by
      refine (sum_congr rfl ?_).trans (unit _ ho)
      intro y hy
      have hn := (mem_sdiff.mp hy).2
      rw [mem_union,not_or] at hn
      simp [m,hn.1,hn.2]
    refine ⟨m,hm,?_,?_⟩
    · rw [split_obs ha hb,hI,hL,hR,hO]
      norm_num
    · rw [split_obs hb ha,union_comm B A,inter_comm B A,hI,hL,hR,hO]
      norm_num

end OV2
