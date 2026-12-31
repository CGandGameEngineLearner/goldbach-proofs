import Conjectures.TriangleLogSaving.Gi02.Cover
import Conjectures.TriangleLogSaving.Gi02.Short

open Finset Filter Real DR
open scoped Topology Classical
namespace PhaseWin

private theorem midRow {n k l : ℕ} (hn : n ≤ k) (hl : k ≤ l) {t : ℕ × ℕ}
    (a : t ∈ goodRows n) (b : t ∈ goodRows l) : t ∈ goodRows k := by
  simp only [goodRows, mem_filter, mem_product, mem_Icc] at a b ⊢
  exact ⟨⟨⟨a.1.1.1,a.1.1.2.trans hn⟩,a.1.2.1,a.1.2.2.trans hn⟩,
    a.2.1,hl.trans_lt b.2.2.1,a.2.2.2.1,hl.trans b.2.2.2.2.1,
    a.2.2.2.2.2.1.trans_le hn,hl.trans_lt b.2.2.2.2.2.2⟩

private theorem subRow {s : ℕ → Finset (ℕ × ℕ)} (h : s = early ∨ s = late ∨ s = comp)
    (n : ℕ) : s n ⊆ goodRows n := by
  rcases h with rfl | rfl | rfl
  · exact filter_subset ..
  · exact filter_subset ..
  · exact (filter_subset ..).trans (filter_subset ..)

theorem ordered : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ∃ U : Finset (ℕ × ℕ), (U.card:ℝ)*log x ≤ C*x ∧
      ∀ s : ℕ → Finset (ℕ × ℕ), s = single ∨ s = early ∨ s = late ∨ s = comp →
        order x s ∧ ∀ n ∈ Ico x (2*x), s n ⊆ U := by
  obtain ⟨C,hC,h⟩ := cover
  obtain ⟨D,hD,d⟩ := shortP
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,d,eventually_ge_atTop 1] with x hx hd hx1
  obtain ⟨U,hu,hsub⟩ := hx
  let V := (primes x).image fun p => (p,1)
  refine ⟨U ∪ V,?_,?_⟩
  · have hc : (↑(U ∪ V).card : ℝ) ≤ U.card + ((primes x).card:ℝ) := by
      exact_mod_cast (card_union_le U V).trans (Nat.add_le_add_left card_image_le _)
    rw [add_mul]
    exact (mul_le_mul_of_nonneg_right hc (log_nonneg (by exact_mod_cast hx1))).trans
      (by rw [add_mul]; exact add_le_add hu hd.1)
  intro s hs
  rcases hs with rfl | hs
  · refine ⟨⟨?_,?_⟩,?_⟩
    · intro n hn t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      have := (mem_filter.mp hp).2.2.1
      have := (mem_Ico.mp hn).2
      simp only [mul_one]
      omega
    · intro t n _ l _ k hn hl a b
      obtain ⟨p,hp,rfl⟩ := mem_image.mp a
      obtain ⟨q,hq,e⟩ := mem_image.mp b
      have eq : q = p := congrArg Prod.fst e
      subst q
      simp only [mem_filter,mem_Icc] at hp hq
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.1.1,hp.1.2.trans hn⟩,
        hl.trans hq.2.1,hp.2.2.1.trans_le hn,hp.2.2.2⟩,rfl⟩
    · intro n hn t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      obtain ⟨hi,_,_,hp⟩ := mem_filter.mp hp
      exact mem_union_right _ (mem_image.mpr ⟨p,mem_filter.mpr
        ⟨mem_range.mpr ((mem_Icc.mp hi).2.trans_lt (mem_Ico.mp hn).2),hp⟩,rfl⟩)
  refine ⟨⟨?_,?_⟩,fun n hn t ht => mem_union_left _ (hsub n hn (subRow hs n ht))⟩
  · intro n hn t ht
    have := (mem_filter.mp (subRow hs n ht)).2.2.2.2.2.1
    have := (mem_Ico.mp hn).2
    omega
  intro t n _ l _ k hn hl a b
  have hg := midRow hn hl (subRow hs n a) (subRow hs l b)
  rcases hs with rfl | rfl | rfl
  · exact mem_filter.mpr ⟨hg,(mem_filter.mp a).2.trans (Nat.pow_le_pow_left hn 2)⟩
  · exact mem_filter.mpr ⟨hg,(Nat.pow_le_pow_left hl 2).trans_lt (mem_filter.mp b).2⟩
  · obtain ⟨ha,ht⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hg,(mem_filter.mp ha).2.trans
      (Nat.pow_le_pow_left hn 2)⟩,ht⟩

end PhaseWin
