import Mathlib

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

private lemma costOne {ι : Type*} (E : Finset ι) (f g : ι → ℝ)
    (c n γ : ℝ) (hc : 0 < c) (hn : 0 < n)
    (hb : ∀ D : Finset ι, |(∑ u ∈ D, f u) - ∑ u ∈ D, g u| ≤ γ*n^3) :
    ((E.filter fun u => c*n < |f u-g u|).card:ℝ) * (c*n) ≤ 2*γ*n^3 := by
  let A := E.filter fun u => c*n < f u-g u
  let B := E.filter fun u => c*n < g u-f u
  have hA : (A.card:ℝ) * (c*n) ≤ γ*n^3 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=fun u => f u - g u)
      fun u hu => (mem_filter.mp hu).2.le).trans ?_
    rw [sum_sub_distrib]
    exact (abs_le.mp (hb _)).2
  have hB : (B.card:ℝ) * (c*n) ≤ γ*n^3 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=fun u => g u - f u)
      fun u hu => (mem_filter.mp hu).2.le).trans ?_
    rw [sum_sub_distrib]
    linarith [(abs_le.mp (hb B)).1]
  have sub : (E.filter fun u => c*n < |f u-g u|) ⊆ A ∪ B := by
    intro u hu
    obtain ⟨he,hf⟩ := mem_filter.mp hu
    rcases lt_abs.mp hf with h|h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨he,h⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨he,by linarith⟩))
  have h := ((card_le_card sub).trans (card_union_le _ _))
  have h' : (((E.filter fun u => c*n < |f u-g u|).card):ℝ) ≤ A.card + (B.card:ℝ) := by
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ c*n)).trans ?_
  linarith

theorem simAll {κ : Type*} (T : Finset κ) (c : ℝ) (hc : 0 < c) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (ι : Type) (n : ℝ), 0 < n → ∀ E : Finset ι, c*n^2 ≤ (E.card:ℝ) →
      ∀ f g : κ → ι → ℝ, (∀ i ∈ T, ∀ D : Finset ι,
       |(∑ u ∈ D, f i u) - ∑ u ∈ D, g i u| ≤ γ*n^3) →
      ∃ u ∈ E, ∀ i ∈ T, |f i u-g i u| ≤ c/2*n := by
  let γ := c^2 / (8*(T.card+1:ℝ))
  have hg : 0 < γ := by unfold γ; positivity
  refine ⟨γ,hg,?_⟩
  intro ι n hn E he f g hb
  let B := fun i => E.filter fun u => c/2*n < |f i u-g i u|
  have h : ((T.biUnion B).card:ℝ)*(c/2*n) ≤ (T.card:ℝ)*(2*γ*n^3) := by
    have le : ((T.biUnion B).card:ℝ) ≤ ∑ i ∈ T, ((B i).card:ℝ) := by
      exact_mod_cast card_biUnion_le
    refine (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ c/2*n)).trans ?_
    rw [sum_mul,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => costOne E (f i) (g i) (c/2) n γ (by positivity) hn (hb i hi)
  have hg' : γ * (8*(T.card+1:ℝ)) = c^2 := div_mul_cancel₀ _ (by positivity)
  have hh : ((T.biUnion B).card:ℝ) < E.card := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ c/2*n)
    refine h.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ c/2*n)))
    have ha : (T.card:ℝ)*2*γ < c^2/2 := by nlinarith
    linarith [mul_lt_mul_of_pos_right ha (show 0 < n^3 by positivity)]
  obtain ⟨u,hu,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (T.biUnion B).card < E.card by exact_mod_cast hh)
  exact ⟨u,hu,fun i hi => le_of_not_gt fun hh =>
    hn (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hu,hh⟩⟩)⟩

end TileC
