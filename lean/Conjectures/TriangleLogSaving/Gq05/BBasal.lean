import Conjectures.TriangleLogSaving.Gq05.BCut
import Conjectures.TriangleLogSaving.Gq05.BLine

-- Adapted from our GL06 Basal with its original credits.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineQ
open Crown

theorem basal {I J : Type} [Fintype I] [DecidableEq I] (A M : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ M)
    (hd : ∀ p : ℕ, p.Prime → p ≤ 300 → p ∣ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, let N := A*T
    ∀ (R : Finset J) (f : J → (I → ℕ) → ℤ) (s : J → I → ℤ), Aff f s →
    ∀ (a : I), (∀ j ∈ R, s j a = 1) →
    (∀ z ∈ grid I T M, (R.image (fun j => f j z)).card ≤ 103 ∧
      ∀ j ∈ R, ∀ p : ℕ, p.Prime → p ∣ M → ¬(p:ℤ) ∣ f j z) →
      c*(grid I T M).card ≤ net N T M R ∅ f * cash N ^ 103 := by
  obtain ⟨c,hc,h⟩ := line A M ha hm hd
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with T h ht
  intro N R f s hf a ha' hg
  have h0 : 0 ∈ cells T M := mem_filter.mpr ⟨mem_range.mpr ht,dvd_zero _⟩
  have hh (z : I → ℕ) (hz : z ∈ grid I T M) :
      c*(cells T M).card ≤ (∑ i ∈ cells T M, value N R ∅ f (repl a z i)) * cash N ^ 103 := by
    let F := R.image (fun j => f j (repl a z 0))
    obtain ⟨hcard,hgood⟩ := hg _ (repl_grid hz a h0)
    have hw := h 103 F hcard (by decide) (by
      intro t ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      exact hgood j hj)
    have hle : (cells T M).card ≤ N :=
      ((card_filter_le _ _).trans_eq (card_range T)).trans (Nat.le_mul_of_pos_left _ ha)
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hc.le).trans (hw.trans ?_)
    have hc0 : 0 ≤ cash N := by
      apply prod_nonneg
      intro p hp
      have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
      exact div_nonneg (by positivity) (sub_nonneg.mpr hp')
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc0 _)
    simp only [value,prod_empty,sum_boole]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hi,hm',ho⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hm'⟩,?_⟩
    intro j hj p hp
    have he : f j (repl a z i) = (i:ℤ) + f j (repl a z 0) := by
      rw [hf j, hf j, ha' j hj]
      ring
    rw [he]
    exact ho _ (mem_image.mpr ⟨j,hj,rfl⟩) p hp
  have hs := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,← sum_mul,swap_grid a T M (value N R ∅ f)] at hs
  apply le_of_mul_le_mul_left _ (show 0 < ((cells T M).card:ℝ) by
    exact_mod_cast card_pos.mpr ⟨0,h0⟩)
  unfold net
  linarith only [hs]

end EngineQ
