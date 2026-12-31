import Conjectures.TriangleLogSaving.Gq10.BLine
import Conjectures.TriangleLogSaving.Gq10.BCut

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Basal via EngineD.basal, using our GR05 estimates.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace DenseQ
open Crown EngineD

theorem peel {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] (A M : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ M)
    (hd : ∀ p : ℕ, p.Prime → p ≤ 300 → p ∣ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, let N := A*T
    ∀ (R W : Finset J) (f : J → (I → ℕ) → ℤ) (s : J → I → ℤ) (gate : (I → ℕ) → Prop), Aff f s →
    W ⊆ R → ∀ (m : ℕ), m ≤ 130 → ∀ (a : I), Stable gate a →
    (∀ z ∈ grid I T M, (W.image fun j => s j a * f j z).card ≤ m) → (∀ j ∈ W, s j a = 1 ∨ s j a = -1) →
    (∀ j ∈ R \ W, s j a = 0) →
    (∀ z ∈ grid I T M, ∀ j ∈ R, ∀ p : ℕ, p.Prime → p ∣ M → ¬(p:ℤ) ∣ f j z) →
      c * net gate N T M (R \ W) ∅ f ≤ net gate N T M R ∅ f * cash N ^ m := by
  obtain ⟨c,hc,h⟩ := line A M ha hm hd
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with T h ht
  intro N R W f s gate hf hw m hr a st img ha' hz0 hg
  have h0 : 0 ∈ cells T M := mem_filter.mpr ⟨mem_range.mpr ht,dvd_zero _⟩
  have hc0 : 0 ≤ cash N := by
    apply prod_nonneg
    intro p hp
    have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
    exact div_nonneg (by positivity) (sub_nonneg.mpr hp')
  have hh (z : I → ℕ) (hz : z ∈ grid I T M) :
      c*(cells T M).card * value gate N (R \ W) ∅ f z ≤
        (∑ i ∈ cells T M, value gate N R ∅ f (repl a z i)) * cash N ^ m := by
    by_cases hdry : gate z ∧ dry N (R \ W) f z
    case neg =>
      rw [show value gate N (R \ W) ∅ f z = 0 from ite_eq_right hdry, mul_zero]
      exact mul_nonneg (sum_nonneg fun _ _ => by simp [value]; split <;> norm_num)
        (pow_nonneg hc0 _)
    rw [show value gate N (R \ W) ∅ f z = 1 by simp [value, hdry], mul_one]
    let shift := fun j => s j a * f j (repl a z 0)
    let F := W.image shift
    have hgood := hg _ (repl_grid hz a h0)
    have hb := h m F (img _ (repl_grid hz a h0)) hr (by
      intro t ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      intro p hp hm'
      have ht' := hgood j (hw hj) p hp hm'
      rcases ha' j hj with h1|h1 <;> simpa [shift,h1] using ht')
    have hle : (cells T M).card ≤ N :=
      ((card_filter_le _ _).trans_eq (card_range T)).trans (Nat.le_mul_of_pos_left _ ha)
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hc.le).trans (hb.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc0 _)
    simp only [value,prod_empty,sum_boole]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hi,hm',ho⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hm'⟩,(st z i).mpr hdry.1,?_⟩
    intro j hj p hp
    by_cases hjw : j ∈ W
    · have hx := ho _ (mem_image.mpr ⟨j,hjw,rfl⟩) p hp
      have he : s j a * f j (repl a z i) = (i:ℤ) + shift j := by
        unfold shift
        rw [hf j, hf j]
        rcases ha' j hjw with h1|h1 <;> rw [h1] <;> ring
      rw [← he] at hx
      exact fun hdiv => hx (dvd_mul_of_dvd_right hdiv _)
    · have hj' := mem_sdiff.mpr ⟨hj,hjw⟩
      rw [hf j, hz0 j hj', zero_mul, add_zero]
      exact hdry.2 j hj' p hp
  have hs := sum_le_sum hh
  rw [← mul_sum,← sum_mul,swap_grid a T M (value gate N R ∅ f)] at hs
  apply le_of_mul_le_mul_left _ (show 0 < ((cells T M).card:ℝ) by
    exact_mod_cast card_pos.mpr ⟨0,h0⟩)
  unfold net
  linarith only [hs]

end DenseQ
