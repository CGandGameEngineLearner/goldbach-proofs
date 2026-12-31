import Conjectures.TriangleLogSaving.Gw08.Upper

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ReflectP

open scoped Topology

private theorem room (C : ℝ) (hc : 1 ≤ C) (k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧ 100*C ≤ Real.log n ^ ((3:ℝ)/8) ∧
      4*C ≤ Real.log n ^ ε ∧ 8*C * Real.log n ^ k ≤ n := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc0 : 0 < C := by linarith
  have ho := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (show (0:ℝ) < 1 by norm_num)).def
    (show 0 < 1/(8*C) by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (show (0:ℝ) < 3/8 by norm_num)).comp ht).eventually
      (eventually_ge_atTop (100*C)),
    ((tendsto_rpow_atTop he).comp ht).eventually (eventually_ge_atTop (4*C)),
    tendsto_natCast_atTop_atTop.eventually ho] with n hl h1 h2 h3
  refine ⟨hl,h1,h2,?_⟩
  have hl0 : 0 < log n := by linarith
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div] at h3
  rw [mul_comm (8*C)]
  exact (le_div_iff₀ (by linarith)).mp h3

theorem survive (C : ℝ) (hc : 1 ≤ C) (k : ℕ) (ε : ℝ) (he : 0 < ε) :
  ∀ᶠ n : ℕ in atTop, ∀ (T : Finset ℤ) (Y B : Finset ℕ),
    (T.card:ℝ) ≤ 50 * Real.sqrt (Real.log n) →
    (∀ x ∈ Y, x ∉ B → ∃ d ∈ T, ∃ a ∈ A n, (a:ℤ) = x+d) →
    (n:ℝ) ≤ C * Real.sqrt (Real.log n) ^ (2*k) * Y.card →
    (∀ d ∈ T, ((rival n d Y).card:ℝ)*(Real.log n)^((k:ℝ)+1-1/8) ≤ n) →
    4 ≤ B.card ∧ ∀ j : ℕ, B.card ≤ j + 1 → (n:ℝ) ≤ j * Real.log n ^ ((k:ℝ)+ε) := by
  filter_upwards [room C hc k ε he] with n h T Y B ht hb hy hd
  obtain ⟨hl,h1,h2,h3⟩ := h
  have hl0 : 0 < Real.log n := by linarith
  have hc0 : 0 < C := by linarith
  let R := T.biUnion fun d => rival n d Y
  have hsub : Y ⊆ B ∪ R := by
    intro x hx
    by_cases h : x ∈ B
    · exact mem_union_left _ h
    obtain ⟨d,hdt,ha⟩ := hb x hx h
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,hdt,mem_filter.mpr ⟨hx,ha⟩⟩)
  have hy' : (Y.card:ℝ) ≤ B.card + (R.card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hR : (R.card:ℝ) * Real.log n ^ ((k:ℝ)+1-1/8) ≤
      (50 * Real.sqrt (Real.log n)) * n := by
    calc
      _ ≤ (∑ d ∈ T, ((rival n d Y).card:ℝ)) * Real.log n ^ ((k:ℝ)+1-1/8) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_biUnion_le
      _ ≤ _ := by
        rw [sum_mul]
        refine (sum_le_sum hd).trans ?_
        rw [sum_const,nsmul_eq_mul]
        gcongr
  have hloss : 2 * (C * Real.log n ^ k) * R.card ≤ (n:ℝ) := by
    have ht' : 0 < Real.sqrt (Real.log n) := by positivity
    apply le_of_mul_le_mul_right _ (show 0 < 50*Real.sqrt (Real.log n) by positivity)
    rw [mul_comm (n:ℝ)]
    apply le_trans _ hR
    rw [show (k:ℝ)+1-1/8 = k+(3:ℝ)/8+1/2 by ring,
      Real.rpow_add hl0, Real.rpow_add hl0, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    calc
      _ = (R.card:ℝ) * (Real.log n ^ k * (100*C) * Real.sqrt (Real.log n)) := by ring
      _ ≤ _ := by gcongr
  rw [pow_mul, Real.sq_sqrt hl0.le] at hy
  have hB : (n:ℝ) ≤ 2*(C * Real.log n ^ k) * B.card := by
    linarith only [hy,hloss, mul_le_mul_of_nonneg_left hy' (show 0 ≤ C*Real.log n^k by positivity)]
  have h4 : 4 ≤ B.card := by
    have h4 : (4:ℝ) ≤ B.card := by
      apply le_of_mul_le_mul_left _ (show 0 < 2 * (C * Real.log n ^ k) by positivity)
      linarith only [hB,h3]
    exact_mod_cast h4
  refine ⟨h4,?_⟩
  intro j hj
  have hj' : (B.card:ℝ) ≤ 2*j := by exact_mod_cast show B.card ≤ 2*j by omega
  rw [Real.rpow_add hl0, Real.rpow_natCast]
  calc
    _ ≤ 2*(C * Real.log n ^ k) * B.card := hB
    _ ≤ 2*(C * Real.log n ^ k) * (2*j) := by gcongr
    _ = (j:ℝ) * (Real.log n ^ k * (4*C)) := by ring
    _ ≤ _ := by gcongr

end ReflectP
