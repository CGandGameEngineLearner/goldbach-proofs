import Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentityLocalMixedLeftLocalMarkedMoveBad
import Conjectures.Goldbach.DivisorCountSubpower

/-! The exceptional set is small even after charging a divisor bound. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace SAXTMV

def exceptional (N : ℕ) : Finset ℕ := rpBad N ∪ (rpBad N).image (fun y => N-y)

set_option maxHeartbeats 2500000 in
private lemma exceptional_card (N : ℕ) :
    ((exceptional N).card:ℝ) ≤ 4 * (N:ℝ)^((5:ℝ)/6) * (Real.log N/Real.log 2) := by
  have hh : (exceptional N).card ≤ (rpBad N).card + (rpBad N).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have ht : ((exceptional N).card:ℝ) ≤ ((rpBad N).card:ℝ) + ((rpBad N).card:ℝ) := by
    exact_mod_cast hh
  linarith only [rpBad_card N,ht]

set_option maxHeartbeats 2500000 in
lemma divisor_cost {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ (∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ D*(n:ℝ)^((1:ℝ)/12)) ∧
    ∀ᶠ N : ℕ in atTop,
      (∑ x ∈ X N, if x ∈ exceptional N then 10 * (D*(N:ℝ)^((1:ℝ)/12)) else 0) ≤
        (η/2) * M N := by
  obtain ⟨D,hD,h⟩ := Conjectures.Goldbach.DivisorCountSubpower (1/12) (by norm_num)
  refine ⟨D,hD,h,?_⟩
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨N₀,ht⟩ := rpLog (show (0:ℝ)<1/12 by norm_num)
    (show 0 < η*Real.log 2/(80*D) by positivity) 3
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (4:ℕ)] with N hN hn
  have hx : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp : (0:ℝ) < N := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  rw [← sum_filter,sum_const,nsmul_eq_mul,M,L]
  have hsub : (X N).filter (fun x => x ∈ exceptional N) ⊆ exceptional N :=
    fun _ hx => (mem_filter.mp hx).2
  refine (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card hsub)).trans (exceptional_card N)) (by positivity)).trans ?_
  rw [← mul_div_assoc (η/2),le_div_iff₀ (by positivity : (0:ℝ) < Real.log N ^ 2)]
  have he : (N:ℝ)^((5:ℝ)/6) * (N:ℝ)^((1:ℝ)/12) * (N:ℝ)^((1:ℝ)/12) = N := by
    rw [← Real.rpow_add hp,← Real.rpow_add hp,show (5:ℝ)/6+1/12+1/12=1 by norm_num,Real.rpow_one]
  let E := 40 * D * (N:ℝ)^((5:ℝ)/6) * (N:ℝ)^((1:ℝ)/12) / Real.log 2
  calc
    _ = E * Real.log N ^ 3 := by unfold E; ring
    _ ≤ E * (η*Real.log 2/(80*D) * (N:ℝ)^((1:ℝ)/12)) :=
      mul_le_mul_of_nonneg_left (ht N hN) (by unfold E; positivity)
    _ = η/2 * ((N:ℝ)^((5:ℝ)/6) * (N:ℝ)^((1:ℝ)/12) * (N:ℝ)^((1:ℝ)/12)) := by
      unfold E
      field_simp
      ring
    _ ≤ _ := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp.le (sigma_ge_one N)) (by positivity)

end SAXTMV
