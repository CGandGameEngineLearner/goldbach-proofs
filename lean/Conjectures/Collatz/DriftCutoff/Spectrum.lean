import Conjectures.Collatz.DriftCutoff.Bound
import Conjectures.Collatz.DriftSparsePeak.Concentration

noncomputable section
namespace DCut
open Finset CollatzDriftPairs Filter

def uniform : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ H B : ℕ, 1 ≤ H → N ≤ H →
  (∑ h ∈ DSP.R H, ‖DSP.P (A B) h‖) ≤ ε * (H : ℝ)

theorem amplitude (O : Finset ℕ) (h : ℕ) : ‖DSP.P O h‖ ≤ (O.card:ℝ) := by
  unfold DSP.P
  apply (norm_sum_le _ _).trans
  simp [norm_pow,DWB.atom_norm]

theorem of_bound (hb : bounded) : uniform := by
  obtain ⟨M,hM⟩ := bounded_iff.mp hb
  intro ε hε
  have hl : Tendsto (fun h : ℕ => Real.log (h:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hl.eventually (eventually_ge_atTop (1200 * (M : ℝ) / ε + 1)))
  refine ⟨N,?_⟩
  intro H B hh hn
  have he : 1200 * (M : ℝ) / ε + 1 ≤ Real.log H := hN H hn
  have hp : 0 < Real.log H := lt_of_lt_of_le (by positivity) he
  have hm : 1200 * (M : ℝ) ≤ Real.log H * ε := (div_le_iff₀ hε).mp (by linarith)
  calc
    _ ≤ ∑ _h ∈ DSP.R H, (M:ℝ) :=
      sum_le_sum (fun h _ => (amplitude _ h).trans (by exact_mod_cast hM B))
    _ = ((DSP.R H).card:ℝ) * M := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply (mul_le_mul_iff_left₀ hp).mp
      calc
        _ = (((DSP.R H).card:ℝ) * Real.log H) * M := by ring
        _ ≤ (1200 * H) * (M:ℝ) :=
          mul_le_mul_of_nonneg_right (DSP.resonant_card hh) (by positivity)
        _ = (H:ℝ) * (1200 * M) := by ring
        _ ≤ (H:ℝ) * (Real.log H * ε) := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = _ := by ring

theorem of_uniform (hu : uniform) : bounded := by
  obtain ⟨N,hN⟩ := hu (1/8) (by norm_num)
  obtain ⟨K,hK⟩ := DSP.concentration
  refine bounded_iff.mpr ⟨N+K,?_⟩
  intro B
  by_contra! hlarge
  let n := (A B).card
  have hn : 0 < n := by unfold n; omega
  have hn' : 0 < (n:ℝ) := by positivity
  have hpos : ∀ x ∈ S B, 0 < x := fun _ hx => (mem_S.mp hx).1
  have hq : ((S B \ (S B).image DWB.T).card)^40 ≤ n^19 := by
    rw [sdiff_eq_empty_iff_subset.mpr (S_pre B),card_empty,zero_pow (by decide : 40 ≠ 0)]
    exact Nat.zero_le _
  have hE : (n:ℝ)^2 / 4 ≤ ∑ h ∈ DSP.R n, ‖DSP.P (A B) h‖^2 :=
    hK (S B) hpos (show K ≤ n by unfold n; omega) hq
  have hsum := hN n B hn (by unfold n; omega)
  have hbad : (n:ℝ)^2 / 4 ≤ (n:ℝ)^2 / 8 := calc
    _ ≤ ∑ h ∈ DSP.R n, ‖DSP.P (A B) h‖^2 := hE
    _ ≤ ∑ h ∈ DSP.R n, (n:ℝ) * ‖DSP.P (A B) h‖ := by
      refine sum_le_sum (fun h _ => ?_)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (amplitude _ _) (norm_nonneg _)
    _ ≤ (n:ℝ) * (1/8 * n) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum hn'.le
    _ = _ := by ring
  linarith only [hbad,show (0:ℝ)< (n:ℝ)^2 by positivity]

end DCut
end
