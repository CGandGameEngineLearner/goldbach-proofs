import Conjectures.Collatz.DriftSparsePeak.Energy
import Conjectures.Collatz.DriftSparsePeak.Fejer

noncomputable section
open Finset CollatzDriftPairs DWB Filter
namespace DSP

/-- The nonresonant contribution is negligible compared to the diagonal
term of the Fejér kernel. This leaves a positive proportion on the sparse set. -/
theorem concentration :
    ∃ N : ℕ, ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) →
      (let O := S.filter (fun x => x % 2 = 1)
       let n := O.card
       let q := (S \ S.image T).card
       N ≤ n → q ^ 40 ≤ n ^ 19 → (n:ℝ)^2 / 4 ≤ ∑ h ∈ R n, ‖P O h‖^2) := by
  obtain ⟨C,hc,he⟩ := unweighted
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(3/100:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/100)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (8*C)))
  refine ⟨N+1,?_⟩
  intro S hs O n q hn hq
  have hn' : 0 < n := by omega
  have hcut := tail_bound hn' hq hc (hN n (by omega)) (he S hs n hn')
  have hf : (n:ℝ)^2 / 2 ≤ ∑ h ∈ Icc 1 (2 * n), ‖P O h‖^2 := fejer O
  rw [← sum_filter_add_sum_filter_not _ (fun h => (n:ℝ) * D h ^ 100 ≤ 1)] at hf
  change (∑ h ∈ (Icc 1 (2*n)).filter (fun h => ¬ (n:ℝ) * D h ^ 100 ≤ 1), ‖P O h‖^2)
      ≤ (n:ℝ)^2 / 4 at hcut
  unfold R
  linarith only [hf,hcut]

theorem peak {O : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hE : (n:ℝ)^2 / 4 ≤ ∑ h ∈ R n, ‖P O h‖^2) :
    ∃ h ∈ R n, (1/9600:ℝ) * n * Real.log n ≤ ‖P O h‖^2 := by
  by_contra! hb
  have hc := resonant_card hn
  have ht : (n:ℝ)^2 / 4 ≤ (n:ℝ)^2 / 8 := calc
    _ ≤ ∑ h ∈ R n, ‖P O h‖^2 := hE
    _ ≤ ∑ _h ∈ R n, (1/9600:ℝ) * n * Real.log n :=
      sum_le_sum (fun h hh => (hb h hh).le)
    _ = (1/9600:ℝ) * n * (((R n).card:ℝ) * Real.log n) := by
      rw [sum_const,nsmul_eq_mul]
      ring
    _ ≤ (1/9600:ℝ) * n * (1200 * n) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring
  linarith only [ht,show (0:ℝ)< (n:ℝ)^2 by positivity]

end DSP
end
