import RationalArcs

open Real TernaryGoldbach
noncomputable section
namespace GoldbachEnergy

/-- A large denominator leaves more of the pointwise budget for the twisted error. -/
theorem pointwise_of_variable_error {N c : ℝ} (hn : 10^20 ≤ N)
    (hrem : ∀ α ∈ minorArcs N, ∀ r : ℚ, (r.den:ℝ) ≤ approximationOrder N →
      |α-r| ≤ 1/(approximationOrder N*r.den) →
      ‖wave N α-principalWave N r.den (α-r)‖ ≤
        c*N/Real.log N - min (0.088*N/Real.log N) (N/r.den.totient)) :
    ∀ α ∈ minorArcs N, ‖wave N α‖ ≤ c*N/Real.log N := by
  intro α hα
  have hn0 : 0 < N := lt_of_lt_of_le (by norm_num) hn
  have hL := LeanLab.Zinoviev1997.log_1e20_ge.trans (Real.log_le_log (by norm_num) hn)
  have ht : 1 ≤ approximationOrder N := by
    dsimp [approximationOrder]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤46) hL 4]
  obtain ⟨r,hq,hβ⟩ := rational_cover (x := α) ht
  have h := hrem α hα r hq hβ
  have hp := le_min (principal_on_minor hn hα r) (norm_principal N _ _ hn0 r.pos)
  have htri := norm_add_le (wave N α-principalWave N r.den (α-r)) (principalWave N r.den (α-r))
  rw [sub_add_cancel] at htri
  linarith only [h,hp,htri]

#print axioms pointwise_of_variable_error
end GoldbachEnergy
