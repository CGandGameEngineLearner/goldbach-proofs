import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.NormStep
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.QuarticEnd
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U35

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB08.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.NormEnd === -/
section
namespace M25.Cyclo
noncomputable section

theorem norm_end {x y : ℤ} (hxy : |y| < |x|) (hc : IsCoprime x y)
    (hx : ¬5 ∣ x) (hy : ¬5 ∣ y)
    (hv : ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 → 5 ∣ padicValInt p (form x y))
    (hl : Real.log |(x:ℝ)| < 180) : False := by
  have hx' : x ≠ 0 := by omega
  obtain ⟨w,t,ht,he⟩ := filtered_power hc hx hy hv
  obtain ⟨A,B,hw⟩ := tau_norm w
  rcases he with ⟨h,hf⟩|⟨h,hf⟩
  · have hu : 2*(1+ξ)*bar (1+ξ) = ↑(3:ℤ)+τ*↑(1:ℤ) := by
      rw [map_add,map_one,bar_gen,tau_pos];norm_num
    obtain ⟨h1,h2⟩ := norm_step h hw hu
    have hf1 : form x y = 1*t^5 := by simpa using hf
    have hn := norm_value h1 h2 (k:=1) (by norm_num) (by norm_num) hf1
    obtain ⟨ha,htn⟩ := norm_constraints hc hx' ht (by norm_num) hf1 hn
    exact quartic_end x y A B hxy hc hl ha htn
      (Or.inl ⟨by simpa only [mul_one,real0,real1] using h1,by simpa only [one_mul,real0,real1] using h2⟩)
  · have hu : 2*(1-ξ)*bar (1-ξ) = ↑(5:ℤ)+τ*↑(-1:ℤ) := by
      rw [map_sub,map_one,bar_gen,tau_neg];push_cast;ring
    obtain ⟨h1,h2⟩ := norm_step h hw hu
    have hn := norm_value h1 h2 (k:=5) (by norm_num) (by norm_num) hf
    obtain ⟨ha,htn⟩ := norm_constraints hc hx' ht (by norm_num) hf hn
    apply quartic_end x y A B hxy hc hl ha htn
    right
    change 32*(2*x^2-x*y+2*y^2)=5*real0 A B-5*real1 A B ∧
      32*(x*y)= -real0 A B +5*real1 A B
    exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

end
end M25.Cyclo
end

/- === END Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.NormEnd === -/
