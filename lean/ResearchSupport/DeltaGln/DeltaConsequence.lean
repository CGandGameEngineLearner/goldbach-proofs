import ResearchSupport.DeltaGln.DeltaCompleted
import ResearchSupport.DeltaGln.DeltaPrimitiveAP
import ResearchSupport.DeltaGln.DeltaDiscBudget
import ResearchSupport.DeltaGln.CtrAnalytic

/-! From a pole-free completed symmetric power to the required uniform primitive sum.
The constants are shared by all degrees, conductors, characters and all integer endpoints. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Complex
namespace GoldbachGL
open DeltaEuler

theorem perron_cost {D n : ℕ} :
    perronC * (4800 * (10 * (D:ℝ) * (1 + Real.log n)) + D) *
        (n:ℝ) ^ (11/20:ℝ) * (1 + Real.log n) ≤ (D:ℝ) * modeCost 6912144 n := by
  have hu := Real.log_natCast_nonneg n
  have h' : (4800 * (10 * (D:ℝ) * (1 + Real.log n)) + D) ≤
      48001 * (D:ℝ) * (1 + Real.log n) := by
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) hu]
  calc
    _ ≤ perronC * (48001 * (D:ℝ) * (1 + Real.log n)) *
        (n:ℝ) ^ (11/20:ℝ) * (1 + Real.log n) := by
      have := perronC_nonneg
      gcongr
    _ = _ := by unfold perronC modeCost stripScale; ring

theorem RegularTwist.coeff_bound {θ : ℕ → ℝ} {n m d y : ℕ} {χ : DirichletCharacter ℂ d}
    {F : ℂ → ℂ} (h : RegularTwist θ m χ F)
    (hn : 5000 ≤ n) (hm : m ≤ 8 * degreeCut n)
    (hd : 0 < d) (hdn : d ≤ n) (hy : y ≤ n) :
    ‖∑ k ∈ Icc 1 y, coeff θ m χ k‖ ≤ ((m:ℝ)+1) * modeCost 6912144 n := by
  have hn' : 1 ≤ n := by omega
  have hD : ((m+1:ℕ):ℝ) = (m:ℝ)+1 := by simp
  have hM : ((m+1:ℕ):ℝ) ≤ 17 * n := by
    have hmi : (m:ℝ) ≤ 8 * (degreeCut n:ℝ) := by exact_mod_cast hm
    linarith [degree_direct hn']
  have hl (z : ℂ) (hz : z.re = 2) : Real.exp (-2 * ((m+1:ℕ):ℝ)) ≤ ‖F z‖ := by
    rw [hD]
    exact euler_lower_two θ m χ h.euler hz
  have hs (z : ℂ) (hz : -1/2 ≤ z.re) :
      ‖F z‖ ≤ Real.exp (8 * ((m+1:ℕ):ℝ)) *
        ((d:ℝ) * (12 * ((m+1:ℕ):ℝ) + 2) * ‖z+2‖)^(m+1) := by
    rw [hD]
    exact h.growth z hz
  have hb : 0 < 10 * ((m+1:ℕ):ℝ) * (1 + Real.log n) := by
    have := Real.log_natCast_nonneg n
    positivity
  have hc (k : ℕ) (_hk : 1 ≤ k) : ‖coeff θ m χ k‖ ≤ ((m+1:ℕ):ℝ) * Real.log k := by
    rw [hD]
    exact coeff_norm_log θ m χ k
  rw [← hD]
  refine le_trans (norm_sum_of_disc (F:=F) hn' hy (by positivity) hc hb
    (fun _ _ => h.holo.differentiableOn) ?_ ?_
    (fun _ hz => LSeries_eq_two θ m χ h.euler hz)) perron_cost
  · exact fun _ _ z hz => h.nonzero z (re_gt_half_of_disc hz)
  · exact fun t ht z hz => disc_cost hn (by exact_mod_cast hd) (by exact_mod_cast hdn)
      hM hs hl ht hz

theorem CompletedFamily.primitive {θ : ℕ → ℝ} (H : CompletedFamily θ) :
    ∀ᶠ n : ℕ in atTop, PrimitiveEstimate θ 6912144 n := by
  filter_upwards [eventually_ge_atTop 5000,level_eventually] with n hn hq
  intro m hm hm' d hd hd' χ hχ y hy
  obtain ⟨F,hF⟩ := (H m hm d hd χ hχ).regular hd
  exact hF.coeff_bound hn hm' hd (hd'.trans hq) hy

end GoldbachGL
