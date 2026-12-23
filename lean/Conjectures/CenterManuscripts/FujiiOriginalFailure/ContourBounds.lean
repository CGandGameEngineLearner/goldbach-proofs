import Conjectures.CenterManuscripts.FujiiOriginalFailure.ResidueExhaustion

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory Filter Set
open scoped Topology
namespace Fujii
open LeanLab.PNTPort.DirichletZF

@[simp] theorem vertical_add_real (σ t u : ℝ) : vertical σ t + (u : ℂ) = vertical (σ+u) t := by
  unfold vertical; push_cast; ring


theorem mellinSymbol_polyBound_box {a₀ a₁ r₀ r₁ l b : ℝ} (ha₀ : 0 < a₀)
    (hr₀ : 0 < r₀) (hl : 0 < l) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ a ∈ Set.Icc a₀ a₁, ∀ r ∈ Set.Icc r₀ r₁, ∀ σ ∈ Set.Icc l b, ∀ t : ℝ,
      ‖mellinSymbol a r (vertical σ t)‖ ≤ C / (1+|t|)^k := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ)/r₀)
  let K : Set (ℝ × ℝ × ℝ) := Set.Icc a₀ a₁ ×ˢ (Set.Icc r₀ r₁ ×ˢ Set.Icc l b)
  let f := fun p : ℝ × ℝ × ℝ ↦ verticalConstant p.1 p.2.2 p.2.1 n
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hf : ContinuousOn f K := by
    intro p hp
    have ha := ha₀.trans_le hp.1.1
    have hr := hr₀.trans_le hp.2.1.1
    have hσ := hl.trans_le hp.2.2.1
    have hpγ : 0 < p.2.2/p.1+(n:ℝ) := by positivity
    have hγ : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ Real.Gamma (q.2.2/q.1+n)) p :=
      (Real.differentiableAt_Gamma (fun j he ↦ by linarith only [hpγ,he,Nat.cast_nonneg (α := ℝ) j])).continuousAt.comp
        (f := fun q : ℝ × ℝ × ℝ ↦ q.2.2/q.1+n) (by fun_prop (disch := positivity))
    apply ContinuousAt.continuousWithinAt
    dsimp only [f,verticalConstant]
    have hbase : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.1/q.2.2+q.1) p := by fun_prop (disch := positivity)
    have hfirst : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.1) p := by fun_prop
    have hexp : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p := by fun_prop
    exact ((((hbase.pow n).mul hγ).div hfirst ha.ne').rpow hexp (Or.inr hr))
  obtain ⟨C,hC⟩ := hK.bddAbove_image hf
  refine ⟨max C 0, le_max_right _ _, fun a ha r hr σ hσ t ↦ ?_⟩
  have hap := ha₀.trans_le ha.1; have hrp := hr₀.trans_le hr.1; have hσp := hl.trans_le hσ.1
  have he : (k:ℝ) ≤ n*r := ((div_lt_iff₀ hr₀).mp hn).le.trans (mul_le_mul_of_nonneg_left hr.1 (Nat.cast_nonneg _))
  have hvc : 0 ≤ verticalConstant a σ r n := by
    unfold verticalConstant; exact Real.rpow_nonneg (by positivity [Real.Gamma_pos_of_pos (show 0 < σ/a+(n:ℝ) by positivity)]) _
  have hc : verticalConstant a σ r n ≤ max C 0 := (hC (mem_image_of_mem f (show (a,r,σ) ∈ K from ⟨ha,hr,hσ⟩))).trans (le_max_left _ _)
  have ht : 1 ≤ 1+|t| := by linarith [abs_nonneg t]
  have hh := Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg he)
  rw [Real.rpow_neg (by linarith : 0 ≤ 1+|t|) (k:ℝ),Real.rpow_natCast] at hh
  exact (mellinSymbol_decay hap hσp hrp n t).trans (by
    rw [div_eq_mul_inv]; exact mul_le_mul hc hh (Real.rpow_nonneg (by linarith) _) (le_max_right _ _))



theorem beta_logDeriv_polyBound (D : ℝ) (hD : 0 ≤ D) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {σ t η : ℝ}, σ ∈ Set.Icc (1/4) (11/4) → 0 < η → 1/η ≤ D*(1+|t|) →
      (∀ ρ : StripZero, η ≤ ‖vertical σ t-ρ.val‖) →
        ‖logDeriv chi4.LFunction (vertical σ t)‖ ≤ C*(1+|t|)^2 := by
  let A := |(3/4)*betaDiskErrorConstant| + |betaDiskCountConstant| * D
  refine ⟨A*(72*Z), by dsimp [A]; positivity [Z_pos], fun {σ t η} hσ hη hgap hsep ↦ ?_⟩
  have hw := beta_logDeriv_wide hσ hη hsep
  have ht : 1 ≤ 1+|t| := by linarith [abs_nonneg t]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h₁ : (3/4)*betaDiskErrorConstant + betaDiskCountConstant/η ≤ A*(1+|t|) := by
    dsimp [A]; rw [add_mul, mul_assoc]
    apply add_le_add ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) ht))
    rw [div_eq_mul_one_div]; exact mul_le_mul (le_abs_self _) hgap (by positivity) (abs_nonneg _)
  have hB : 1 ≤ 24*Z*(|t|+3) := by nlinarith only [one_le_Z,abs_nonneg t,mul_nonneg Z_pos.le (abs_nonneg t)]
  have h₂ : Real.log (24*Z*(|t|+3)) ≤ 72*Z*(1+|t|) := (Real.log_le_self (by linarith)).trans (by
    nlinarith only [mul_nonneg Z_pos.le (abs_nonneg t)])
  calc _ ≤ _ := hw
       _ ≤ (A*(1+|t|))*(72*Z*(1+|t|)) := mul_le_mul h₁ h₂ (Real.log_nonneg hB) (by positivity)
       _ = _ := by ring


theorem norm_shiftedIntegrand (a r u y σ t : ℝ) :
    ‖shiftedIntegrand a r u y (vertical σ t)‖ =
      ‖logDeriv chi4.LFunction (vertical (σ+u) t)‖ * ‖mellinSymbol a r (vertical σ t)‖ * Real.exp (σ*y) := by
  simp [shiftedIntegrand,Complex.norm_exp]


theorem beta_ne_on_shiftedLine (hRH : RH4) {σ u : ℝ} (hp : 0 < σ+u) (hhalf : σ+u ≠ 1/2) (t : ℝ) :
    chi4.LFunction (vertical σ t+u) ≠ 0 := by
  rw [vertical_add_real]; by_cases h : 1 ≤ σ+u
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4 (Or.inl chi4_ne_one) (by simpa)
  · intro hz; apply hhalf; simpa using hRH (vertical (σ+u) t) (by simpa) (by simpa using lt_of_not_ge h) hz

theorem shiftedIntegrand_continuous_line (hRH : RH4) {a σ u : ℝ} (ha : 0 < a) (r y : ℝ)
    (hσ : 0 < σ) (hσu : 0 < σ+u) (hhalf : σ+u ≠ 1/2) :
    Continuous (fun t ↦ shiftedIntegrand a r u y (vertical σ t)) := by
  apply continuous_iff_continuousAt.mpr; intro t
  exact (analyticAt_shiftedIntegrand ha r u y (by simpa) (beta_ne_on_shiftedLine hRH hσu hhalf t)).continuousAt.comp
    (show ContinuousAt (vertical σ) t by unfold vertical; fun_prop)

end Fujii
