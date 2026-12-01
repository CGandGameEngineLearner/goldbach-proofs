import New.Derivatives.Vacuum.VacuumDescent

/-!
# The content of `ERH.BostMoretBaillyKeyFormula`: a linear mean of an `L²` profile

The structure `ERH.BostMoretBaillyKeyFormula P M` has the fields `h_Fal_class`, `steinitzClass`,
`bottomCMType`, `contentLogNorm`, `C_cont`, which no field ties to the abelian varieties of the
stages. This file states what the structure asserts once they are eliminated:

* `ERH.HasLinearL2VacuumMean P M`: there are a constant `C ≥ 0` and, at every stage `s`, a table
  `h_L2 s` on the infinite places of the coefficient field `(M s).K` whose weighted mean is at most
  `C * g_s` (`g_s` the number of infinite places of `P.E s`) and which bounds every conjugate of
  every rational reading of the vacuum `(M s).F_vac`, up to the Gaussian shell term;
* `ERH.nonempty_bostMoretBaillyKeyFormula_iff`: the structure is inhabited if and only if
  `ERH.HasLinearL2VacuumMean P M` holds.

So a proof of the key formula for the stages has to produce exactly such a table; the Faltings
height enters the proof, not the statement.
-/

noncomputable section

namespace ERH

open NumberField New New.Space

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- A stage-uniform linear bound for the mean of a table on the infinite places of the coefficient
fields that bounds all conjugates of all rational readings of the vacuum. -/
def HasLinearL2VacuumMean (P : Parameters k) (M : ∀ s : ℕ, ERH.ThetaModel P s) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ h_L2 : ∀ s, InfinitePlace (M s).K → ℝ,
    (∀ s, (∑ w : InfinitePlace (M s).K, (w.mult : ℝ) * h_L2 s w) / Module.finrank ℚ (M s).K ≤
      C * (Core.numInfPlaces (P.E s) : ℝ)) ∧
    ∀ (s : ℕ) (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ (M s).F_vac 0)‖ ≤
        Real.exp (h_L2 s (InfinitePlace.mk (σ.toRingHom.comp (M s).K.val.toRingHom)) +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))))

/-- A linear mean gives the structure: zero heights and the content term `C * g_s`. -/
def BostMoretBaillyKeyFormula.ofLinearMean {P : Parameters k} {M : ∀ s : ℕ, ERH.ThetaModel P s}
    (C : ℝ) (hC : 0 ≤ C) (h_L2 : ∀ s, InfinitePlace (M s).K → ℝ)
    (h_mean : ∀ s, (∑ w : InfinitePlace (M s).K, (w.mult : ℝ) * h_L2 s w) /
      Module.finrank ℚ (M s).K ≤ C * (Core.numInfPlaces (P.E s) : ℝ))
    (h_arch : ∀ (s : ℕ) (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ (M s).F_vac 0)‖ ≤
        Real.exp (h_L2 s (InfinitePlace.mk (σ.toRingHom.comp (M s).K.val.toRingHom)) +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))))) :
    ERH.BostMoretBaillyKeyFormula P M where
  h_Fal_class _ _ := 0
  steinitzClass _ _ := 1
  bottomCMType _ _ := 1
  contentLogNorm s := C * (Core.numInfPlaces (P.E s) : ℝ)
  C_cont := C
  hC_cont_nonneg := hC
  contentLogNorm_le _ := le_rfl
  h_L2 := h_L2
  mean_L2_slope_le s := by
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hlog : 0 ≤ (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) :=
      mul_nonneg (by positivity) (Real.log_nonneg h2pi)
    have := h_mean s
    simp only [Finset.sum_const_zero, zero_div, zero_add]
    linarith
  torsion_arch_le := h_arch

/-- The structure gives a linear mean, with the constant
`max (M_F / (2 [k : ℚ]) + log (2π) / 4 + C_cont) 0`. -/
theorem BostMoretBaillyKeyFormula.hasLinearL2VacuumMean {P : Parameters k}
    {M : ∀ s : ℕ, ERH.ThetaModel P s} (B : ERH.BostMoretBaillyKeyFormula P M) :
    HasLinearL2VacuumMean P M := by
  set M_F : ℝ := ERH.VacuumDescent.bottomFaltingsHeightCap P B.h_Fal_class
  set C_lin : ℝ := M_F / (2 * (Module.finrank ℚ k : ℝ)) + Real.log (2 * Real.pi) / 4 + B.C_cont
  refine ⟨max C_lin 0, le_max_right _ _, B.h_L2, fun s ↦ ?_, B.torsion_arch_le⟩
  have h_st := ERH.VacuumDescent.steinitz_faltingsHeight_le_of_finiteClasses P B.h_Fal_class s
    (B.steinitzClass s) (B.bottomCMType s)
  have h_sum := h_st.1.trans_eq h_st.2.1
  have h_slope := B.mean_L2_slope_le s
  have h_cont := B.contentLogNorm_le s
  have hg : (0 : ℝ) ≤ (Core.numInfPlaces (P.E s) : ℝ) := Nat.cast_nonneg _
  calc (∑ w : InfinitePlace (M s).K, (w.mult : ℝ) * B.h_L2 s w) / Module.finrank ℚ (M s).K
      ≤ (M_F / (Module.finrank ℚ k : ℝ) * (Core.numInfPlaces (P.E s) : ℝ)) / 2 +
          (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) +
          B.C_cont * (Core.numInfPlaces (P.E s) : ℝ) := by linarith
    _ = C_lin * (Core.numInfPlaces (P.E s) : ℝ) := by simp only [C_lin]; ring
    _ ≤ max C_lin 0 * (Core.numInfPlaces (P.E s) : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hg

/-- **The content of the key-formula structure.** `ERH.BostMoretBaillyKeyFormula P M` is inhabited
if and only if the vacuum readings of the family have an `L²` profile of linear mean. -/
theorem nonempty_bostMoretBaillyKeyFormula_iff {P : Parameters k}
    {M : ∀ s : ℕ, ERH.ThetaModel P s} :
    Nonempty (ERH.BostMoretBaillyKeyFormula P M) ↔ HasLinearL2VacuumMean P M :=
  ⟨fun ⟨B⟩ ↦ B.hasLinearL2VacuumMean,
    fun ⟨C, hC, h_L2, h_mean, h_arch⟩ ↦
      ⟨BostMoretBaillyKeyFormula.ofLinearMean C hC h_L2 h_mean h_arch⟩⟩

end ERH

end
