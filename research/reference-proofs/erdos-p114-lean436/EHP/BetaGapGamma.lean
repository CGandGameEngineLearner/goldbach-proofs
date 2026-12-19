module

public import EHP.RealBetaIntegral

@[expose] public section

noncomputable section

namespace EHP

/-- The gamma quotient in the model length and the deformation mass bound. -/
def betaGapValue (s : ℝ) : ℝ :=
  2*Real.pi * (Real.Gamma s / Real.Gamma ((1+s)/2)^2)

theorem betaGapValue_eq_beta (s : ℝ) (hs : -1 < s) (hs₀ : s ≠ 0) :
    betaGapValue s = (2:ℝ)^s * ((s+1)/s) * realBetaIntegral (1/2) (1+s/2) := by
  let b : ℝ := (1+s)/2
  have hb : 0<b := by dsimp [b]; linarith
  have hG := (Real.Gamma_pos_of_pos hb).ne'
  have h₂ := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) s).ne'
  have hd := Real.Gamma_mul_Gamma_add_half b
  rw [show b+1/2=1+s/2 by dsimp [b]; ring,
    show 2*b=s+1 by dsimp [b]; ring,
    show 1-(s+1) = -s by ring, Real.rpow_neg (by norm_num : (0:ℝ)≤2),
    Real.Gamma_add_one hs₀] at hd
  have hfactor : (2:ℝ)^s * Real.Gamma (1+s/2) =
      s*Real.Gamma s*Real.sqrt Real.pi / Real.Gamma b := by
    apply (eq_div_iff hG).mpr
    calc
      _ = (Real.Gamma b * Real.Gamma (1+s/2))*(2:ℝ)^s := by ring
      _ = _ := by rw [hd]; field_simp
  rw [realBetaIntegral_eq_gamma _ _ (by norm_num) (by linarith),
    Real.Gamma_one_half_eq, show 1/2+(1+s/2)=b+1 by dsimp [b]; ring,
    Real.Gamma_add_one hb.ne']
  change 2*Real.pi*(Real.Gamma s/Real.Gamma b^2)=_
  calc
    _ = (s+1)/s * (Real.sqrt Real.pi/(b*Real.Gamma b)) *
        (s*Real.Gamma s*Real.sqrt Real.pi/Real.Gamma b) := by
      rw [show s+1=2*b by dsimp [b]; ring]
      nth_rw 1 [← Real.sq_sqrt Real.pi_pos.le]
      field_simp [hG,hs₀,hb.ne']
    _ = _ := by rw [← hfactor]; ring

end EHP
