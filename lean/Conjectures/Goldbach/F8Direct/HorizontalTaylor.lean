import Conjectures.Goldbach.F8Direct.EMD2Taylor

namespace F8Direct.HorizontalTaylor
open EM10 Set
noncomputable section

theorem real_part_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun u => (f u).re) f'.re x := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

def approx (σ : ℝ) : ℂ := integerCharacterApprox ((σ:ℂ)+1000*Complex.I)
def first (σ : ℝ) : ℂ :=
  finiteCharacterD1 σ + horizontalTailD1 1 σ - horizontalTailD1 2 σ
def second (σ : ℝ) : ℂ :=
  finiteCharacterD2 σ + horizontalTailD2 1 σ - horizontalTailD2 2 σ

theorem approx_hasDerivAt (σ : ℝ) : HasDerivAt approx (first σ) σ := by
  have he : approx = fun u => finiteCharacter u + horizontalTail 1 u - horizontalTail 2 u :=
    funext integerCharacterApprox_on_line
  rw [he]
  exact ((finiteCharacter_hasDerivAt σ).add
    (horizontalTail_hasDerivAt (by norm_num) σ)).sub
      (horizontalTail_hasDerivAt (by norm_num) σ)

theorem first_hasDerivAt (σ : ℝ) : HasDerivAt first (second σ) σ := by
  exact ((finiteCharacterD1_hasDerivAt σ).add
    (horizontalTailD1_hasDerivAt (by norm_num) σ)).sub
      (horizontalTailD1_hasDerivAt (by norm_num) σ)

theorem second_norm_lt {σ : ℝ} (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖second σ‖ < 2908 := by
  have h : ‖deriv (deriv approx) σ‖ < 2908 :=
    integerCharacterApprox_d2_norm_lt hσ0 hσ1
  rw [show deriv approx = first from funext (fun u => (approx_hasDerivAt u).deriv),
    (first_hasDerivAt σ).deriv] at h
  exact h

theorem real_hasDerivAt (σ : ℝ) :
    HasDerivAt (fun u => (approx u).re) (first σ).re σ := by
  exact real_part_hasDerivAt (approx_hasDerivAt σ)

theorem real_first_hasDerivAt (σ : ℝ) :
    HasDerivAt (fun u => (first u).re) (second σ).re σ := by
  exact real_part_hasDerivAt (first_hasDerivAt σ)

theorem real_second_lower {σ : ℝ} (hσ : σ ∈ Icc (1/2:ℝ) (5/4:ℝ)) :
    -(2908:ℝ) ≤ (second σ).re := by
  have h := (Complex.abs_re_le_norm (second σ)).trans (second_norm_lt hσ.1 hσ.2).le
  exact (abs_le.mp h).1

theorem real_cell_lower {σ m c d : ℝ}
    (hσ : σ ∈ Icc (1/2:ℝ) (5/4:ℝ)) (hm : m ∈ Icc (1/2:ℝ) (5/4:ℝ))
    (hdist : |σ-m| ≤ 3/256) (hc : c ≤ (approx m).re) (hd : |(first m).re| ≤ d) :
    c-d*(3/256)-2908/2*(3/256)^2-21/25000 ≤
      (Zero1.chi.LFunction ((σ:ℂ)+1000*Complex.I)).re := by
  have ht := second_derivative_cell_lower real_hasDerivAt real_first_hasDerivAt
    hm hσ (fun u hu => real_second_lower hu) (by norm_num : (0:ℝ) ≤ 2908)
    (by norm_num : (0:ℝ) ≤ 3/256) hdist hc hd
  have he : ‖Zero1.chi.LFunction ((σ:ℂ)+1000*Complex.I)-approx σ‖ ≤ 21/25000 :=
    (norm_actual_character_sub_integer_lt hσ.1 hσ.2).le
  exact complex_error_transfers_real_lower he ht

end
end F8Direct.HorizontalTaylor
