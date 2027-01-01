import Conjectures.EdgePublic.GeoSobolevLogQuadrature.MoveIdentity

noncomputable section
namespace GSQ
namespace Move
open MeasureTheory Metric Finset

variable {R W : ℝ} (m : Move R W) {n : ℕ} {x : Fin n → ℂ} {D C : ℝ}

def cost (D C : ℝ) : ℝ := 4*D + 128*(C + Real.pi) + 2560*D*spMass

lemma cost_pos (hD : 0 < D) (hC : 0 < C) : 0 < cost D C := by
  have hs := spMass_nn
  unfold cost
  positivity

lemma cost_bound (hR : 0 < R) (hW : 1 ≤ W) (hD : 0 < D) (hC : 0 < C) :
    2 * (D * W^2 * (2*W/R)) + 2 * ((C + Real.pi) * (2*W)^2 * (16*W/R)) +
      D * W^2 * (2 * ((4*W)^2 * spMass * (16*W/R))) +
      D * (2 * ((4*W)^2 * spMass * (16*W/R))) * (2*W)^2 ≤ cost D C * W^5/R := by
  have hpow : W^3 ≤ W^5 := pow_le_pow_right₀ hW (by norm_num)
  calc
    _ = (4*D + 128*(C + Real.pi)) * W^3/R + 2560*D*spMass*W^5/R := by ring
    _ ≤ (4*D + 128*(C + Real.pi)) * W^5/R + 2560*D*spMass*W^5/R := by
      exact add_le_add_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) hR.le) _
    _ = _ := by unfold cost; ring

theorem bound (hD : 0 < D) (hC : 0 < C) (hx : PlanarData x R 64 D C) :
    -(cost D C * W^5/R) ≤ pairVal x R (ellDelta m.η W m.y m.l) := by
  have hR := m.hR
  have hW := m.posW
  have hs := spMass_nn
  have hval := hx.hx.2 (m.tx ∘ x) (m.tx_inj.comp hx.hx.1)
  have hv := (le_abs_self _).trans
    (m.sum_abs hx (by positivity) m.v m.v_bound (fun _ => m.v_out))
  have hp := (abs_le.mp (m.pot_bound hx)).1
  have hψ := (abs_le.mp (m.sum_abs hx (by positivity) m.ψ m.psi_bound
    (fun _ => m.psi_out))).1
  have hν := (abs_le.mp (hx.hm m.y (2*W) (by linarith [m.hW]) _ (by positivity)
    m.ψ (fun _ => m.psi_out) m.psi_bound)).1
  rw [m.identity x hx.hn2 (offset x R)]
  exact (neg_le_neg (cost_bound hR m.hW hD hC)).trans (by
    linarith only [hval,hv,hp,hψ,hν])

end Move

theorem competitor (D C : ℝ) (hD : 0 < D) (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ {n : ℕ} (x : Fin n → ℂ) (R : ℝ), PlanarData x R 64 D C →
    ∀ W : ℝ, 1 ≤ W → W ≤ R/8 → ∀ η y : ℂ, ‖η‖ ≤ 1/4 → ‖y‖ ≤ R →
    ∀ l ∈ Set.Icc (0:ℝ) 1, -(M*W^5/R) ≤ pairVal x R (ellDelta η W y l) := by
  refine ⟨Move.cost D C,Move.cost_pos hD hC,?_⟩
  intro n x R hx W hW hle η y he hy l hl
  exact (Move.mk η y l hx.hR hW hle he hy hl.1).bound hD hC hx

end GSQ
