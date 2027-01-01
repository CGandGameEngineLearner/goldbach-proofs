import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Tiles
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Concentrate
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.GateResult

noncomputable section
namespace FTOD.CD
open Filter Matrix Axis Equiv Finset NormedSpace Two Press
open scoped Topology Classical
variable {l r w : ℕ} {β m t d ε : ℝ}

lemma instrument : Instrument := by
  intro l I J ii ij e he hn β t hb ht ρ hh
  exact Gate.read_perm e he hn hb ht ρ hh

def cost (p : Letter w) (r : ℕ) (β t v : ℝ) :=
  Real.log (mean r β t (exp (v • tileSum p r))) / V r

lemma low_cost (p : Letter w) (hb : 0 < β) (t v : ℝ) :
    v * mean r β t (tileSum p r) / V r ≤ cost p r β t v := by
  have hd : (v • tileSum p r)ᵀ = v • tileSum p r := by rw [transpose_smul,tile_sym]
  have hh := trace_jensen (tilted_pos r β t) (by rw [tilted_trace];exact part_pos _ hb _) hd
  rw [tilted_trace,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_div_assoc,
    ← le_div_iff₀ (part_pos r hb t)] at hh
  exact div_le_div_of_nonneg_right
    ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hh)).mpr hh) (volume_pos r).le

theorem choose_cost (p : Letter w) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {r : ℕ}, w+3 ∣ r+3 → ∀ {β t : ℝ}, 0 < β → 0 < t → t ≤ 1 →
      cost p r β t (d*t) + cost p r β t (-(d*t)) ≤ 2*ε*(d*t)/V w := by
  have hn : 2 ≤ Fintype.card (X w) := by
    rw [volume_card,V]
    exact le_trans (by omega : 2 ≤ w+3) (Nat.le_self_pow (by decide) _)
  obtain ⟨d,hd,hc⟩ := log_cost scalar_done instrument hn he
  refine ⟨d,hd,?_⟩
  intro r hr β t hb ht ht'
  have h := hc _ (point_inj hr) hb ht ht' (piece p) (fun j x hx => act_fix _ _ _ hx)
  rw [cost,cost,← add_div]
  apply (div_le_div_of_nonneg_right h (volume_pos r).le).trans
  rw [← tile_count hr]
  have hv := tile_count hr
  have h₁ := volume_pos w
  have h₂ := volume_pos r
  have h₃ : 0 < (Fintype.card ↥(grid w r):ℝ) :=
    pos_of_mul_pos_left (hv.symm ▸ h₂ : (0:ℝ) < _ * _) h₁.le
  exact le_of_eq (by field_simp)

def tilted_test (p : Letter w) (r : ℕ) (t v : ℝ) :=
  t • spinM (X r) + v • tileSum p r

lemma test_cost (p : Letter w) (hb : 0 < β) (t v : ℝ) :
    Real.log (trace (exp (tilted_test p r t v) * exp (spinH r β)) / part r β 0) / V r =
      cost p r β t v + (value β t r - value β 0 r) := by
  have hd : (v • tileSum p r)ᵀ = v • tileSum p r := by rw [transpose_smul,tile_sym]
  have hp := trace_jensen (tilted_pos r β t) (by rw [tilted_trace];exact part_pos _ hb _) hd
  have hp' : 0 < trace (exp (v • tileSum p r) * tilted r β t) :=
    (mul_pos (Real.exp_pos _) (by rw [tilted_trace];exact part_pos _ hb _)).trans_le hp
  rw [tilted_test,add_comm (t • spinM (X r)),Matrix.exp_add_of_commute _ _
    (((tile_comm p).smul_left v).smul_right t), Matrix.mul_assoc,← tilted_factor,
    Real.log_div hp'.ne' (part_zero _ hb).ne',cost,mean,
    Real.log_div hp'.ne' (part_pos _ hb _).ne',value,value]
  ring

end FTOD.CD
