import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Heat

namespace DistantBridge.Fdd
open TothFarBridge TothHeatLine Filter
open scoped Topology Real
noncomputable section

variable {M n : ℕ}

lemma arg_slope (hM : 0 < M) (u : Fin M → ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * (angle (fun i => u i * h)).arg) (𝓝[>] 0)
      (𝓝 ((∑ i, u i) / M)) := by
  let A := fun h : ℝ => angle (fun i => u i * h)
  have hzero : A 0 = (M:ℂ) := by simp [A,angle,wave]
  have hterm (i : Fin M) : HasDerivAt (fun h : ℝ => wave (u i*h))
      ((u i:ℂ)*Complex.I) 0 := by
    have h := (((hasDerivAt_id' (0:ℝ)).const_mul (u i)).ofReal_comp.mul_const Complex.I).cexp
    simpa [wave] using h
  have hA : HasDerivAt A (((∑ i, u i:ℝ):ℂ)*Complex.I) 0 := by
    rw [Complex.ofReal_sum, Finset.sum_mul]
    exact HasDerivAt.fun_sum (fun i _ => hterm i)
  have hz : A 0 ∈ Complex.slitPlane := by
    rw [hzero]
    exact Or.inl (by simp; positivity)
  have h := Complex.continuous_im.continuousAt.tendsto.comp
    (hA.clog_real hz).tendsto_slope_zero_right
  have he : (((∑ i, u i:ℝ):ℂ)*Complex.I / A 0).im = (∑ i, u i) / M := by
    rw [hzero, mul_div_right_comm, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    simp
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp [hzero,Complex.log_im,A]

lemma angle_limit (hM : 0 < M) (u : Fin M → ℝ) :
    Tendsto (fun b : ℝ => Real.sqrt b * (angle (shifted b u)).arg)
      atTop (𝓝 ((∑ i, u i) / M)) := by
  have h := (arg_slope hM u).comp (tendsto_inv_atTop_nhdsGT_zero.comp Real.tendsto_sqrt_atTop)
  refine h.congr' (Eventually.of_forall fun b => ?_)
  simp only [Function.comp_apply,inv_inv]
  rw [show shifted b u = fun i => u i * (Real.sqrt b)⁻¹ by funext i; exact div_eq_mul_inv _ _]

lemma angle_phase {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    {z : ℕ → ℤ} {v : ℝ} (hz : Tendsto (fun n => (z n:ℝ)/Real.sqrt (b n)) atTop (𝓝 v))
    (hM : 0 < M) (u : Fin M → ℝ) :
    Tendsto (fun n => wave ((z n:ℝ) * (angle (shifted (b n) u)).arg))
      atTop (𝓝 (wave (v * ((∑ i, u i) / M)))) := by
  have hw : Continuous wave := by unfold wave; fun_prop
  apply (hw.tendsto _).comp
  refine (hz.mul ((angle_limit hM u).comp hb)).congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply]
  field_simp

lemma phase_coeff_sum {t : Fin n → ℚ} (g : Mesh 1 t) (u : Fin n → ℝ) :
    (∑ r, coeff g.count g.index u r) / g.count = ∑ j, u j * (t j : ℝ) := by
  have hg : g.width * g.count = 1 := by simpa using g.last.symm
  have hc := g.hc
  rw [coeff_sum g.bound,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [g.time,div_eq_iff (by positivity : (g.count:ℝ) ≠ 0)]
  calc
    _ = u j * g.index j * (g.width * g.count) := by rw [hg,mul_one]
    _ = _ := by ring

end
end DistantBridge.Fdd
