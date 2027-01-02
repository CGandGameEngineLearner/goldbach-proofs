import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1BootA

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

/-- Uniform `C^m` pointwise bounds on `closedBall 0 R` for `MV1FieldHyp`. -/
theorem mv1_sup_bounds {l u C_ψ C_m : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hCψ : 0 < C_ψ) (hCm : 0 < C_m)
    (m : ℕ) (R ρ : ℝ) (hR : 0 < R) (hlt : R < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ {W : Field} {b h : ℝ}, MV1FieldHyp l u C_ψ C_m ρ W b h →
      ∀ p q : ℕ, p + q ≤ m → ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        |iterD p q (fun w => (W.1 w).re) z| ≤ S ∧
        |iterD p q (fun w => (W.1 w).im) z| ≤ S ∧
        |iterD p q (fun w => B W w - 1) z| ≤ S ∧
        |iterD p q W.2.1 z| ≤ S ∧
        |iterD p q W.2.2 z| ≤ S := by
  set r₁ := (R + ρ) / 2
  set r₂ := (r₁ + ρ) / 2
  have hR1 : R < r₁ := by dsimp [r₁]; linarith
  have h12 : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have h2ρ : r₂ < ρ := by dsimp [r₂, r₁]; linarith
  obtain ⟨C, hC, hL2⟩ := mv1_L2_bounds hl hlu hCψ hCm (m + 2) r₂ ρ (by linarith) h2ρ
  set δ := r₂ - r₁
  have hδ : 0 < δ := sub_pos.mpr h12
  refine ⟨(2 / δ + 4 + δ) * C + 1, by positivity, fun {W b h} H p q hpq z hz => ?_⟩
  have hmem : z ∈ Metric.ball (0 : ℂ) r₁ := by
    rw [Metric.mem_ball]; exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hR1
  have hbd : ∀ g : ℂ → ℝ, ContDiff ℝ sm g →
      (∀ i j, i + j ≤ m + 2 → l2Norm (Metric.ball (0 : ℂ) r₂) (iterD i j g) ≤ C) →
      |iterD p q g z| ≤ (2 / δ + 4 + δ) * C + 1 := fun g hg hgl => by
    have hs := abs_le_of_disc_sobolev h12 (contDiff_iterD p q hg) z hmem
    have hdy_eq : dy (iterD p q g) = iterD p (q + 1) g := iterD_dy_comm p q hg
    have hdxy_eq : dx (dy (iterD p q g)) = iterD (p + 1) (q + 1) g := by rw [hdy_eq]; rfl
    rw [show dx (iterD p q g) = iterD (p + 1) q g from rfl, hdy_eq,
        show dx (iterD p (q + 1) g) = iterD (p + 1) (q + 1) g from rfl] at hs
    have h0 := hgl p q (by omega)
    have hx := hgl (p + 1) q (by omega)
    have hy := hgl p (q + 1) (by omega)
    have hxy := hgl (p + 1) (q + 1) (by omega)
    change |iterD p q g z| ≤ (2 / δ + 4 + δ) * C + 1
    have hd_pos : 0 < 2 / δ := div_pos (by norm_num) hδ
    nlinarith
  exact ⟨hbd _ (Complex.reCLM.contDiff.comp H.ok.1) (fun i j h => (hL2 H i j h).1),
         hbd _ (Complex.imCLM.contDiff.comp H.ok.1) (fun i j h => (hL2 H i j h).2.1),
         hbd _ ((contDiff_B H.ok).sub contDiff_const) (fun i j h => (hL2 H i j h).2.2.1),
         hbd _ H.ok.2.1 (fun i j h => (hL2 H i j h).2.2.2.1),
         hbd _ H.ok.2.2 (fun i j h => (hL2 H i j h).2.2.2.2)⟩

/-- Subsequential `C^∞` convergence of rescaled radial-gauge `hMin` minimizers to a nontrivial
    entire planar GL local minimizer solving `SatisfiesEntireGL (1 / b_*) u`. -/
private lemma mv1_dxc_add {f g : ℂ → ℂ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) (X : ℂ) :
    dxc (fun Y => f Y + g Y) X = dxc f X + dxc g X := by
  have hd : ∀ {k : ℂ → ℂ}, ContDiff ℝ sm k → DifferentiableAt ℝ (fun t : ℝ => k (X + (t : ℂ))) 0 :=
    fun hk => ((hk.comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero) 0
  exact deriv_add (hd hf) (hd hg)

private lemma mv1_dyc_add {f g : ℂ → ℂ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) (X : ℂ) :
    dyc (fun Y => f Y + g Y) X = dyc f X + dyc g X := by
  have hd : ∀ {k : ℂ → ℂ}, ContDiff ℝ sm k → DifferentiableAt ℝ (fun t : ℝ => k (X + Complex.I * (t : ℂ))) 0 :=
    fun hk => ((hk.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero) 0
  exact deriv_add (hd hf) (hd hg)

private lemma mv1_hconv_dens {l u C_ψ C_m : ℝ} (hl : 0 < l)
    {W' : ℕ → Field} {ρ' : ℕ → ℝ} {b' h' : ℕ → ℝ}
    (hhyp : ∀ n, MV1FieldHyp l u C_ψ C_m (ρ' n) (W' n) (b' n) (h' n))
    {ψ : ℕ → ℕ} {bstar : ℝ} (hb : ∀ n, b' (ψ n) ∈ Set.Icc l u)
    (hb_conv : Tendsto (fun n => b' (ψ n)) atTop (𝓝 bstar))
    {ur ui : ℂ → ℝ} {ustar : ℂ → ℂ} (hustar_eq : ∀ z, ustar z = (ur z : ℂ) + Complex.I * (ui z : ℂ))
    (hustar_cd : ContDiff ℝ sm ustar)
    (hsub_ur : ∀ (p q : ℕ) (R : ℝ), 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (fun w => ((W' (ψ n)).1 w).re) z - iterD p q ur z| ≤ ε)
    (hsub_ui : ∀ (p q : ℕ) (R : ℝ), 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (fun w => ((W' (ψ n)).1 w).im) z - iterD p q ui z| ≤ ε)
    (hsub_a1 : ∀ (p q : ℕ) (R : ℝ), 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (W' (ψ n)).2.1 z - iterD p q A0x z| ≤ ε)
    (hsub_a2 : ∀ (p q : ℕ) (R : ℝ), 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (W' (ψ n)).2.2 z - iterD p q A0y z| ≤ ε)
    (hmk_bd : ∀ (sel : Field → ℂ → ℝ),
      (∀ n, ContDiff ℝ sm (sel (W' n))) →
      (∀ {V : Field} {S : ℝ} {m : ℕ} {R : ℝ},
        (∀ p q, p + q ≤ m → ∀ w ∈ Metric.closedBall (0 : ℂ) R,
          |iterD p q (fun y => (V.1 y).re) w| ≤ S ∧
          |iterD p q (fun y => (V.1 y).im) w| ≤ S ∧
          |iterD p q (fun y => B V y - 1) w| ≤ S ∧
          |iterD p q V.2.1 w| ≤ S ∧
          |iterD p q V.2.2 w| ≤ S) →
        ∀ p q, p + q ≤ m → ∀ w ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (sel V) w| ≤ S) →
      ∀ (p q : ℕ) (R : ℝ), 0 < R → ∃ M : ℝ, 0 ≤ M ∧
        ∀ n : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (sel (W' n)) z| ≤ M)
    {R : ℝ} (hR : 0 < R) (δ' : ℂ → ℂ) (hδ'_cd : ContDiff ℝ sm δ') :
    Tendsto (fun n => ∫ X in Metric.ball (0 : ℂ) R,
      (b' (ψ n) * (‖covX ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) X‖ ^ 2 +
                   ‖covY ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) X‖ ^ 2) +
       (1 - ‖(W' (ψ n)).1 X + δ' X‖ ^ 2) ^ 2 / 2))
      atTop (𝓝 (∫ X in Metric.ball (0 : ℂ) R, planarDens bstar (fun X => ustar X + δ' X) X)) := by
  let densW : Field → ℝ → ℂ → ℝ := fun V bb X =>
    bb * (‖covX V X‖ ^ 2 + ‖covY V X‖ ^ 2) + (1 - ‖V.1 X‖ ^ 2) ^ 2 / 2
  let F_n : ℕ → ℂ → ℝ := fun n X => densW ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) (b' (ψ n)) X
  let F : ℂ → ℝ := fun X => planarDens bstar (fun Y => ustar Y + δ' Y) X
  have hpt_conv : ∀ (f : ℕ → ℂ → ℝ) (g : ℂ → ℝ),
      (∀ (p q : ℕ) (R : ℝ), 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (f n) z - iterD p q g z| ≤ ε) →
      ∀ p q z, Tendsto (fun n => iterD p q (f n) z) atTop (𝓝 (iterD p q g z)) :=
    fun f g hc p q z => by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := hc p q (‖z‖ + 1) (by positivity) (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      exact (hN n hn z (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)).trans_lt (half_lt_self hε)
  have hcd_Fn : ∀ n, Continuous (F_n n) := fun n => by
    let V : Field := ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2)
    have hV : okS V := ⟨(hhyp (ψ n)).ok.1.add hδ'_cd, (hhyp (ψ n)).ok.2.1, (hhyp (ψ n)).ok.2.2⟩
    have hcx : ContDiff ℝ sm (covX V) :=
      (contDiff_dxc hV.1).sub ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hV.2.1)).mul hV.1)
    have hcy : ContDiff ℝ sm (covY V) :=
      (contDiff_dyc hV.1).sub ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hV.2.2)).mul hV.1)
    exact (continuous_const.mul (((cont_of_sm hcx).norm.pow 2).add ((cont_of_sm hcy).norm.pow 2))).add
      (((continuous_const.sub ((cont_of_sm hV.1).norm.pow 2)).pow 2).div_const 2)
  have hpt_F : ∀ X : ℂ, Tendsto (fun n => F_n n X) atTop (𝓝 (F X)) := fun X => by
    have hcw : Tendsto (fun n => (W' (ψ n)).1 X) atTop (𝓝 (ustar X)) := by
      have hr := hpt_conv _ ur hsub_ur 0 0 X
      have hi := hpt_conv _ ui hsub_ui 0 0 X
      have hsum := (Complex.continuous_ofReal.tendsto _ |>.comp hr).add
        ((Complex.continuous_ofReal.tendsto _ |>.comp hi).const_mul Complex.I)
      have hlim : (ur X : ℂ) + Complex.I * (ui X : ℂ) = ustar X := (hustar_eq X).symm
      change Tendsto (fun n => (((W' (ψ n)).1 X).re : ℂ) + Complex.I * (((W' (ψ n)).1 X).im : ℂ))
        atTop (𝓝 ((ur X : ℂ) + Complex.I * (ui X : ℂ))) at hsum
      rw [hlim] at hsum
      exact hsum.congr fun n => by apply Complex.ext <;> simp
    have hdxw : Tendsto (fun n => dxc (W' (ψ n)).1 X) atTop (𝓝 (dxc ustar X)) := by
      have hr := hpt_conv _ ur hsub_ur 1 0 X
      have hi := hpt_conv _ ui hsub_ui 1 0 X
      have hsum := (Complex.continuous_ofReal.tendsto _ |>.comp hr).add
        ((Complex.continuous_ofReal.tendsto _ |>.comp hi).const_mul Complex.I)
      have hur_eq : (fun w => (ustar w).re) = ur := funext fun w => by rw [hustar_eq w]; simp
      have hui_eq : (fun w => (ustar w).im) = ui := funext fun w => by rw [hustar_eq w]; simp
      have hlim : (dx ur X : ℂ) + Complex.I * (dx ui X : ℂ) = dxc ustar X := by
        apply Complex.ext
        · simp [← hur_eq, dx_re hustar_cd X]
        · simp [← hui_eq, dx_im hustar_cd X]
      change Tendsto (fun n => (dx (fun w => ((W' (ψ n)).1 w).re) X : ℂ) +
        Complex.I * (dx (fun w => ((W' (ψ n)).1 w).im) X : ℂ))
        atTop (𝓝 ((dx ur X : ℂ) + Complex.I * (dx ui X : ℂ))) at hsum
      rw [hlim] at hsum
      exact hsum.congr fun n => by
        apply Complex.ext <;> simp [dx_re (hhyp (ψ n)).ok.1 X, dx_im (hhyp (ψ n)).ok.1 X]
    have hdyw : Tendsto (fun n => dyc (W' (ψ n)).1 X) atTop (𝓝 (dyc ustar X)) := by
      have hr := hpt_conv _ ur hsub_ur 0 1 X
      have hi := hpt_conv _ ui hsub_ui 0 1 X
      have hsum := (Complex.continuous_ofReal.tendsto _ |>.comp hr).add
        ((Complex.continuous_ofReal.tendsto _ |>.comp hi).const_mul Complex.I)
      have hur_eq : (fun w => (ustar w).re) = ur := funext fun w => by rw [hustar_eq w]; simp
      have hui_eq : (fun w => (ustar w).im) = ui := funext fun w => by rw [hustar_eq w]; simp
      have hlim : (dy ur X : ℂ) + Complex.I * (dy ui X : ℂ) = dyc ustar X := by
        apply Complex.ext
        · simp [← hur_eq, dy_re hustar_cd X]
        · simp [← hui_eq, dy_im hustar_cd X]
      change Tendsto (fun n => (dy (fun w => ((W' (ψ n)).1 w).re) X : ℂ) +
        Complex.I * (dy (fun w => ((W' (ψ n)).1 w).im) X : ℂ))
        atTop (𝓝 ((dy ur X : ℂ) + Complex.I * (dy ui X : ℂ))) at hsum
      rw [hlim] at hsum
      exact hsum.congr fun n => by
        apply Complex.ext <;> simp [dy_re (hhyp (ψ n)).ok.1 X, dy_im (hhyp (ψ n)).ok.1 X]
    have ha1w : Tendsto (fun n => (W' (ψ n)).2.1 X) atTop (𝓝 (A0x X)) := by
      simpa [iterD] using hpt_conv _ A0x hsub_a1 0 0 X
    have ha2w : Tendsto (fun n => (W' (ψ n)).2.2 X) atTop (𝓝 (A0y X)) := by
      simpa [iterD] using hpt_conv _ A0y hsub_a2 0 0 X
    have hcx_t : Tendsto (fun n => covX ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) X) atTop
        (𝓝 (covX0 (fun Y => ustar Y + δ' Y) X)) := by
      have hgoal : (fun n => covX ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) X) =
          fun n => (dxc (W' (ψ n)).1 X + dxc δ' X) -
            Complex.I * ((W' (ψ n)).2.1 X : ℂ) * ((W' (ψ n)).1 X + δ' X) :=
        funext fun n => by
          have hd := mv1_dxc_add (hhyp (ψ n)).ok.1 hδ'_cd X
          exact congrArg (· - Complex.I * ((W' (ψ n)).2.1 X : ℂ) * ((W' (ψ n)).1 X + δ' X)) hd
      have hlim : covX0 (fun Y => ustar Y + δ' Y) X =
          (dxc ustar X + dxc δ' X) - Complex.I * (A0x X : ℂ) * (ustar X + δ' X) :=
        congrArg (· - Complex.I * (A0x X : ℂ) * (ustar X + δ' X)) (mv1_dxc_add hustar_cd hδ'_cd X)
      rw [hgoal, hlim]
      exact (hdxw.add tendsto_const_nhds).sub
        ((((Complex.continuous_ofReal.tendsto _ |>.comp ha1w).const_mul Complex.I).mul
          (hcw.add tendsto_const_nhds)))
    have hcy_t : Tendsto (fun n => covY ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) X) atTop
        (𝓝 (covY0 (fun Y => ustar Y + δ' Y) X)) := by
      have hgoal : (fun n => covY ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) X) =
          fun n => (dyc (W' (ψ n)).1 X + dyc δ' X) -
            Complex.I * ((W' (ψ n)).2.2 X : ℂ) * ((W' (ψ n)).1 X + δ' X) :=
        funext fun n => by
          have hd := mv1_dyc_add (hhyp (ψ n)).ok.1 hδ'_cd X
          exact congrArg (· - Complex.I * ((W' (ψ n)).2.2 X : ℂ) * ((W' (ψ n)).1 X + δ' X)) hd
      have hlim : covY0 (fun Y => ustar Y + δ' Y) X =
          (dyc ustar X + dyc δ' X) - Complex.I * (A0y X : ℂ) * (ustar X + δ' X) :=
        congrArg (· - Complex.I * (A0y X : ℂ) * (ustar X + δ' X)) (mv1_dyc_add hustar_cd hδ'_cd X)
      rw [hgoal, hlim]
      exact (hdyw.add tendsto_const_nhds).sub
        ((((Complex.continuous_ofReal.tendsto _ |>.comp ha2w).const_mul Complex.I).mul
          (hcw.add tendsto_const_nhds)))
    exact (hb_conv.mul ((hcx_t.norm.pow 2).add (hcy_t.norm.pow 2))).add
      (((tendsto_const_nhds.sub ((hcw.add tendsto_const_nhds).norm.pow 2)).pow 2).div_const 2)
  obtain ⟨M1, _, hM1⟩ := hmk_bd (fun V z => (V.1 z).re)
    (fun n => Complex.reCLM.contDiff.comp (hhyp n).ok.1)
    (fun h p q hpq w hw => (h p q hpq w hw).1) 0 0 R hR
  obtain ⟨M2, _, hM2⟩ := hmk_bd (fun V z => (V.1 z).im)
    (fun n => Complex.imCLM.contDiff.comp (hhyp n).ok.1)
    (fun h p q hpq w hw => (h p q hpq w hw).2.1) 0 0 R hR
  obtain ⟨M3, _, hM3⟩ := hmk_bd (fun V z => (V.1 z).re)
    (fun n => Complex.reCLM.contDiff.comp (hhyp n).ok.1)
    (fun h p q hpq w hw => (h p q hpq w hw).1) 1 0 R hR
  obtain ⟨M4, _, hM4⟩ := hmk_bd (fun V z => (V.1 z).im)
    (fun n => Complex.imCLM.contDiff.comp (hhyp n).ok.1)
    (fun h p q hpq w hw => (h p q hpq w hw).2.1) 1 0 R hR
  obtain ⟨M5, _, hM5⟩ := hmk_bd (fun V z => (V.1 z).re)
    (fun n => Complex.reCLM.contDiff.comp (hhyp n).ok.1)
    (fun h p q hpq w hw => (h p q hpq w hw).1) 0 1 R hR
  obtain ⟨M6, _, hM6⟩ := hmk_bd (fun V z => (V.1 z).im)
    (fun n => Complex.imCLM.contDiff.comp (hhyp n).ok.1)
    (fun h p q hpq w hw => (h p q hpq w hw).2.1) 0 1 R hR
  obtain ⟨M7, _, hM7⟩ := hmk_bd (fun V => V.2.1) (fun n => (hhyp n).ok.2.1)
    (fun h p q hpq w hw => (h p q hpq w hw).2.2.2.1) 0 0 R hR
  obtain ⟨M8, _, hM8⟩ := hmk_bd (fun V => V.2.2) (fun n => (hhyp n).ok.2.2)
    (fun h p q hpq w hw => (h p q hpq w hw).2.2.2.2) 0 0 R hR
  obtain ⟨D0, hD0'⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (cont_of_sm hδ'_cd).continuousOn
  obtain ⟨Dx, hDx'⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (cont_of_sm (contDiff_dxc hδ'_cd)).continuousOn
  obtain ⟨Dy, hDy'⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (cont_of_sm (contDiff_dyc hδ'_cd)).continuousOn
  set D := max (max D0 0) (max (max Dx 0) (max Dy 0))
  set M0 := max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8))
  set M := 2 * M0 + D + 1
  have hM0_nn : 0 ≤ M0 := le_trans (le_trans (abs_nonneg _) (hM1 0 0 (by simp [Metric.mem_closedBall, hR.le])))
    (le_trans (le_max_left M1 M2) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hD_nn : 0 ≤ D := le_trans (le_max_right D0 0) (le_max_left _ _)
  have hM0_le : M0 ≤ M := by dsimp [M]; linarith
  have hM_nn : 0 ≤ M := by dsimp [M]; linarith
  set B_dom := u * (2 * (2 * M + 2 * M ^ 2) ^ 2) + (1 + (2 * M) ^ 2) ^ 2 / 2
  refine tendsto_integral_of_dominated_convergence (fun _ => B_dom)
    (fun n => (hcd_Fn n).aestronglyMeasurable)
    (integrableOn_const (by
      rw [Complex.volume_ball]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top))
    (fun n => (ae_restrict_mem measurableSet_ball).mono fun X hX => by
      have hXc : X ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hX
      have hnn : 0 ≤ F_n n X := by
        have hbpos : 0 ≤ b' (ψ n) := le_trans hl.le (hb n).1
        dsimp [F_n, densW]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hre_le : |((W' (ψ n)).1 X).re| ≤ M0 := (hM1 (ψ n) X hXc).trans
        (le_trans (le_max_left M1 M2) (le_trans (le_max_left _ _) (le_max_left _ _)))
      have him_le : |((W' (ψ n)).1 X).im| ≤ M0 := (hM2 (ψ n) X hXc).trans
        (le_trans (le_max_right M1 M2) (le_trans (le_max_left _ _) (le_max_left _ _)))
      have hdxr_le : |(dxc (W' (ψ n)).1 X).re| ≤ M0 := by
        have h := hM3 (ψ n) X hXc; change |dx (fun w => ((W' (ψ n)).1 w).re) X| ≤ M3 at h
        rw [dx_re (hhyp (ψ n)).ok.1 X] at h
        exact h.trans (le_trans (le_max_left M3 M4) (le_trans (le_max_right _ _) (le_max_left _ _)))
      have hdxi_le : |(dxc (W' (ψ n)).1 X).im| ≤ M0 := by
        have h := hM4 (ψ n) X hXc; change |dx (fun w => ((W' (ψ n)).1 w).im) X| ≤ M4 at h
        rw [dx_im (hhyp (ψ n)).ok.1 X] at h
        exact h.trans (le_trans (le_max_right M3 M4) (le_trans (le_max_right _ _) (le_max_left _ _)))
      have hdyr_le : |(dyc (W' (ψ n)).1 X).re| ≤ M0 := by
        have h := hM5 (ψ n) X hXc; change |dy (fun w => ((W' (ψ n)).1 w).re) X| ≤ M5 at h
        rw [dy_re (hhyp (ψ n)).ok.1 X] at h
        exact h.trans (le_trans (le_max_left M5 M6) (le_trans (le_max_left _ _) (le_max_right _ _)))
      have hdyi_le : |(dyc (W' (ψ n)).1 X).im| ≤ M0 := by
        have h := hM6 (ψ n) X hXc; change |dy (fun w => ((W' (ψ n)).1 w).im) X| ≤ M6 at h
        rw [dy_im (hhyp (ψ n)).ok.1 X] at h
        exact h.trans (le_trans (le_max_right M5 M6) (le_trans (le_max_left _ _) (le_max_right _ _)))
      have ha1_le : |(W' (ψ n)).2.1 X| ≤ M := (hM7 (ψ n) X hXc).trans
        (le_trans (le_max_left M7 M8) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM0_le)))
      have ha2_le : |(W' (ψ n)).2.2 X| ≤ M := (hM8 (ψ n) X hXc).trans
        (le_trans (le_max_right M7 M8) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM0_le)))
      have hw_le : ‖(W' (ψ n)).1 X‖ ≤ 2 * M0 := by
        have := Complex.norm_le_abs_re_add_abs_im ((W' (ψ n)).1 X); linarith
      have hd_le : ‖δ' X‖ ≤ D := (hD0' X hXc).trans (le_trans (le_max_left D0 0) (le_max_left _ _))
      have hdxc_d : ‖dxc δ' X‖ ≤ D := (hDx' X hXc).trans
        (le_trans (le_max_left Dx 0) (le_trans (le_max_left _ _) (le_max_right _ _)))
      have hdyc_d : ‖dyc δ' X‖ ≤ D := (hDy' X hXc).trans
        (le_trans (le_max_left Dy 0) (le_trans (le_max_right _ _) (le_max_right _ _)))
      have h12 : ‖(W' (ψ n)).1 X + δ' X‖ ≤ M :=
        (norm_add_le _ _).trans (by dsimp [M]; linarith)
      have hcx_le : ‖covX ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) X‖ ≤ 2 * M + 2 * M ^ 2 := by
        have hrew : covX ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) X =
            (dxc (W' (ψ n)).1 X + dxc δ' X) -
            Complex.I * ((W' (ψ n)).2.1 X : ℂ) * ((W' (ψ n)).1 X + δ' X) :=
          congrArg (· - Complex.I * ((W' (ψ n)).2.1 X : ℂ) * ((W' (ψ n)).1 X + δ' X))
            (mv1_dxc_add (hhyp (ψ n)).ok.1 hδ'_cd X)
        rw [hrew]
        have hdxw : ‖dxc (W' (ψ n)).1 X‖ ≤ 2 * M0 := by
          have := Complex.norm_le_abs_re_add_abs_im (dxc (W' (ψ n)).1 X); linarith
        calc _ ≤ ‖dxc (W' (ψ n)).1 X + dxc δ' X‖ + ‖Complex.I * ((W' (ψ n)).2.1 X : ℂ) * ((W' (ψ n)).1 X + δ' X)‖ :=
              norm_sub_le _ _
          _ ≤ (‖dxc (W' (ψ n)).1 X‖ + ‖dxc δ' X‖) + |(W' (ψ n)).2.1 X| * ‖(W' (ψ n)).1 X + δ' X‖ := by
              refine add_le_add (norm_add_le _ _) ?_
              simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ M + M * M := add_le_add (by dsimp [M]; linarith) (mul_le_mul ha1_le h12 (norm_nonneg _) hM_nn)
          _ ≤ 2 * M + 2 * M ^ 2 := by nlinarith
      have hcy_le : ‖covY ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) X‖ ≤ 2 * M + 2 * M ^ 2 := by
        have hrew : covY ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) X =
            (dyc (W' (ψ n)).1 X + dyc δ' X) -
            Complex.I * ((W' (ψ n)).2.2 X : ℂ) * ((W' (ψ n)).1 X + δ' X) :=
          congrArg (· - Complex.I * ((W' (ψ n)).2.2 X : ℂ) * ((W' (ψ n)).1 X + δ' X))
            (mv1_dyc_add (hhyp (ψ n)).ok.1 hδ'_cd X)
        rw [hrew]
        have hdyw : ‖dyc (W' (ψ n)).1 X‖ ≤ 2 * M0 := by
          have := Complex.norm_le_abs_re_add_abs_im (dyc (W' (ψ n)).1 X); linarith
        calc _ ≤ ‖dyc (W' (ψ n)).1 X + dyc δ' X‖ + ‖Complex.I * ((W' (ψ n)).2.2 X : ℂ) * ((W' (ψ n)).1 X + δ' X)‖ :=
              norm_sub_le _ _
          _ ≤ (‖dyc (W' (ψ n)).1 X‖ + ‖dyc δ' X‖) + |(W' (ψ n)).2.2 X| * ‖(W' (ψ n)).1 X + δ' X‖ := by
              refine add_le_add (norm_add_le _ _) ?_
              simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ M + M * M := add_le_add (by dsimp [M]; linarith) (mul_le_mul ha2_le h12 (norm_nonneg _) hM_nn)
          _ ≤ 2 * M + 2 * M ^ 2 := by nlinarith
      have hpot_le : |1 - ‖(W' (ψ n)).1 X + δ' X‖ ^ 2| ≤ 1 + (2 * M) ^ 2 := by
        have hsq : ‖(W' (ψ n)).1 X + δ' X‖ ^ 2 ≤ (2 * M) ^ 2 := by nlinarith [norm_nonneg ((W' (ψ n)).1 X + δ' X)]
        have hnn_sq : 0 ≤ ‖(W' (ψ n)).1 X + δ' X‖ ^ 2 := sq_nonneg _
        rw [abs_le]; constructor <;> linarith
      dsimp [F_n, densW, B_dom]
      have hcx_sq : ‖covX ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) X‖ ^ 2 ≤ (2 * M + 2 * M ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcx_le 2
      have hcy_sq : ‖covY ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) X‖ ^ 2 ≤ (2 * M + 2 * M ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcy_le 2
      have hpot_sq : (1 - ‖(W' (ψ n)).1 X + δ' X‖ ^ 2) ^ 2 ≤ (1 + (2 * M) ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpot_le 2
      have hb_le : b' (ψ n) ≤ u := (hb n).2
      have hsum_nn : 0 ≤ ‖covX ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) X‖ ^ 2 +
          ‖covY ((fun Y => (W' (ψ n)).1 Y + δ' Y), (W' (ψ n)).2) X‖ ^ 2 := by positivity
      have hu_nn : 0 ≤ u := le_trans hl.le (le_trans (hb n).1 hb_le)
      have h1_le := mul_le_mul hb_le (add_le_add hcx_sq hcy_sq) hsum_nn hu_nn
      have h2_le := div_le_div_of_nonneg_right hpot_sq (by norm_num : (0 : ℝ) ≤ 2)
      linarith)
    (Eventually.of_forall hpt_F)

theorem mv1_exists_subseq_limit {Ω : Set ℂ} (hΩ : SmoothDom Ω) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1) :
    ∃ C_ψ C_m D₀ M₀ : ℝ, 0 < C_ψ ∧ 0 < C_m ∧ 10 ≤ D₀ ∧ 1 ≤ M₀ ∧
      ∀ (κ b : ℕ → ℝ) (U : ℕ → Field) (x₀ : ℕ → ℂ) (ρ : ℕ → ℝ),
        (∀ n, M₀ ≤ κ n) →
        (∀ n, b n ∈ Set.Icc l u) →
        Tendsto (fun n => b n * κ n ^ 2) atTop atTop →
        (∀ n, GeoMovingDisc.hMin Ω (Real.sqrt 2 * κ n) (b n * κ n ^ 2) (U n)) →
        (∀ n, 1 ≤ ρ n) →
        Tendsto ρ atTop atTop →
        (∀ n, Metric.ball (x₀ n) ((ρ n + D₀) / Real.sqrt (b n * κ n ^ 2)) ⊆ Ω) →
        let W := fun n => radGauge (rescaleField (U n) (x₀ n) (b n * κ n ^ 2))
        ∃ (φ : ℕ → ℕ) (bstar : ℝ) (ustar : ℂ → ℂ),
          StrictMono φ ∧
          bstar ∈ Set.Icc l u ∧
          Tendsto (b ∘ φ) atTop (𝓝 bstar) ∧
          ContDiff ℝ sm ustar ∧
          (∀ z : ℂ, ‖ustar z‖ ≤ 1) ∧
          IsPlanarLocalMin bstar ustar ∧
          SatisfiesEntireGL (1 / bstar) ustar ∧
          ¬(∀ z : ℂ, ustar z = 0) ∧
          (∀ (p q : ℕ) (R : ℝ), 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
            ∀ z ∈ Metric.closedBall (0 : ℂ) R,
              |iterD p q (fun w => ((W (φ n)).1 w).re) z - iterD p q (fun w => (ustar w).re) z| ≤ ε ∧
              |iterD p q (fun w => ((W (φ n)).1 w).im) z - iterD p q (fun w => (ustar w).im) z| ≤ ε ∧
              |iterD p q (W (φ n)).2.1 z - iterD p q A0x z| ≤ ε ∧
              |iterD p q (W (φ n)).2.2 z - iterD p q A0y z| ≤ ε) := by
  obtain ⟨C_ψ, C_m, D₀, M₀, hCψ, hCm, hD₀, hM₀, hap⟩ := mv1_a_priori hΩ hl hlu hu
  refine ⟨C_ψ, C_m, D₀, M₀, hCψ, hCm, hD₀, hM₀, ?_⟩
  intro κ b U x₀ ρ hκ hb hh_tend hmin hρ1 hρ_tend hball W
  -- Shift to a tail where `1 ≤ b n * κ n ^ 2`.
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hh_tend.eventually_ge_atTop 1)
  let κ' : ℕ → ℝ := fun n => κ (n + N₀)
  let b' : ℕ → ℝ := fun n => b (n + N₀)
  let h' : ℕ → ℝ := fun n => b' n * κ' n ^ 2
  let U' : ℕ → Field := fun n => U (n + N₀)
  let x₀' : ℕ → ℂ := fun n => x₀ (n + N₀)
  let ρ' : ℕ → ℝ := fun n => ρ (n + N₀)
  let W' : ℕ → Field := fun n => W (n + N₀)
  have hh1' : ∀ n, 1 ≤ h' n := fun n => hN₀ (n + N₀) (Nat.le_add_left _ _)
  have hh_tend' : Tendsto h' atTop atTop :=
    hh_tend.comp (tendsto_add_atTop_nat N₀)
  have hρ_tend' : Tendsto ρ' atTop atTop :=
    hρ_tend.comp (tendsto_add_atTop_nat N₀)
  have hhyp : ∀ n, MV1FieldHyp l u C_ψ C_m (ρ' n) (W' n) (b' n) (h' n) := fun n => by
    have hκ_pos : 0 < κ' n := lt_of_lt_of_le one_pos (le_trans hM₀ (hκ (n + N₀)))
    have hb_pos : 0 < b' n := lt_of_lt_of_le hl (hb (n + N₀)).1
    have hh_pos : 0 < h' n := by dsimp [h']; positivity
    have hsh_pos : 0 < Real.sqrt (h' n) := Real.sqrt_pos.mpr hh_pos
    have hap_n := hap (hκ (n + N₀)) (hb (n + N₀)) (hmin (n + N₀)) (x₀' n) (ρ' n)
      (lt_of_lt_of_le one_pos (hρ1 (n + N₀))) (hball (n + N₀))
    have hsub9 : Metric.ball (x₀' n) (ρ' n / Real.sqrt (h' n)) ⊆ Ω :=
      (Metric.ball_subset_ball (div_le_div_of_nonneg_right (by linarith [hD₀]) hsh_pos.le)).trans
        (hball (n + N₀))
    have hpde_n := mv1_pde_and_gradB hΩ hκ_pos hb_pos (hmin (n + N₀)) (x₀' n)
      (lt_of_lt_of_le one_pos (hρ1 (n + N₀))) hsub9
    have hU_rs := okS_rescaleField (hmin (n + N₀)).1 (x₀' n) (h' n)
    have hmemΩ : ∀ X ∈ Metric.ball (0 : ℂ) (ρ' n), x₀' n + X / (Real.sqrt (h' n) : ℂ) ∈ Ω := fun X hX => by
      apply hsub9
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hsh_pos]
      rw [Metric.mem_ball, dist_zero_right] at hX
      exact div_lt_div_of_pos_right hX hsh_pos
    refine
      { ok := hpde_n.1
        hb := hb (n + N₀)
        hh1 := hh1' n
        hnorm := fun X hX => by
          rw [norm_radGauge]; exact hap_n.1 _ (subset_closure (hmemΩ X hX))
        hcov := fun X hX => by
          rw [covX_radGauge hU_rs, covY_radGauge hU_rs, norm_mul, norm_mul,
              show ‖Complex.exp (-Complex.I * (radGaugePhase (rescaleField (U' n) (x₀' n) (h' n)) X : ℂ))‖ = 1 by
                rw [show -Complex.I * (radGaugePhase (rescaleField (U' n) (x₀' n) (h' n)) X : ℂ) =
                  ((-radGaugePhase (rescaleField (U' n) (x₀' n) (h' n)) X : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I],
              one_mul, one_mul,
              covX_rescaleField (hmin (n + N₀)).1 (x₀' n) hh_pos,
              covY_rescaleField (hmin (n + N₀)).1 (x₀' n) hh_pos,
              norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh_pos,
              div_pow, div_pow, ← add_div, Real.sq_sqrt hh_pos.le, div_le_iff₀ hh_pos]
          exact hap_n.2.1 _ (subset_closure (hmemΩ X hX))
        hBbd := fun X hX => by
          rw [hpde_n.2.1 X, show B (U' n) (x₀' n + X / (Real.sqrt (h' n) : ℂ)) / h' n - 1 =
            (B (U' n) (x₀' n + X / (Real.sqrt (h' n) : ℂ)) - h' n) / h' n by
              field_simp [hh_pos.ne'], abs_div, abs_of_pos hh_pos]
          have hmem : x₀' n + X / (Real.sqrt (h' n) : ℂ) ∈
              Metric.ball (x₀' n) ((ρ' n + 9) / Real.sqrt (h' n)) := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hsh_pos]
            rw [Metric.mem_ball, dist_zero_right] at hX
            exact div_lt_div_of_pos_right (by linarith) hsh_pos
          exact div_le_div_of_nonneg_right (hap_n.2.2 _ hmem) hh_pos.le
        ha1 := fun X => by
          dsimp [W', W, radGauge]; congr 1
          exact intervalIntegral.integral_congr fun t _ => congrArg (t * ·) (B_radGauge hU_rs ((t : ℂ) * X)).symm
        ha2 := fun X => by
          dsimp [W', W, radGauge]; congr 1
          exact intervalIntegral.integral_congr fun t _ => congrArg (t * ·) (B_radGauge hU_rs ((t : ℂ) * X)).symm
        hdxB := fun X hX => (hpde_n.2.2 X hX).1
        hdyB := fun X hX => (hpde_n.2.2 X hX).2.1
        hpde := fun X hX => (hpde_n.2.2 X hX).2.2 }
  -- Helper: locally uniform `iterD` bounds along `W'` from `mv1_sup_bounds` + compactness on initial segment.
  have hmk_bd : ∀ (sel : Field → ℂ → ℝ)
      (hcd_s : ∀ n, ContDiff ℝ sm (sel (W' n)))
      (hsel : ∀ {V : Field} {S : ℝ} {m : ℕ} {R : ℝ},
        (∀ p q, p + q ≤ m → ∀ w ∈ Metric.closedBall (0 : ℂ) R,
          |iterD p q (fun y => (V.1 y).re) w| ≤ S ∧
          |iterD p q (fun y => (V.1 y).im) w| ≤ S ∧
          |iterD p q (fun y => B V y - 1) w| ≤ S ∧
          |iterD p q V.2.1 w| ≤ S ∧
          |iterD p q V.2.2 w| ≤ S) →
        ∀ p q, p + q ≤ m → ∀ w ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (sel V) w| ≤ S),
      ∀ (p q : ℕ) (R : ℝ), 0 < R → ∃ M : ℝ, 0 ≤ M ∧
        ∀ n : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (sel (W' n)) z| ≤ M := by
    intro sel hcd_s hsel p q R hR
    obtain ⟨S, hS_pos, hS⟩ := mv1_sup_bounds hl hlu hCψ hCm (p + q) R (R + 1) hR (by linarith)
    obtain ⟨N_R, hN_R⟩ := Filter.eventually_atTop.mp (hρ_tend'.eventually_ge_atTop (R + 1))
    have hfin : ∀ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧
        ∀ n < N, ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (sel (W' n)) z| ≤ M := fun N => by
      induction N with
      | zero => exact ⟨0, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ N ih =>
        obtain ⟨M₁, hM₁, hbd₁⟩ := ih
        obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
          (cont_of_sm (contDiff_iterD p q (hcd_s N))).continuousOn
        refine ⟨max M₁ (max M₂ 0), le_trans hM₁ (le_max_left _ _), fun n hn z hz => ?_⟩
        by_cases hltN : n < N
        · exact (hbd₁ n hltN z hz).trans (le_max_left _ _)
        · have heq : n = N := by omega
          subst heq
          have := hM₂ z hz
          rw [Real.norm_eq_abs] at this
          exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
    obtain ⟨M₀', hM₀', hbd₀⟩ := hfin N_R
    refine ⟨max S M₀', le_trans hS_pos.le (le_max_left _ _), fun n z hz => ?_⟩
    by_cases hn : n < N_R
    · exact (hbd₀ n hn z hz).trans (le_max_right _ _)
    · have hge : R + 1 ≤ ρ' n := hN_R n (Nat.le_of_not_lt hn)
      exact (hsel (hS ((hhyp n).mono hge)) p q le_rfl z hz).trans (le_max_left _ _)
  -- Extract common subsequence sequentially on `ur, ui, a1, a2, b`.
  obtain ⟨φ₁, ur, hφ₁, hur_cd, hur_conv⟩ := exists_subseq_tendsto_Cinf
    (f := fun n z => ((W' n).1 z).re)
    (fun n => Complex.reCLM.contDiff.comp (hhyp n).ok.1)
    (hmk_bd (fun V z => (V.1 z).re) (fun n => Complex.reCLM.contDiff.comp (hhyp n).ok.1)
      (fun h p q hpq w hw => (h p q hpq w hw).1))
  obtain ⟨φ₂, ui, hφ₂, hui_cd, hui_conv⟩ := exists_subseq_tendsto_Cinf
    (f := fun n z => ((W' (φ₁ n)).1 z).im)
    (fun n => Complex.imCLM.contDiff.comp (hhyp (φ₁ n)).ok.1)
    (fun p q R hR => by
      obtain ⟨M, hM, hb'⟩ := hmk_bd (fun V z => (V.1 z).im)
        (fun n => Complex.imCLM.contDiff.comp (hhyp n).ok.1)
        (fun h p q hpq w hw => (h p q hpq w hw).2.1) p q R hR
      exact ⟨M, hM, fun n => hb' (φ₁ n)⟩)
  obtain ⟨φ₃, a1s, hφ₃, ha1s_cd, ha1s_conv⟩ := exists_subseq_tendsto_Cinf
    (f := fun n z => (W' (φ₁ (φ₂ n))).2.1 z)
    (fun n => (hhyp (φ₁ (φ₂ n))).ok.2.1)
    (fun p q R hR => by
      obtain ⟨M, hM, hb'⟩ := hmk_bd (fun V => V.2.1) (fun n => (hhyp n).ok.2.1)
        (fun h p q hpq w hw => (h p q hpq w hw).2.2.2.1) p q R hR
      exact ⟨M, hM, fun n => hb' (φ₁ (φ₂ n))⟩)
  obtain ⟨φ₄, a2s, hφ₄, ha2s_cd, ha2s_conv⟩ := exists_subseq_tendsto_Cinf
    (f := fun n z => (W' (φ₁ (φ₂ (φ₃ n)))).2.2 z)
    (fun n => (hhyp (φ₁ (φ₂ (φ₃ n)))).ok.2.2)
    (fun p q R hR => by
      obtain ⟨M, hM, hb'⟩ := hmk_bd (fun V => V.2.2) (fun n => (hhyp n).ok.2.2)
        (fun h p q hpq w hw => (h p q hpq w hw).2.2.2.2) p q R hR
      exact ⟨M, hM, fun n => hb' (φ₁ (φ₂ (φ₃ n)))⟩)
  let ψ0 : ℕ → ℕ := fun n => φ₁ (φ₂ (φ₃ (φ₄ n)))
  obtain ⟨bstar, hbstar, φ₅, hφ₅, hb_conv⟩ := isCompact_Icc.tendsto_subseq (fun n => hb (ψ0 n + N₀))
  let ψ : ℕ → ℕ := fun n => ψ0 (φ₅ n)
  let φ : ℕ → ℕ := fun n => ψ n + N₀
  have hψ_mono : StrictMono ψ := (((hφ₁.comp hφ₂).comp hφ₃).comp hφ₄).comp hφ₅
  have hφ_mono : StrictMono φ := fun _ _ h => Nat.add_lt_add_right (hψ_mono h) N₀
  have hsub_ur : ∀ (p q : ℕ) (R : ℝ), 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (fun w => ((W (φ n)).1 w).re) z - iterD p q ur z| ≤ ε :=
    fun p q R hR ε hε => by
      obtain ⟨N, hN⟩ := hur_conv p q R hR ε hε
      exact ⟨N, fun n hn => hN (φ₂ (φ₃ (φ₄ (φ₅ n)))) (le_trans hn ((((hφ₂.comp hφ₃).comp hφ₄).comp hφ₅).id_le n))⟩
  have hsub_ui : ∀ (p q : ℕ) (R : ℝ), 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (fun w => ((W (φ n)).1 w).im) z - iterD p q ui z| ≤ ε :=
    fun p q R hR ε hε => by
      obtain ⟨N, hN⟩ := hui_conv p q R hR ε hε
      exact ⟨N, fun n hn => hN (φ₃ (φ₄ (φ₅ n))) (le_trans hn (((hφ₃.comp hφ₄).comp hφ₅).id_le n))⟩
  have hsub_a1 : ∀ (p q : ℕ) (R : ℝ), 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (W (φ n)).2.1 z - iterD p q a1s z| ≤ ε :=
    fun p q R hR ε hε => by
      obtain ⟨N, hN⟩ := ha1s_conv p q R hR ε hε
      exact ⟨N, fun n hn => hN (φ₄ (φ₅ n)) (le_trans hn ((hφ₄.comp hφ₅).id_le n))⟩
  have hsub_a2 : ∀ (p q : ℕ) (R : ℝ), 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (W (φ n)).2.2 z - iterD p q a2s z| ≤ ε :=
    fun p q R hR ε hε => by
      obtain ⟨N, hN⟩ := ha2s_conv p q R hR ε hε
      exact ⟨N, fun n hn => hN (φ₅ n) (le_trans hn (hφ₅.id_le n))⟩
  -- Identify `a1s = A0x` and `a2s = A0y` from `|B - 1| ≤ C_m / h → 0`.
  have hI_tend : ∀ X : ℂ, Tendsto (fun n => ∫ t in (0 : ℝ)..1, t * B (W (φ n)) ((t : ℂ) * X)) atTop (𝓝 (1 / 2)) := by
    intro X
    rw [Metric.tendsto_atTop]; intro ε hε
    have hh_φ : Tendsto (fun n => h' (ψ n)) atTop atTop := hh_tend'.comp hψ_mono.tendsto_atTop
    have hρ_φ : Tendsto (fun n => ρ' (ψ n)) atTop atTop := hρ_tend'.comp hψ_mono.tendsto_atTop
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hρ_φ.eventually_ge_atTop (‖X‖ + 1))
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hh_φ.eventually_ge_atTop (C_m / ε + 1))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 : ‖X‖ + 1 ≤ ρ' (ψ n) := hN1 n (le_trans (le_max_left _ _) hn)
    have hn2 : C_m / ε + 1 ≤ h' (ψ n) := hN2 n (le_trans (le_max_right _ _) hn)
    have hh_pos : 0 < h' (ψ n) := by linarith [hh1' (ψ n)]
    have hhalf : (1 / 2 : ℝ) = ∫ t in (0 : ℝ)..1, t := by norm_num
    have hInt1 : IntervalIntegrable (fun t : ℝ => t * B (W (φ n)) ((t : ℂ) * X)) volume 0 1 :=
      (continuous_id.mul ((cont_of_sm (contDiff_B (hhyp (ψ n)).ok)).comp
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 1
    have hInt2 : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [Real.dist_eq, hhalf, ← intervalIntegral.integral_sub hInt1 hInt2]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t : ℝ => t * B (W (φ n)) ((t : ℂ) * X) - t) (C := C_m / h' (ψ n))
      fun t ht => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have hmem : (t : ℂ) * X ∈ Metric.ball (0 : ℂ) (ρ' (ψ n)) := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
          nlinarith [ht.1, ht.2, hn1, norm_nonneg X]
        have hsub : t * B (W (φ n)) ((t : ℂ) * X) - t = t * (B (W' (ψ n)) ((t : ℂ) * X) - 1) := by
          have : W (φ n) = W' (ψ n) := rfl; rw [this]; ring
        rw [Real.norm_eq_abs, hsub, abs_mul, abs_of_pos ht.1]
        have h1 := (hhyp (ψ n)).hBbd _ hmem
        have hnn : 0 ≤ C_m / h' (ψ n) := by positivity
        nlinarith [ht.1, ht.2, h1, hnn]
    have hlt_ε : C_m / h' (ψ n) < ε := by
      rw [div_lt_iff₀ hh_pos]
      have h1 : C_m < ε * (C_m / ε + 1) := by field_simp [hε.ne']; linarith
      exact h1.trans_le (mul_le_mul_of_nonneg_left (by linarith [hn2]) hε.le)
    have := by simpa [Real.norm_eq_abs] using hbd
    linarith
  have ha1s_eq : a1s = A0x := by
    funext X
    have h1 : Tendsto (fun n => (W (φ n)).2.1 X) atTop (𝓝 (a1s X)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := hsub_a1 0 0 (‖X‖ + 1) (by positivity) (ε / 2) (by positivity)
      exact ⟨N, fun n hn => by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (hN n hn X (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)) (by linarith)⟩
    have h2 : Tendsto (fun n => (W (φ n)).2.1 X) atTop (𝓝 (A0x X)) := by
      have heq : (fun n => (W (φ n)).2.1 X) = fun n => -X.im * ∫ t in (0 : ℝ)..1, t * B (W (φ n)) ((t : ℂ) * X) :=
        funext fun n => (hhyp (ψ n)).ha1 X
      rw [heq]; unfold A0x
      simpa [div_eq_mul_inv] using (hI_tend X).const_mul (-X.im)
    exact tendsto_nhds_unique h1 h2
  have ha2s_eq : a2s = A0y := by
    funext X
    have h1 : Tendsto (fun n => (W (φ n)).2.2 X) atTop (𝓝 (a2s X)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := hsub_a2 0 0 (‖X‖ + 1) (by positivity) (ε / 2) (by positivity)
      exact ⟨N, fun n hn => by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (hN n hn X (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)) (by linarith)⟩
    have h2 : Tendsto (fun n => (W (φ n)).2.2 X) atTop (𝓝 (A0y X)) := by
      have heq : (fun n => (W (φ n)).2.2 X) = fun n => X.re * ∫ t in (0 : ℝ)..1, t * B (W (φ n)) ((t : ℂ) * X) :=
        funext fun n => (hhyp (ψ n)).ha2 X
      rw [heq]; unfold A0y
      simpa [div_eq_mul_inv] using (hI_tend X).const_mul X.re
    exact tendsto_nhds_unique h1 h2
  subst ha1s_eq; subst ha2s_eq
  let ustar : ℂ → ℂ := fun z => ⟨ur z, ui z⟩
  have hustar_cd : ContDiff ℝ sm ustar := by
    have heq : ustar = fun z => (ur z : ℂ) + Complex.I * (ui z : ℂ) :=
      funext fun z => by apply Complex.ext <;> simp [ustar]
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp hur_cd).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hui_cd))
  have hpt_conv : ∀ (f : ℕ → ℂ → ℝ) (g : ℂ → ℝ),
      (∀ (p q : ℕ) (R : ℝ), 0 < R → ∀ ε > 0, ∃ N, ∀ n ≥ N,
        ∀ z ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (f n) z - iterD p q g z| ≤ ε) →
      ∀ (p q : ℕ) (z : ℂ), Tendsto (fun n => iterD p q (f n) z) atTop (𝓝 (iterD p q g z)) :=
    fun f g hg p q z => by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := hg p q (‖z‖ + 1) (by positivity) (ε / 2) (by positivity)
      exact ⟨N, fun n hn => by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (hN n hn z (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)) (by linarith)⟩
  have hnorm_u : ∀ z : ℂ, ‖ustar z‖ ≤ 1 := fun z => by
    have htr := hpt_conv _ ur hsub_ur 0 0 z
    have hti := hpt_conv _ ui hsub_ui 0 0 z
    have htn : Tendsto (fun n => ‖(W (φ n)).1 z‖) atTop (𝓝 ‖ustar z‖) := by
      have hc : Tendsto (fun n => ((W (φ n)).1 z : ℂ)) atTop (𝓝 (ustar z)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp htr (ε / 2) (by positivity)
        obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hti (ε / 2) (by positivity)
        refine ⟨max N1 N2, fun n hn => ?_⟩
        rw [Complex.dist_eq]
        have h1 : |((W (φ n)).1 z).re - ur z| < ε / 2 := by
          simpa [Real.dist_eq, iterD] using hN1 n (le_trans (le_max_left _ _) hn)
        have h2 : |((W (φ n)).1 z).im - ui z| < ε / 2 := by
          simpa [Real.dist_eq, iterD] using hN2 n (le_trans (le_max_right _ _) hn)
        have hle := Complex.norm_le_abs_re_add_abs_im ((W (φ n)).1 z - ustar z)
        have hre_s : ((W (φ n)).1 z - ustar z).re = ((W (φ n)).1 z).re - ur z := by
          simp [ustar]
        have him_s : ((W (φ n)).1 z - ustar z).im = ((W (φ n)).1 z).im - ui z := by
          simp [ustar]
        rw [hre_s, him_s] at hle
        linarith
      exact hc.norm
    have hρ_φ : Tendsto (fun n => ρ' (ψ n)) atTop atTop := hρ_tend'.comp hψ_mono.tendsto_atTop
    have hev : ∀ᶠ n in atTop, ‖(W (φ n)).1 z‖ ≤ 1 := by
      filter_upwards [hρ_φ.eventually_ge_atTop (‖z‖ + 1)] with n hn
      exact (hhyp (ψ n)).hnorm z (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    exact le_of_tendsto htn hev
  have hgl : SatisfiesEntireGL (1 / bstar) ustar := by
    refine ⟨hustar_cd, hnorm_u, fun z => ?_⟩
    have hbstar_pos : 0 < bstar := lt_of_lt_of_le hl hbstar.1
    have h1b_t : Tendsto (fun n => 1 / b (φ n)) atTop (𝓝 (1 / bstar)) :=
      tendsto_const_nhds.div hb_conv hbstar_pos.ne'
    have hur_t := fun p q => hpt_conv _ ur hsub_ur p q z
    have hui_t := fun p q => hpt_conv _ ui hsub_ui p q z
    have ha1_t := fun p q => hpt_conv _ A0x hsub_a1 p q z
    have ha2_t := fun p q => hpt_conv _ A0y hsub_a2 p q z
    have hρ_φ : Tendsto (fun n => ρ' (ψ n)) atTop atTop := hρ_tend'.comp hψ_mono.tendsto_atTop
    have hev : ∀ᶠ n in atTop, z ∈ Metric.ball (0 : ℂ) (ρ' (ψ n)) := by
      filter_upwards [hρ_φ.eventually_ge_atTop (‖z‖ + 1)] with n hn
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hdxA0 : dx A0x z = 0 := by simp [A0x, dx, Complex.add_im, deriv_const]
    have hdyA0 : dy A0y z = 0 := by simp [A0y, dy, Complex.add_re, Complex.mul_re, deriv_const]
    have hre_eq : lap ur z = -2 * (A0x z * dx ui z + A0y z * dy ui z) +
        (A0x z ^ 2 + A0y z ^ 2) * ur z - 1 / bstar * (1 - (ur z ^ 2 + ui z ^ 2)) * ur z := by
      have hl_t : Tendsto (fun n => iterD 2 0 (fun w => ((W (φ n)).1 w).re) z +
          iterD 0 2 (fun w => ((W (φ n)).1 w).re) z) atTop (𝓝 (lap ur z)) :=
        (hur_t 2 0).add (hur_t 0 2)
      have hr_t : Tendsto (fun n =>
          -2 * ((W (φ n)).2.1 z * iterD 1 0 (fun w => ((W (φ n)).1 w).im) z +
                (W (φ n)).2.2 z * iterD 0 1 (fun w => ((W (φ n)).1 w).im) z) -
          (iterD 1 0 (W (φ n)).2.1 z + iterD 0 1 (W (φ n)).2.2 z) * ((W (φ n)).1 z).im +
          ((W (φ n)).2.1 z ^ 2 + (W (φ n)).2.2 z ^ 2) * ((W (φ n)).1 z).re -
          1 / b (φ n) * (1 - (((W (φ n)).1 z).re ^ 2 + ((W (φ n)).1 z).im ^ 2)) * ((W (φ n)).1 z).re)
          atTop (𝓝 (-2 * (A0x z * dx ui z + A0y z * dy ui z) +
            (A0x z ^ 2 + A0y z ^ 2) * ur z - 1 / bstar * (1 - (ur z ^ 2 + ui z ^ 2)) * ur z)) := by
        have h := ((((ha1_t 0 0).mul (hui_t 1 0)).add ((ha2_t 0 0).mul (hui_t 0 1))).const_mul (-2)
          |>.sub (((ha1_t 1 0).add (ha2_t 0 1)).mul (hui_t 0 0))
          |>.add ((((ha1_t 0 0).pow 2).add ((ha2_t 0 0).pow 2)).mul (hur_t 0 0))
          |>.sub ((h1b_t.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (((hur_t 0 0).pow 2).add ((hui_t 0 0).pow 2)))).mul (hur_t 0 0)))
        simpa [iterD, hdxA0, hdyA0] using h
      have hev_eq : (fun n => iterD 2 0 (fun w => ((W (φ n)).1 w).re) z +
          iterD 0 2 (fun w => ((W (φ n)).1 w).re) z) =ᶠ[atTop]
          (fun n =>
          -2 * ((W (φ n)).2.1 z * iterD 1 0 (fun w => ((W (φ n)).1 w).im) z +
                (W (φ n)).2.2 z * iterD 0 1 (fun w => ((W (φ n)).1 w).im) z) -
          (iterD 1 0 (W (φ n)).2.1 z + iterD 0 1 (W (φ n)).2.2 z) * ((W (φ n)).1 z).im +
          ((W (φ n)).2.1 z ^ 2 + (W (φ n)).2.2 z ^ 2) * ((W (φ n)).1 z).re -
          1 / b (φ n) * (1 - (((W (φ n)).1 z).re ^ 2 + ((W (φ n)).1 z).im ^ 2)) * ((W (φ n)).1 z).re) := by
        filter_upwards [hev] with n hn
        have hp := congrArg Complex.re ((hhyp (ψ n)).hpde z hn)
        have hWw : W' (ψ n) = W (φ n) := rfl
        rw [hWw] at hp
        rw [← lap_re (hhyp (ψ n)).ok.1 z] at hp
        have hns : ‖(W (φ n)).1 z‖ ^ 2 = ((W (φ n)).1 z).re ^ 2 + ((W (φ n)).1 z).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hxr : (dxc (W (φ n)).1 z).re = dx (fun w => ((W (φ n)).1 w).re) z := (dx_re (hhyp (ψ n)).ok.1 z).symm
        have hxi : (dxc (W (φ n)).1 z).im = dx (fun w => ((W (φ n)).1 w).im) z := (dx_im (hhyp (ψ n)).ok.1 z).symm
        have hyr : (dyc (W (φ n)).1 z).re = dy (fun w => ((W (φ n)).1 w).re) z := (dy_re (hhyp (ψ n)).ok.1 z).symm
        have hyi : (dyc (W (φ n)).1 z).im = dy (fun w => ((W (φ n)).1 w).im) z := (dy_im (hhyp (ψ n)).ok.1 z).symm
        simp only [Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          hxr, hxi, hyr, hyi, hns, Complex.re_ofNat, Complex.im_ofNat] at hp
        change lap (fun w => ((W (φ n)).1 w).re) z = _
        dsimp [iterD, lap] at hp ⊢; linarith
      exact tendsto_nhds_unique (hl_t.congr' hev_eq) hr_t
    have him_eq : lap ui z = 2 * (A0x z * dx ur z + A0y z * dy ur z) +
        (A0x z ^ 2 + A0y z ^ 2) * ui z - 1 / bstar * (1 - (ur z ^ 2 + ui z ^ 2)) * ui z := by
      have hl_t : Tendsto (fun n => iterD 2 0 (fun w => ((W (φ n)).1 w).im) z +
          iterD 0 2 (fun w => ((W (φ n)).1 w).im) z) atTop (𝓝 (lap ui z)) :=
        (hui_t 2 0).add (hui_t 0 2)
      have hr_t : Tendsto (fun n =>
          2 * ((W (φ n)).2.1 z * iterD 1 0 (fun w => ((W (φ n)).1 w).re) z +
               (W (φ n)).2.2 z * iterD 0 1 (fun w => ((W (φ n)).1 w).re) z) +
          (iterD 1 0 (W (φ n)).2.1 z + iterD 0 1 (W (φ n)).2.2 z) * ((W (φ n)).1 z).re +
          ((W (φ n)).2.1 z ^ 2 + (W (φ n)).2.2 z ^ 2) * ((W (φ n)).1 z).im -
          1 / b (φ n) * (1 - (((W (φ n)).1 z).re ^ 2 + ((W (φ n)).1 z).im ^ 2)) * ((W (φ n)).1 z).im)
          atTop (𝓝 (2 * (A0x z * dx ur z + A0y z * dy ur z) +
            (A0x z ^ 2 + A0y z ^ 2) * ui z - 1 / bstar * (1 - (ur z ^ 2 + ui z ^ 2)) * ui z)) := by
        have h := ((((ha1_t 0 0).mul (hur_t 1 0)).add ((ha2_t 0 0).mul (hur_t 0 1))).const_mul 2
          |>.add (((ha1_t 1 0).add (ha2_t 0 1)).mul (hur_t 0 0))
          |>.add ((((ha1_t 0 0).pow 2).add ((ha2_t 0 0).pow 2)).mul (hui_t 0 0))
          |>.sub ((h1b_t.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (((hur_t 0 0).pow 2).add ((hui_t 0 0).pow 2)))).mul (hui_t 0 0)))
        simpa [iterD, hdxA0, hdyA0] using h
      have hev_eq : (fun n => iterD 2 0 (fun w => ((W (φ n)).1 w).im) z +
          iterD 0 2 (fun w => ((W (φ n)).1 w).im) z) =ᶠ[atTop]
          (fun n =>
          2 * ((W (φ n)).2.1 z * iterD 1 0 (fun w => ((W (φ n)).1 w).re) z +
               (W (φ n)).2.2 z * iterD 0 1 (fun w => ((W (φ n)).1 w).re) z) +
          (iterD 1 0 (W (φ n)).2.1 z + iterD 0 1 (W (φ n)).2.2 z) * ((W (φ n)).1 z).re +
          ((W (φ n)).2.1 z ^ 2 + (W (φ n)).2.2 z ^ 2) * ((W (φ n)).1 z).im -
          1 / b (φ n) * (1 - (((W (φ n)).1 z).re ^ 2 + ((W (φ n)).1 z).im ^ 2)) * ((W (φ n)).1 z).im) := by
        filter_upwards [hev] with n hn
        have hp := congrArg Complex.im ((hhyp (ψ n)).hpde z hn)
        have hWw : W' (ψ n) = W (φ n) := rfl
        rw [hWw] at hp
        rw [← lap_im (hhyp (ψ n)).ok.1 z] at hp
        have hns : ‖(W (φ n)).1 z‖ ^ 2 = ((W (φ n)).1 z).re ^ 2 + ((W (φ n)).1 z).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hxr : (dxc (W (φ n)).1 z).re = dx (fun w => ((W (φ n)).1 w).re) z := (dx_re (hhyp (ψ n)).ok.1 z).symm
        have hxi : (dxc (W (φ n)).1 z).im = dx (fun w => ((W (φ n)).1 w).im) z := (dx_im (hhyp (ψ n)).ok.1 z).symm
        have hyr : (dyc (W (φ n)).1 z).re = dy (fun w => ((W (φ n)).1 w).re) z := (dy_re (hhyp (ψ n)).ok.1 z).symm
        have hyi : (dyc (W (φ n)).1 z).im = dy (fun w => ((W (φ n)).1 w).im) z := (dy_im (hhyp (ψ n)).ok.1 z).symm
        simp only [Complex.sub_im, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          hxr, hxi, hyr, hyi, hns, Complex.re_ofNat, Complex.im_ofNat] at hp
        change lap (fun w => ((W (φ n)).1 w).im) z = _
        dsimp [iterD, lap] at hp ⊢; linarith
      exact tendsto_nhds_unique (hl_t.congr' hev_eq) hr_t
    have hns_u : ‖ustar z‖ ^ 2 = ur z ^ 2 + ui z ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [ustar]; ring
    apply Complex.ext
    · rw [← lap_re hustar_cd z]
      have hx_r : (dxc ustar z).re = dx ur z := (dx_re hustar_cd z).symm
      have hx_i : (dxc ustar z).im = dx ui z := (dx_im hustar_cd z).symm
      have hy_r : (dyc ustar z).re = dy ur z := (dy_re hustar_cd z).symm
      have hy_i : (dyc ustar z).im = dy ui z := (dy_im hustar_cd z).symm
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hns_u,
        Complex.re_ofNat, Complex.im_ofNat, hx_r, hx_i, hy_r, hy_i]
      change lap ur z = _; dsimp [ustar, A0x, A0y] at hre_eq ⊢; linarith
    · rw [← lap_im hustar_cd z]
      have hx_r : (dxc ustar z).re = dx ur z := (dx_re hustar_cd z).symm
      have hx_i : (dxc ustar z).im = dx ui z := (dx_im hustar_cd z).symm
      have hy_r : (dyc ustar z).re = dy ur z := (dy_re hustar_cd z).symm
      have hy_i : (dyc ustar z).im = dy ui z := (dy_im hustar_cd z).symm
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hns_u,
        Complex.re_ofNat, Complex.im_ofNat, hx_r, hx_i, hy_r, hy_i]
      change lap ui z = _; dsimp [ustar, A0x, A0y] at him_eq ⊢; linarith
  have hlocal_min : IsPlanarLocalMin bstar ustar := by
    refine ⟨hustar_cd, fun R hR w hw hw_out => ?_⟩
    set δ : ℂ → ℂ := fun X => w X - ustar X
    have hδ_cd : ContDiff ℝ sm δ := hw.sub hustar_cd
    have hδ_out : ∀ X, X ∉ Metric.ball (0 : ℂ) R → δ X = 0 := fun X hX => by
      dsimp [δ]; rw [hw_out X hX, sub_self]
    -- For every `n` with `R ≤ ρ' (ψ n)`, rescaled minimality gives the inequality on `ball 0 R`.
    let densW : Field → ℝ → ℂ → ℝ := fun V bb X =>
      bb * (‖covX V X‖ ^ 2 + ‖covY V X‖ ^ 2) + (1 - ‖V.1 X‖ ^ 2) ^ 2 / 2
    have hdxc_δ_out : ∀ X, X ∉ Metric.ball (0 : ℂ) R → dxc δ X = 0 := fun X hX => by
      have hopen : ∀ Y, R < ‖Y‖ → dxc δ Y = 0 := fun Y hY => by
        have hev : (fun t : ℝ => δ (Y + (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 := by
          have hc : Continuous (fun t : ℝ => ‖Y + (t : ℂ)‖) := by fun_prop
          filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (by simpa using hY)] with t ht
          exact hδ_out _ (by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact ht.le)
        unfold dxc; rw [hev.deriv_eq, deriv_const]
      have hge : R ≤ ‖X‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hX
      have htend : Tendsto (fun k : ℕ => ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * X) atTop (𝓝 X) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
          simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp h1).mul_const X
      have hzero_t : Tendsto (fun k : ℕ => dxc δ (((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * X)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hopen _ (by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
          have hRpos : 0 < ‖X‖ := lt_of_lt_of_le hR hge
          nlinarith)).symm)
      exact tendsto_nhds_unique (((cont_of_sm (contDiff_dxc hδ_cd)).tendsto X).comp htend) hzero_t
    have hdyc_δ_out : ∀ X, X ∉ Metric.ball (0 : ℂ) R → dyc δ X = 0 := fun X hX => by
      have hopen : ∀ Y, R < ‖Y‖ → dyc δ Y = 0 := fun Y hY => by
        have hev : (fun t : ℝ => δ (Y + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 := by
          have hc : Continuous (fun t : ℝ => ‖Y + Complex.I * (t : ℂ)‖) := by fun_prop
          filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (by simpa using hY)] with t ht
          exact hδ_out _ (by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact ht.le)
        unfold dyc; rw [hev.deriv_eq, deriv_const]
      have hge : R ≤ ‖X‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hX
      have htend : Tendsto (fun k : ℕ => ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * X) atTop (𝓝 X) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
          simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp h1).mul_const X
      have hzero_t : Tendsto (fun k : ℕ => dyc δ (((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * X)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hopen _ (by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
          have hRpos : 0 < ‖X‖ := lt_of_lt_of_le hR hge
          nlinarith)).symm)
      exact tendsto_nhds_unique (((cont_of_sm (contDiff_dyc hδ_cd)).tendsto X).comp htend) hzero_t
    have hineq_n : ∀ n, R ≤ ρ' (ψ n) →
        ∫ X in Metric.ball (0 : ℂ) R, densW (W (φ n)) (b (φ n)) X ≤
        ∫ X in Metric.ball (0 : ℂ) R, densW ((fun X => (W (φ n)).1 X + δ X), (W (φ n)).2) (b (φ n)) X := by
      intro n hRρ
      have hh_pos : 0 < h' (ψ n) := by linarith [hh1' (ψ n)]
      have hsh_pos : 0 < Real.sqrt (h' (ψ n)) := Real.sqrt_pos.mpr hh_pos
      have hb_pos : 0 < b (φ n) := lt_of_lt_of_le hl (hb (φ n)).1
      let phase_n : ℂ → ℝ := radGaugePhase (rescaleField (U (φ n)) (x₀ (φ n)) (h' (ψ n)))
      have hU_rs := okS_rescaleField (hmin (φ n)).1 (x₀ (φ n)) (h' (ψ n))
      have hph_cd := contDiff_radGaugePhase hU_rs
      let map_n : ℂ → ℂ := fun x => (Real.sqrt (h' (ψ n)) : ℂ) * (x - x₀ (φ n))
      have hmap_cd : ContDiff ℝ sm map_n := contDiff_const.mul (contDiff_id.sub contDiff_const)
      have hmap_inv : ∀ X : ℂ, map_n (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ)) = X := fun X => by
        dsimp [map_n]
        have hne : (Real.sqrt (h' (ψ n)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh_pos.ne'
        field_simp [hne]; ring
      let Utilde : Field :=
        (fun x => (U (φ n)).1 x + Complex.exp (Complex.I * (phase_n (map_n x) : ℂ)) * δ (map_n x),
         (U (φ n)).2)
      have hUt_ok : okS Utilde :=
        ⟨(hmin (φ n)).1.1.add (((Complex.contDiff_exp.of_le smTop_le_top).comp (contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp (hph_cd.comp hmap_cd)))).mul (hδ_cd.comp hmap_cd)),
         (hmin (φ n)).1.2.1, (hmin (φ n)).1.2.2⟩
      have hE := (hmin (φ n)).2 Utilde hUt_ok
      -- Relate `rescaleField Utilde` and `radGauge` to `(W (φ n).1 + δ, W (φ n).2)`!
      let Vt : Field := rescaleField Utilde (x₀ (φ n)) (h' (ψ n))
      have hVt_ok : okS Vt := okS_rescaleField hUt_ok (x₀ (φ n)) (h' (ψ n))
      have hVt_ph : radGaugePhase Vt = phase_n := by
        funext X; dsimp [radGaugePhase, Vt, phase_n, rescaleField, Utilde]
      have hVt_rg_1 : (radGauge Vt).1 = fun X => (W (φ n)).1 X + δ X := by
        funext X
        have hphX : radGaugePhase Vt X = phase_n X := congrFun hVt_ph X
        change Complex.exp (-Complex.I * (radGaugePhase Vt X : ℂ)) *
          ((U (φ n)).1 (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ)) +
            Complex.exp (Complex.I * (phase_n (map_n (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ))) : ℂ)) *
              δ (map_n (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ)))) =
          Complex.exp (-Complex.I * (phase_n X : ℂ)) *
            (U (φ n)).1 (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ)) + δ X
        rw [hphX, hmap_inv X, mul_add]
        have hexp : Complex.exp (-Complex.I * (phase_n X : ℂ)) *
            Complex.exp (Complex.I * (phase_n X : ℂ)) = 1 := by
          rw [← Complex.exp_add]; simp
        rw [← mul_assoc, hexp, one_mul]
      have hVt_rg_2 : (radGauge Vt).2 = (W (φ n)).2 := by
        funext; rfl
      have hVt_rg : radGauge Vt = ((fun X => (W (φ n)).1 X + δ X), (W (φ n)).2) :=
        Prod.ext hVt_rg_1 hVt_rg_2
      have hnorm_eq_x : ∀ X : ℂ, ‖Utilde.1 (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ))‖ =
          ‖(W (φ n)).1 X + δ X‖ := fun X => by
        have := norm_radGauge Vt X; rw [hVt_rg_1] at this
        simpa [Vt, rescaleField] using this.symm
      have hcov_eq_x : ∀ X : ℂ,
          ‖covX Utilde (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ))‖ ^ 2 +
          ‖covY Utilde (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ))‖ ^ 2 =
          h' (ψ n) * (‖covX ((fun Y => (W (φ n)).1 Y + δ Y), (W (φ n)).2) X‖ ^ 2 +
                      ‖covY ((fun Y => (W (φ n)).1 Y + δ Y), (W (φ n)).2) X‖ ^ 2) := fun X => by
        have hcx := covX_radGauge hVt_ok X
        have hcy := covY_radGauge hVt_ok X
        rw [hVt_rg, covX_rescaleField hUt_ok (x₀ (φ n)) hh_pos X] at hcx
        rw [hVt_rg, covY_rescaleField hUt_ok (x₀ (φ n)) hh_pos X] at hcy
        have hne : ‖Complex.exp (-Complex.I * (radGaugePhase Vt X : ℂ))‖ = 1 := by
          rw [show -Complex.I * (radGaugePhase Vt X : ℂ) =
            ((-radGaugePhase Vt X : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hnx : ‖covX ((fun Y => (W (φ n)).1 Y + δ Y), (W (φ n)).2) X‖ =
            ‖covX Utilde (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ))‖ / Real.sqrt (h' (ψ n)) := by
          rw [hcx, norm_mul, hne, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh_pos]
        have hny : ‖covY ((fun Y => (W (φ n)).1 Y + δ Y), (W (φ n)).2) X‖ =
            ‖covY Utilde (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ))‖ / Real.sqrt (h' (ψ n)) := by
          rw [hcy, norm_mul, hne, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh_pos]
        rw [hnx, hny, div_pow, div_pow, ← add_div, Real.sq_sqrt hh_pos.le]; field_simp [hh_pos.ne']
      have hcov_eq_u : ∀ X : ℂ,
          ‖covX (U (φ n)) (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ))‖ ^ 2 +
          ‖covY (U (φ n)) (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ))‖ ^ 2 =
          h' (ψ n) * (‖covX (W (φ n)) X‖ ^ 2 + ‖covY (W (φ n)) X‖ ^ 2) := fun X => by
        have hcx := covX_radGauge hU_rs X
        have hcy := covY_radGauge hU_rs X
        rw [covX_rescaleField (hmin (φ n)).1 (x₀ (φ n)) hh_pos X] at hcx
        rw [covY_rescaleField (hmin (φ n)).1 (x₀ (φ n)) hh_pos X] at hcy
        have hne : ‖Complex.exp (-Complex.I * (phase_n X : ℂ))‖ = 1 := by
          rw [show -Complex.I * (phase_n X : ℂ) = ((-phase_n X : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
        have hnx : ‖covX (W (φ n)) X‖ =
            ‖covX (U (φ n)) (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ))‖ / Real.sqrt (h' (ψ n)) := by
          rw [show W (φ n) = radGauge (rescaleField (U (φ n)) (x₀ (φ n)) (h' (ψ n))) from rfl,
              hcx, norm_mul, hne, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh_pos]
        have hny : ‖covY (W (φ n)) X‖ =
            ‖covY (U (φ n)) (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ))‖ / Real.sqrt (h' (ψ n)) := by
          rw [show W (φ n) = radGauge (rescaleField (U (φ n)) (x₀ (φ n)) (h' (ψ n))) from rfl,
              hcy, norm_mul, hne, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh_pos]
        rw [hnx, hny, div_pow, div_pow, ← add_div, Real.sq_sqrt hh_pos.le]; field_simp [hh_pos.ne']
      have hdens_diff : ∀ X : ℂ,
          GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) Utilde (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ)) -
          GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) (U (φ n)) (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ)) =
          (h' (ψ n) / (2 * b (φ n))) *
            (densW ((fun Y => (W (φ n)).1 Y + δ Y), (W (φ n)).2) (b (φ n)) X -
             densW (W (φ n)) (b (φ n)) X) := fun X => by
        rw [GeoMovingDisc.hDens_eq, GeoMovingDisc.hDens_eq]
        have hB_eq : B Utilde (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ)) =
            B (U (φ n)) (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ)) := rfl
        have hnu : ‖(U (φ n)).1 (x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ))‖ = ‖(W (φ n)).1 X‖ := by
          have := norm_radGauge (rescaleField (U (φ n)) (x₀ (φ n)) (h' (ψ n))) X
          simpa [W, rescaleField] using this.symm
        have hK2 : (Real.sqrt 2 * κ (φ n)) ^ 2 = 2 * h' (ψ n) / b (φ n) := by
          have hbf : h' (ψ n) = b (φ n) * κ (φ n) ^ 2 := rfl
          rw [hbf, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp [hb_pos.ne']
        rw [hB_eq, hnorm_eq_x X, hnu, hK2]
        have hct := hcov_eq_x X; have hcu := hcov_eq_u X
        dsimp [densW]; rw [hct, hcu]; field_simp [hb_pos.ne']; ring
      set Br := Metric.ball (x₀ (φ n)) (R / Real.sqrt (h' (ψ n)))
      have hBr_sub : Br ⊆ Ω :=
        (Metric.ball_subset_ball (div_le_div_of_nonneg_right (by linarith [hD₀]) hsh_pos.le)).trans (hball (φ n))
      have hdiff_out : ∀ x ∉ Br,
          GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) Utilde x =
          GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) (U (φ n)) x := fun x hx => by
        set X := map_n x
        have hx_eq : x₀ (φ n) + X / (Real.sqrt (h' (ψ n)) : ℂ) = x := by
          dsimp [X, map_n]
          have hne : (Real.sqrt (h' (ψ n)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh_pos.ne'
          field_simp [hne]; ring
        have hX_out : X ∉ Metric.ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right, not_lt]; dsimp [X, map_n]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh_pos]
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
          rwa [div_le_iff₀ hsh_pos, mul_comm] at hx
        have hd0 : δ X = 0 := hδ_out X hX_out
        have hcx_eq : covX ((fun Y => (W (φ n)).1 Y + δ Y), (W (φ n)).2) X = covX (W (φ n)) X := by
          have hd := mv1_dxc_add (hhyp (ψ n)).ok.1 hδ_cd X
          have h1 : covX ((fun Y => (W (φ n)).1 Y + δ Y), (W (φ n)).2) X =
              (dxc (W (φ n)).1 X + dxc δ X) - Complex.I * ((W (φ n)).2.1 X : ℂ) * ((W (φ n)).1 X + δ X) :=
            congrArg (· - Complex.I * ((W (φ n)).2.1 X : ℂ) * ((W (φ n)).1 X + δ X)) hd
          rw [h1, hd0, add_zero, hdxc_δ_out X hX_out, add_zero]; rfl
        have hcy_eq : covY ((fun Y => (W (φ n)).1 Y + δ Y), (W (φ n)).2) X = covY (W (φ n)) X := by
          have hd := mv1_dyc_add (hhyp (ψ n)).ok.1 hδ_cd X
          have h1 : covY ((fun Y => (W (φ n)).1 Y + δ Y), (W (φ n)).2) X =
              (dyc (W (φ n)).1 X + dyc δ X) - Complex.I * ((W (φ n)).2.2 X : ℂ) * ((W (φ n)).1 X + δ X) :=
            congrArg (· - Complex.I * ((W (φ n)).2.2 X : ℂ) * ((W (φ n)).1 X + δ X)) hd
          rw [h1, hd0, add_zero, hdyc_δ_out X hX_out, add_zero]; rfl
        have := hdens_diff X; rw [hx_eq] at this
        dsimp [densW] at this; rw [hd0, add_zero, hcx_eq, hcy_eq, sub_self, mul_zero] at this
        linarith
      -- Integrate the difference over `Ω`, restrict to `Br`, and change variables to `ball 0 R`!
      have hi_c : ∀ V : Field, okS V → IntegrableOn (GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) V) Ω :=
        fun V hV => by
          have hcx : ContDiff ℝ sm (covX V) :=
            (contDiff_dxc hV.1).sub ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hV.2.1)).mul hV.1)
          have hcy : ContDiff ℝ sm (covY V) :=
            (contDiff_dyc hV.1).sub ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hV.2.2)).mul hV.1)
          have hns : ∀ f : ℂ → ℂ, Continuous f → Continuous (fun z => ‖f z‖ ^ 2) := fun f hf => hf.norm.pow 2
          have hc : Continuous (GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) V) := by
            rw [show GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) V = fun z =>
              (‖covX V z‖ ^ 2 + ‖covY V z‖ ^ 2 + (B V z - h' (ψ n)) ^ 2 +
               (Real.sqrt 2 * κ (φ n)) ^ 2 * (1 - ‖V.1 z‖ ^ 2) ^ 2 / 4) / 2 from
                funext fun z => GeoMovingDisc.hDens_eq _ _ _ z]
            exact ((((hns _ (cont_of_sm hcx)).add (hns _ (cont_of_sm hcy))).add
              (((cont_of_sm (contDiff_B hV)).sub continuous_const).pow 2)).add
              ((continuous_const.mul ((continuous_const.sub (hns _ (cont_of_sm hV.1))).pow 2)).div_const 4)).div_const 2
          exact (hc.continuousOn.integrableOn_compact hΩ.2.2.1).mono_set subset_closure
      have hsub_nn : 0 ≤ ∫ x in Br,
          (GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) Utilde x -
           GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) (U (φ n)) x) := by
        have hdiff_Ω : 0 ≤ ∫ x in Ω,
            (GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) Utilde x -
             GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) (U (φ n)) x) := by
          rw [integral_sub (hi_c Utilde hUt_ok) (hi_c (U (φ n)) (hmin (φ n)).1)]
          exact sub_nonneg.mpr hE
        have heq_set : ∫ x in Ω,
            (GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) Utilde x -
             GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) (U (φ n)) x) =
            ∫ x in Br,
            (GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) Utilde x -
             GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) (U (φ n)) x) := by
          rw [← integral_indicator hΩ.1.measurableSet, ← integral_indicator measurableSet_ball]
          congr 1; ext x
          by_cases hx : x ∈ Br
          · rw [Set.indicator_of_mem (hBr_sub hx), Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx]
            by_cases hΩx : x ∈ Ω
            · rw [Set.indicator_of_mem hΩx, hdiff_out x hx, sub_self]
            · rw [Set.indicator_of_notMem hΩx]
        rwa [heq_set] at hdiff_Ω
      -- Change variables `x = x₀ + (1 / √h) • X`!
      set g : ℂ → ℝ := fun X => densW ((fun Y => (W (φ n)).1 Y + δ Y), (W (φ n)).2) (b (φ n)) X -
        densW (W (φ n)) (b (φ n)) X
      have hcv : ∫ x in Br,
          (GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) Utilde x -
           GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) (U (φ n)) x) =
          (1 / (2 * b (φ n))) * ∫ X in Metric.ball (0 : ℂ) R, g X := by
        let G : ℂ → ℝ := fun x =>
          GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) Utilde x -
          GeoMovingDisc.hDens (Real.sqrt 2 * κ (φ n)) (h' (ψ n)) (U (φ n)) x
        have h1 : ∫ x in Br, G x = ∫ y in Metric.ball (0 : ℂ) (R / Real.sqrt (h' (ψ n))), G (x₀ (φ n) + y) := by
          rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
              ← integral_add_left_eq_self _ (x₀ (φ n))]
          congr 1; ext y
          by_cases hy : y ∈ Metric.ball (0 : ℂ) (R / Real.sqrt (h' (ψ n)))
          · rw [Set.indicator_of_mem (by simpa [Br, Metric.mem_ball, dist_eq_norm] using hy), Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem (by simpa [Br, Metric.mem_ball, dist_eq_norm] using hy), Set.indicator_of_notMem hy]
        have hsm := Measure.integral_comp_smul (volume : Measure ℂ)
          ((Metric.ball (0 : ℂ) (R / Real.sqrt (h' (ψ n)))).indicator (fun y => G (x₀ (φ n) + y)))
          (Real.sqrt (h' (ψ n)))⁻¹
        rw [Complex.finrank_real_complex, inv_pow, inv_inv, abs_of_pos (pow_pos hsh_pos 2), smul_eq_mul] at hsm
        have hpre : ∫ X : ℂ,
            (Metric.ball (0 : ℂ) (R / Real.sqrt (h' (ψ n)))).indicator (fun y => G (x₀ (φ n) + y))
              ((Real.sqrt (h' (ψ n)))⁻¹ • X) =
            ∫ X in Metric.ball (0 : ℂ) R, (h' (ψ n) / (2 * b (φ n))) * g X := by
          rw [← integral_indicator measurableSet_ball]; congr 1; ext X
          have hmem : (Real.sqrt (h' (ψ n)))⁻¹ • X ∈ Metric.ball (0 : ℂ) (R / Real.sqrt (h' (ψ n))) ↔
              X ∈ Metric.ball (0 : ℂ) R := by
            rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right,
                norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsh_pos), div_eq_inv_mul]
            exact ⟨fun h => lt_of_mul_lt_mul_left h (inv_pos.mpr hsh_pos).le,
                   fun h => mul_lt_mul_of_pos_left h (inv_pos.mpr hsh_pos)⟩
          by_cases hX : X ∈ Metric.ball (0 : ℂ) R
          · rw [Set.indicator_of_mem (hmem.mpr hX), Set.indicator_of_mem hX,
                show (Real.sqrt (h' (ψ n)))⁻¹ • X = X / (Real.sqrt (h' (ψ n)) : ℂ) by
                  rw [Complex.real_smul]; push_cast; ring]
            exact hdens_diff X
          · rw [Set.indicator_of_notMem (mt hmem.mp hX), Set.indicator_of_notMem hX]
        rw [hpre, integral_indicator measurableSet_ball, integral_const_mul] at hsm
        rw [h1]
        have hinv_eq : h' (ψ n) / (2 * b (φ n)) = (Real.sqrt (h' (ψ n))) ^ 2 * (1 / (2 * b (φ n))) := by
          rw [Real.sq_sqrt hh_pos.le]; ring
        have hsq_pos : (Real.sqrt (h' (ψ n))) ^ 2 ≠ 0 := (pow_pos hsh_pos 2).ne'
        rw [hinv_eq] at hsm
        have := congrArg (fun t => t / (Real.sqrt (h' (ψ n))) ^ 2) hsm
        have hres : ∫ y in Metric.ball (0 : ℂ) (R / Real.sqrt (h' (ψ n))), G (x₀ (φ n) + y) =
            (1 / (2 * b (φ n))) * ∫ X in Metric.ball (0 : ℂ) R, g X := by
          field_simp [hsq_pos] at this ⊢; linarith
        exact hres
      rw [hcv] at hsub_nn
      have hpos : 0 < 1 / (2 * b (φ n)) := by positivity
      have hg_nn : 0 ≤ ∫ X in Metric.ball (0 : ℂ) R, g X := nonneg_of_mul_nonneg_right hsub_nn hpos
      have hci : ∀ V : Field, okS V → IntegrableOn (densW V (b (φ n))) (Metric.ball (0 : ℂ) R) :=
        fun V hV => by
          have hcx : ContDiff ℝ sm (covX V) :=
            (contDiff_dxc hV.1).sub ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hV.2.1)).mul hV.1)
          have hcy : ContDiff ℝ sm (covY V) :=
            (contDiff_dyc hV.1).sub ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hV.2.2)).mul hV.1)
          have hc : Continuous (densW V (b (φ n))) :=
            (continuous_const.mul (((cont_of_sm hcx).norm.pow 2).add ((cont_of_sm hcy).norm.pow 2))).add
              (((continuous_const.sub ((cont_of_sm hV.1).norm.pow 2)).pow 2).div_const 2)
          exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
            Metric.ball_subset_closedBall
      rw [show ∫ X in Metric.ball (0 : ℂ) R, g X =
        (∫ X in Metric.ball (0 : ℂ) R, densW ((fun Y => (W (φ n)).1 Y + δ Y), (W (φ n)).2) (b (φ n)) X) -
        (∫ X in Metric.ball (0 : ℂ) R, densW (W (φ n)) (b (φ n)) X) from
          integral_sub (hci _ ⟨(hhyp (ψ n)).ok.1.add hδ_cd, (hhyp (ψ n)).ok.2.1, (hhyp (ψ n)).ok.2.2⟩)
            (hci _ (hhyp (ψ n)).ok)] at hg_nn
      linarith
    -- Pass `n → ∞` using uniform convergence on `closedBall 0 R`.
    have hρ_φ : Tendsto (fun n => ρ' (ψ n)) atTop atTop := hρ_tend'.comp hψ_mono.tendsto_atTop
    have hev_R : ∀ᶠ n in atTop, R ≤ ρ' (ψ n) := hρ_φ.eventually_ge_atTop R
    have hconv_dens : ∀ (δ' : ℂ → ℂ) (hδ'_cd : ContDiff ℝ sm δ'),
        Tendsto (fun n => ∫ X in Metric.ball (0 : ℂ) R,
          densW ((fun X => (W (φ n)).1 X + δ' X), (W (φ n)).2) (b (φ n)) X)
          atTop (𝓝 (∫ X in Metric.ball (0 : ℂ) R, planarDens bstar (fun X => ustar X + δ' X) X)) :=
      fun δ' hδ'_cd => mv1_hconv_dens hl hhyp (fun n => hb (φ n)) hb_conv
        (ur := ur) (ui := ui) (ustar := ustar) (fun z => by apply Complex.ext <;> simp [ustar])
        hustar_cd hsub_ur hsub_ui hsub_a1 hsub_a2 hmk_bd hR δ' hδ'_cd
    have hL := hconv_dens (fun _ => 0) contDiff_const
    have hR' := hconv_dens δ hδ_cd
    have hLeq : (fun X => ustar X + 0) = ustar := funext fun _ => add_zero _
    have hReq : (fun X => ustar X + δ X) = w := funext fun X => by dsimp [δ]; ring
    simp only [add_zero] at hL; rw [hReq] at hR'
    exact le_of_tendsto_of_tendsto hL hR' (hev_R.mono hineq_n)
  have hnz : ¬(∀ z : ℂ, ustar z = 0) :=
    planarLocalMin_not_identically_zero (lt_of_lt_of_le hl hbstar.1) (lt_of_le_of_lt hbstar.2 hu) hlocal_min
  refine ⟨φ, bstar, ustar, hφ_mono, hbstar, hb_conv, hustar_cd, hnorm_u, hlocal_min, hgl, hnz, ?_⟩
  intro p q R hR ε hε
  obtain ⟨N1, hN1⟩ := hsub_ur p q R hR ε hε
  obtain ⟨N2, hN2⟩ := hsub_ui p q R hR ε hε
  obtain ⟨N3, hN3⟩ := hsub_a1 p q R hR ε hε
  obtain ⟨N4, hN4⟩ := hsub_a2 p q R hR ε hε
  refine ⟨max (max N1 N2) (max N3 N4), fun n hn z hz =>
    ⟨hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) z hz,
     hN2 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn) z hz,
     hN3 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) z hz,
     hN4 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) z hz⟩⟩

end GeoMV1
