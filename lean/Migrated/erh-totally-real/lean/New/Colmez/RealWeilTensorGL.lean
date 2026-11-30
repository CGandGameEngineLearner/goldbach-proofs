import New.Colmez.RealWhittakerSimilitude
import New.Colmez.AdelicWeilDatumOfPairs

/-!
# The Weil representation of `GL₂(ℝ)` on an orthogonal sum: the standard Gaussian

Yuan–Zhang, *On the averaged Colmez conjecture*, §6.2 ("Approximation by induced theta series"),
at a real place: for positive definite spaces `V₁ ⊂ V` and the standard Gaussian `φ`,
`r_V(g) φ (x, u) = ρ(g)^{(d - d₁)/2} δ(g)^{(d - d₁)/2} r_{V₁}(g) φ (x, u)` for `x ∈ V₁`.

The Weil representation of `SL₂(ℝ)` acts on the Gaussians `e^{-a q}` of every positive definite
form `q` by the same rule: `r(g) e^{-a q} = J^m e^{-a' q}` with `J`, `a'` depending on `(g, a)`
only and `m` half the dimension (`uniformOn`). Hence the same holds for `GL₂(ℝ)` and the standard
function `Φ(x, u) = e^{-2π u q(x)} 1_{u > 0}` (`exists_simRepGL_stdSim`), and for `V = V₁ ⊕ V₂`:

* **`simRepGL_stdSim_sum_restrict`**:
  `r_V(g) Φ_V ((x, 0), u) = r_{V₂}(g) Φ_{V₂} (0, u) · r_{V₁}(g) Φ_{V₁} (x, u)`.

The factor `r_{V₂}(g) Φ_{V₂} (0, u)` is the section of the Eisenstein series at `s = 0`
(`RealWhittakerSimilitude.lean`). Consumer: the approximation (6.2.1) of a pseudo-theta series
(`PseudoThetaSeries.lean`).
-/

noncomputable section

namespace ERH.Colmez

open Complex Matrix

open scoped Real

namespace RealWeilDatum

/-- `g ∈ SL₂(ℝ)` acts on the Gaussians of every positive definite form by one rule. -/
def UniformOn (g : SpecialLinearGroup (Fin 2) ℝ) : Prop :=
  ∀ (a : ℂ) (ha : 0 < a.re), ∃ (J a' : ℂ) (ha' : 0 < a'.re),
    ∀ {ι : Type} [Fintype ι] (D : RealWeilDatum ι),
      D.weilRep g (D.gvec a ha) = J ^ D.m • D.gvec a' ha'

lemma uniformOn_sl2N (b : ℝ) : UniformOn (sl2N b) := fun a ha ↦
  ⟨1, a + 2 * Real.pi * I * b, re_pos_N ha b, fun D ↦ by
    rw [weilRep_sl2N, rN_gvec, one_pow, one_smul]⟩

lemma uniformOn_sl2M (t : ℝˣ) : UniformOn (sl2M t) := fun a ha ↦
  ⟨((t : ℝ) : ℂ), ((t : ℝ) : ℂ) ^ 2 * a, re_pos_M ha t, fun D ↦ by
    rw [weilRep_sl2M, rM_gvec]⟩

lemma uniformOn_sl2W : UniformOn sl2W := fun a ha ↦
  ⟨-(2 * Real.pi * I) / a, 4 * (Real.pi : ℂ) ^ 2 / a, re_pos_W ha, fun D ↦ by
    rw [weilRep_sl2W, rW_gvec]⟩

lemma UniformOn.mul {g g' : SpecialLinearGroup (Fin 2) ℝ} (hg : UniformOn g)
    (hg' : UniformOn g') : UniformOn (g * g') := fun a ha ↦ by
  obtain ⟨J', a', ha', h'⟩ := hg' a ha
  obtain ⟨J, a'', ha'', h⟩ := hg a' ha'
  exact ⟨J * J', a'', ha'', fun D ↦ by
    rw [map_mul, mul_apply_eq_comp, h' D, map_smul, h D, smul_smul, ← mul_pow, mul_comm J' J]⟩

/-- **Every element of `SL₂(ℝ)` acts on the Gaussians of all positive definite forms by one
rule**: `r(g) e^{-a q} = J^m e^{-a' q}`, with `J` and `a'` independent of the form. -/
theorem uniformOn (g : SpecialLinearGroup (Fin 2) ℝ) : UniformOn g := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact g.2
  by_cases hc : g.1 1 0 = 0
  · have h00 : g.1 0 0 ≠ 0 := by
      intro h0
      rw [hc, h0] at hdet
      simp at hdet
    have hg : g = sl2N (g.1 0 1 * g.1 0 0) * sl2M (Units.mk0 _ h00) := by
      have h11 : g.1 1 1 = (g.1 0 0)⁻¹ := by
        rw [hc, mul_zero, sub_zero] at hdet
        exact eq_inv_of_mul_eq_one_right hdet
      refine sl2_ext ?_ ?_ ?_ ?_
      · rw [sl2_mul_apply]
        simp [sl2N, sl2M]
      · rw [sl2_mul_apply]
        simp [sl2N, sl2M, h00]
      · rw [sl2_mul_apply]
        simp [sl2N, sl2M, hc]
      · rw [sl2_mul_apply]
        simp [sl2N, sl2M, h11]
    rw [hg]
    exact (uniformOn_sl2N _).mul (uniformOn_sl2M _)
  · rw [WeilDatum.sl2_eq_bigCell g (Units.mk0 _ hc) rfl]
    exact (((uniformOn_sl2N _).mul (uniformOn_sl2M _)).mul uniformOn_sl2W).mul (uniformOn_sl2N _)

variable {ι : Type} [Fintype ι] (D : RealWeilDatum ι)

/-- The slice `e^{-2π|u| q}` of the standard function is a Gaussian. -/
lemma stdSlice_eq_gvec (u : ℝˣ) :
    D.stdSlice u = D.gvec ((((absU u : ℝˣ) : ℝ) : ℂ) * (2 * Real.pi))
      (re_pos_dil (absU_pos u) re_two_pi_pos) :=
  D.rDil_gvec (absU_pos u) _ _

lemma simScalar_eq_pow (a : ℝˣ) :
    D.simScalar a = (((|(a : ℝ)| ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ) ^ D.m := by
  unfold simScalar
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  congr 2
  ring

end RealWeilDatum

open RealWeilDatum in
/-- **The Weil representation of `GL₂(ℝ)` acts on the standard function of every positive
definite form by one rule**: `r(g) Φ (x, u) = c^m e^{-A q(x)}` if `u / det g > 0` and `0`
otherwise, with `c`, `A` depending on `(g, u)` only. -/
theorem RealWeilDatum.exists_simRepGL_stdSim (g : GL (Fin 2) ℝ) (u : ℝˣ) :
    ∃ c A : ℂ, ∀ {ι : Type} [Fintype ι] (D : RealWeilDatum ι) (x : ι → ℝ),
      (D.simRepGL g D.stdSim : (ι → ℝ) × ℝˣ → ℂ) (x, u) =
        if 0 < ((((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ)) : ℝ) then c ^ D.m * D.gauss A x
        else 0 := by
  obtain ⟨v, hv⟩ : ∃ v : ℝˣ, v = (GeneralLinearGroup.det g)⁻¹ * u := ⟨_, rfl⟩
  rw [← hv]
  by_cases hpos : 0 < (v : ℝ)
  · -- the parameter of the Gaussian after the inverse dilation
    have hα : 0 < ((((absU v : ℝˣ) : ℝ) : ℂ) * (2 * Real.pi)).re :=
      re_pos_dil (absU_pos v) re_two_pi_pos
    have hβ : 0 < (((((absU u : ℝˣ) : ℝ)⁻¹ : ℝ) : ℂ) *
        ((((absU v : ℝˣ) : ℝ) : ℂ) * (2 * Real.pi))).re :=
      re_pos_dil (inv_pos.2 (absU_pos u)) hα
    obtain ⟨J, a', ha', hJ⟩ := uniformOn (sl2ConjD (sgnU u) (gl2ToSL g)) _ hβ
    refine ⟨(((|((GeneralLinearGroup.det g : ℝˣ) : ℝ)| ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ) * J,
      (((absU u : ℝˣ) : ℝ) : ℂ) * a', fun {ι} _ D x ↦ ?_⟩
    rw [ite_eq_left hpos, simRepGL_apply]
    change (D.realScaleRep u (gl2ToSL g)
      (D.slice (D.RD (GeneralLinearGroup.det g) D.stdSim) u) : (ι → ℝ) → ℂ) x = _
    rw [slice_RD, map_smul, ← hv, slice_stdSim_of_pos D hpos, stdSlice_eq_gvec]
    have key : D.realScaleRep u (gl2ToSL g)
        (D.gvec ((((absU v : ℝˣ) : ℝ) : ℂ) * (2 * Real.pi)) hα) =
        J ^ D.m • D.gvec ((((absU u : ℝˣ) : ℝ) : ℂ) * a') (re_pos_dil (absU_pos u) ha') := by
      change D.rDil ((absU u : ℝˣ) : ℝ) (absU_pos u)
        (D.weilRep (sl2ConjD (sgnU u) (gl2ToSL g))
          (D.rDil ((absU u : ℝˣ) : ℝ)⁻¹ (inv_pos.2 (absU_pos u))
            (D.gvec ((((absU v : ℝˣ) : ℝ) : ℂ) * (2 * Real.pi)) hα))) = _
      rw [rDil_gvec, hJ D, map_smul, rDil_gvec]
    rw [key, smul_smul, simScalar_eq_pow, ← mul_pow]
    rfl
  · have hneg : (v : ℝ) < 0 := lt_of_le_of_ne (not_lt.1 hpos) v.ne_zero
    refine ⟨0, 0, fun {ι} _ D x ↦ ?_⟩
    rw [ite_eq_right hpos, simRepGL_apply]
    change (D.realScaleRep u (gl2ToSL g)
      (D.slice (D.RD (GeneralLinearGroup.det g) D.stdSim) u) : (ι → ℝ) → ℂ) x = _
    rw [slice_RD, ← hv, slice_stdSim_of_neg D hneg, smul_zero, map_zero]
    rfl

namespace RealWeilDatum

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] (D : RealWeilDatum ι) (D' : RealWeilDatum ι')

lemma sum_q (x : ι → ℝ) : (D.sum D').q (Sum.elim x 0) = D.q x := by
  unfold q
  rw [Fintype.sum_sum_type]
  simp [RealWeilDatum.sum]

/-- **The comparison of `r_V` and `r_{V₁}` on the standard function at a real place**
(Yuan–Zhang (6.2.1) at a real place): for `V = V₁ ⊕ V₂`, `g ∈ GL₂(ℝ)`, `x ∈ V₁`, `u ∈ ℝ^×`,
`r_V(g) Φ_V ((x, 0), u) = r_{V₂}(g) Φ_{V₂} (0, u) · r_{V₁}(g) Φ_{V₁} (x, u)`. -/
theorem simRepGL_stdSim_sum_restrict (g : GL (Fin 2) ℝ) (x : ι → ℝ) (u : ℝˣ) :
    ((D.sum D').simRepGL g (D.sum D').stdSim : (ι ⊕ ι' → ℝ) × ℝˣ → ℂ) (Sum.elim x 0, u) =
      (D'.simRepGL g D'.stdSim : (ι' → ℝ) × ℝˣ → ℂ) (0, u) *
        (D.simRepGL g D.stdSim : (ι → ℝ) × ℝˣ → ℂ) (x, u) := by
  obtain ⟨c, A, h⟩ := exists_simRepGL_stdSim g u
  rw [h (D.sum D'), h D', h D]
  by_cases hpos : 0 < ((((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ)) : ℝ)
  · rw [ite_eq_left hpos, ite_eq_left hpos, ite_eq_left hpos, gauss_zero]
    have hm : (D.sum D').m = D.m + D'.m := rfl
    have hg : (D.sum D').gauss A (Sum.elim x 0) = D.gauss A x := by
      unfold gauss
      rw [sum_q]
    rw [hm, hg, pow_add]
    ring
  · rw [ite_eq_right hpos, ite_eq_right hpos, zero_mul]

end RealWeilDatum

end ERH.Colmez
