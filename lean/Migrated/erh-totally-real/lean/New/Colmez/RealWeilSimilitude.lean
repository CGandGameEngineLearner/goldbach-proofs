import New.Colmez.RealWeilWeight
import New.Colmez.LocalWeilSimilitude

/-!
# The similitude parameter at a real place (positive scalars)

For a positive definite diagonal form `q` of dimension `2m` on `ℝ^ι` and `t > 0`, the Weil
representation of the form `t q` on the span of Gaussians is the conjugate of that of `q` by the
dilation `φ ↦ φ(√t ·)` (`RealWeilDatum.rDil t`, `gauss a ↦ gauss (t a)`). This file proves the
compatibility with conjugation by `d(a) = diag(1, a)`, `a > 0`:

`rDil a⁻¹ * weilRep g * rDil a = weilRep (d(a) g d(a)⁻¹)`   (`weilRep_dil_conj`),

the archimedean analogue of `WeilDatum.weilRep_scale_conj`: with `r_u = rDil u * weilRep * rDil u⁻¹`
the representation of the form `u q`, it says `r_{a⁻¹u}(g) = r_u(d(a) g d(a)⁻¹)`.

Source: Yuan–Zhang §6.1 (YZZ §2.1.3), the extension of the Weil representation to `GL₂(ℝ)` on
functions of `(x, u)`; here for `u > 0` and `det g > 0`.
-/

noncomputable section

namespace ERH.Colmez

open Complex MeasureTheory Matrix

variable {ι : Type*} [Fintype ι]

namespace RealWeilDatum

variable (D : RealWeilDatum ι)

/-- The dilation `φ ↦ φ(√t ·)`. -/
def opDil (t : ℝ) (φ : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ := fun x ↦ φ fun i ↦ Real.sqrt t * x i

lemma opDil_gauss {t : ℝ} (ht : 0 < t) (a : ℂ) : opDil t (D.gauss a) = D.gauss (t * a) := by
  funext x
  simp only [opDil, gauss, q_smul, Real.sq_sqrt ht.le]
  congr 1
  push_cast
  ring

omit [Fintype ι] in
lemma re_pos_dil {t : ℝ} (ht : 0 < t) {a : ℂ} (ha : 0 < a.re) : 0 < ((t : ℂ) * a).re := by
  rw [re_ofReal_mul]
  positivity

lemma opDil_mem {t : ℝ} (ht : 0 < t) {φ : (ι → ℝ) → ℂ} (hφ : φ ∈ D.gaussSpace) :
    opDil t φ ∈ D.gaussSpace := by
  refine Submodule.span_induction (p := fun φ _ ↦ opDil t φ ∈ D.gaussSpace) ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    rw [opDil_gauss D ht]
    exact Submodule.subset_span ⟨⟨_, re_pos_dil ht ha⟩, rfl⟩
  · exact zero_mem _
  · intro φ₁ φ₂ _ _ h1 h2
    exact add_mem h1 h2
  · intro c φ _ h
    exact Submodule.smul_mem _ c h

/-- The dilation by `√t`, `t > 0`, on the span of Gaussians. -/
def rDil (t : ℝ) (ht : 0 < t) : Module.End ℂ D.gaussSpace where
  toFun φ := ⟨opDil t φ, D.opDil_mem ht φ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rDil_gvec {t : ℝ} (ht : 0 < t) (a : ℂ) (ha : 0 < a.re) :
    D.rDil t ht (D.gvec a ha) = D.gvec (t * a) (re_pos_dil ht ha) :=
  Subtype.ext (D.opDil_gauss ht a)

lemma rDil_mul_inv {t : ℝ} (ht : 0 < t) : D.rDil t ht * D.rDil t⁻¹ (inv_pos.2 ht) = 1 :=
  D.end_ext fun a ha ↦ by
    change D.rDil t ht (D.rDil t⁻¹ (inv_pos.2 ht) (D.gvec a ha)) = D.gvec a ha
    rw [rDil_gvec, rDil_gvec]
    refine D.gvec_congr ?_
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp

lemma rDil_inv_mul {t : ℝ} (ht : 0 < t) : D.rDil t⁻¹ (inv_pos.2 ht) * D.rDil t ht = 1 :=
  D.end_ext fun a ha ↦ by
    change D.rDil t⁻¹ (inv_pos.2 ht) (D.rDil t ht (D.gvec a ha)) = D.gvec a ha
    rw [rDil_gvec, rDil_gvec]
    refine D.gvec_congr ?_
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp

/-- The conjugate of the Weil representation by a dilation, as a homomorphism. -/
def dilRep (t : ℝ) (ht : 0 < t) : SpecialLinearGroup (Fin 2) ℝ →* Module.End ℂ D.gaussSpace where
  toFun g := D.rDil t⁻¹ (inv_pos.2 ht) * D.weilRep g * D.rDil t ht
  map_one' := by rw [map_one, mul_one, rDil_inv_mul]
  map_mul' g g' := by
    rw [map_mul]
    calc D.rDil t⁻¹ (inv_pos.2 ht) * (D.weilRep g * D.weilRep g') * D.rDil t ht
        = D.rDil t⁻¹ (inv_pos.2 ht) * D.weilRep g * 1 * D.weilRep g' * D.rDil t ht := by
          rw [mul_one]
          simp only [mul_assoc]
      _ = D.rDil t⁻¹ (inv_pos.2 ht) * D.weilRep g * D.rDil t ht *
            (D.rDil t⁻¹ (inv_pos.2 ht) * D.weilRep g' * D.rDil t ht) := by
          rw [← D.rDil_mul_inv ht]
          simp only [mul_assoc]

/-- **Conjugation by `d(a)`, `a > 0`, at a real place**:
`rDil a⁻¹ * weilRep g * rDil a = weilRep (d(a) g d(a)⁻¹)`. -/
theorem weilRep_dil_conj (a : ℝˣ) (ha : 0 < (a : ℝ)) (g : SpecialLinearGroup (Fin 2) ℝ) :
    D.rDil (a : ℝ)⁻¹ (inv_pos.2 ha) * D.weilRep g * D.rDil (a : ℝ) ha =
      D.weilRep (sl2ConjD a g) := by
  have ha0 : ((a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : D.dilRep (a : ℝ) ha = D.weilRep.comp (sl2ConjD a) := by
    refine sl2_hom_ext (fun b ↦ ?_) (fun t ↦ ?_) ?_
    · rw [MonoidHom.comp_apply, sl2ConjD_sl2N, weilRep_sl2N]
      change D.rDil (a : ℝ)⁻¹ (inv_pos.2 ha) * D.weilRep (sl2N b) * D.rDil (a : ℝ) ha = _
      rw [weilRep_sl2N]
      refine D.end_ext fun c hc ↦ ?_
      change D.rDil (a : ℝ)⁻¹ (inv_pos.2 ha) (D.rN b (D.rDil (a : ℝ) ha (D.gvec c hc))) = _
      rw [rDil_gvec, rN_gvec, rDil_gvec, rN_gvec]
      refine D.gvec_congr ?_
      rw [Units.val_inv_eq_inv_val]
      push_cast
      field_simp
    · rw [MonoidHom.comp_apply, sl2ConjD_sl2M, weilRep_sl2M]
      change D.rDil (a : ℝ)⁻¹ (inv_pos.2 ha) * D.weilRep (sl2M t) * D.rDil (a : ℝ) ha = _
      rw [weilRep_sl2M]
      refine D.end_ext fun c hc ↦ ?_
      change D.rDil (a : ℝ)⁻¹ (inv_pos.2 ha) (D.rM t (D.rDil (a : ℝ) ha (D.gvec c hc))) = _
      rw [rDil_gvec, rM_gvec, map_smul, rDil_gvec, rM_gvec]
      refine D.smul_gvec_congr rfl ?_
      push_cast
      field_simp
    · rw [MonoidHom.comp_apply, sl2ConjD_sl2W, map_mul, weilRep_sl2M, weilRep_sl2W]
      change D.rDil (a : ℝ)⁻¹ (inv_pos.2 ha) * D.weilRep sl2W * D.rDil (a : ℝ) ha = _
      rw [weilRep_sl2W]
      refine D.end_ext fun c hc ↦ ?_
      have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
      change D.rDil (a : ℝ)⁻¹ (inv_pos.2 ha) (D.rW (D.rDil (a : ℝ) ha (D.gvec c hc))) =
        D.rM a⁻¹ (D.rW (D.gvec c hc))
      rw [rDil_gvec, rW_gvec, map_smul, rDil_gvec, rW_gvec, map_smul, rM_gvec, smul_smul]
      refine D.smul_gvec_congr ?_ ?_
      · rw [← mul_pow]
        congr 1
        rw [Units.val_inv_eq_inv_val]
        push_cast
        field_simp
      · rw [Units.val_inv_eq_inv_val]
        push_cast
        field_simp
  have h2 := congrArg (fun f : SpecialLinearGroup (Fin 2) ℝ →* Module.End ℂ D.gaussSpace ↦ f g) h
  exact h2

end RealWeilDatum

end ERH.Colmez
