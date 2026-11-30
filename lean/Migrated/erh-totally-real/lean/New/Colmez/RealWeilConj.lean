import New.Colmez.RealWeilSimilitude

/-!
# Complex conjugation and the Weil representation at a real place

For a positive definite diagonal form of dimension `2m` on `ℝ^ι`, complex conjugation `C` of
functions preserves the span of Gaussians (`conj (gauss a) = gauss (conj a)`), and

`C (weilRep g (C φ)) = weilRep (d(-1) g d(-1)⁻¹) φ`   (`cvec_weilRep_cvec`).

The left side is the Weil representation for the conjugate character `ψ̄_∞(t) = e^{2πi t}`, i.e.
for the negative definite form `-q` and `ψ_∞`. So the representation `r_u` of the form `u q` for
`u < 0` is `r_{|u|}` twisted by `d(-1)`: together with `weilRep_dil_conj` this is the
compatibility `r_{a⁻¹u}(g) = r_u(d(a) g d(a)⁻¹)` for `a < 0` needed for Waldspurger's extension
to `GL₂(ℝ)` (Yuan–Zhang §6.1; the archimedean Schwartz function `e^{-2πu q(x)} 1_{u>0}`).
-/

noncomputable section

namespace ERH.Colmez

open Complex MeasureTheory Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

namespace RealWeilDatum

variable (D : RealWeilDatum ι)

lemma conj_gauss (a : ℂ) (x : ι → ℝ) : conj (D.gauss a x) = D.gauss (conj a) x := by
  simp only [gauss]
  rw [← Complex.exp_conj]
  congr 1
  simp

lemma conj_mem {φ : (ι → ℝ) → ℂ} (hφ : φ ∈ D.gaussSpace) :
    (fun x ↦ conj (φ x)) ∈ D.gaussSpace := by
  refine Submodule.span_induction (p := fun φ _ ↦ (fun x ↦ conj (φ x)) ∈ D.gaussSpace)
    ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    have h1 : (fun x ↦ conj (D.gauss a x)) = D.gauss (conj a) := funext fun x ↦ D.conj_gauss a x
    rw [h1]
    exact Submodule.subset_span ⟨⟨conj a, by simpa using ha⟩, rfl⟩
  · have h0 : (fun x : ι → ℝ ↦ conj ((0 : (ι → ℝ) → ℂ) x)) = 0 := by
      funext x
      simp
    rw [h0]
    exact zero_mem _
  · intro φ₁ φ₂ _ _ h1 h2
    have h3 : (fun x ↦ conj ((φ₁ + φ₂) x)) = (fun x ↦ conj (φ₁ x)) + fun x ↦ conj (φ₂ x) := by
      funext x
      simp
    rw [h3]
    exact add_mem h1 h2
  · intro c φ _ h1
    have h3 : (fun x ↦ conj ((c • φ) x)) = conj c • fun x ↦ conj (φ x) := by
      funext x
      simp
    rw [h3]
    exact Submodule.smul_mem _ _ h1

/-- Complex conjugation on the span of Gaussians. -/
def cvec (φ : D.gaussSpace) : D.gaussSpace :=
  ⟨fun x ↦ conj ((φ : (ι → ℝ) → ℂ) x), D.conj_mem φ.2⟩

lemma cvec_add (φ φ' : D.gaussSpace) : D.cvec (φ + φ') = D.cvec φ + D.cvec φ' :=
  Subtype.ext (funext fun x ↦ by
    change conj ((φ : (ι → ℝ) → ℂ) x + (φ' : (ι → ℝ) → ℂ) x) = _
    rw [map_add]
    rfl)

lemma cvec_smul (c : ℂ) (φ : D.gaussSpace) : D.cvec (c • φ) = conj c • D.cvec φ :=
  Subtype.ext (funext fun x ↦ by
    change conj (c * (φ : (ι → ℝ) → ℂ) x) = _
    rw [map_mul]
    rfl)

lemma cvec_cvec (φ : D.gaussSpace) : D.cvec (D.cvec φ) = φ :=
  Subtype.ext (funext fun x ↦ by
    change conj (conj ((φ : (ι → ℝ) → ℂ) x)) = _
    rw [Complex.conj_conj])

lemma cvec_gvec (a : ℂ) (ha : 0 < a.re) :
    D.cvec (D.gvec a ha) = D.gvec (conj a) (by simpa using ha) :=
  Subtype.ext (funext fun x ↦ D.conj_gauss a x)

/-- The Weil representation conjugated by complex conjugation, as a homomorphism. -/
def conjRep : SpecialLinearGroup (Fin 2) ℝ →* Module.End ℂ D.gaussSpace where
  toFun g :=
    { toFun := fun φ ↦ D.cvec (D.weilRep g (D.cvec φ))
      map_add' := fun φ φ' ↦ by rw [cvec_add, map_add, cvec_add]
      map_smul' := fun c φ ↦ by
        rw [cvec_smul, map_smul, cvec_smul, Complex.conj_conj]
        rfl }
  map_one' := by
    refine LinearMap.ext fun φ ↦ ?_
    change D.cvec (D.weilRep 1 (D.cvec φ)) = φ
    rw [map_one]
    exact D.cvec_cvec φ
  map_mul' g g' := by
    refine LinearMap.ext fun φ ↦ ?_
    change D.cvec (D.weilRep (g * g') (D.cvec φ)) =
      D.cvec (D.weilRep g (D.cvec (D.cvec (D.weilRep g' (D.cvec φ)))))
    rw [cvec_cvec, map_mul]
    rfl

/-- **Complex conjugation twists the Weil representation by `d(-1)`.** -/
theorem cvec_weilRep_cvec (g : SpecialLinearGroup (Fin 2) ℝ) (φ : D.gaussSpace) :
    D.cvec (D.weilRep g (D.cvec φ)) = D.weilRep (sl2ConjD (-1) g) φ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : D.conjRep = D.weilRep.comp (sl2ConjD (-1)) := by
    refine sl2_hom_ext (fun b ↦ ?_) (fun t ↦ ?_) ?_
    · rw [MonoidHom.comp_apply, sl2ConjD_sl2N, weilRep_sl2N]
      refine D.end_ext fun a ha ↦ ?_
      change D.cvec (D.weilRep (sl2N b) (D.cvec (D.gvec a ha))) = _
      rw [weilRep_sl2N, cvec_gvec, rN_gvec, cvec_gvec, rN_gvec]
      refine D.gvec_congr ?_
      simp only [map_add, map_mul, Complex.conj_conj, conj_ofReal, conj_I, map_ofNat,
        Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one]
      push_cast
      ring
    · rw [MonoidHom.comp_apply, sl2ConjD_sl2M, weilRep_sl2M]
      refine D.end_ext fun a ha ↦ ?_
      change D.cvec (D.weilRep (sl2M t) (D.cvec (D.gvec a ha))) = _
      rw [weilRep_sl2M, cvec_gvec, rM_gvec, cvec_smul, cvec_gvec, rM_gvec]
      refine D.smul_gvec_congr ?_ ?_
      · simp only [map_pow, conj_ofReal]
      · simp only [map_mul, map_pow, conj_ofReal, Complex.conj_conj]
    · rw [MonoidHom.comp_apply, sl2ConjD_sl2W, map_mul, weilRep_sl2M, weilRep_sl2W]
      refine D.end_ext fun a ha ↦ ?_
      have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
      change D.cvec (D.weilRep sl2W (D.cvec (D.gvec a ha))) = D.rM (-1)⁻¹ (D.rW (D.gvec a ha))
      rw [weilRep_sl2W, cvec_gvec, rW_gvec, cvec_smul, cvec_gvec, rW_gvec, map_smul, rM_gvec,
        smul_smul]
      refine D.smul_gvec_congr ?_ ?_
      · rw [← mul_pow]
        simp only [map_pow, map_div₀, map_neg, map_mul, Complex.conj_conj, conj_ofReal, conj_I,
          map_ofNat, Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one]
        congr 1
        push_cast
        field_simp
      · simp only [map_div₀, map_mul, map_pow, Complex.conj_conj, conj_ofReal, map_ofNat,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one]
        push_cast
        field_simp
  have h2 := congrArg (fun f : SpecialLinearGroup (Fin 2) ℝ →* Module.End ℂ D.gaussSpace ↦ f g φ) h
  exact h2

end RealWeilDatum

end ERH.Colmez
