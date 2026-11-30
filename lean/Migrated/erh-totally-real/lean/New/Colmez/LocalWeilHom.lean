import New.Colmez.LocalWeilUnramified
import New.Colmez.SL2Presentation

/-!
# The Weil representation of `SL₂(K_w)` on the Schwartz–Bruhat space

For a Weil datum `D` on `K_w^n` (a diagonal quadratic form of even dimension with its quadratic
character; `ERH.Colmez.WeilDatum`, e.g. `WeilDatum.ofPair` for a binary form over `K`):

* `WeilDatum.weilRep D : SL₂(K_w) →* Module.End ℂ (schwartzSpace K w n)` is the homomorphism with
  `weilRep (n(b)) φ = ψ_w(b q) φ`, `weilRep (m(a)) φ = χ(a) |a|ᵐ φ(a ·)`, `weilRep w φ = κ ℱφ(2 s ·)`
  (`weilRep_sl2N`, `weilRep_sl2M`, `weilRep_sl2W`); it exists because the operators satisfy the
  defining relations of `SL₂` (`WeilDatum.sl2Relations`, `ERH.Colmez.exists_sl2_hom`);
* `IsUnramified.weilRep_stdSchwartz`: for an unramified datum the characteristic function of
  `O_w^n` is fixed by every element of `SL₂(K_w)` with entries in `O_w`.

Source: the Weil representation `r` of Yuan–Zhang §6.1 (YZZ §2.1.3) at a finite place,
restricted to `SL₂(F_v)`; the invariance of the standard function under the maximal compact
subgroup is what makes the restricted product over the places meaningful.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField Matrix

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

/-- The operators of a Weil datum satisfy the defining relations of `SL₂(K_w)`. -/
theorem sl2Relations : SL2Relations D.rN D.rM D.rW where
  N_zero := D.rN_zero
  N_add := D.rN_add
  M_one := D.rM_one
  M_mul := D.rM_mul
  M_N := D.rM_rN
  W_M := D.rW_rM
  W_W := D.rW_rW
  W_N_W := D.rW_rN_rW

/-- **The Weil representation of `SL₂(K_w)`** on the Schwartz–Bruhat space of `K_w^n`. -/
def weilRep : SpecialLinearGroup (Fin 2) (LocField w) →* Module.End ℂ (schwartzSpace K w n) :=
  (exists_sl2_hom D.sl2Relations).choose

lemma weilRep_sl2N (b : LocField w) : D.weilRep (sl2N b) = D.rN b :=
  (exists_sl2_hom D.sl2Relations).choose_spec.1 b

lemma weilRep_sl2M (a : (LocField w)ˣ) : D.weilRep (sl2M a) = D.rM a :=
  (exists_sl2_hom D.sl2Relations).choose_spec.2.1 a

lemma weilRep_sl2W : D.weilRep sl2W = D.rW :=
  (exists_sl2_hom D.sl2Relations).choose_spec.2.2

variable {D}

/-- The standard function as an element of the Schwartz–Bruhat space. -/
def stdVec (K : Type*) [Field K] [NumberField K] (w : FinPlace K) (n : Type*) [Fintype n] :
    schwartzSpace K w n := ⟨stdSchwartz K w n, stdSchwartz_mem K w n⟩

lemma IsUnramified.rN_stdVec (h : D.IsUnramified) {b : LocField w} (hb : b ∈ LocInt w) :
    D.rN b (stdVec K w n) = stdVec K w n :=
  Subtype.ext (h.opN_stdSchwartz hb)

lemma IsUnramified.rM_stdVec (h : D.IsUnramified) {a : (LocField w)ˣ}
    (ha : Valued.v (a : LocField w) = 1) : D.rM a (stdVec K w n) = stdVec K w n :=
  Subtype.ext (h.opM_stdSchwartz ha)

lemma IsUnramified.rW_stdVec (h : D.IsUnramified) : D.rW (stdVec K w n) = stdVec K w n :=
  Subtype.ext h.opW_stdSchwartz

/-- The big-cell decomposition of an element of `SL₂` with invertible lower left entry. -/
lemma sl2_eq_bigCell {F : Type*} [Field F] (g : SpecialLinearGroup (Fin 2) F) (c : Fˣ)
    (hc : (c : F) = g.1 1 0) :
    g = sl2N (g.1 0 0 * ((c⁻¹ : Fˣ) : F)) * sl2M (-c⁻¹) * sl2W *
      sl2N (g.1 1 1 * ((c⁻¹ : Fˣ) : F)) := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact g.2
  have hc0 : (c : F) ≠ 0 := c.ne_zero
  have e := sl2_nmwn_coe (g.1 0 0 * ((c⁻¹ : Fˣ) : F)) (-c⁻¹) (g.1 1 1 * ((c⁻¹ : Fˣ) : F))
  have h00 : (sl2N (g.1 0 0 * ((c⁻¹ : Fˣ) : F)) * sl2M (-c⁻¹) * sl2W *
      sl2N (g.1 1 1 * ((c⁻¹ : Fˣ) : F))).1 0 0 =
      -(g.1 0 0 * ((c⁻¹ : Fˣ) : F) * (((-c⁻¹ : Fˣ) : Fˣ) : F)⁻¹) := congrFun (congrFun e 0) 0
  have h01 : (sl2N (g.1 0 0 * ((c⁻¹ : Fˣ) : F)) * sl2M (-c⁻¹) * sl2W *
      sl2N (g.1 1 1 * ((c⁻¹ : Fˣ) : F))).1 0 1 =
      (((-c⁻¹ : Fˣ) : Fˣ) : F) - g.1 0 0 * ((c⁻¹ : Fˣ) : F) * (((-c⁻¹ : Fˣ) : Fˣ) : F)⁻¹ *
        (g.1 1 1 * ((c⁻¹ : Fˣ) : F)) := congrFun (congrFun e 0) 1
  have h10 : (sl2N (g.1 0 0 * ((c⁻¹ : Fˣ) : F)) * sl2M (-c⁻¹) * sl2W *
      sl2N (g.1 1 1 * ((c⁻¹ : Fˣ) : F))).1 1 0 = -(((-c⁻¹ : Fˣ) : Fˣ) : F)⁻¹ :=
    congrFun (congrFun e 1) 0
  have h11 : (sl2N (g.1 0 0 * ((c⁻¹ : Fˣ) : F)) * sl2M (-c⁻¹) * sl2W *
      sl2N (g.1 1 1 * ((c⁻¹ : Fˣ) : F))).1 1 1 =
      -((((-c⁻¹ : Fˣ) : Fˣ) : F)⁻¹ * (g.1 1 1 * ((c⁻¹ : Fˣ) : F))) := congrFun (congrFun e 1) 1
  have key : g.1 0 1 = (g.1 0 0 * g.1 1 1 - 1) * (c : F)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hc0, hc]
    linear_combination -hdet
  refine sl2_ext ?_ ?_ ?_ ?_
  · rw [h00]
    simp only [Units.val_neg, Units.val_inv_eq_inv_val, inv_neg, inv_inv]
    field_simp
  · rw [h01, key]
    simp only [Units.val_neg, Units.val_inv_eq_inv_val, inv_neg, inv_inv]
    field_simp
    ring
  · rw [h10]
    simp only [Units.val_neg, Units.val_inv_eq_inv_val, inv_neg, inv_inv, neg_neg]
    exact hc.symm
  · rw [h11]
    simp only [Units.val_neg, Units.val_inv_eq_inv_val, inv_neg, inv_inv]
    field_simp

/-- Case of an invertible lower left entry. -/
lemma IsUnramified.weilRep_stdVec_of_unit (h : D.IsUnramified)
    (g : SpecialLinearGroup (Fin 2) (LocField w)) (hg : ∀ i j, g i j ∈ LocInt w)
    (hc : Valued.v (g 1 0) = 1) : D.weilRep g (stdVec K w n) = stdVec K w n := by
  have hc0 : g 1 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact zero_ne_one hc
  let c : (LocField w)ˣ := Units.mk0 (g 1 0) hc0
  have hcinv : ((c⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w := by
    change Valued.v (((c⁻¹ : (LocField w)ˣ) : LocField w)) ≤ 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, Units.val_mk0, hc, inv_one]
  have hcv : Valued.v (((-c⁻¹ : (LocField w)ˣ) : (LocField w)ˣ) : LocField w) = 1 := by
    rw [Units.val_neg, Valuation.map_neg, Units.val_inv_eq_inv_val, map_inv₀, Units.val_mk0, hc,
      inv_one]
  rw [sl2_eq_bigCell g c rfl, map_mul, map_mul, map_mul, weilRep_sl2N, weilRep_sl2M, weilRep_sl2W,
    weilRep_sl2N]
  change D.rN _ (D.rM _ (D.rW (D.rN _ (stdVec K w n)))) = _
  rw [h.rN_stdVec (mul_mem (hg 1 1) hcinv), h.rW_stdVec, h.rM_stdVec hcv,
    h.rN_stdVec (mul_mem (hg 0 0) hcinv)]

/-- **The unramified vector is fixed by `SL₂(O_w)`.** -/
theorem IsUnramified.weilRep_stdVec (h : D.IsUnramified)
    (g : SpecialLinearGroup (Fin 2) (LocField w)) (hg : ∀ i j, g i j ∈ LocInt w) :
    D.weilRep g (stdVec K w n) = stdVec K w n := by
  by_cases hc : Valued.v (g 1 0) = 1
  · exact h.weilRep_stdVec_of_unit g hg hc
  · -- then `g 0 0` is a unit, and `w g` has an invertible lower left entry
    have hc' : Valued.v (g 1 0) < 1 := lt_of_le_of_ne (hg 1 0) hc
    have hdet : g 0 0 * g 1 1 = 1 + g 0 1 * g 1 0 := by
      have := g.det_coe
      rw [det_fin_two] at this
      linear_combination this
    have hbc : Valued.v (g 0 1 * g 1 0) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hg 0 1)) hc'
    have had : Valued.v (g 0 0) * Valued.v (g 1 1) = 1 := by
      rw [← map_mul, hdet]
      exact Valued.v.map_one_add_of_lt hbc
    have ha : Valued.v (g 0 0) = 1 := by
      refine le_antisymm (hg 0 0) ?_
      rw [← had]
      exact mul_le_of_le_one_right' (hg 1 1)
    have hmul : (sl2W * g).1 = !![g.1 1 0, g.1 1 1; -g.1 0 0, -g.1 0 1] := by
      change (sl2W : SpecialLinearGroup (Fin 2) (LocField w)).1 * g.1 = _
      rw [sl2W_val]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hentry : ∀ i j, (sl2W * g).1 i j ∈ LocInt w := by
      intro i j
      rw [hmul]
      fin_cases i <;> fin_cases j <;> simp <;>
        first
          | exact hg 1 0
          | exact hg 1 1
          | exact hg 0 0
          | exact hg 0 1
    have hlow : Valued.v ((sl2W * g).1 1 0) = 1 := by
      have h10 : (sl2W * g).1 1 0 = -g.1 0 0 := congrFun (congrFun hmul 1) 0
      rw [h10, Valuation.map_neg]
      exact ha
    have h1 := h.weilRep_stdVec_of_unit (sl2W * g) hentry hlow
    rw [map_mul, weilRep_sl2W] at h1
    -- `rW ψ = φ₀` for `ψ = weilRep g φ₀`; apply `rW` and `rM (-1)`
    have h2 : D.rW (D.weilRep g (stdVec K w n)) = stdVec K w n := h1
    have h3 : D.rM (-1) (D.weilRep g (stdVec K w n)) = stdVec K w n := by
      have h4 := congrArg (D.rW) h2
      rw [h.rW_stdVec] at h4
      have h5 : D.rW (D.rW (D.weilRep g (stdVec K w n))) =
          D.rM (-1) (D.weilRep g (stdVec K w n)) := by
        rw [← D.rW_rW]
        rfl
      rw [← h5]
      exact h4
    have hneg : Valued.v (((-1 : (LocField w)ˣ) : (LocField w)ˣ) : LocField w) = 1 := by simp
    have h6 := congrArg (D.rM (-1)) h3
    rw [h.rM_stdVec hneg] at h6
    have h7 : D.rM (-1) (D.rM (-1) (D.weilRep g (stdVec K w n))) =
        D.weilRep g (stdVec K w n) := by
      have h8 : D.rM (-1) * D.rM (-1) = 1 := by
        rw [← D.rM_mul, neg_one_mul, neg_neg, D.rM_one]
      change (D.rM (-1) * D.rM (-1)) (D.weilRep g (stdVec K w n)) = _
      rw [h8]
      rfl
    rw [← h7]
    exact h6

end WeilDatum

end ERH.Colmez
