import New.Colmez.LocalIntertwiningGL
import New.Colmez.LocalWeilTensor
import New.Colmez.StandardInvariance

/-!
# The Weil representation of `GL₂(K_w)` on an orthogonal sum, with the similitude variable

Yuan–Zhang, *On the averaged Colmez conjecture*, §6.2 ("Approximation by induced theta series"):
for quadratic spaces `V₁ ⊂ V` over a totally real field and a finite place `w` where the Schwartz
function is standard, `r_V(g) φ_w (x, u) = δ_w(g)^{(d - d₁)/2} r_{V₁}(g) φ_w (x, u)` for
`g ∈ GL₂(F_w)`, `x ∈ V₁(F_w)`, `u ∈ F_w^×` — the local source of the identity (6.2.1).

This file proves it on `GL₂(K_w)` with the variable `u`, for `V = V₁ ⊕ V₂` given by Weil data `D`
(on `K_w^n`), `D'` (on `K_w^{n'}`, unramified), in the form with the sign that the printed identity
omits (the quadratic character of `V₂`; see `LocalWeilTensor.lean`):

* `simRepGL_tsim`: `r_V(g)(Φ ⊗ Φ') = r_{V₁}(g) Φ ⊗ r_{V₂}(g) Φ'` on functions of `(x, u)`;
* `unramSign`: the sign `ε_{V₂}(g) = r_{V₂}(g) φ⁰ (0, det g) / δ_w(g)^{m₂}`; it is `±1`
  (`IsUnramified.unramSign_eq`), `1` at `g = 1` and right `GL₂(O_w)`-invariant
  (`IsUnramified.unramSign_mul_integral`);
* `IsUnramified.simRepGL_stdSim_zero`: `r_{V₂}(g) φ⁰ (0, u) = ε_{V₂}(g) δ_w(g)^{m₂}` if
  `u / det g` is a unit, and `0` otherwise;
* **`simRepGL_tsim_stdSim_restrict`**: for `x ∈ V₁`,
  `r_V(g)(Φ ⊗ φ⁰)((x, 0), u) = [u / det g a unit] · ε_{V₂}(g) δ_w(g)^{m₂} · r_{V₁}(g) Φ (x, u)`.

Consumer: the approximation (6.2.1) of a pseudo-theta series by its outer and inner theta series
(`PseudoThetaSeries.lean`), which is the hypothesis of `ERH.Colmez.keyLemma_of_approximation`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory Matrix Complex

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n n' : Type*} [Fintype n]
  [Fintype n']

/-- Two Weil data with the same coefficients, dual generator, character and half-dimension are
equal. -/
lemma eq_of_fields {D₁ D₂ : WeilDatum K w n} (hs : D₁.s = D₂.s) (hgen : D₁.d = D₂.d)
    (hχ : D₁.χ = D₂.χ) (hm : D₁.m = D₂.m) : D₁ = D₂ := by
  cases D₁
  cases D₂
  simp only at hs hgen hχ hm
  subst hs hgen hχ hm
  rfl

variable (D : WeilDatum K w n) (D' : WeilDatum K w n') (h : D'.d = D.d)

/-- Scaling the form commutes with the orthogonal sum. -/
lemma scale_sum (u : (LocField w)ˣ) :
    (D.sum D' h).scale u = (D.scale u).sum (D'.scale u) h := by
  refine eq_of_fields ?_ rfl rfl rfl
  funext i
  cases i <;> rfl

/-- The tensor product of a function of `(x, u)` on `V₁` and one on `V₂`:
`(Φ ⊗ Φ')((x, x'), u) = Φ(x, u) Φ'(x', u)`. -/
def tsim (Φ : simSpace K w n) (Φ' : simSpace K w n') : simSpace K w (n ⊕ n') :=
  ⟨fun p ↦ (Φ : (n → LocField w) × (LocField w)ˣ → ℂ) (fun i ↦ p.1 (Sum.inl i), p.2) *
      (Φ' : (n' → LocField w) × (LocField w)ˣ → ℂ) (fun j ↦ p.1 (Sum.inr j), p.2),
    fun u ↦ tensorFn_mem (Φ.2 u) (Φ'.2 u)⟩

lemma simSlice_tsim (Φ : simSpace K w n) (Φ' : simSpace K w n') (u : (LocField w)ˣ) :
    simSlice (tsim Φ Φ') u = tvec (simSlice Φ u) (simSlice Φ' u) := rfl

lemma tsim_apply (Φ : simSpace K w n) (Φ' : simSpace K w n') (x : n → LocField w)
    (x' : n' → LocField w) (u : (LocField w)ˣ) :
    (tsim Φ Φ' : (n ⊕ n' → LocField w) × (LocField w)ˣ → ℂ) (Sum.elim x x', u) =
      (Φ : (n → LocField w) × (LocField w)ˣ → ℂ) (x, u) *
        (Φ' : (n' → LocField w) × (LocField w)ˣ → ℂ) (x', u) := rfl

/-- `SL₂(K_w)` acts on a tensor product factor by factor. -/
theorem RS_tsim (g : SpecialLinearGroup (Fin 2) (LocField w)) (Φ : simSpace K w n)
    (Φ' : simSpace K w n') :
    (D.sum D' h).RS g (tsim Φ Φ') = tsim (D.RS g Φ) (D'.RS g Φ') := by
  refine simSlice_ext fun u ↦ ?_
  have key := (D.scale u).weilRep_tensor (D'.scale u) h g (simSlice Φ u) (simSlice Φ' u)
  rw [slice_RS, simSlice_tsim, scale_sum]
  exact key

lemma sum_simScalar (a : (LocField w)ˣ) :
    (D.sum D' h).simScalar a = D.simScalar a * D'.simScalar a := by
  unfold simScalar
  have hm : (D.sum D' h).m = D.m + D'.m := rfl
  rw [hm, ← Complex.ofReal_mul, ← Real.rpow_add (haarMod_pos K w a)]
  congr 2
  push_cast
  ring

/-- `d(a)` acts on a tensor product factor by factor. -/
theorem RD_tsim (a : (LocField w)ˣ) (Φ : simSpace K w n) (Φ' : simSpace K w n') :
    (D.sum D' h).RD a (tsim Φ Φ') = tsim (D.RD a Φ) (D'.RD a Φ') := by
  refine Subtype.ext (funext fun p ↦ ?_)
  change (D.sum D' h).simScalar a *
      ((Φ : (n → LocField w) × (LocField w)ˣ → ℂ) (fun i ↦ p.1 (Sum.inl i), a⁻¹ * p.2) *
        (Φ' : (n' → LocField w) × (LocField w)ˣ → ℂ) (fun j ↦ p.1 (Sum.inr j), a⁻¹ * p.2)) =
    D.simScalar a *
        (Φ : (n → LocField w) × (LocField w)ˣ → ℂ) (fun i ↦ p.1 (Sum.inl i), a⁻¹ * p.2) *
      (D'.simScalar a *
        (Φ' : (n' → LocField w) × (LocField w)ˣ → ℂ) (fun j ↦ p.1 (Sum.inr j), a⁻¹ * p.2))
  rw [sum_simScalar]
  ring

/-- **The Weil representation of `GL₂(K_w)` on an orthogonal sum acts on a tensor product
factor by factor**: `r_V(g)(Φ ⊗ Φ') = r_{V₁}(g) Φ ⊗ r_{V₂}(g) Φ'`. -/
theorem simRepGL_tsim (g : GL (Fin 2) (LocField w)) (Φ : simSpace K w n)
    (Φ' : simSpace K w n') :
    (D.sum D' h).simRepGL g (tsim Φ Φ') = tsim (D.simRepGL g Φ) (D'.simRepGL g Φ') := by
  rw [simRepGL_apply, simRepGL_apply, simRepGL_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp, RD_tsim, RS_tsim]

omit [Fintype n] [Fintype n'] in
/-- `δ_w` is positive on `GL₂(K_w)`. -/
lemma nonarchDelta_gl_pos (g : GL (Fin 2) (LocField w)) : 0 < nonarchDelta g.1 := by
  rw [nonarchDelta_gl2]
  exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (norm_pos_iff.2 (Units.ne_zero _))))
    (nonarchDelta_sl2_pos _)

omit [Fintype n] [Fintype n'] in
/-- `δ_w(n(b) m(t) κ) = |t|` for `κ ∈ SL₂(O_w)`. -/
lemma nonarchDelta_sl2N_sl2M_mul (b : LocField w) (t : (LocField w)ˣ)
    (κ : SpecialLinearGroup (Fin 2) (LocField w)) (hκ : ∀ i j, κ i j ∈ LocInt w) :
    nonarchDelta (sl2N b * sl2M t * κ).1 = haarMod K w t := by
  have e1 : nonarchDelta (sl2N b * sl2M t * κ).1 = nonarchDelta (sl2N b * sl2M t).1 :=
    nonarchDelta_mul_of_integral _ κ.1
      (fun i j ↦ (mem_LocInt_iff_norm_le_one K).1 (hκ i j)) (by rw [κ.det_coe, norm_one])
  have e2 := nonarchDelta_upperTriangular_mul (1 : LocField w) b 1 one_ne_zero
    (upperTriangularK (t : LocField w) 0 (t : LocField w)⁻¹)
  rw [norm_one, div_one, Real.sqrt_one, one_mul] at e2
  have e3 := nonarchDelta_upperTriangular (t : LocField w) 0 (t : LocField w)⁻¹
    (inv_ne_zero t.ne_zero)
  have e4 : √(‖(t : LocField w)‖ / ‖(t : LocField w)⁻¹‖) = ‖(t : LocField w)‖ := by
    rw [norm_inv, div_inv_eq_mul, ← sq, Real.sqrt_sq (norm_nonneg _)]
  rw [e4] at e3
  have e6 : (sl2N b * sl2M t).1 =
      upperTriangularK (1 : LocField w) b 1 *
        upperTriangularK (t : LocField w) 0 (t : LocField w)⁻¹ := by
    change (sl2N b).1 * (sl2M t).1 = _
    rw [sl2M_val]
    rfl
  rw [e1, haarMod_eq_norm, e6]
  exact e2.trans e3

/-- The sign `ε(g) = r(g) φ⁰ (0, det g) / δ_w(g)^m` of a Weil datum at `g ∈ GL₂(K_w)`: for an
unramified datum it is the value of the quadratic character at the diagonal entry of the Iwasawa
decomposition. -/
def unramSign (g : GL (Fin 2) (LocField w)) : ℂ :=
  (D.simRepGL g (stdSim K w n) : (n → LocField w) × (LocField w)ˣ → ℂ)
      (0, GeneralLinearGroup.det g) / ((nonarchDelta g.1 : ℝ) : ℂ) ^ D.m

variable {D}

/-- For an unramified datum there is a sign `ε = ±1` with
`r(g) φ⁰ (0, u) = ε δ_w(g)^m` if `u / det g` is a unit and `0` otherwise. -/
theorem IsUnramified.exists_sign (hD : D.IsUnramified) (g : GL (Fin 2) (LocField w)) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ u : (LocField w)ˣ,
      (D.simRepGL g (stdSim K w n) : (n → LocField w) × (LocField w)ˣ → ℂ) (0, u) =
        if Valued.v ((((GeneralLinearGroup.det g)⁻¹ * u : (LocField w)ˣ)) : LocField w) = 1
        then ε * ((nonarchDelta g.1 : ℝ) : ℂ) ^ D.m else 0 := by
  obtain ⟨a, ha⟩ : ∃ a : (LocField w)ˣ, a = GeneralLinearGroup.det g := ⟨_, rfl⟩
  obtain ⟨b₀, t, κ, hκ, hh'⟩ := exists_sl2_iwasawa (sl2ConjD a⁻¹ (gl2ToSL g))
  have hna : 0 < ‖(a : LocField w)‖ := norm_pos_iff.2 a.ne_zero
  have hδ : nonarchDelta g.1 = (√‖(a : LocField w)‖)⁻¹ * haarMod K w t := by
    rw [nonarchDelta_gl2, ← ha, hh', nonarchDelta_sl2N_sl2M_mul b₀ t κ hκ]
  refine ⟨D.chiC t, ?_, fun u ↦ ?_⟩
  · unfold chiC
    rcases Int.units_eq_one_or (D.χ t) with h1 | h1 <;> rw [h1] <;> simp
  rw [simRepGL_apply_zero, ← ha, D.scale_weilRep_eq u a, hh']
  by_cases hu : Valued.v (((a⁻¹ * u : (LocField w)ˣ)) : LocField w) = 1
  · rw [ite_eq_left hu, simSlice_stdSim_of_unit hu, (hD.scale hu).weilRep_stdVec_zero b₀ t κ hκ, hδ]
    change D.simScalar a * (D.chiC t * modC t ^ D.m) = _
    have hs : D.simScalar a = (((√‖(a : LocField w)‖)⁻¹ : ℝ) : ℂ) ^ D.m := by
      unfold simScalar
      rw [haarMod_eq_norm, ← Complex.ofReal_pow]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hna.le, ← Real.rpow_natCast, ← Real.rpow_mul hna.le]
      congr 1
      ring
    rw [hs]
    unfold modC
    push_cast
    ring
  · rw [ite_eq_right hu, simSlice_stdSim_of_not_unit hu]
    simp

/-- The sign of an unramified datum is `±1`, and it is the sign of `IsUnramified.exists_sign`. -/
theorem IsUnramified.simRepGL_stdSim_zero (hD : D.IsUnramified) (g : GL (Fin 2) (LocField w))
    (u : (LocField w)ˣ) :
    (D.simRepGL g (stdSim K w n) : (n → LocField w) × (LocField w)ˣ → ℂ) (0, u) =
      if Valued.v ((((GeneralLinearGroup.det g)⁻¹ * u : (LocField w)ˣ)) : LocField w) = 1
      then D.unramSign g * ((nonarchDelta g.1 : ℝ) : ℂ) ^ D.m else 0 := by
  obtain ⟨ε, -, hε⟩ := hD.exists_sign g
  have hδ : ((nonarchDelta g.1 : ℝ) : ℂ) ^ D.m ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (nonarchDelta_gl_pos g).ne')
  have hsign : D.unramSign g = ε := by
    unfold unramSign
    rw [hε, ite_eq_left (by simp), mul_div_assoc, div_self hδ, mul_one]
  rw [hsign]
  exact hε u

theorem IsUnramified.unramSign_eq (hD : D.IsUnramified) (g : GL (Fin 2) (LocField w)) :
    D.unramSign g = 1 ∨ D.unramSign g = -1 := by
  obtain ⟨ε, hε1, hε⟩ := hD.exists_sign g
  have hδ : ((nonarchDelta g.1 : ℝ) : ℂ) ^ D.m ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (nonarchDelta_gl_pos g).ne')
  have hsign : D.unramSign g = ε := by
    unfold unramSign
    rw [hε, ite_eq_left (by simp), mul_div_assoc, div_self hδ, mul_one]
  rw [hsign]
  exact hε1

/-- The sign of an unramified datum is right `GL₂(O_w)`-invariant. -/
theorem IsUnramified.unramSign_mul_integral (hD : D.IsUnramified) (g κ : GL (Fin 2) (LocField w))
    (hκ : ∀ i j, κ.1 i j ∈ LocInt w)
    (hdet : Valued.v ((GeneralLinearGroup.det κ : (LocField w)ˣ) : LocField w) = 1) :
    D.unramSign (g * κ) = D.unramSign g := by
  have hδ : nonarchDelta (g * κ).1 = nonarchDelta g.1 := by
    refine nonarchDelta_mul_of_integral g.1 κ.1
      (fun i j ↦ (mem_LocInt_iff_norm_le_one K).1 (hκ i j)) ?_
    have h1 : κ.1.det = ((GeneralLinearGroup.det κ : (LocField w)ˣ) : LocField w) := by
      rw [GeneralLinearGroup.val_det_apply]
    rw [h1]
    exact norm_eq_one_of_valued_eq_one (K := K) (w := w) hdet
  unfold unramSign
  have hu : Valued.v ((((GeneralLinearGroup.det g)⁻¹ * GeneralLinearGroup.det (g * κ) :
      (LocField w)ˣ)) : LocField w) = 1 := by
    rw [map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hdet
  have hu' : Valued.v ((((GeneralLinearGroup.det g)⁻¹ * GeneralLinearGroup.det g :
      (LocField w)ˣ)) : LocField w) = 1 := by
    rw [inv_mul_cancel, Units.val_one, map_one]
  rw [hδ, map_mul, mul_apply_eq_comp, hD.simRepGL_stdSim κ hκ hdet,
    hD.simRepGL_stdSim_zero g, hD.simRepGL_stdSim_zero g, ite_eq_left hu, ite_eq_left hu']

variable (D)

/-- **The comparison of `r_V` and `r_{V₁}` on `GL₂(K_w)` with the similitude variable**
(Yuan–Zhang (6.2.1) at an unramified finite place): for `V = V₁ ⊕ V₂` with `V₂` unramified,
`g ∈ GL₂(K_w)`, `x ∈ V₁` and `u ∈ K_w^×`,
`r_V(g)(Φ ⊗ φ⁰)((x, 0), u) = [u / det g a unit] · ε_{V₂}(g) δ_w(g)^{m₂} · r_{V₁}(g) Φ (x, u)`. -/
theorem simRepGL_tsim_stdSim_restrict (hD' : D'.IsUnramified) (g : GL (Fin 2) (LocField w))
    (Φ : simSpace K w n) (x : n → LocField w) (u : (LocField w)ˣ) :
    ((D.sum D' h).simRepGL g (tsim Φ (stdSim K w n')) :
        (n ⊕ n' → LocField w) × (LocField w)ˣ → ℂ) (Sum.elim x 0, u) =
      (if Valued.v ((((GeneralLinearGroup.det g)⁻¹ * u : (LocField w)ˣ)) : LocField w) = 1
        then D'.unramSign g * ((nonarchDelta g.1 : ℝ) : ℂ) ^ D'.m else 0) *
        (D.simRepGL g Φ : (n → LocField w) × (LocField w)ˣ → ℂ) (x, u) := by
  rw [simRepGL_tsim, tsim_apply, hD'.simRepGL_stdSim_zero g u, mul_comm]

end WeilDatum

end ERH.Colmez
