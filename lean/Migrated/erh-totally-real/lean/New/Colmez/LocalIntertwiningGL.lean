import New.Colmez.LocalIntertwiningGeneral
import New.Colmez.LocalWeilGL2Unramified
import New.Colmez.RealWeilScale
import New.Colmez.LocalWeilUnipotent

/-!
# The local intertwining integral on `GL₂(K_w)` with the similitude variable

Yuan–Zhang §7.1 (YZZ Proposition 6.1), unramified finite place `w`, binary space (`m = 1`): for
the standard function `φ⁰(x, u) = 1_{O_w^n}(x) 1_{O_w^×}(u)` of `S(V(K_w) × K_w^×)`, the
Eisenstein section on `GL₂(K_w) × K_w^×`

`Φ_s(g, u) = δ(g)^s · r(g) φ⁰(0, u)`   (`WeilDatum.eisSecGL`)

has the intertwining integral

`∫_{K_w} Φ_s(w n(b) g, u) db = χ(u) · L(s, χ)/L(s+1, χ) · δ(g)^{-s} · r(g) φ⁰(0, u)`

for every `g ∈ GL₂(K_w)` and `u ∈ K_w^×` (**`IsUnramified.integral_eisSecGL`**): the normalised
local term `W°_{0,w}(s, g, u)` of "Decomposition of constant term" is `δ(g)^{-s} r(g) φ⁰(0, u)`;
the factor `χ(u)` is the dependence on `u` of the Weil index of the form `u q`.

The proof writes `g = h d(a)` (`a = det g`, `h ∈ SL₂`), moves `d(a)` to the left
(`r_u(h) = r_{a⁻¹u}(d(a)⁻¹ h d(a))`, `WeilDatum.weilRep_scale_conj`) and uses the statement on
`SL₂(K_w)` of `LocalIntertwiningGeneral.lean` for the unramified datum of the form `a⁻¹u q`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory Matrix Complex

section SL2

variable {F : Type*} [Field F]

lemma sl2ConjD_one (g : SpecialLinearGroup (Fin 2) F) : sl2ConjD (1 : Fˣ) g = g := by
  rw [sl2ConjD_apply]
  refine sl2_ext ?_ ?_ ?_ ?_ <;>
    simp [sl2ConjDFun_00, sl2ConjDFun_01, sl2ConjDFun_10, sl2ConjDFun_11]

lemma sl2ConjD_inv_cancel (a : Fˣ) (g : SpecialLinearGroup (Fin 2) F) :
    sl2ConjD a (sl2ConjD a⁻¹ g) = g := by
  rw [← sl2ConjD_mul, mul_inv_cancel, sl2ConjD_one]

/-- `d(a)⁻¹ (w n(b) h) d(a) = m(a) w n(a b) · d(a)⁻¹ h d(a)`. -/
lemma sl2ConjD_inv_sl2W_sl2N_mul (a : Fˣ) (b : F) (h : SpecialLinearGroup (Fin 2) F) :
    sl2ConjD a⁻¹ (sl2W * sl2N b * h) =
      sl2M a * (sl2W * sl2N ((a : F) * b) * sl2ConjD a⁻¹ h) := by
  rw [map_mul, map_mul, sl2ConjD_sl2W, sl2ConjD_sl2N, inv_inv]
  simp only [mul_assoc]

end SL2

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

/-- The Eisenstein section `Φ_s(g, u) = δ(g)^s · r(g) φ⁰(0, u)` on `GL₂(K_w) × K_w^×`. -/
def eisSecGL (s : ℂ) (g : GL (Fin 2) (LocField w)) (u : (LocField w)ˣ) : ℂ :=
  cexp (s * Real.log (nonarchDelta g.1)) *
    (D.simRepGL g (stdSim K w n) : (n → LocField w) × (LocField w)ˣ → ℂ) (0, u)

/-- `r(g) φ(0, u) = |a|^{-m/2} · r_u(h) φ(·, a⁻¹ u)(0)` for `g = h d(a)`. -/
lemma simRepGL_apply_zero (g : GL (Fin 2) (LocField w)) (φ : simSpace K w n)
    (u : (LocField w)ˣ) :
    (D.simRepGL g φ : (n → LocField w) × (LocField w)ˣ → ℂ) (0, u) =
      D.simScalar (GeneralLinearGroup.det g) *
        ((D.scale u).weilRep (gl2ToSL g)
          (simSlice φ ((GeneralLinearGroup.det g)⁻¹ * u)) : (n → LocField w) → ℂ) 0 := by
  rw [simRepGL_apply]
  change ((D.scale u).weilRep (gl2ToSL g)
    (simSlice (D.RD (GeneralLinearGroup.det g) φ) u) : (n → LocField w) → ℂ) 0 = _
  rw [slice_RD, map_smul]
  rfl

/-- `r_u(x) = r_{a⁻¹u}(d(a)⁻¹ x d(a))`. -/
lemma scale_weilRep_eq (u a : (LocField w)ˣ) (x : SpecialLinearGroup (Fin 2) (LocField w)) :
    (D.scale u).weilRep x = (D.scale (a⁻¹ * u)).weilRep (sl2ConjD a⁻¹ x) := by
  rw [D.weilRep_scale_conj u a, sl2ConjD_inv_cancel]

omit [Fintype n] in
/-- `δ(g) = |a|^{-1/2} δ(d(a)⁻¹ h d(a))` for `g = h d(a)`, `a = det g`. -/
lemma nonarchDelta_gl2 (g : GL (Fin 2) (LocField w)) :
    nonarchDelta g.1 =
      (√‖((GeneralLinearGroup.det g : (LocField w)ˣ) : LocField w)‖)⁻¹ *
        nonarchDelta (sl2ConjD (GeneralLinearGroup.det g)⁻¹ (gl2ToSL g)).1 := by
  obtain ⟨a, ha⟩ : ∃ a : (LocField w)ˣ, a = GeneralLinearGroup.det g := ⟨_, rfl⟩
  rw [← ha]
  have ha0 : (a : LocField w) ≠ 0 := a.ne_zero
  have hna : 0 < ‖(a : LocField w)‖ := norm_pos_iff.2 ha0
  have h11 : g.1 1 1 = (gl2ToSL g).1 1 1 * (a : LocField w) := by
    rw [gl2ToSL_11, ← ha, mul_assoc, Units.inv_mul, mul_one]
  have hdet : g.1.det = (a : LocField w) := by
    rw [ha, GeneralLinearGroup.val_det_apply]
  unfold nonarchDelta
  rw [hdet, (sl2ConjD a⁻¹ (gl2ToSL g)).det_coe, norm_one, Real.sqrt_one, h11, sl2ConjD_apply,
    sl2ConjDFun_10, sl2ConjDFun_11, norm_mul, norm_mul, gl2ToSL_10]
  have hmax : max ‖g.1 1 0‖ (‖(gl2ToSL g).1 1 1‖ * ‖(a : LocField w)‖) =
      ‖(a : LocField w)‖ * max (‖(a : LocField w)‖⁻¹ * ‖g.1 1 0‖) ‖(gl2ToSL g).1 1 1‖ := by
    rw [mul_max_of_nonneg _ _ hna.le, ← mul_assoc, mul_inv_cancel₀ hna.ne', one_mul, mul_comm]
  have hinv : ‖((a⁻¹ : (LocField w)ˣ) : LocField w)‖ = ‖(a : LocField w)‖⁻¹ := by
    rw [Units.val_inv_eq_inv_val, norm_inv]
  rw [hinv, hmax]
  have hsq : ‖(a : LocField w)‖ = √‖(a : LocField w)‖ * √‖(a : LocField w)‖ :=
    (Real.mul_self_sqrt hna.le).symm
  have hs0 : √‖(a : LocField w)‖ ≠ 0 := (Real.sqrt_pos.2 hna).ne'
  generalize max (‖(a : LocField w)‖⁻¹ * ‖g.1 1 0‖) ‖(gl2ToSL g).1 1 1‖ = M
  generalize √‖(a : LocField w)‖ = r at hsq hs0
  rw [hsq]
  by_cases hM : M = 0
  · rw [hM]
    simp
  · field_simp

/-- **The intertwining integral on `GL₂(K_w) × K_w^×`** at an unramified place, `m = 1`:
`∫ Φ_s(w n(b) g, u) db = χ(u) · (1 - χ(ϖ) q^{-(s+1)}) / (1 - χ(ϖ) q^{-s}) · δ(g)^{-s} r(g) φ⁰(0, u)`
for every `g ∈ GL₂(K_w)`, `u ∈ K_w^×`, `Re s > 0`. -/
theorem IsUnramified.integral_eisSecGL {D : WeilDatum K w n} (h : D.IsUnramified)
    (hm : D.m = 1) (s : ℂ) (hs : 0 < s.re) (g : GL (Fin 2) (LocField w))
    (u : (LocField w)ˣ) :
    ∫ b : LocField w, D.eisSecGL s (SpecialLinearGroup.toGL (sl2W * sl2N b) * g) u =
      D.chiC u * ((1 - D.chiC (uniformizer w) * (w.q : ℂ) ^ (-(s + 1))) /
          (1 - D.chiC (uniformizer w) * (w.q : ℂ) ^ (-s))) *
        (cexp (-(s * Real.log (nonarchDelta g.1))) *
          (D.simRepGL g (stdSim K w n) : (n → LocField w) × (LocField w)ˣ → ℂ) (0, u)) := by
  obtain ⟨a, ha⟩ : ∃ a : (LocField w)ˣ, a = GeneralLinearGroup.det g := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : SpecialLinearGroup (Fin 2) (LocField w),
      h' = sl2ConjD a⁻¹ (gl2ToSL g) := ⟨_, rfl⟩
  have ha0 : (a : LocField w) ≠ 0 := a.ne_zero
  have hna : 0 < ‖(a : LocField w)‖ := norm_pos_iff.2 ha0
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log ‖(a : LocField w)‖ := ⟨_, rfl⟩
  -- `δ` of `(√|a|)⁻¹ · δ(Y)`
  have hexp : ∀ Y : SpecialLinearGroup (Fin 2) (LocField w),
      Real.log ((√‖(a : LocField w)‖)⁻¹ * nonarchDelta Y.1) =
        -(L / 2) + Real.log (nonarchDelta Y.1) := by
    intro Y
    rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 hna).ne') (nonarchDelta_sl2_pos Y).ne',
      Real.log_inv, Real.log_sqrt hna.le, hL]
  -- the values at `g`
  have hval : (D.simRepGL g (stdSim K w n) : (n → LocField w) × (LocField w)ˣ → ℂ) (0, u) =
      D.simScalar a * ((D.scale (a⁻¹ * u)).weilRep h'
        (simSlice (stdSim K w n) (a⁻¹ * u)) : (n → LocField w) → ℂ) 0 := by
    rw [simRepGL_apply_zero, ← ha, D.scale_weilRep_eq u a, ← hh']
  have hδg : nonarchDelta g.1 = (√‖(a : LocField w)‖)⁻¹ * nonarchDelta h'.1 := by
    rw [nonarchDelta_gl2, ← ha, ← hh']
  -- the integrand
  have key : ∀ b : LocField w,
      D.eisSecGL s (SpecialLinearGroup.toGL (sl2W * sl2N b) * g) u =
        cexp (s * Real.log ((√‖(a : LocField w)‖)⁻¹ *
          nonarchDelta (sl2M a * (sl2W * sl2N ((a : LocField w) * b) * h')).1)) *
        (D.simScalar a * ((D.scale (a⁻¹ * u)).weilRep
          (sl2M a * (sl2W * sl2N ((a : LocField w) * b) * h'))
          (simSlice (stdSim K w n) (a⁻¹ * u)) : (n → LocField w) → ℂ) 0) := by
    intro b
    have hdetb : GeneralLinearGroup.det (SpecialLinearGroup.toGL (sl2W * sl2N b) * g) = a := by
      rw [map_mul, SpecialLinearGroup.coeToGL_det, one_mul, ha]
    have hslb : gl2ToSL (SpecialLinearGroup.toGL (sl2W * sl2N b) * g) =
        sl2W * sl2N b * gl2ToSL g := by
      rw [gl2ToSL_mul, gl2ToSL_toGL, SpecialLinearGroup.coeToGL_det, sl2ConjD_one]
    have hc : sl2ConjD a⁻¹ (sl2W * sl2N b * gl2ToSL g) =
        sl2M a * (sl2W * sl2N ((a : LocField w) * b) * h') := by
      rw [sl2ConjD_inv_sl2W_sl2N_mul, hh']
    unfold eisSecGL
    rw [nonarchDelta_gl2, simRepGL_apply_zero, hdetb, hslb, hc, D.scale_weilRep_eq u a, hc]
  rw [integral_congr_ae (Filter.Eventually.of_forall key), hval, hδg]
  by_cases hu : Valued.v (((a⁻¹ * u : (LocField w)ˣ)) : LocField w) = 1
  · -- the datum of `a⁻¹ u q` is unramified
    obtain ⟨D', hD'⟩ : ∃ D' : WeilDatum K w n, D' = D.scale (a⁻¹ * u) := ⟨_, rfl⟩
    have hur : D'.IsUnramified := hD' ▸ h.scale hu
    have hm' : D'.m = 1 := hD' ▸ hm
    have hχ' : ∀ t : (LocField w)ˣ, D'.chiC t = D.chiC t := fun t ↦ by
      rw [hD']
      rfl
    have hχau : D.chiC a = D.chiC u := by
      have h1 := h.chiC_eq_one_of_unit hu
      rw [chiC_mul, chiC_inv] at h1
      have h2 := D.chiC_mul_self u
      calc D.chiC a = D.chiC a * (D.chiC u * D.chiC u) := by rw [h2, mul_one]
        _ = D.chiC a * D.chiC u * D.chiC u := by ring
        _ = D.chiC u := by rw [h1, one_mul]
    rw [simSlice_stdSim_of_unit hu, ← hD']
    obtain ⟨G, hG⟩ : ∃ G : LocField w → ℂ, G = fun x ↦
        D'.eisSecAt s (sl2W * sl2N x * h') := ⟨_, rfl⟩
    obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℂ, e₀ = cexp (s * -((L : ℂ) / 2)) := ⟨_, rfl⟩
    have he₀0 : e₀ ≠ 0 := he₀ ▸ Complex.exp_ne_zero _
    have hLexp : cexp (s * Real.log (haarMod K w a)) = e₀⁻¹ * e₀⁻¹ := by
      rw [he₀, ← Complex.exp_neg, ← Complex.exp_add, haarMod_eq_norm, ← hL]
      congr 1
      ring
    have hint : ∀ b : LocField w,
        cexp (s * Real.log ((√‖(a : LocField w)‖)⁻¹ *
          nonarchDelta (sl2M a * (sl2W * sl2N ((a : LocField w) * b) * h')).1)) *
        (D.simScalar a * (D'.weilRep (sl2M a * (sl2W * sl2N ((a : LocField w) * b) * h'))
          (stdVec K w n) : (n → LocField w) → ℂ) 0) =
        e₀ * D.simScalar a * (D.chiC a * modC a ^ 1 * (e₀⁻¹ * e₀⁻¹)) *
          G ((a : LocField w) * b) := by
      intro b
      have h1 := D'.eisSecAt_sl2M_mul s a (sl2W * sl2N ((a : LocField w) * b) * h')
      unfold eisSecAt at h1
      rw [hχ', hm', hLexp] at h1
      rw [hexp, hG]
      unfold eisSecAt
      push_cast
      rw [mul_add, Complex.exp_add, ← he₀]
      linear_combination (e₀ * D.simScalar a) * h1
    rw [integral_congr_ae (Filter.Eventually.of_forall hint), MeasureTheory.integral_const_mul,
      integral_units_mul K w a G, hG, hur.integral_eisSecAt_eq hm' s hs h', hχ', hexp]
    have hmod : modC (K := K) a ≠ 0 := modC_ne_zero a
    have hneg : cexp (-(s * ((-(L / 2) + Real.log (nonarchDelta h'.1) : ℝ) : ℂ))) =
        e₀⁻¹ * cexp (-(s * Real.log (nonarchDelta h'.1))) := by
      rw [he₀, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hneg, hχau]
    unfold modC at hmod ⊢
    push_cast
    field_simp
  · -- `φ⁰(·, a⁻¹u) = 0`
    rw [simSlice_stdSim_of_not_unit hu]
    simp

end WeilDatum

end ERH.Colmez
