import New.Colmez.LocalWeilTensorGL

/-!
# The sign of an unramified Weil datum depends only on its quadratic character

For `g ∈ GL₂(K_w)` there is `t = t(g) ∈ K_w^×` (the diagonal entry of an Iwasawa decomposition,
`iwasawaT g`) such that for EVERY unramified Weil datum `D` at `w`

`ε_D(g) = χ_D(t(g))`   (`IsUnramified.unramSign_eq_chiC`),

where `ε_D = unramSign` is the sign in the identity (6.2.1) of Yuan–Zhang at an unramified place.
So two unramified data with the same quadratic character have the same sign
(`IsUnramified.unramSign_congr`).

Consumer: the sign functions of `keyLemma_pseudoTheta` depend only on the codimension.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory Matrix Complex

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K}

/-- There is `t ∈ K_w^×`, depending on `g` only, with `ε_D(g) = χ_D(t)` for every unramified
datum `D`. -/
theorem exists_unramSign_eq_chiC (g : GL (Fin 2) (LocField w)) :
    ∃ t : (LocField w)ˣ, ∀ {n : Type} [Fintype n] (D : WeilDatum K w n), D.IsUnramified →
      D.unramSign g = D.chiC t := by
  obtain ⟨a, ha⟩ : ∃ a : (LocField w)ˣ, a = GeneralLinearGroup.det g := ⟨_, rfl⟩
  obtain ⟨b₀, t, κ, hκ, hh'⟩ := exists_sl2_iwasawa (sl2ConjD a⁻¹ (gl2ToSL g))
  have hna : 0 < ‖(a : LocField w)‖ := norm_pos_iff.2 a.ne_zero
  have hδ : nonarchDelta g.1 = (√‖(a : LocField w)‖)⁻¹ * haarMod K w t := by
    rw [nonarchDelta_gl2, ← ha, hh', nonarchDelta_sl2N_sl2M_mul b₀ t κ hκ]
  refine ⟨t, fun {n} _ D hD ↦ ?_⟩
  have hu : Valued.v (((a⁻¹ * a : (LocField w)ˣ)) : LocField w) = 1 := by
    rw [inv_mul_cancel, Units.val_one, map_one]
  have hδ0 : ((nonarchDelta g.1 : ℝ) : ℂ) ^ D.m ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (nonarchDelta_gl_pos g).ne')
  have key : (D.simRepGL g (stdSim K w n) : (n → LocField w) × (LocField w)ˣ → ℂ) (0, a) =
      D.chiC t * ((nonarchDelta g.1 : ℝ) : ℂ) ^ D.m := by
    rw [simRepGL_apply_zero, ← ha, D.scale_weilRep_eq a a, hh', simSlice_stdSim_of_unit hu,
      (hD.scale hu).weilRep_stdVec_zero b₀ t κ hκ, hδ]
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
  unfold unramSign
  rw [← ha, key, mul_div_assoc, div_self hδ0, mul_one]

/-- The diagonal entry `t(g)` of an Iwasawa decomposition of `g`, chosen once. -/
def iwasawaT (g : GL (Fin 2) (LocField w)) : (LocField w)ˣ :=
  (exists_unramSign_eq_chiC (K := K) g).choose

/-- **The sign of an unramified datum is its quadratic character at `t(g)`**. -/
theorem IsUnramified.unramSign_eq_chiC {n : Type} [Fintype n] {D : WeilDatum K w n}
    (hD : D.IsUnramified) (g : GL (Fin 2) (LocField w)) :
    D.unramSign g = D.chiC (iwasawaT g) :=
  (exists_unramSign_eq_chiC (K := K) g).choose_spec D hD

/-- Unramified data with the same quadratic character have the same sign. -/
theorem IsUnramified.unramSign_congr {n n' : Type} [Fintype n] [Fintype n']
    {D : WeilDatum K w n} {D' : WeilDatum K w n'} (hD : D.IsUnramified) (hD' : D'.IsUnramified)
    (hχ : D.χ = D'.χ) (g : GL (Fin 2) (LocField w)) : D.unramSign g = D'.unramSign g := by
  rw [hD.unramSign_eq_chiC, hD'.unramSign_eq_chiC]
  unfold chiC
  rw [hχ]

end WeilDatum

end ERH.Colmez
