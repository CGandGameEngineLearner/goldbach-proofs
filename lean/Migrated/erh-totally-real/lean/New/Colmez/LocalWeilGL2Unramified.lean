import New.Colmez.LocalWeilGL2Hom

/-!
# The unramified vector of the Weil representation of `GL₂(K_w)`

At a finite place `w` and for an unramified Weil datum `D`, the function
`Φ⁰(x, u) = 1_{O_w^n}(x) · 1_{O_w^×}(u)` (`stdSim`) of `S(V × K_w^×)` is fixed by `GL₂(O_w)`
under the Weil representation `WeilDatum.simRepGL` (`IsUnramified.simRepGL_stdSim`): the datum
of `u q` is unramified for a unit `u` (`IsUnramified.scale`), so each slice is fixed by `SL₂(O_w)`
(`IsUnramified.weilRep_stdVec`), and `d(a)` with `a` a unit permutes the slices at units.

This is the local input of the restricted tensor product over the places (Yuan–Zhang §6.1,
YZZ §2.1.3): the standard function at almost every place.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField Matrix

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]

open Classical in
/-- The standard function `1_{O_w^n}(x) · 1_{O_w^×}(u)` on `K_w^n × K_w^×`. -/
def stdSim (K : Type*) [Field K] [NumberField K] (w : FinPlace K) (n : Type*) [Fintype n] :
    simSpace K w n :=
  ⟨fun p ↦ if Valued.v (p.2 : LocField w) = 1 then stdSchwartz K w n p.1 else 0, fun u ↦ by
    by_cases hu : Valued.v (u : LocField w) = 1
    · simp only [hu, ↓reduceIte]
      exact stdSchwartz_mem K w n
    · simp only [hu, ↓reduceIte]
      exact (schwartzSpace K w n).zero_mem⟩

lemma simSlice_stdSim_of_unit {u : (LocField w)ˣ} (hu : Valued.v (u : LocField w) = 1) :
    simSlice (stdSim K w n) u = WeilDatum.stdVec K w n := by
  apply Subtype.ext
  funext x
  change (if Valued.v (u : LocField w) = 1 then stdSchwartz K w n x else 0) = _
  simp only [hu, ↓reduceIte]
  rfl

lemma simSlice_stdSim_of_not_unit {u : (LocField w)ˣ} (hu : ¬ Valued.v (u : LocField w) = 1) :
    simSlice (stdSim K w n) u = 0 := by
  apply Subtype.ext
  funext x
  change (if Valued.v (u : LocField w) = 1 then stdSchwartz K w n x else 0) = _
  simp only [hu, ↓reduceIte]
  rfl

namespace WeilDatum

variable {D : WeilDatum K w n}

/-- The datum of `u q` is unramified for a unit `u`. -/
lemma IsUnramified.scale (h : D.IsUnramified) {u : (LocField w)ˣ}
    (hu : Valued.v (u : LocField w) = 1) : (D.scale u).IsUnramified where
  different := h.different
  two := h.two
  coeff i := by
    change Valued.v (((u * D.s i : (LocField w)ˣ)) : LocField w) = 1
    rw [Units.val_mul, map_mul, hu, h.coeff i, one_mul]
  dual := h.dual

/-- `SL₂(O_w)` fixes the standard function of `S(V × K_w^×)`. -/
theorem IsUnramified.RS_stdSim (h : D.IsUnramified)
    (g : SpecialLinearGroup (Fin 2) (LocField w)) (hg : ∀ i j, g i j ∈ LocInt w) :
    D.RS g (stdSim K w n) = stdSim K w n := by
  refine simSlice_ext fun u ↦ ?_
  rw [slice_RS]
  by_cases hu : Valued.v (u : LocField w) = 1
  · rw [simSlice_stdSim_of_unit hu, (h.scale hu).weilRep_stdVec g hg]
  · rw [simSlice_stdSim_of_not_unit hu, map_zero]

/-- `d(a)` fixes the standard function of `S(V × K_w^×)` for a unit `a`. -/
theorem RD_stdSim (D : WeilDatum K w n) {a : (LocField w)ˣ}
    (ha : Valued.v (a : LocField w) = 1) : D.RD a (stdSim K w n) = stdSim K w n := by
  refine simSlice_ext fun u ↦ ?_
  have hs : D.simScalar a = 1 := by
    unfold simScalar
    rw [haarMod_eq_one_of_unit ha, Real.one_rpow]
    norm_num
  have hv : Valued.v (((a⁻¹ * u : (LocField w)ˣ)) : LocField w) = Valued.v (u : LocField w) := by
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, ha, inv_one, one_mul]
  rw [slice_RD, hs, one_smul]
  by_cases hu : Valued.v (u : LocField w) = 1
  · rw [simSlice_stdSim_of_unit hu, simSlice_stdSim_of_unit (hv.trans hu)]
  · rw [simSlice_stdSim_of_not_unit hu, simSlice_stdSim_of_not_unit (by rwa [hv])]

/-- **The unramified vector is fixed by `GL₂(O_w)`**: for an unramified datum, the Weil
representation of an element of `GL₂(K_w)` with integral entries and unit determinant fixes
`1_{O_w^n}(x) · 1_{O_w^×}(u)`. -/
theorem IsUnramified.simRepGL_stdSim (h : D.IsUnramified) (g : GL (Fin 2) (LocField w))
    (hg : ∀ i j, g.1 i j ∈ LocInt w)
    (hdet : Valued.v ((GeneralLinearGroup.det g : (LocField w)ˣ) : LocField w) = 1) :
    D.simRepGL g (stdSim K w n) = stdSim K w n := by
  have hinv : (((GeneralLinearGroup.det g)⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w := by
    change Valued.v ((((GeneralLinearGroup.det g)⁻¹ : (LocField w)ˣ)) : LocField w) ≤ 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, hdet, inv_one]
  have hsl : ∀ i j, (gl2ToSL g) i j ∈ LocInt w := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hg 0 0
    · change (gl2ToSL g).1 0 1 ∈ LocInt w
      rw [gl2ToSL_01]
      exact mul_mem (hg 0 1) hinv
    · exact hg 1 0
    · change (gl2ToSL g).1 1 1 ∈ LocInt w
      rw [gl2ToSL_11]
      exact mul_mem (hg 1 1) hinv
  rw [simRepGL_apply, mul_apply_eq_comp, D.RD_stdSim hdet, h.RS_stdSim _ hsl]

end WeilDatum

end ERH.Colmez
