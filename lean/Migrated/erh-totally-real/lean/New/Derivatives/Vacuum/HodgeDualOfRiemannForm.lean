import New.Derivatives.Vacuum.DualLatticeUniformisation
import Lib.CM.Colmez.HodgeDualPeriods

/-!
# The dual lattice of a Riemann form as a Hodge dual lattice

Let `B` be a form on `ℂ^ι`, real linear in the first variable and complex linear in the second,
with symmetric real part, and let `E` be its Riemann form. Then `E(iu, iv) = E(u, v)`
(`riemannForm_I_smul_I_smul`), and the complex linear map `hodgeRep B` with coordinates
`π · (E(iu, e_i) + i E(u, e_i))` represents `E` for the Hodge pairing `(Σ Im (w_i conj z_i)) / π`
(`hodgePeriodPairing_hodgeRep`). If `E(u, iu) > 0` for `u ≠ 0`, this map is a complex linear
isomorphism (`exists_hodgeRepEquiv`); it carries the dual lattice of a subgroup `L` for `E` onto
the dual of `L` for the Hodge pairing (`mem_dualSubmodule_hodgePeriodPairing_iff`). Consequently a
uniformisation whose period lattice is the dual lattice for `E` gives one whose period lattice is
the Hodge dual of `L` (`exists_uniformisation_hodgeDual`).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety New.Space Complex
open scoped MonoidalCategory ComplexConjugate

namespace ERH.VacuumDescent.CubicalFibreModel

/-- **The Riemann form is invariant under multiplication by `i`.** If the real part of `B` is
symmetric, then `E(iu, iv) = E(u, v)`. -/
theorem riemannForm_I_smul_I_smul {V : Type*} [FinComplexSpace V] (B : RealComplexForm V)
    (hsymm : ∀ u v, (B u v).re = (B v u).re) (u v : V) :
    B.riemannForm (I • u) (I • v) = B.riemannForm u v := by
  have a := hsymm (I • u) v
  have b := hsymm (I • v) u
  rw [(B v).map_smul] at a
  rw [(B u).map_smul] at b
  simp only [smul_eq_mul, I_mul_re] at a b
  rw [riemannForm_def, riemannForm_def]
  congr 1
  rw [(B (I • u)).map_smul, (B (I • v)).map_smul]
  simp only [smul_eq_mul, sub_im, I_mul_im]
  linarith

/-- If the real part of `B` is symmetric, then `E(u, iv) = -E(iu, v)`. -/
theorem riemannForm_I_smul_right {V : Type*} [FinComplexSpace V] (B : RealComplexForm V)
    (hsymm : ∀ u v, (B u v).re = (B v u).re) (u v : V) :
    B.riemannForm u (I • v) = -B.riemannForm (I • u) v := by
  have h := riemannForm_I_smul_I_smul B hsymm (I • u) v
  rw [smul_smul, I_mul_I, neg_one_smul, map_neg, LinearMap.neg_apply] at h
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The complex linear map `u ↦ (π · (E(iu, e_i) + i E(u, e_i)))_i` of `ℂ^ι`, where `E` is the
Riemann form of `B` and `e_i` is the standard basis. When the real part of `B` is symmetric it
represents `E` for the Hodge pairing (`hodgePeriodPairing_hodgeRep`). -/
def hodgeRep (B : RealComplexForm (ι → ℂ)) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun u i := Real.pi * (B.riemannForm (I • u) (Pi.single i 1) +
    I * B.riemannForm u (Pi.single i 1))
  map_add' u v := by
    ext i
    simp only [smul_add, map_add, LinearMap.add_apply, Pi.add_apply, ofReal_add]
    ring
  map_smul' c u := by
    ext i
    have hc : c • u = c.re • u + c.im • I • u := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, real_smul]
      conv_lhs => rw [← re_add_im c]
      ring
    have hI : I • (c.re • u + c.im • I • u) = c.re • I • u + c.im • -u := by
      rw [smul_add, smul_comm I c.re u, smul_comm I c.im (I • u), smul_smul I I u, I_mul_I,
        neg_one_smul]
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [hc, hI]
    simp only [map_add, map_smul, map_neg, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, smul_eq_mul, ofReal_add, ofReal_mul, ofReal_neg]
    conv_rhs => rw [← re_add_im c]
    linear_combination (-(Real.pi : ℂ) * c.im * B.riemannForm u (Pi.single i 1)) * I_mul_I

lemma hodgeRep_apply (B : RealComplexForm (ι → ℂ)) (u : ι → ℂ) (i : ι) :
    hodgeRep B u i = Real.pi * (B.riemannForm (I • u) (Pi.single i 1) +
      I * B.riemannForm u (Pi.single i 1)) := rfl

/-- **The representing map represents the Riemann form.** If the real part of `B` is symmetric,
the Hodge pairing of `hodgeRep B u` with `z` is `E(u, z)`. -/
theorem hodgePeriodPairing_hodgeRep (B : RealComplexForm (ι → ℂ))
    (hsymm : ∀ u v, (B u v).re = (B v u).re) (u z : ι → ℂ) :
    ERH.Colmez.hodgePeriodPairing ι (hodgeRep B u) z = B.riemannForm u z := by
  have hz : z = ∑ i, ((z i).re • (Pi.single i 1 : ι → ℂ) + (z i).im • I • Pi.single i 1) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, real_smul, smul_eq_mul, mul_one]
      apply Complex.ext <;> simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · simp
  have hterm (i : ι) : (hodgeRep B u i * conj (z i)).im =
      Real.pi * ((z i).re * B.riemannForm u (Pi.single i 1) +
        (z i).im * B.riemannForm u (I • Pi.single i 1)) := by
    rw [riemannForm_I_smul_right B hsymm, hodgeRep_apply]
    simp only [mul_im, mul_re, ofReal_re, ofReal_im, add_re, add_im, I_re, I_im, conj_re, conj_im]
    ring
  change (∑ i, (hodgeRep B u i * conj (z i)).im) / Real.pi = _
  conv_rhs => rw [hz]
  simp only [hterm, ← Finset.mul_sum, map_sum, map_add, map_smul, smul_eq_mul]
  field_simp

/-- If the real part of `B` is symmetric and `E(u, iu) > 0` for `u ≠ 0`, the representing map is
injective. -/
theorem hodgeRep_injective (B : RealComplexForm (ι → ℂ))
    (hsymm : ∀ u v, (B u v).re = (B v u).re)
    (hpos : ∀ u : ι → ℂ, u ≠ 0 → 0 < B.riemannForm u (I • u)) :
    Function.Injective (hodgeRep B) := by
  refine (injective_iff_map_eq_zero (hodgeRep B)).mpr fun u hu ↦ ?_
  by_contra hu0
  have h := hodgePeriodPairing_hodgeRep B hsymm u (I • u)
  rw [hu, map_zero, LinearMap.zero_apply] at h
  exact (hpos u hu0).ne h

/-- **The Riemann form is the Hodge pairing after a complex linear isomorphism.** If the real part
of `B` is symmetric and `E(u, iu) > 0` for `u ≠ 0`, there is a complex linear automorphism `h` of
`ℂ^ι` with `⟨h u, z⟩ = E(u, z)` for the Hodge pairing. -/
theorem exists_hodgeRepEquiv (B : RealComplexForm (ι → ℂ))
    (hsymm : ∀ u v, (B u v).re = (B v u).re)
    (hpos : ∀ u : ι → ℂ, u ≠ 0 → 0 < B.riemannForm u (I • u)) :
    ∃ h : (ι → ℂ) ≃L[ℂ] (ι → ℂ),
      ∀ u z, ERH.Colmez.hodgePeriodPairing ι (h u) z = B.riemannForm u z :=
  ⟨(LinearEquiv.ofInjectiveEndo (hodgeRep B)
      (hodgeRep_injective B hsymm hpos)).toContinuousLinearEquiv,
    fun u z ↦ hodgePeriodPairing_hodgeRep B hsymm u z⟩

omit [DecidableEq ι] in
/-- **The Hodge dual of `L` is the image of the dual lattice for the Riemann form.** If `h`
represents the Riemann form `E` of `B` for the Hodge pairing, then `w` lies in the Hodge dual of
`L` if and only if `h⁻¹ w` lies in the dual lattice of `L` for `E`. -/
theorem mem_dualSubmodule_hodgePeriodPairing_iff (L : Submodule ℤ (ι → ℂ))
    (B : RealComplexForm (ι → ℂ)) (h : (ι → ℂ) ≃L[ℂ] (ι → ℂ))
    (hh : ∀ u z, ERH.Colmez.hodgePeriodPairing ι (h u) z = B.riemannForm u z) (w : ι → ℂ) :
    w ∈ (ERH.Colmez.hodgePeriodPairing ι).dualSubmodule L ↔
      h.symm w ∈ RealComplexForm.dualLattice (L := L) B := by
  have hint (q : ℝ) : q ∈ (1 : Submodule ℤ ℝ) ↔ ∃ n : ℤ, q = n := by
    rw [Submodule.mem_one]
    simp [eq_comm]
  have hdual : h.symm w ∈ RealComplexForm.dualLattice (L := L) B ↔
      ∀ l ∈ L, ∃ n : ℤ, B.riemannForm (h.symm w) l = n := Iff.rfl
  rw [LinearMap.BilinForm.mem_dualSubmodule, hdual]
  refine forall₂_congr fun l _ ↦ ?_
  rw [hint, ← hh, ContinuousLinearEquiv.apply_symm_apply]

/-- **A uniformisation with the Hodge dual of `L` as period lattice.** Let `w` be a uniformisation
of `D'` by `ℂ^ι` whose period lattice is the dual lattice of `L` for the Riemann form `E` of `B`,
where the real part of `B` is symmetric and `E(u, iu) > 0` for `u ≠ 0`. Then there are a complex
linear automorphism `h` of `ℂ^ι` representing `E` for the Hodge pairing and a uniformisation `w'`
of `D'` whose period lattice is the Hodge dual of `L`, with `w' (h a) = w a`. -/
theorem exists_uniformisation_hodgeDual {D' : Over (Spec (CommRingCat.of ℂ))} [AddObj D']
    (w : Uniformisation D' (ι → ℂ)) (L : Submodule ℤ (ι → ℂ)) (B : RealComplexForm (ι → ℂ))
    (hsymm : ∀ u v, (B u v).re = (B v u).re)
    (hpos : ∀ u : ι → ℂ, u ≠ 0 → 0 < B.riemannForm u (I • u))
    (hw : w.lattice = RealComplexForm.dualLattice (L := L) B) :
    ∃ (h : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) (w' : Uniformisation D' (ι → ℂ)),
      (∀ u z, ERH.Colmez.hodgePeriodPairing ι (h u) z = B.riemannForm u z) ∧
      w'.lattice = (ERH.Colmez.hodgePeriodPairing ι).dualSubmodule L ∧
      ∀ a, w'.expMap (h a) = w.expMap a := by
  obtain ⟨h, hh⟩ := exists_hodgeRepEquiv B hsymm hpos
  refine ⟨h, w.ofLinearEquiv h.symm, hh, Submodule.ext fun x ↦ ?_, fun a ↦ ?_⟩
  · rw [Uniformisation.mem_lattice_ofLinearEquiv, hw,
      mem_dualSubmodule_hodgePeriodPairing_iff L B h hh]
  · change w.expMap (h.symm (h a)) = w.expMap a
    rw [ContinuousLinearEquiv.symm_apply_apply]

end ERH.VacuumDescent.CubicalFibreModel
