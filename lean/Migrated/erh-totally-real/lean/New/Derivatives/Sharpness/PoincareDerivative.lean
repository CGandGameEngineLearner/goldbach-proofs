import New.Derivatives.Sharpness.GeometricSuppliers
import New.Derivatives.Vacuum.MarkedFrameComparisons

/-!
# The derivative of the Poincaré series (node H1.G4: `hP0` and `hderiv`)

Let `U` be a power series in the variables `Φ` over a field with `U(0) ≠ 0`, and let `K` be its
Poincaré series in the variables `Φ ⊕ Φ`, that is, a series with

`K(z, z') * (U(z) * U(z')) = U(0) * U(z + z')`.

Let `Lg j` be the logarithmic derivatives of `U` (`Lg j * U = ∂_j U`). This file proves:

* `ERH.GeometricSuppliers.pderiv_poincare`: `∂_{z'_j} K = (Lg j (z + z') - Lg j (z')) * K`;
* `ERH.GeometricSuppliers.evalYZero_poincare` and
  `ERH.GeometricSuppliers.evalYZero_rescale_poincare`: `K(z, 0) = 1`, also after rescaling;
* `ERH.GeometricSuppliers.exists_derivative_of_poincare`: over `ℂ_[p]`, if the scaled logarithmic
  derivatives `N j = κ₀⁻¹ * t j * (Lg j (t z) - Lg j (0))` are integral, then the rescaled
  Poincaré series satisfies `hP0` and `hderiv` of `norm_coeff_poincare_eq_of_unitCoupling` with
  integral series `A j` such that `evalYZero (A j) = N j`.

With erh-30's `exists_fiveCopy_poincare` this reduces the field `h_firstExit` of
`DirectLargePrimeData` to: the scaled logarithmic derivatives `N j` are integral and
`IsLeastDegUnitModMax (N (partner τ)) (single τ p)` — the conclusion of
`Tate.UnitCouplingOfPoincare`.
-/

noncomputable section

namespace ERH

namespace GeometricSuppliers

open MvPowerSeries

/-! ## Restriction to `Y = 0` -/

section EvalYZero

variable {Φ R : Type} [CommRing R]

/-- Restriction to `Y = 0` is Mathlib's `killCompl` along the left inclusion. -/
private lemma evalYZero_eq_killCompl (F : MvPowerSeries (Φ ⊕ Φ) R) :
    evalYZero F = killCompl (Function.Embedding.inl : Φ ↪ Φ ⊕ Φ) F := by
  ext β
  simp [coeff_killCompl]

/-- Restriction to `Y = 0` is multiplicative. -/
private lemma evalYZero_mul (F G : MvPowerSeries (Φ ⊕ Φ) R) :
    evalYZero (F * G) = evalYZero F * evalYZero G := by
  simp only [evalYZero_eq_killCompl, map_mul]

/-- Restriction to `Y = 0` is subtractive. -/
private lemma evalYZero_sub (F G : MvPowerSeries (Φ ⊕ Φ) R) :
    evalYZero (F - G) = evalYZero F - evalYZero G := by
  simp only [evalYZero_eq_killCompl, map_sub]

/-- Restriction to `Y = 0` fixes constants. -/
private lemma evalYZero_C (c : R) : evalYZero (C c : MvPowerSeries (Φ ⊕ Φ) R) = C c := by
  rw [evalYZero_eq_killCompl, killCompl_C]

/-- Restriction to `Y = 0` of a left variable. -/
private lemma evalYZero_X_inl (τ : Φ) :
    evalYZero (X (Sum.inl τ) : MvPowerSeries (Φ ⊕ Φ) R) = X τ := by
  rw [evalYZero_eq_killCompl]
  exact killCompl_X (e := (Function.Embedding.inl : Φ ↪ Φ ⊕ Φ)) τ

/-- Restriction to `Y = 0` of a right variable. -/
private lemma evalYZero_X_inr (τ : Φ) :
    evalYZero (X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) R) = 0 := by
  rw [evalYZero_eq_killCompl]
  exact killCompl_X_eq_zero (by simp)

open WithPiTopology in
/-- Restriction to `Y = 0` commutes with substitution. -/
private lemma evalYZero_subst {a : Φ → MvPowerSeries (Φ ⊕ Φ) R} (ha : HasSubst a)
    (F : MvPowerSeries Φ R) :
    evalYZero (F.subst a) = F.subst (fun τ ↦ evalYZero (a τ)) := by
  let : UniformSpace R := ⊥
  have hε : Continuous (killCompl (R := R) (Function.Embedding.inl : Φ ↪ Φ ⊕ Φ)) := by
    refine continuous_pi fun d ↦ ?_
    exact continuous_coeff R _
  rw [evalYZero_eq_killCompl, comp_subst_apply ha hε, coe_aeval, subst_eq_eval₂]
  simp only [evalYZero_eq_killCompl]
  rfl

/-- Restriction to `Y = 0` commutes with rescaling. -/
private lemma evalYZero_rescale (t : Φ → R) (F : MvPowerSeries (Φ ⊕ Φ) R) :
    evalYZero (rescale (Sum.elim t t) F) = rescale t (evalYZero F) := by
  ext β
  simp [Finsupp.prod_sumElim, Function.comp_def]

end EvalYZero

/-! ## The sum substitution `z ↦ z + z'` -/

section SumSubstitution

variable {Φ R : Type} [CommRing R]

/-- The family `z_τ + z'_τ` can be substituted. -/
private lemma hasSubst_X_inl_add_X_inr [Finite Φ] :
    HasSubst (fun τ : Φ ↦ (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) R)) :=
  hasSubst_of_constantCoeff_zero fun τ ↦ by simp

/-- `F(z + z')` restricted to `z' = 0` is `F`. -/
private lemma evalYZero_subst_X_inl_add_X_inr [Finite Φ] (F : MvPowerSeries Φ R) :
    evalYZero (F.subst fun τ : Φ ↦ (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) R)) =
      F := by
  rw [evalYZero_subst hasSubst_X_inl_add_X_inr]
  have h : (fun τ : Φ ↦ evalYZero (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) R)) =
      X := by
    funext τ
    rw [evalYZero_eq_killCompl, map_add, ← evalYZero_eq_killCompl, ← evalYZero_eq_killCompl,
      evalYZero_X_inl, evalYZero_X_inr, add_zero]
  rw [h, subst_self, id]

/-- `F(z)` restricted to `z' = 0` is `F`. -/
private lemma evalYZero_rename_inl [Finite Φ] (F : MvPowerSeries Φ R) :
    evalYZero (rename (Sum.inl : Φ → Φ ⊕ Φ) F) = F := by
  rw [rename_eq_subst, evalYZero_subst (HasSubst.X_comp _)]
  have h : (fun τ : Φ ↦ evalYZero ((X ∘ Sum.inl) τ : MvPowerSeries (Φ ⊕ Φ) R)) = X := by
    funext τ
    rw [Function.comp_apply, evalYZero_X_inl]
  rw [h, subst_self, id]

/-- `F(z')` restricted to `z' = 0` is the constant `F(0)`. -/
private lemma evalYZero_rename_inr [Finite Φ] (F : MvPowerSeries Φ R) :
    evalYZero (rename (Sum.inr : Φ → Φ ⊕ Φ) F) = C (constantCoeff F) := by
  rw [rename_eq_subst, evalYZero_subst (HasSubst.X_comp _)]
  have h : (fun τ : Φ ↦ evalYZero ((X ∘ Sum.inr) τ : MvPowerSeries (Φ ⊕ Φ) R)) = 0 := by
    funext τ
    rw [Function.comp_apply, evalYZero_X_inr, Pi.zero_apply]
  rw [h, subst_zero_eq_C_constantCoeff]
  simp

/-- The derivative in a right variable of a series in the left variables vanishes. -/
private lemma pderiv_inr_rename_inl [Fintype Φ] (j : Φ) (F : MvPowerSeries Φ R) :
    pderiv (Sum.inr j) (rename (Sum.inl : Φ → Φ ⊕ Φ) F) = 0 := by
  rw [rename_eq_subst, New.pderiv_subst (HasSubst.X_comp _)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Function.comp_apply, pderiv_X_of_ne (by simp), mul_zero]

/-- The derivative in a right variable of a series in the right variables. -/
private lemma pderiv_inr_rename_inr [Fintype Φ] (j : Φ) (F : MvPowerSeries Φ R) :
    pderiv (Sum.inr j) (rename (Sum.inr : Φ → Φ ⊕ Φ) F) =
      rename (Sum.inr : Φ → Φ ⊕ Φ) (pderiv j F) := by
  rw [rename_eq_subst, rename_eq_subst, New.pderiv_subst (HasSubst.X_comp _),
    Finset.sum_eq_single j]
  · rw [Function.comp_apply, pderiv_X_self, mul_one]
  · intro i _ hij
    rw [Function.comp_apply, pderiv_X_of_ne (by simpa using hij), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The chain rule for `F(z + z')` in a right variable. -/
private lemma pderiv_inr_subst_X_inl_add_X_inr [Fintype Φ] (j : Φ) (F : MvPowerSeries Φ R) :
    pderiv (Sum.inr j)
        (F.subst fun τ : Φ ↦ (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) R)) =
      (pderiv j F).subst
        fun τ : Φ ↦ (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) R) := by
  rw [New.pderiv_subst hasSubst_X_inl_add_X_inr, Finset.sum_eq_single j]
  · rw [map_add, pderiv_X_of_ne (by simp), pderiv_X_self, zero_add, mul_one]
  · intro i _ hij
    rw [map_add, pderiv_X_of_ne (by simp), pderiv_X_of_ne (by simpa using hij), zero_add,
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Rescaling fixes constants. -/
private lemma rescale_C_eq {σ : Type} (t : σ → R) (c : R) :
    rescale t (C c : MvPowerSeries σ R) = C c := by
  rw [rescale_eq_subst, subst_C]

/-- Rescaling both groups of variables in `F(z + z')` is rescaling `F`. -/
private lemma rescale_subst_X_inl_add_X_inr [Finite Φ] (t : Φ → R) (F : MvPowerSeries Φ R) :
    rescale (Sum.elim t t)
        (F.subst fun τ : Φ ↦ (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) R)) =
      (rescale t F).subst
        fun τ : Φ ↦ (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) R) := by
  rw [rescale_eq_subst, rescale_eq_subst,
    subst_comp_subst_apply hasSubst_X_inl_add_X_inr (HasSubst.smul_X _),
    subst_comp_subst_apply (HasSubst.smul_X _) hasSubst_X_inl_add_X_inr]
  congr 1
  funext τ
  rw [subst_add (HasSubst.smul_X _), subst_X (HasSubst.smul_X _), subst_X (HasSubst.smul_X _),
    Pi.smul_apply', Pi.smul_apply', Pi.smul_apply', subst_smul hasSubst_X_inl_add_X_inr,
    subst_X hasSubst_X_inl_add_X_inr, Sum.elim_inl, Sum.elim_inr, smul_add]

/-- Rescaling both groups of variables in `F(z')` is rescaling `F`. -/
private lemma rescale_rename_inr [Finite Φ] (t : Φ → R) (F : MvPowerSeries Φ R) :
    rescale (Sum.elim t t) (rename (Sum.inr : Φ → Φ ⊕ Φ) F) =
      rename (Sum.inr : Φ → Φ ⊕ Φ) (rescale t F) := by
  rw [rename_eq_subst, rename_eq_subst, rescale_eq_subst, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.X_comp _) (HasSubst.smul_X _),
    subst_comp_subst_apply (HasSubst.smul_X _) (HasSubst.X_comp _)]
  congr 1
  funext τ
  rw [Function.comp_apply, subst_X (HasSubst.smul_X _), Pi.smul_apply', Pi.smul_apply',
    subst_smul (HasSubst.X_comp _), subst_X (HasSubst.X_comp _), Function.comp_apply,
    Sum.elim_inr]

/-- Base change of coefficients commutes with `F ↦ F(z + z')`. -/
private lemma map_subst_X_inl_add_X_inr [Finite Φ] {S : Type} [CommRing S] (h : R →+* S)
    (F : MvPowerSeries Φ R) :
    (F.subst fun τ : Φ ↦ (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) R)).map h =
      (F.map h).subst
        fun τ : Φ ↦ (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) S) := by
  rw [map_subst hasSubst_X_inl_add_X_inr]
  congr 1
  funext τ
  rw [map_add, map_X, map_X]

end SumSubstitution

/-! ## The Poincaré series -/

section Poincare

variable {Φ k : Type} [Field k]

/-- The product `U(z) * U(z')` is not zero when `U(0) ≠ 0`. -/
private lemma rename_inl_mul_rename_inr_ne_zero [Finite Φ] {U : MvPowerSeries Φ k}
    (hU : constantCoeff U ≠ 0) :
    rename (Sum.inl : Φ → Φ ⊕ Φ) U * rename (Sum.inr : Φ → Φ ⊕ Φ) U ≠ 0 := by
  intro h
  apply hU
  have h2 := congrArg constantCoeff h
  simpa [constantCoeff_rename] using h2

/-- **The derivative of the Poincaré series.** If `K(z, z') * (U(z) * U(z')) = U(0) * U(z + z')`
and `Lg j * U = ∂_j U`, then `∂_{z'_j} K = (Lg j (z + z') - Lg j (z')) * K`. -/
theorem pderiv_poincare [Fintype Φ] {U : MvPowerSeries Φ k} (hU : constantCoeff U ≠ 0)
    {K : MvPowerSeries (Φ ⊕ Φ) k}
    (hK : K * (rename Sum.inl U * rename Sum.inr U) =
      C (constantCoeff U) * U.subst (fun τ ↦ X (Sum.inl τ) + X (Sum.inr τ)))
    {Lg : Φ → MvPowerSeries Φ k} (hLg : ∀ j, Lg j * U = pderiv j U) (j : Φ) :
    pderiv (Sum.inr j) K =
      ((Lg j).subst (fun τ ↦ X (Sum.inl τ) + X (Sum.inr τ)) - rename Sum.inr (Lg j)) * K := by
  have hL : pderiv (Sum.inr j) (K * (rename Sum.inl U * rename Sum.inr U)) =
      pderiv (Sum.inr j) K * (rename Sum.inl U * rename Sum.inr U) +
        K * (rename Sum.inl U * (rename Sum.inr (Lg j) * rename Sum.inr U)) := by
    rw [Derivation.leibniz, Derivation.leibniz, pderiv_inr_rename_inl, pderiv_inr_rename_inr,
      ← hLg, map_mul]
    simp only [smul_eq_mul]
    ring
  have hR : pderiv (Sum.inr j)
        (C (constantCoeff U) * U.subst (fun τ ↦ X (Sum.inl τ) + X (Sum.inr τ))) =
      (Lg j).subst (fun τ ↦ X (Sum.inl τ) + X (Sum.inr τ)) *
        (K * (rename Sum.inl U * rename Sum.inr U)) := by
    rw [Derivation.leibniz, pderiv_C, pderiv_inr_subst_X_inl_add_X_inr, ← hLg,
      subst_mul hasSubst_X_inl_add_X_inr, hK]
    simp only [smul_eq_mul]
    ring
  have h := hL.symm.trans ((congrArg (pderiv (Sum.inr j)) hK).trans hR)
  apply mul_right_cancel₀ (rename_inl_mul_rename_inr_ne_zero hU)
  linear_combination h

/-- **The Poincaré series restricted to `z' = 0` is `1`.** -/
theorem evalYZero_poincare [Finite Φ] {U : MvPowerSeries Φ k} (hU : constantCoeff U ≠ 0)
    {K : MvPowerSeries (Φ ⊕ Φ) k}
    (hK : K * (rename Sum.inl U * rename Sum.inr U) =
      C (constantCoeff U) * U.subst (fun τ ↦ X (Sum.inl τ) + X (Sum.inr τ))) :
    evalYZero K = 1 := by
  have h := congrArg evalYZero hK
  rw [evalYZero_mul, evalYZero_mul, evalYZero_mul, evalYZero_rename_inl, evalYZero_rename_inr,
    evalYZero_C, evalYZero_subst_X_inl_add_X_inr] at h
  have hne : U * C (constantCoeff U) ≠ 0 := by
    intro h0
    apply hU
    have h2 := congrArg constantCoeff h0
    simpa using h2
  apply mul_right_cancel₀ hne
  rw [h]
  ring

/-- **The rescaled Poincaré series restricted to `z' = 0` is `1`.** -/
theorem evalYZero_rescale_poincare [Finite Φ] {U : MvPowerSeries Φ k}
    (hU : constantCoeff U ≠ 0) {K : MvPowerSeries (Φ ⊕ Φ) k}
    (hK : K * (rename Sum.inl U * rename Sum.inr U) =
      C (constantCoeff U) * U.subst (fun τ ↦ X (Sum.inl τ) + X (Sum.inr τ)))
    (t : Φ → k) :
    evalYZero (K.rescale (Sum.elim t t)) = 1 := by
  rw [evalYZero_rescale, evalYZero_poincare hU hK, map_one]

end Poincare

/-! ## The consumer's shape over `ℂ_[p]` -/

/-- **`hP0` and `hderiv` for the Poincaré series (node H1.G4).** Let `K` be the Poincaré series of
`U` over `ℂ_[p]` and `Lg j` the logarithmic derivatives of `U`. If the scaled logarithmic
derivatives `κ₀⁻¹ * t j * (Lg j (t z) - Lg j (0))` are the integral series `N j`, then the rescaled
Poincaré series `K.rescale (Sum.elim t t)` restricts to `1` at `z' = 0`, and its derivatives in
the right variables are `κ₀ • (A j * K)` for integral series `A j` with `evalYZero (A j) = N j`. -/
theorem exists_derivative_of_poincare {Φ : Type} [Fintype Φ] {p : ℕ} [Fact p.Prime]
    {U : MvPowerSeries Φ ℂ_[p]} (hU : constantCoeff U ≠ 0)
    {K : MvPowerSeries (Φ ⊕ Φ) ℂ_[p]}
    (hK : K * (rename Sum.inl U * rename Sum.inr U) =
      C (constantCoeff U) * U.subst (fun τ ↦ X (Sum.inl τ) + X (Sum.inr τ)))
    {Lg : Φ → MvPowerSeries Φ ℂ_[p]} (hLg : ∀ j, Lg j * U = pderiv j U)
    (t : Φ → ℂ_[p]) {κ₀ : ℂ_[p]} (hκ : κ₀ ≠ 0)
    {N : Φ → MvPowerSeries Φ (New.valRingCp p)}
    (hN : ∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
      C (κ₀⁻¹ * t j) * rescale t (Lg j - C (constantCoeff (Lg j)))) :
    ∃ A : Φ → MvPowerSeries (Φ ⊕ Φ) (New.valRingCp p),
      evalYZero (K.rescale (Sum.elim t t)) = 1 ∧
      (∀ j : Φ, MvPowerSeries.pderiv (Sum.inr j) (K.rescale (Sum.elim t t)) =
        κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) * K.rescale (Sum.elim t t))) ∧
      ∀ j : Φ, evalYZero (A j) = N j := by
  refine ⟨fun j ↦ (N j).subst (fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ) :
      MvPowerSeries (Φ ⊕ Φ) (New.valRingCp p))) - rename Sum.inr (N j),
    evalYZero_rescale_poincare hU hK t, fun j ↦ ?_, fun j ↦ ?_⟩
  · beta_reduce
    have hmap : ((N j).subst (fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ) :
        MvPowerSeries (Φ ⊕ Φ) (New.valRingCp p))) - rename Sum.inr (N j)).map
        (algebraMap (New.valRingCp p) ℂ_[p]) =
        C (κ₀⁻¹ * t j) * ((rescale t (Lg j)).subst (fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ) :
          MvPowerSeries (Φ ⊕ Φ) ℂ_[p])) - rename Sum.inr (rescale t (Lg j))) := by
      rw [map_sub, map_subst_X_inl_add_X_inr, ← rename_map, hN, map_sub, rescale_C_eq,
        subst_mul hasSubst_X_inl_add_X_inr, subst_C, subst_sub hasSubst_X_inl_add_X_inr,
        subst_C]
      simp only [map_mul, map_sub, rename_C]
      ring
    have hder : pderiv (Sum.inr j) (rescale (Sum.elim t t) K) =
        t j • (((rescale t (Lg j)).subst (fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ) :
          MvPowerSeries (Φ ⊕ Φ) ℂ_[p])) - rename Sum.inr (rescale t (Lg j))) *
            rescale (Sum.elim t t) K) := by
      rw [New.MarkedFrame.pderiv_rescale, pderiv_poincare hU hK hLg j, map_mul, map_sub,
        rescale_subst_X_inl_add_X_inr, rescale_rename_inr, Sum.elim_inr]
    have hC : (C κ₀ : MvPowerSeries (Φ ⊕ Φ) ℂ_[p]) * C (κ₀⁻¹ * t j) = C (t j) := by
      rw [← map_mul, mul_inv_cancel_left₀ hκ]
    rw [hder, hmap, smul_eq_C_mul, smul_eq_C_mul]
    linear_combination
      (-(((rescale t (Lg j)).subst (fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ) :
        MvPowerSeries (Φ ⊕ Φ) ℂ_[p])) - rename Sum.inr (rescale t (Lg j))) *
          rescale (Sum.elim t t) K)) * hC
  · have h0 : constantCoeff (N j) = 0 := by
      have h := congrArg (coeff (0 : Φ →₀ ℕ)) (hN j)
      rw [coeff_map, coeff_C_mul, coeff_rescale, map_sub, coeff_zero_C] at h
      simp only [coeff_zero_eq_constantCoeff_apply, sub_self, mul_zero] at h
      apply IsFractionRing.injective (New.valRingCp p) ℂ_[p]
      rw [map_zero, h]
    rw [evalYZero_sub, evalYZero_subst_X_inl_add_X_inr, evalYZero_rename_inr, h0, map_zero,
      sub_zero]

end GeometricSuppliers

end ERH
