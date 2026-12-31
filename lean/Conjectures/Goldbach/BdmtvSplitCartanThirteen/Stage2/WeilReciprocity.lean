import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.WeilReciprocityTame

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 2 (Weil Reciprocity on the Smooth Plane Quartic `Q_f`)

Proves Weil reciprocity on `Q_f` over any field `F` with `(13 : F) ≠ 0`:
1. Projection formula at finite places `prod_tameSym_fin_ofRF`:
   `∏ w ∈ placesOver p, tameSym (Place.fin w) f (ofRF s) = tameSymRF (PlaceRF.fin p) (normU f) s`,
   covering `ord_p(s) = 0`, units at `p` via CRT + `norm_pi_eq_prod`, and local uniformizers
   uniformly across all ramification types `e ∈ {1, 2, 3}` via the 3x3 Cayley-Hamilton equation.
2. Global projection formula `finprod_tameSym_ofRF_eq_one`:
   `∏ᶠ v : Place F, tameSym v f (ofRF s) = 1` via `prod_tameSymRF_eq_one`.
3. Degree-3 generator reduction and Steinberg relation, proving:
   - **`weil_reciprocity_tame`**: `∏ᶠ v : Place F, tameSym v f g = 1`
   - **`weil_reciprocity`**: `evalDiv f (divFuncRaw g) = evalDiv g (divFuncRaw f)` for disjoint divisors
   - **`weil_reciprocity_pow7`**: `evalDiv g (divFuncRaw f) = (evalDiv f D₀) ^ 7` when
     `divFuncRaw g = (7 : ℤ) • D₀` and `supp(div f)` is disjoint from `supp(D₀)`.
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Classical

/-! ## 1. Residue Norm Pullback and Projection Formula When `ord_p(s) = 0` -/

theorem spanSpecGen_le_of_mem_placesOver {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)}
    {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)} (hw : w ∈ placesOver p) :
    spanSpecGen p ≤ w.asIdeal := by
  have hfin : FiniteMultiplicity w.asIdeal (spanSpecGen p) :=
    FiniteMultiplicity.of_prime_left w.prime (spanSpecGen_ne_bot p)
  have hdvd := (hfin.pow_dvd_iff_le_multiplicity).mpr (ramIdx_pos hw)
  rwa [pow_one, Ideal.dvd_iff_le] at hdvd

theorem spanSpecGen_le_pow_ramIdx {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)}
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :
    spanSpecGen p ≤ w.asIdeal ^ ramIdx p w := by
  have hfin : FiniteMultiplicity w.asIdeal (spanSpecGen p) :=
    FiniteMultiplicity.of_prime_left w.prime (spanSpecGen_ne_bot p)
  exact Ideal.dvd_iff_le.mp ((hfin.pow_dvd_iff_le_multiplicity).mpr le_rfl)

theorem finrank_quotKp_eq_inertiaIdx {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)}
    {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)} (hw : w ∈ placesOver p) :
    let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) :=
      quotKpAlgebra p w.asIdeal (spanSpecGen_le_of_mem_placesOver hw)
    Module.finrank (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) = inertiaIdx w := by
  let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) :=
    quotKpAlgebra p w.asIdeal (spanSpecGen_le_of_mem_placesOver hw)
  have := quotKpAlgebra_isScalarTower p w.asIdeal (spanSpecGen_le_of_mem_placesOver hw)
  have : Module.Finite F (Polynomial F ⧸ p.asIdeal) := by
    rw [asIdeal_eq_span_specGen p]; exact polyQuot_finiteDimensional (specGen_ne_zero p)
  have : Module.Finite F (QfAffRing F ⧸ w.asIdeal) :=
    qfAffRing_quot_finite_of_ne_bot w.asIdeal w.ne_bot
  have : Module.Finite (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) :=
    Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p.asIdeal) _
  have hmul := Module.finrank_mul_finrank F (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal)
  have hdeg := placeDeg_fin_eq_mul_inertiaIdx hw
  rw [placeDegRF_fin_eq_finrank p] at hdeg
  change Module.finrank F (QfAffRing F ⧸ w.asIdeal) =
    Module.finrank F (Polynomial F ⧸ p.asIdeal) * inertiaIdx w at hdeg
  have hpos : 0 < Module.finrank F (Polynomial F ⧸ p.asIdeal) := by
    rw [← placeDegRF_fin_eq_finrank p, placeDegRF]
    have hne0 : (specGen p).natDegree ≠ 0 := fun h0 =>
      (specGen_irreducible p).not_isUnit (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc =>
          specGen_ne_zero p (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, Polynomial.C_0])))
    omega
  exact Nat.eq_of_mul_eq_mul_left hpos (hmul.trans hdeg)

/-- Residue norm pullback: `resAtFin w (ofRF s) = algebraMap k_p k_w (resAtRF p s)` when
`ord_p(s) ≥ 0`. -/
theorem resAtFin_ofRF_eq {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)}
    {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)} (hw : w ∈ placesOver p)
    {s : (RatFunc F)ˣ} (hs : 0 ≤ ordRF (PlaceRF.fin p) s) :
    let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) :=
      quotKpAlgebra p w.asIdeal (spanSpecGen_le_of_mem_placesOver hw)
    resAtFin w (ofRF s).val = algebraMap (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal)
      (resAtRF p s.val) := by
  let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) :=
    quotKpAlgebra p w.asIdeal (spanSpecGen_le_of_mem_placesOver hw)
  have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  have hd_not_p : s.val.denom ∉ p.asIdeal := (ordRF_fin_nonneg_iff_denom_notMem p s).mp hs
  have hd_not_w : algebraMap (Polynomial F) (QfAffRing F) s.val.denom ∉ w.asIdeal := by
    intro hmem
    have hunder : s.val.denom ∈ (underPoly w).asIdeal := hmem
    rw [(mem_placesOver_iff p w).mp hw] at hunder
    exact hd_not_p hunder
  have hmul : algebraMap (QfAffRing F) (QfFuncField F)
      (algebraMap (Polynomial F) (QfAffRing F) s.val.denom) * (ofRF s).val =
      algebraMap (QfAffRing F) (QfFuncField F)
        (algebraMap (Polynomial F) (QfAffRing F) s.val.num) := by
    have hden_rf : algebraMap (Polynomial F) (RatFunc F) s.val.denom ≠ 0 :=
      fun h => RatFunc.denom_ne_zero s.val
        (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rw [h, map_zero]))
    have hnd : algebraMap (Polynomial F) (RatFunc F) s.val.denom * s.val =
        algebraMap (Polynomial F) (RatFunc F) s.val.num := by
      calc algebraMap (Polynomial F) (RatFunc F) s.val.denom * s.val
          = algebraMap (Polynomial F) (RatFunc F) s.val.denom *
              (algebraMap (Polynomial F) (RatFunc F) s.val.num /
                algebraMap (Polynomial F) (RatFunc F) s.val.denom) := by
            rw [RatFunc.num_div_denom]
        _ = algebraMap (Polynomial F) (RatFunc F) s.val.num := mul_div_cancel₀ _ hden_rf
    change algebraMap (QfAffRing F) (QfFuncField F)
        (algebraMap (Polynomial F) (QfAffRing F) s.val.denom) *
        algebraMap (RatFunc F) (QfFuncField F) s.val = _
    rw [← IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F) (QfFuncField F),
      IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (QfFuncField F),
      ← map_mul, hnd, ← IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (QfFuncField F),
      IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F) (QfFuncField F)]
  have hres := resAtFin_eq_of_mul w hd_not_w hmul
  dsimp only
  rw [hres, resAtRF, map_mul, map_inv₀]
  rfl

/-- `normRes (Place.fin w) (ofRF s) = (normResRF (PlaceRF.fin p) s) ^ inertiaIdx w` when
`ord_p(s) ≥ 0`. -/
theorem normRes_fin_ofRF_eq_pow {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)}
    {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)} (hw : w ∈ placesOver p)
    {s : (RatFunc F)ˣ} (hs : 0 ≤ ordRF (PlaceRF.fin p) s) :
    normRes (Place.fin w) (ofRF s).val = (normResRF (PlaceRF.fin p) s.val) ^ inertiaIdx w := by
  let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) :=
    quotKpAlgebra p w.asIdeal (spanSpecGen_le_of_mem_placesOver hw)
  have := quotKpAlgebra_isScalarTower p w.asIdeal (spanSpecGen_le_of_mem_placesOver hw)
  have : Module.Finite F (Polynomial F ⧸ p.asIdeal) := by
    rw [asIdeal_eq_span_specGen p]; exact polyQuot_finiteDimensional (specGen_ne_zero p)
  have : Module.Finite F (QfAffRing F ⧸ w.asIdeal) :=
    qfAffRing_quot_finite_of_ne_bot w.asIdeal w.ne_bot
  have : Module.Finite (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) :=
    Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p.asIdeal) _
  simp only [normRes, normResRF]
  rw [resAtFin_ofRF_eq hw hs, ← Algebra.norm_norm (R := F) (S := Polynomial F ⧸ p.asIdeal),
    Algebra.norm_algebraMap, finrank_quotKp_eq_inertiaIdx hw, map_pow]

/-- Projection formula at finite `p` when `ord_p(s) = 0`. -/
theorem prod_tameSym_fin_ofRF_ord_zero {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    (f : (QfFuncField F)ˣ) {s : (RatFunc F)ˣ} (hs : ordRF (PlaceRF.fin p) s = 0) :
    ∏ w ∈ placesOver p, tameSym (Place.fin w) f (ofRF s) =
      tameSymRF (PlaceRF.fin p) (normU f) s := by
  have hs_w : ∀ w ∈ placesOver p, ordAt (Place.fin w) (ofRF s) = 0 := fun w hw => by
    rw [ordAt_fin_ofRF hw, hs, mul_zero]
  have hlhs : ∏ w ∈ placesOver p, tameSym (Place.fin w) f (ofRF s) =
      ∏ w ∈ placesOver p, (normResRF (PlaceRF.fin p) s.val) ^
        ((inertiaIdx w : ℤ) * (-ordAt (Place.fin w) f)) := by
    refine Finset.prod_congr rfl fun w hw => ?_
    simp only [tameSym, hs_w w hw, mul_zero, zpow_zero, one_pow, one_mul]
    rw [normRes_zpow (Place.fin w) (hs_w w hw), normRes_fin_ofRF_eq_pow hw (le_of_eq hs.symm),
      ← zpow_natCast, ← zpow_mul]
  rw [hlhs]
  have hnr_ne : normResRF (PlaceRF.fin p) s.val ≠ 0 := by
    intro hz
    have hprod : normResRF (PlaceRF.fin p) s.val * normResRF (PlaceRF.fin p) s⁻¹.val = 1 := by
      rw [← normResRF_mul (PlaceRF.fin p) (le_of_eq hs.symm) (by rw [ordRF_inv, hs, neg_zero]),
        Units.mul_inv, normResRF_one]
    rw [hz, zero_mul] at hprod
    exact zero_ne_one hprod
  have hsum_zpow : ∀ (T : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing F)))
      (e : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) → ℤ),
      ∏ w ∈ T, (normResRF (PlaceRF.fin p) s.val) ^ (e w) =
        (normResRF (PlaceRF.fin p) s.val) ^ (∑ w ∈ T, e w) := by
    intro T e
    induction T using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hnr_ne]
  rw [hsum_zpow]
  have hexp : ∑ w ∈ placesOver p, (inertiaIdx w : ℤ) * (-ordAt (Place.fin w) f) =
      -ordRF (PlaceRF.fin p) (normU f) := by
    rw [← sum_inertiaIdx_mul_ordAt_eq_ordRF_norm p f, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [hexp]
  simp only [tameSymRF, hs, mul_zero, zpow_zero, one_pow, one_mul]
  rw [normResRF_zpow (PlaceRF.fin p) hs]

/-! ## 2. `k_p`-Basis of `QfAffRing F ⧸ spanSpecGen p`, CRT Norm & Charpoly Decomposition -/

/-- Canonical 3-element `k_p`-basis `{1, x̄, x̄²}` of `QfAffRing F ⧸ spanSpecGen p`. -/
noncomputable def quotSpecGenBasis {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :
    let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ spanSpecGen p) :=
      quotKpAlgebra p (spanSpecGen p) le_rfl
    Module.Basis (Fin 3) (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ spanSpecGen p) := by
  let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ spanSpecGen p) :=
    quotKpAlgebra p (spanSpecGen p) le_rfl
  let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
  have hdimA : pbA.dim = 3 := by simp [pbA, qfPolyY_natDegree]
  let bA : Module.Basis (Fin 3) (Polynomial F) (QfAffRing F) := pbA.basis.reindex (finCongr hdimA)
  let vfam : Fin 3 → QfAffRing F ⧸ spanSpecGen p := fun i =>
    Ideal.Quotient.mk (spanSpecGen p) (bA i)
  have hli : LinearIndependent (Polynomial F ⧸ p.asIdeal) vfam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let q : Fin 3 → Polynomial F := fun i => Classical.choose (Ideal.Quotient.mk_surjective (c i))
    have hq : ∀ i, Ideal.Quotient.mk p.asIdeal (q i) = c i :=
      fun i => Classical.choose_spec (Ideal.Quotient.mk_surjective (c i))
    have hmem : ∑ i : Fin 3, q i • bA i ∈ spanSpecGen p := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hq i, Algebra.smul_def, map_mul]
      rfl
    rw [spanSpecGen, Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨r, hr⟩
    have hrepr : ∀ i : Fin 3, q i = specGen p * bA.repr r i := by
      intro i
      have h1 := congrArg (fun z => bA.repr z i) hr
      rw [map_sum, Finset.sum_apply', Finset.sum_eq_single i] at h1
      · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bA.repr_self, Finsupp.single_eq_same,
          mul_one] at h1
        have h2 : bA.repr (algebraMap (Polynomial F) (QfAffRing F) (specGen p) * r) i =
            specGen p * bA.repr r i := by
          rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact h1.trans h2
      · intro j _ hji
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bA.repr_self,
          Finsupp.single_eq_of_ne hji.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    intro i
    rw [← hq i, Ideal.Quotient.eq_zero_iff_mem, asIdeal_eq_span_specGen p,
      Ideal.mem_span_singleton]
    exact ⟨bA.repr r i, hrepr i⟩
  have hsp : ⊤ ≤ Submodule.span (Polynomial F ⧸ p.asIdeal) (Set.range vfam) := by
    intro x _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a = ∑ i : Fin 3, bA.repr a i • bA i := (bA.sum_repr a).symm
    have hmk : Ideal.Quotient.mk (spanSpecGen p) a =
        ∑ i : Fin 3, Ideal.Quotient.mk p.asIdeal (bA.repr a i) • vfam i := by
      conv_lhs => rw [ha]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul]; rfl
    rw [hmk]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact Module.Basis.mk hli hsp

/-- The left-multiplication matrix of `mk a` on `QfAffRing F ⧸ spanSpecGen p` equals the mod-`p`
reduction of `Algebra.leftMulMatrix bA a`. -/
theorem leftMulMatrix_quotSpecGen {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) (a : QfAffRing F) :
    let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ spanSpecGen p) :=
      quotKpAlgebra p (spanSpecGen p) le_rfl
    let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
    let bA : Module.Basis (Fin 3) (Polynomial F) (QfAffRing F) :=
      pbA.basis.reindex (finCongr (by simp [pbA, qfPolyY_natDegree]))
    Algebra.leftMulMatrix (quotSpecGenBasis p) (Ideal.Quotient.mk (spanSpecGen p) a) =
      (Algebra.leftMulMatrix bA a).map (Ideal.Quotient.mk p.asIdeal) := by
  let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ spanSpecGen p) :=
    quotKpAlgebra p (spanSpecGen p) le_rfl
  let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
  have hdimA : pbA.dim = 3 := by simp [pbA, qfPolyY_natDegree]
  let bA : Module.Basis (Fin 3) (Polynomial F) (QfAffRing F) := pbA.basis.reindex (finCongr hdimA)
  let bB := quotSpecGenBasis p
  have hbB : ∀ i : Fin 3, bB i = Ideal.Quotient.mk (spanSpecGen p) (bA i) := fun i => by
    simp [bB, quotSpecGenBasis, bA, pbA]
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply]
  have hmulA : a * bA j = ∑ k : Fin 3, Algebra.leftMulMatrix bA a k j • bA k := by
    conv_lhs => rw [← bA.sum_repr (a * bA j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.leftMulMatrix_eq_repr_mul]
  have hmulB : Ideal.Quotient.mk (spanSpecGen p) a * bB j =
      ∑ k : Fin 3, Ideal.Quotient.mk p.asIdeal (Algebra.leftMulMatrix bA a k j) • bB k := by
    rw [hbB j, ← map_mul, hmulA, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, hbB k]; rfl
  rw [hmulB, map_sum, Finset.sum_apply', Finset.sum_eq_single i]
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bB.repr_self, Finsupp.single_eq_same, mul_one]
  · intro l _ hli
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bB.repr_self,
      Finsupp.single_eq_of_ne hli.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Norm formula: `∏ w ∈ placesOver p, (Algebra.norm F (mk_w a)) ^ ramIdx p w =
polyNorm (specGen p) (intNorm a)`. -/
theorem prod_norm_pow_eq_polyNorm_intNorm {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) (a : QfAffRing F) :
    ∏ w ∈ placesOver p, (Algebra.norm F (Ideal.Quotient.mk w.asIdeal a)) ^ ramIdx p w =
      polyNorm (specGen p) (Algebra.intNorm (Polynomial F) (QfAffRing F) a) := by
  have hway1 : Algebra.norm F (Ideal.Quotient.mk (spanSpecGen p) a) =
      polyNorm (specGen p) (Algebra.intNorm (Polynomial F) (QfAffRing F) a) := by
    let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ spanSpecGen p) :=
      quotKpAlgebra p (spanSpecGen p) le_rfl
    have := quotKpAlgebra_isScalarTower p (spanSpecGen p) le_rfl
    have : Module.Finite F (Polynomial F ⧸ p.asIdeal) := by
      rw [asIdeal_eq_span_specGen p]; exact polyQuot_finiteDimensional (specGen_ne_zero p)
    have : Module.Finite F (QfAffRing F ⧸ spanSpecGen p) :=
      qfAffRing_quot_finite_of_ne_bot _ (spanSpecGen_ne_bot p)
    have : Module.Finite (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ spanSpecGen p) :=
      Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p.asIdeal) _
    rw [← Algebra.norm_norm (R := F) (S := Polynomial F ⧸ p.asIdeal),
      Algebra.norm_eq_matrix_det (quotSpecGenBasis p), leftMulMatrix_quotSpecGen p a]
    let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
    have hdimA : pbA.dim = 3 := by simp [pbA, qfPolyY_natDegree]
    let bA : Module.Basis (Fin 3) (Polynomial F) (QfAffRing F) := pbA.basis.reindex (finCongr hdimA)
    have hdet : ((Algebra.leftMulMatrix bA a).map (Ideal.Quotient.mk p.asIdeal)).det =
        Ideal.Quotient.mk p.asIdeal (Algebra.intNorm (Polynomial F) (QfAffRing F) a) := by
      change ((Ideal.Quotient.mk p.asIdeal).mapMatrix (Algebra.leftMulMatrix bA a)).det = _
      rw [← RingHom.map_det, Algebra.intNorm_eq_norm, Algebra.norm_eq_matrix_det bA]
    rw [hdet]
    have hres := normResRF_fin_algebraMap p (Algebra.intNorm (Polynomial F) (QfAffRing F) a)
    simpa [normResRF, resAtRF_algebraMap] using hres
  have hway2 : Algebra.norm F (Ideal.Quotient.mk (spanSpecGen p) a) =
      ∏ w ∈ placesOver p, (Algebra.norm F (Ideal.Quotient.mk w.asIdeal a)) ^ ramIdx p w := by
    have : ∀ w : ↥(placesOver p), FiniteDimensional F (QfAffRing F ⧸ w.1.asIdeal ^ ramIdx p w.1) :=
      fun w => qfAffRing_quot_finite_of_ne_bot _ (pow_ne_zero _ w.1.ne_bot)
    rw [← norm_algEquiv (quotSpecGenEquivPi p), norm_pi_eq_prod]
    have h1 : ∏ w : ↥(placesOver p),
        Algebra.norm F (quotSpecGenEquivPi p (Ideal.Quotient.mk (spanSpecGen p) a) w) =
        ∏ w ∈ (placesOver p).attach,
          (Algebra.norm F (Ideal.Quotient.mk w.1.asIdeal a)) ^ ramIdx p w.1 := by
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [quotSpecGenEquivPi_apply, norm_quot_pow_eq_pow]
    rw [h1, Finset.prod_attach (placesOver p)
      (fun w => (Algebra.norm F (Ideal.Quotient.mk w.asIdeal a)) ^ ramIdx p w)]
  rw [← hway2, hway1]

/-- CRT isomorphism lifted to a `k_p`-algebra equivalence. -/
noncomputable def quotSpecGenEquivPiKp {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :
    let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ spanSpecGen p) :=
      quotKpAlgebra p (spanSpecGen p) le_rfl
    let _ : ∀ w : ↥(placesOver p),
        Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.1.asIdeal ^ ramIdx p w.1) :=
      fun w => quotKpAlgebra p (w.1.asIdeal ^ ramIdx p w.1) (spanSpecGen_le_pow_ramIdx w.1)
    (QfAffRing F ⧸ spanSpecGen p) ≃ₐ[Polynomial F ⧸ p.asIdeal]
      (∀ w : ↥(placesOver p), QfAffRing F ⧸ w.1.asIdeal ^ ramIdx p w.1) := by
  let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ spanSpecGen p) :=
    quotKpAlgebra p (spanSpecGen p) le_rfl
  let _ : ∀ w : ↥(placesOver p),
      Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.1.asIdeal ^ ramIdx p w.1) :=
    fun w => quotKpAlgebra p (w.1.asIdeal ^ ramIdx p w.1) (spanSpecGen_le_pow_ramIdx w.1)
  exact
    { toRingEquiv := (quotSpecGenEquivPi p).toRingEquiv
      commutes' := fun c => by
        induction c using Quotient.inductionOn' with
        | h q =>
          funext w
          rfl }

/-- Characteristic polynomial mod `p` factors as the product of `e_w`-th powers of the
characteristic polynomials on `QfAffRing F ⧸ w.asIdeal`. -/
theorem charpoly_map_eq_prod_over_places {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) (a : QfAffRing F) :
    let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
    let bA : Module.Basis (Fin 3) (Polynomial F) (QfAffRing F) :=
      pbA.basis.reindex (finCongr (by simp [pbA, qfPolyY_natDegree]))
    (Algebra.leftMulMatrix bA a).charpoly.map (Ideal.Quotient.mk p.asIdeal) =
      ∏ w ∈ (placesOver p).attach,
        (let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.1.asIdeal) :=
          quotKpAlgebra p w.1.asIdeal (spanSpecGen_le_of_mem_placesOver w.2)
        have : FiniteDimensional (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.1.asIdeal) := by
          have := quotKpAlgebra_isScalarTower p w.1.asIdeal (spanSpecGen_le_of_mem_placesOver w.2)
          have : Module.Finite F (QfAffRing F ⧸ w.1.asIdeal) :=
            qfAffRing_quot_finite_of_ne_bot w.1.asIdeal w.1.ne_bot
          exact Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p.asIdeal) _
        ((Algebra.lmul (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.1.asIdeal)
          (Ideal.Quotient.mk w.1.asIdeal a)).charpoly) ^ ramIdx p w.1) := by
  let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ spanSpecGen p) :=
    quotKpAlgebra p (spanSpecGen p) le_rfl
  let _ : ∀ w : ↥(placesOver p),
      Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.1.asIdeal ^ ramIdx p w.1) :=
    fun w => quotKpAlgebra p (w.1.asIdeal ^ ramIdx p w.1) (spanSpecGen_le_pow_ramIdx w.1)
  have : FiniteDimensional (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ spanSpecGen p) := by
    have := quotKpAlgebra_isScalarTower p (spanSpecGen p) le_rfl
    have : Module.Finite F (QfAffRing F ⧸ spanSpecGen p) :=
      qfAffRing_quot_finite_of_ne_bot _ (spanSpecGen_ne_bot p)
    exact Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p.asIdeal) _
  have : ∀ w : ↥(placesOver p),
      FiniteDimensional (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.1.asIdeal ^ ramIdx p w.1) := by
    intro w
    have := quotKpAlgebra_isScalarTower p (w.1.asIdeal ^ ramIdx p w.1) (spanSpecGen_le_pow_ramIdx w.1)
    have : Module.Finite F (QfAffRing F ⧸ w.1.asIdeal ^ ramIdx p w.1) :=
      qfAffRing_quot_finite_of_ne_bot _ (pow_ne_zero _ w.1.ne_bot)
    exact Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p.asIdeal) _
  dsimp only
  rw [← Matrix.charpoly_map, ← leftMulMatrix_quotSpecGen p a]
  have htoMat : Algebra.leftMulMatrix (quotSpecGenBasis p) (Ideal.Quotient.mk (spanSpecGen p) a) =
      LinearMap.toMatrix (quotSpecGenBasis p) (quotSpecGenBasis p)
        (Algebra.lmul (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ spanSpecGen p)
          (Ideal.Quotient.mk (spanSpecGen p) a)) := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul, LinearMap.toMatrix_apply]; rfl
  rw [htoMat, LinearMap.charpoly_toMatrix, ← charpoly_lmul_algEquiv (quotSpecGenEquivPiKp p),
    charpoly_lmul_pi]
  change ∏ w ∈ (placesOver p).attach, _ = _
  refine Finset.prod_congr rfl fun w _ => ?_
  have hch := charpoly_quot_pow_eq_pow p w.2 (ramIdx p w.1) le_rfl a
  have happ : quotSpecGenEquivPiKp p (Ideal.Quotient.mk (spanSpecGen p) a) w =
      Ideal.Quotient.mk (w.1.asIdeal ^ ramIdx p w.1) a :=
    quotSpecGenEquivPi_apply p a w
  rw [happ]
  exact hch

/-! ## 3. Projection Formula at Finite `p` for `s = specGen p` -/

/-- Helper: any `u ∈ (QfFuncField F)ˣ` with `ord_w(u) = 0` for all `w ∈ placesOver p` can be
written as `d * u = a` with `d ∈ Polynomial F \ p.asIdeal` and `a ∈ QfAffRing F`. -/
private theorem exists_poly_denom_notMem_of_ord_zero_over {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    {u : (QfFuncField F)ˣ} (hu : ∀ w ∈ placesOver p, ordAt (Place.fin w) u = 0) :
    ∃ (d : Polynomial F) (a : QfAffRing F), d ∉ p.asIdeal ∧ a ≠ 0 ∧
      algebraMap (QfAffRing F) (QfFuncField F) (algebraMap (Polynomial F) (QfAffRing F) d) * u.val =
        algebraMap (QfAffRing F) (QfFuncField F) a := by
  let pbK := AdjoinRoot.powerBasis (qfPolyY_ratFunc_monic F).ne_zero
  have hdimK : pbK.dim = 3 := by simp [pbK, qfPolyY_ratFunc_natDegree]
  let bK : Module.Basis (Fin 3) (RatFunc F) (QfFuncField F) := pbK.basis.reindex (finCongr hdimK)
  let r0 := bK.repr u.val 0
  let r1 := bK.repr u.val 1
  let r2 := bK.repr u.val 2
  let d0 : Polynomial F := r0.denom * r1.denom * r2.denom
  have hd0_ne : d0 ≠ 0 := mul_ne_zero (mul_ne_zero (RatFunc.denom_ne_zero r0)
    (RatFunc.denom_ne_zero r1)) (RatFunc.denom_ne_zero r2)
  have hclear : ∀ r : RatFunc F, ∀ q : Polynomial F, r.denom ∣ q →
      ∃ n : Polynomial F, algebraMap (Polynomial F) (RatFunc F) q * r =
        algebraMap (Polynomial F) (RatFunc F) n := by
    rintro r q ⟨m, rfl⟩
    refine ⟨m * r.num, ?_⟩
    have hden_rf : algebraMap (Polynomial F) (RatFunc F) r.denom ≠ 0 :=
      fun h => RatFunc.denom_ne_zero r (IsFractionRing.injective _ _ (by rw [h, map_zero]))
    rw [map_mul, map_mul, mul_assoc]
    have hnd : algebraMap (Polynomial F) (RatFunc F) r.denom * r =
        algebraMap (Polynomial F) (RatFunc F) r.num := by
      calc algebraMap (Polynomial F) (RatFunc F) r.denom * r
          = algebraMap (Polynomial F) (RatFunc F) r.denom *
              (algebraMap (Polynomial F) (RatFunc F) r.num /
                algebraMap (Polynomial F) (RatFunc F) r.denom) := by rw [RatFunc.num_div_denom]
        _ = algebraMap (Polynomial F) (RatFunc F) r.num := mul_div_cancel₀ _ hden_rf
    rw [mul_comm (algebraMap (Polynomial F) (RatFunc F) r.denom), mul_assoc, mul_comm r, hnd]
  obtain ⟨n0, hn0⟩ := hclear r0 d0 ⟨r1.denom * r2.denom, by dsimp [d0]; ring⟩
  obtain ⟨n1, hn1⟩ := hclear r1 d0 ⟨r0.denom * r2.denom, by dsimp [d0]; ring⟩
  obtain ⟨n2, hn2⟩ := hclear r2 d0 ⟨r0.denom * r1.denom, by dsimp [d0]; ring⟩
  let a0 : QfAffRing F :=
    algebraMap (Polynomial F) (QfAffRing F) n0 +
    algebraMap (Polynomial F) (QfAffRing F) n1 * affX F +
    algebraMap (Polynomial F) (QfAffRing F) n2 * affX F ^ 2
  have ha0_eq : algebraMap (QfAffRing F) (QfFuncField F)
      (algebraMap (Polynomial F) (QfAffRing F) d0) * u.val =
      algebraMap (QfAffRing F) (QfFuncField F) a0 := by
    have hu_sum : u.val = algebraMap (RatFunc F) (QfFuncField F) r0 +
        algebraMap (RatFunc F) (QfFuncField F) r1 * algebraMap (QfAffRing F) (QfFuncField F) (affX F) +
        algebraMap (RatFunc F) (QfFuncField F) r2 * (algebraMap (QfAffRing F) (QfFuncField F) (affX F)) ^ 2 := by
      conv_lhs => rw [← bK.sum_repr u.val]
      rw [Fin.sum_univ_three]
      have hb0 : bK 0 = 1 := by simp [bK, pbK, AdjoinRoot.powerBasis_gen]
      have hb1 : bK 1 = algebraMap (QfAffRing F) (QfFuncField F) (affX F) := by
        simp [bK, pbK, AdjoinRoot.powerBasis_gen]; exact (affToFuncField_root F).symm
      have hb2 : bK 2 = (algebraMap (QfAffRing F) (QfFuncField F) (affX F)) ^ 2 := by
        simp [bK, pbK, AdjoinRoot.powerBasis_gen]; exact congrArg (· ^ 2) (affToFuncField_root F).symm
      rw [hb0, hb1, hb2, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_one]
    have htower : ∀ q : Polynomial F,
        algebraMap (QfAffRing F) (QfFuncField F) (algebraMap (Polynomial F) (QfAffRing F) q) =
        algebraMap (RatFunc F) (QfFuncField F) (algebraMap (Polynomial F) (RatFunc F) q) := fun q => by
      rw [← IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F) (QfFuncField F),
        IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (QfFuncField F)]
    rw [hu_sum, htower d0, mul_add, mul_add, ← map_mul, hn0, ← mul_assoc, ← map_mul, hn1,
      ← mul_assoc, ← map_mul, hn2]
    simp only [a0, map_add, map_mul, map_pow, htower]
  have ha0_ne : a0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha0_eq
    rcases mul_eq_zero.mp ha0_eq with hd | hu0
    · rw [← IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F) (QfFuncField F),
        IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (QfFuncField F)] at hd
      have h1 : algebraMap (Polynomial F) (RatFunc F) d0 = 0 :=
        (algebraMap (RatFunc F) (QfFuncField F)).injective (by rw [hd, map_zero])
      exact hd0_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rw [h1, map_zero]))
    · exact u.ne_zero hu0
  -- Strip the highest power of `specGen p` dividing `d0`
  have hfin_p : FiniteMultiplicity p.asIdeal (Ideal.span ({d0} : Set (Polynomial F))) :=
    FiniteMultiplicity.of_prime_left p.prime (mt Ideal.span_singleton_eq_bot.mp hd0_ne)
  let k := multiplicity p.asIdeal (Ideal.span ({d0} : Set (Polynomial F)))
  have hdvd : (specGen p) ^ k ∣ d0 := by
    have h1 : p.asIdeal ^ k ∣ Ideal.span ({d0} : Set (Polynomial F)) :=
      (hfin_p.pow_dvd_iff_le_multiplicity).mpr le_rfl
    conv_lhs at h1 => rw [asIdeal_eq_span_specGen p]
    rwa [Ideal.span_singleton_pow, Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton] at h1
  rcases hdvd with ⟨d, hd_eq⟩
  have hd_ne : d ≠ 0 := fun h => hd0_ne (by rw [hd_eq, h, mul_zero])
  have hd_notMem : d ∉ p.asIdeal := by
    intro hmem
    have hdvd1 : specGen p ∣ d := by
      rw [asIdeal_eq_span_specGen p, Ideal.mem_span_singleton] at hmem; exact hmem
    have hdvd_k1 : p.asIdeal ^ (k + 1) ∣ Ideal.span ({d0} : Set (Polynomial F)) := by
      rw [asIdeal_eq_span_specGen p, Ideal.span_singleton_pow, Ideal.dvd_iff_le,
        Ideal.span_singleton_le_span_singleton, pow_succ, hd_eq]
      exact mul_dvd_mul_left _ hdvd1
    have hle := (hfin_p.pow_dvd_iff_le_multiplicity).mp hdvd_k1
    omega
  -- Show `(specGen p)^k ∣ a0` in `QfAffRing F` by comparing valuations at all finite places `w`
  have hdvd_a0 : algebraMap (Polynomial F) (QfAffRing F) ((specGen p) ^ k) ∣ a0 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
    have hpk_ne : algebraMap (Polynomial F) (QfAffRing F) ((specGen p) ^ k) ≠ 0 := by
      intro h0
      have h1 := congrArg (algebraMap (QfAffRing F) (QfFuncField F)) h0
      rw [map_zero, ← IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F) (QfFuncField F),
        IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (QfFuncField F)] at h1
      have h2 : algebraMap (Polynomial F) (RatFunc F) ((specGen p) ^ k) = 0 :=
        (algebraMap (RatFunc F) (QfFuncField F)).injective (by rw [h1, map_zero])
      exact pow_ne_zero k (specGen_ne_zero p) (IsFractionRing.injective _ _ (by rw [h2, map_zero]))
    have hIpk_ne : Ideal.span ({algebraMap (Polynomial F) (QfAffRing F) ((specGen p) ^ k)} :
        Set (QfAffRing F)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hpk_ne
    have hIa0_ne : Ideal.span ({a0} : Set (QfAffRing F)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha0_ne
    have hle_div : idealDiv (Ideal.span ({algebraMap (Polynomial F) (QfAffRing F) ((specGen p) ^ k)} :
        Set (QfAffRing F))) hIpk_ne ≤ idealDiv (Ideal.span ({a0} : Set (QfAffRing F))) hIa0_ne := by
      intro v
      cases v with
      | inr _ => simp [idealDiv_apply_inf]
      | inl w =>
        simp only [idealDiv_apply_fin]
        rw [← ordAt_fin_algebraMap w hpk_ne, ← ordAt_fin_algebraMap w ha0_ne]
        by_cases hw : w ∈ placesOver p
        · have hd_ne_w : algebraMap (Polynomial F) (QfAffRing F) d ≠ 0 := by
            intro h0
            have hmem : algebraMap (Polynomial F) (QfAffRing F) d ∈ w.asIdeal := by rw [h0]; exact Ideal.zero_mem _
            have hunder : d ∈ (underPoly w).asIdeal := hmem
            rw [(mem_placesOver_iff p w).mp hw] at hunder
            exact hd_notMem hunder
          have hd0_ne_w : algebraMap (Polynomial F) (QfAffRing F) d0 ≠ 0 := by
            rw [hd_eq, map_mul]; exact mul_ne_zero hpk_ne hd_ne_w
          let u_a0 := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a0)
            (fun h => ha0_ne (affToFuncField_injective F (by rwa [map_zero])))
          let u_pk := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F)
              (algebraMap (Polynomial F) (QfAffRing F) ((specGen p) ^ k)))
            (fun h => hpk_ne (affToFuncField_injective F (by rwa [map_zero])))
          let u_d := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F)
              (algebraMap (Polynomial F) (QfAffRing F) d))
            (fun h => hd_ne_w (affToFuncField_injective F (by rwa [map_zero])))
          have heq_u : u_a0 = u_pk * u_d * u := by
            ext; change algebraMap (QfAffRing F) (QfFuncField F) a0 = _
            rw [← ha0_eq, hd_eq, map_mul, map_mul]; rfl
          have hord_d : ordAt (Place.fin w) u_d ≥ 0 := by
            rw [ordAt_fin_algebraMap w hd_ne_w]; exact Nat.cast_nonneg _
          change ordAt (Place.fin w) u_pk ≤ ordAt (Place.fin w) u_a0
          rw [heq_u, ordAt_mul, ordAt_mul, hu w hw, add_zero]
          omega
        · have hpk0 : ordAt (Place.fin w) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F)
              (algebraMap (Polynomial F) (QfAffRing F) ((specGen p) ^ k)))
              (fun h => hpk_ne (affToFuncField_injective F (by rwa [map_zero])))) = 0 := by
            rw [ordAt_fin_algebraMap w hpk_ne]
            have hspan_pk : Ideal.span ({algebraMap (Polynomial F) (QfAffRing F) ((specGen p) ^ k)} :
                Set (QfAffRing F)) = spanSpecGen p ^ k := by
              rw [map_pow, spanSpecGen, Ideal.span_singleton_pow]
            rw [hspan_pk, multiplicity_pow w.prime]
            have h0 : multiplicity w.asIdeal (spanSpecGen p) = 0 := ramIdx_eq_zero_of_notMem hw
            rw [h0, mul_zero]; rfl
          rw [hpk0, ordAt_fin_algebraMap w ha0_ne]
          exact Nat.cast_nonneg _
    -- Convert `idealDiv I ≤ idealDiv J` into `I ∣ J` via prime factorization
    rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hIpk_ne,
      ← Ideal.finprod_heightOneSpectrum_pow_multiplicity hIa0_ne]
    have hIpk_ne0 : Ideal.span ({algebraMap (Polynomial F) (QfAffRing F) ((specGen p) ^ k)} :
        Set (QfAffRing F)) ≠ 0 := by rwa [Ideal.zero_eq_bot]
    have hIa0_ne0 : Ideal.span ({a0} : Set (QfAffRing F)) ≠ 0 := by rwa [Ideal.zero_eq_bot]
    let S := (Ideal.finite_factors hIpk_ne0).toFinset ∪ (Ideal.finite_factors hIa0_ne0).toFinset
    have hprod1 : ∏ᶠ w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F),
        w.asIdeal ^ multiplicity w.asIdeal (Ideal.span ({algebraMap (Polynomial F) (QfAffRing F) ((specGen p) ^ k)} : Set (QfAffRing F))) =
        ∏ w ∈ S, w.asIdeal ^ multiplicity w.asIdeal (Ideal.span ({algebraMap (Polynomial F) (QfAffRing F) ((specGen p) ^ k)} : Set (QfAffRing F))) :=
      finprod_eq_prod_of_mulSupport_subset _ fun w hw => by
        rw [Function.mem_mulSupport] at hw
        rw [Finset.mem_coe, Finset.mem_union]; left
        rw [Set.Finite.mem_toFinset]
        by_contra hndvd; exact hw (by rw [multiplicity_eq_zero_of_not_dvd hndvd, pow_zero])
    have hprod2 : ∏ᶠ w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F),
        w.asIdeal ^ multiplicity w.asIdeal (Ideal.span ({a0} : Set (QfAffRing F))) =
        ∏ w ∈ S, w.asIdeal ^ multiplicity w.asIdeal (Ideal.span ({a0} : Set (QfAffRing F))) :=
      finprod_eq_prod_of_mulSupport_subset _ fun w hw => by
        rw [Function.mem_mulSupport] at hw
        rw [Finset.mem_coe, Finset.mem_union]; right
        rw [Set.Finite.mem_toFinset]
        by_contra hndvd; exact hw (by rw [multiplicity_eq_zero_of_not_dvd hndvd, pow_zero])
    rw [hprod1, hprod2]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun w _ => ?_
    have hw_le := hle_div (Place.fin w)
    simp only [idealDiv_apply_fin, Nat.cast_le] at hw_le
    exact pow_dvd_pow w.asIdeal hw_le
  rcases hdvd_a0 with ⟨a, ha_eq⟩
  have ha_ne : a ≠ 0 := fun h => ha0_ne (by rw [ha_eq, h, mul_zero])
  refine ⟨d, a, hd_notMem, ha_ne, ?_⟩
  have hpk_ff : algebraMap (QfAffRing F) (QfFuncField F)
      (algebraMap (Polynomial F) (QfAffRing F) ((specGen p) ^ k)) ≠ 0 := by
    intro h0
    rw [← IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F) (QfFuncField F),
      IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (QfFuncField F)] at h0
    have h1 : algebraMap (Polynomial F) (RatFunc F) ((specGen p) ^ k) = 0 :=
      (algebraMap (RatFunc F) (QfFuncField F)).injective (by rw [h0, map_zero])
    exact pow_ne_zero k (specGen_ne_zero p) (IsFractionRing.injective _ _ (by rw [h1, map_zero]))
  apply mul_left_cancel₀ hpk_ff
  rw [← mul_assoc, ← map_mul, ← map_mul, ← hd_eq, ha0_eq, ha_eq, map_mul]

/-- Projection formula at finite `p` for `s = specGen p` and `u` a unit at every `w ∈ placesOver p`. -/
theorem prod_tameSym_fin_ofRF_specGen_of_ord_zero {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    {u : (QfFuncField F)ˣ} (hu : ∀ w ∈ placesOver p, ordAt (Place.fin w) u = 0) :
    let uSpec : (RatFunc F)ˣ := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen p))
      (fun h => specGen_ne_zero p (IsFractionRing.injective _ _ (by rw [h, map_zero])))
    ∏ w ∈ placesOver p, tameSym (Place.fin w) u (ofRF uSpec) =
      tameSymRF (PlaceRF.fin p) (normU u) uSpec := by
  intro uSpec
  obtain ⟨d, a, hd_notMem, ha_ne, hdu⟩ := exists_poly_denom_notMem_of_ord_zero_over p hu
  have hd_ne : d ≠ 0 := fun h => hd_notMem (h ▸ p.asIdeal.zero_mem)
  have hord_Nu : ordRF (PlaceRF.fin p) (normU u) = 0 := by
    rw [← sum_inertiaIdx_mul_ordAt_eq_ordRF_norm p u]
    exact Finset.sum_eq_zero fun w hw => by rw [hu w hw, mul_zero]
  have ho_uSpec : ordRF (PlaceRF.fin p) uSpec = 1 := ordRF_fin_specGen_self p
  have ho_ofSpec : ∀ w ∈ placesOver p, ordAt (Place.fin w) (ofRF uSpec) = (ramIdx p w : ℤ) :=
    fun w hw => by rw [ordAt_fin_ofRF hw, ho_uSpec, mul_one]
  have hlhs : ∏ w ∈ placesOver p, tameSym (Place.fin w) u (ofRF uSpec) =
      ∏ w ∈ placesOver p, (normRes (Place.fin w) u.val) ^ ramIdx p w := by
    refine Finset.prod_congr rfl fun w hw => ?_
    simp only [tameSym, hu w hw, ho_ofSpec w hw, zero_mul, zpow_zero, one_pow, one_mul, neg_zero,
      mul_one]
    rw [normRes_zpow (Place.fin w) (hu w hw), zpow_natCast]
  have hrhs : tameSymRF (PlaceRF.fin p) (normU u) uSpec =
      normResRF (PlaceRF.fin p) (normU u).val := by
    simp only [tameSymRF, hord_Nu, ho_uSpec, zpow_zero, one_pow, one_mul, neg_zero,
      zpow_one, mul_one]
  rw [hlhs, hrhs]
  -- Compute both sides via `d * u = a`
  have hd_not_w : ∀ w ∈ placesOver p, algebraMap (Polynomial F) (QfAffRing F) d ∉ w.asIdeal := by
    intro w hw hmem
    have hunder : d ∈ (underPoly w).asIdeal := hmem
    rw [(mem_placesOver_iff p w).mp hw] at hunder
    exact hd_notMem hunder
  have hres_u : ∀ w ∈ placesOver p,
      normRes (Place.fin w) u.val * Algebra.norm F (Ideal.Quotient.mk w.asIdeal
        (algebraMap (Polynomial F) (QfAffRing F) d)) =
      Algebra.norm F (Ideal.Quotient.mk w.asIdeal a) := by
    intro w hw
    have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    have h1 := resAtFin_eq_of_mul w (hd_not_w w hw) hdu
    have hmk_d : Ideal.Quotient.mk w.asIdeal (algebraMap (Polynomial F) (QfAffRing F) d) ≠ 0 :=
      mt Ideal.Quotient.eq_zero_iff_mem.mp (hd_not_w w hw)
    simp only [normRes, h1, ← map_mul, mul_assoc, inv_mul_cancel₀ hmk_d, mul_one]
  have hprod_mul : (∏ w ∈ placesOver p, (normRes (Place.fin w) u.val) ^ ramIdx p w) *
      (∏ w ∈ placesOver p, (Algebra.norm F (Ideal.Quotient.mk w.asIdeal
        (algebraMap (Polynomial F) (QfAffRing F) d))) ^ ramIdx p w) =
      ∏ w ∈ placesOver p, (Algebra.norm F (Ideal.Quotient.mk w.asIdeal a)) ^ ramIdx p w := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [← mul_pow, hres_u w hw]
  rw [prod_norm_pow_eq_polyNorm_intNorm p (algebraMap (Polynomial F) (QfAffRing F) d),
    prod_norm_pow_eq_polyNorm_intNorm p a] at hprod_mul
  have hnorm_eq : algebraMap (Polynomial F) (RatFunc F)
      (Algebra.intNorm (Polynomial F) (QfAffRing F) (algebraMap (Polynomial F) (QfAffRing F) d)) *
      (normU u).val =
      algebraMap (Polynomial F) (RatFunc F) (Algebra.intNorm (Polynomial F) (QfAffRing F) a) := by
    rw [algebraMap_intNorm_eq_norm, algebraMap_intNorm_eq_norm]
    change qfFuncFieldNorm F _ * qfFuncFieldNorm F u.val = _
    rw [← map_mul, hdu]
  have hint_d : Algebra.intNorm (Polynomial F) (QfAffRing F)
      (algebraMap (Polynomial F) (QfAffRing F) d) = d ^ 3 := by
    rw [Algebra.intNorm_eq_norm, Algebra.norm_algebraMap]
    let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
    have hdim : Module.finrank (Polynomial F) (QfAffRing F) = 3 := by
      rw [Module.finrank_eq_card_basis pbA.basis, Fintype.card_fin, AdjoinRoot.powerBasis'_dim,
        qfPolyY_natDegree]
    rw [hdim]
  have hd3_notMem : d ^ 3 ∉ p.asIdeal := fun h => hd_notMem (p.isPrime.mem_of_pow_mem 3 h)
  have hres_Nu : normResRF (PlaceRF.fin p) (normU u).val * polyNorm (specGen p) (d ^ 3) =
      polyNorm (specGen p) (Algebra.intNorm (Polynomial F) (QfAffRing F) a) := by
    rw [hint_d] at hnorm_eq
    have h1 := resAtRF_eq_of_mul p hd3_notMem hnorm_eq
    have hmk_d3 : Ideal.Quotient.mk p.asIdeal (d ^ 3) ≠ 0 :=
      mt Ideal.Quotient.eq_zero_iff_mem.mp hd3_notMem
    have h2 : normResRF (PlaceRF.fin p) (normU u).val * normResRF (PlaceRF.fin p)
        (algebraMap (Polynomial F) (RatFunc F) (d ^ 3)) =
        normResRF (PlaceRF.fin p) (algebraMap (Polynomial F) (RatFunc F)
          (Algebra.intNorm (Polynomial F) (QfAffRing F) a)) := by
      simp only [normResRF, h1, resAtRF_algebraMap, ← map_mul, mul_assoc, inv_mul_cancel₀ hmk_d3,
        mul_one]
    rwa [normResRF_fin_algebraMap, normResRF_fin_algebraMap] at h2
  have hpd3_ne : polyNorm (specGen p) (d ^ 3) ≠ 0 := by
    rw [← normResRF_fin_algebraMap, normResRF, resAtRF_algebraMap]
    have : Module.Finite F (Polynomial F ⧸ p.asIdeal) := by
      rw [asIdeal_eq_span_specGen p]; exact polyQuot_finiteDimensional (specGen_ne_zero p)
    exact (Algebra.norm_eq_zero_iff.not).mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp hd3_notMem)
  rw [hint_d] at hprod_mul
  exact mul_right_cancel₀ hpd3_ne (hprod_mul.trans hres_Nu.symm)

/-- Projection formula at finite `p` for `f = ofRF uSpec` and `s = uSpec`. -/
theorem prod_tameSym_fin_ofRF_specGen_self {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :
    let uSpec : (RatFunc F)ˣ := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen p))
      (fun h => specGen_ne_zero p (IsFractionRing.injective _ _ (by rw [h, map_zero])))
    ∏ w ∈ placesOver p, tameSym (Place.fin w) (ofRF uSpec) (ofRF uSpec) =
      tameSymRF (PlaceRF.fin p) (normU (ofRF uSpec)) uSpec := by
  intro uSpec
  have ho_uSpec : ordRF (PlaceRF.fin p) uSpec = 1 := ordRF_fin_specGen_self p
  have hnorm_self : normU (ofRF uSpec) = uSpec ^ 3 := by
    ext
    change qfFuncFieldNorm F (algebraMap (RatFunc F) (QfFuncField F) uSpec.val) = uSpec.val ^ 3
    rw [qfFuncFieldNorm, Algebra.norm_algebraMap, qfFuncField_finrank]
  have hlhs : ∏ w ∈ placesOver p, tameSym (Place.fin w) (ofRF uSpec) (ofRF uSpec) =
      (-1 : F) ^ ((∑ w ∈ placesOver p, ramIdx p w * inertiaIdx w) * (specGen p).natDegree) := by
    have hstep : ∀ w ∈ placesOver p, tameSym (Place.fin w) (ofRF uSpec) (ofRF uSpec) =
        (-1 : F) ^ (ramIdx p w * inertiaIdx w * (specGen p).natDegree) := by
      intro w hw
      have how : ordAt (Place.fin w) (ofRF uSpec) = (ramIdx p w : ℤ) := by
        rw [ordAt_fin_ofRF hw, ho_uSpec, mul_one]
      have hmul1 : ofRF uSpec ^ (ramIdx p w : ℤ) * ofRF uSpec ^ (-(ramIdx p w : ℤ)) = 1 := by
        rw [← zpow_add, add_neg_cancel, zpow_zero]
      simp only [tameSym, how, hmul1, Units.val_one, normRes_one, mul_one]
      rw [neg_one_zpow_sq, zpow_natCast, ← pow_mul, placeDeg_fin_eq_mul_inertiaIdx hw, placeDegRF]
      congr 1; ring
    rw [Finset.prod_congr rfl hstep, Finset.sum_mul, Finset.prod_pow_eq_pow_sum]
  rw [hlhs, sum_ramIdx_mul_inertiaIdx_eq_three p, hnorm_self]
  have ho3 : ordRF (PlaceRF.fin p) (uSpec ^ 3) = 3 := by
    rw [ordRF_pow, ho_uSpec]; norm_num
  have hmul1 : (uSpec ^ 3) ^ (1 : ℤ) * uSpec ^ (-(3 : ℤ)) = 1 := by
    rw [zpow_one, ← zpow_natCast uSpec 3, ← zpow_add]; norm_num
  simp only [tameSymRF, ho3, ho_uSpec, mul_one, hmul1, Units.val_one, normResRF_one, placeDegRF]
  rw [pow_mul]
  congr 1
  exact (zpow_natCast (-1 : F) 3).symm

/-- Helper (Steps 1-5 of `prod_tameSym_fin_ofRF_specGen_unif_f1`): produces the characteristic
polynomial `P` of `π` over `F[Y]` and its reduced cofactor `Q` over `k_p` with exact norm. -/
private lemma unif_f1_ch_poly {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)} (hw : w ∈ placesOver p)
    (hf1 : inertiaIdx w = 1) {π : QfAffRing F} (hπ : π ≠ 0)
    (hπ_w : ordAt (Place.fin w) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
      (fun h => hπ (affToFuncField_injective F (by rwa [map_zero])))) = 1) :
    let uπ : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
      (fun h => hπ (affToFuncField_injective F (by rwa [map_zero])))
    let e : ℕ := ramIdx p w
    ∃ (P : Polynomial (Polynomial F)) (Q : Polynomial (Polynomial F ⧸ p.asIdeal)),
      P.coeff 0 = -Algebra.intNorm (Polynomial F) (QfAffRing F) π ∧
      (∑ j ∈ Finset.range 4, algebraMap (Polynomial F) (QfAffRing F) (P.coeff j) * π ^ j = 0) ∧
      (∀ j < e, specGen p ∣ P.coeff j) ∧
      Ideal.Quotient.mk p.asIdeal (P.coeff e) = Q.coeff 0 ∧
      Algebra.norm F (Q.coeff 0) =
        (-1 : F) ^ ((3 - e) * (specGen p).natDegree) *
          ∏ v ∈ (placesOver p).erase w, (normRes (Place.fin v) uπ.val) ^ ramIdx p v := by
  intro uπ e
  have he_le : e ≤ 3 := by
    have hsum := sum_ramIdx_mul_inertiaIdx_eq_three p
    have hle := Finset.single_le_sum (f := fun v => ramIdx p v * inertiaIdx v)
      (fun _ _ => Nat.zero_le _) hw
    rw [hf1, mul_one] at hle
    omega
  -- Step 1: 3x3 characteristic polynomial `P = M.charpoly` over `Polynomial F`
  let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
  have hdimA : pbA.dim = 3 := by simp [pbA, qfPolyY_natDegree]
  let bA : Module.Basis (Fin 3) (Polynomial F) (QfAffRing F) := pbA.basis.reindex (finCongr hdimA)
  let M : Matrix (Fin 3) (Fin 3) (Polynomial F) := Algebra.leftMulMatrix bA π
  let P : Polynomial (Polynomial F) := M.charpoly
  have hP_deg : P.natDegree = 3 := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hP_c0 : P.coeff 0 = -Algebra.intNorm (Polynomial F) (QfAffRing F) π := by
    have hdet := Matrix.det_eq_sign_charpoly_coeff M
    rw [Fintype.card_fin] at hdet
    have hdet' : M.det = Algebra.intNorm (Polynomial F) (QfAffRing F) π := by
      rw [Algebra.intNorm_eq_norm, Algebra.norm_eq_matrix_det bA]
    rw [hdet'] at hdet
    have hsign : (-1 : Polynomial F) ^ 3 = -1 := by norm_num
    rw [hsign, neg_one_mul] at hdet
    linear_combination hdet
  -- Step 2: Cayley-Hamilton `π^3 + c₂ π^2 + c₁ π + c₀ = 0` in `QfAffRing F`
  have hCH : ∑ j ∈ Finset.range 4, algebraMap (Polynomial F) (QfAffRing F) (P.coeff j) * π ^ j = 0 := by
    have hMat0 : Polynomial.aeval M P = 0 := Matrix.aeval_self_charpoly M
    have halg_lm : ∀ c : Polynomial F,
        Algebra.leftMulMatrix bA (algebraMap (Polynomial F) (QfAffRing F) c) =
          c • (1 : Matrix (Fin 3) (Fin 3) (Polynomial F)) := by
      intro c
      funext i j
      rw [Algebra.leftMulMatrix_eq_repr_mul, ← Algebra.smul_def, map_smul, Finsupp.smul_apply,
        bA.repr_self, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Finsupp.single_apply]
      by_cases h : j = i
      · subst h; simp
      · have h' : i ≠ j := Ne.symm h
        simp [h, h']
    have hhom : ∀ Q : Polynomial (Polynomial F),
        Algebra.leftMulMatrix bA (Polynomial.aeval π Q) = Polynomial.aeval M Q := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add Q1 Q2 ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
      | monomial n c =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
          halg_lm c, Algebra.algebraMap_eq_smul_one]
    have haeval0 : Polynomial.aeval π P = 0 := by
      have hlm : Algebra.leftMulMatrix bA (Polynomial.aeval π P) = 0 := by rw [hhom, hMat0]
      have hmul1 : Polynomial.aeval π P * (1 : QfAffRing F) = 0 := by
        have hrepr := congrArg (fun N : Matrix (Fin 3) (Fin 3) (Polynomial F) =>
          ∑ i : Fin 3, (N.mulVec (bA.repr 1) i) • bA i) hlm
        have hlhs : ∑ i : Fin 3,
            ((Algebra.leftMulMatrix bA (Polynomial.aeval π P)).mulVec (bA.repr 1) i) • bA i =
            Polynomial.aeval π P * 1 := by
          have hmv : (Algebra.leftMulMatrix bA (Polynomial.aeval π P)).mulVec (bA.repr 1) =
              bA.repr (Polynomial.aeval π P * 1) := by
            funext i
            rw [Matrix.mulVec, dotProduct]
            have h1 := bA.sum_repr (1 : QfAffRing F)
            have h2 : Polynomial.aeval π P * 1 =
                ∑ j : Fin 3, (bA.repr 1 j) • (Polynomial.aeval π P * bA j) := by
              conv_lhs => rw [← h1]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [Algebra.mul_smul_comm]
            rw [h2, map_sum, Finset.sum_apply']
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Algebra.leftMulMatrix_eq_repr_mul,
              mul_comm]
          rw [hmv]; exact bA.sum_repr _
        rw [hlhs, Matrix.zero_mulVec] at hrepr
        simpa using hrepr
      simpa using hmul1
    rw [Polynomial.aeval_eq_sum_range' (by omega : P.natDegree < 4)] at haeval0
    simpa [Algebra.smul_def] using haeval0
  -- Step 3: Factor `P.map mk_p = X^e * Q` via `charpoly_map_eq_prod_over_places`
  let S_oth : Finset ↥(placesOver p) := (placesOver p).attach.erase ⟨w, hw⟩
  let charPolyAt : ↥(placesOver p) → Polynomial (Polynomial F ⧸ p.asIdeal) := fun v =>
    let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ v.1.asIdeal) :=
      quotKpAlgebra p v.1.asIdeal (spanSpecGen_le_of_mem_placesOver v.2)
    have : FiniteDimensional (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ v.1.asIdeal) := by
      have := quotKpAlgebra_isScalarTower p v.1.asIdeal (spanSpecGen_le_of_mem_placesOver v.2)
      have : Module.Finite F (QfAffRing F ⧸ v.1.asIdeal) :=
        qfAffRing_quot_finite_of_ne_bot v.1.asIdeal v.1.ne_bot
      exact Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p.asIdeal) _
    (Algebra.lmul (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ v.1.asIdeal)
      (Ideal.Quotient.mk v.1.asIdeal π)).charpoly
  have hch_w : charPolyAt ⟨w, hw⟩ = Polynomial.X := by
    let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) :=
      quotKpAlgebra p w.asIdeal (spanSpecGen_le_of_mem_placesOver hw)
    have : FiniteDimensional (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) := by
      have := quotKpAlgebra_isScalarTower p w.asIdeal (spanSpecGen_le_of_mem_placesOver hw)
      have : Module.Finite F (QfAffRing F ⧸ w.asIdeal) :=
        qfAffRing_quot_finite_of_ne_bot w.asIdeal w.ne_bot
      exact Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p.asIdeal) _
    have hπ_mem : π ∈ w.asIdeal := by
      rw [ordAt_fin_algebraMap w hπ] at hπ_w
      have hfin := FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hπ)
      have hdvd := (hfin.pow_dvd_iff_le_multiplicity).mpr (by omega : 1 ≤ multiplicity _ _)
      rwa [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd
    have hmk0 : Ideal.Quotient.mk w.asIdeal π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπ_mem
    have hfin1 : Module.finrank (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) = 1 := by
      rw [finrank_quotKp_eq_inertiaIdx hw, hf1]
    let b1 := (Module.finBasis (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal)).reindex
      (finCongr hfin1)
    change (Algebra.lmul (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal)
      (Ideal.Quotient.mk w.asIdeal π)).charpoly = Polynomial.X
    rw [hmk0, map_zero, ← LinearMap.charpoly_toMatrix _ b1, map_zero]
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one]
    simp
  let Q : Polynomial (Polynomial F ⧸ p.asIdeal) := ∏ v ∈ S_oth, (charPolyAt v) ^ ramIdx p v.1
  have hP_map : P.map (Ideal.Quotient.mk p.asIdeal) = Polynomial.X ^ e * Q := by
    have hfac := charpoly_map_eq_prod_over_places p π
    have hw_mem : (⟨w, hw⟩ : ↥(placesOver p)) ∈ (placesOver p).attach := Finset.mem_attach _ _
    rw [← Finset.mul_prod_erase _ _ hw_mem] at hfac
    simpa only [P, M, bA, pbA, charPolyAt, hch_w, S_oth, Q, e] using hfac
  -- Step 4: Extract `specGen p ∣ P.coeff j` for `j < e` and `mk_p (P.coeff e) = Q.coeff 0`
  have hcoeff_lt : ∀ j < e, specGen p ∣ P.coeff j := by
    intro j hj
    have hc := congrArg (fun R => R.coeff j) hP_map
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow_mul'] at hc
    rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hj))] at hc
    rw [← Ideal.mem_span_singleton, ← asIdeal_eq_span_specGen p, ← Ideal.Quotient.eq_zero_iff_mem]
    exact hc
  have hcoeff_e : Ideal.Quotient.mk p.asIdeal (P.coeff e) = Q.coeff 0 := by
    have hc := congrArg (fun R => R.coeff e) hP_map
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow_mul'] at hc
    simpa using hc
  -- Step 5: Compute `Algebra.norm F (Q.coeff 0)`
  have hQ0_norm : Algebra.norm F (Q.coeff 0) =
      (-1 : F) ^ ((3 - e) * (specGen p).natDegree) *
        ∏ v ∈ (placesOver p).erase w, (normRes (Place.fin v) uπ.val) ^ ramIdx p v := by
    have hcoeff0_prod : ∀ (T : Finset ↥(placesOver p)),
        (∏ v ∈ T, (charPolyAt v) ^ ramIdx p v.1).coeff 0 =
          ∏ v ∈ T, ((charPolyAt v).coeff 0) ^ ramIdx p v.1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mul_coeff_zero, ih]
        congr 1
        simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]
    rw [show Q = ∏ v ∈ S_oth, (charPolyAt v) ^ ramIdx p v.1 from rfl, hcoeff0_prod, map_prod]
    have hfactor : ∀ v : ↥(placesOver p),
        Algebra.norm F (((charPolyAt v).coeff 0) ^ ramIdx p v.1) =
          (-1 : F) ^ (ramIdx p v.1 * inertiaIdx v.1 * (specGen p).natDegree) *
            (normRes (Place.fin v.1) uπ.val) ^ ramIdx p v.1 := by
      intro v
      let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ v.1.asIdeal) :=
        quotKpAlgebra p v.1.asIdeal (spanSpecGen_le_of_mem_placesOver v.2)
      have := quotKpAlgebra_isScalarTower p v.1.asIdeal (spanSpecGen_le_of_mem_placesOver v.2)
      have : Module.Finite F (Polynomial F ⧸ p.asIdeal) := by
        rw [asIdeal_eq_span_specGen p]; exact polyQuot_finiteDimensional (specGen_ne_zero p)
      have : Module.Finite F (QfAffRing F ⧸ v.1.asIdeal) :=
        qfAffRing_quot_finite_of_ne_bot v.1.asIdeal v.1.ne_bot
      have : FiniteDimensional (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ v.1.asIdeal) :=
        Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p.asIdeal) _
      let bv := Module.finBasis (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ v.1.asIdeal)
      have hdet := Matrix.det_eq_sign_charpoly_coeff
        (LinearMap.toMatrix bv bv (Algebra.lmul (Polynomial F ⧸ p.asIdeal)
          (QfAffRing F ⧸ v.1.asIdeal) (Ideal.Quotient.mk v.1.asIdeal π)))
      rw [LinearMap.charpoly_toMatrix, LinearMap.det_toMatrix, Fintype.card_fin,
        finrank_quotKp_eq_inertiaIdx v.2, ← Algebra.norm_apply] at hdet
      have hc0_v : (charPolyAt v).coeff 0 =
          (-1 : Polynomial F ⧸ p.asIdeal) ^ inertiaIdx v.1 *
            Algebra.norm (Polynomial F ⧸ p.asIdeal) (Ideal.Quotient.mk v.1.asIdeal π) := by
        have hsq : (-1 : Polynomial F ⧸ p.asIdeal) ^ inertiaIdx v.1 *
            (-1 : Polynomial F ⧸ p.asIdeal) ^ inertiaIdx v.1 = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (charPolyAt v).coeff 0
            = (-1) ^ inertiaIdx v.1 * ((-1) ^ inertiaIdx v.1 * (charPolyAt v).coeff 0) := by
              rw [← mul_assoc, hsq, one_mul]
          _ = (-1) ^ inertiaIdx v.1 *
              Algebra.norm (Polynomial F ⧸ p.asIdeal) (Ideal.Quotient.mk v.1.asIdeal π) := by
              rw [← hdet]
      rw [hc0_v, map_pow, map_mul, map_pow]
      have hm1 : Algebra.norm F (-1 : Polynomial F ⧸ p.asIdeal) = (-1 : F) ^ (specGen p).natDegree := by
        have h1 : (-1 : Polynomial F ⧸ p.asIdeal) = algebraMap F (Polynomial F ⧸ p.asIdeal) (-1) := by simp
        rw [h1, Algebra.norm_algebraMap, ← placeDegRF_fin_eq_finrank p, placeDegRF]
      have hnr_v : Algebra.norm F (Algebra.norm (Polynomial F ⧸ p.asIdeal)
          (Ideal.Quotient.mk v.1.asIdeal π)) = normRes (Place.fin v.1) uπ.val := by
        rw [Algebra.norm_norm (R := F) (S := Polynomial F ⧸ p.asIdeal)]
        simp only [normRes, uπ, Units.val_mk0, resAtFin_algebraMap]
      rw [hm1, hnr_v, mul_pow, ← pow_mul, ← pow_mul]
      congr 1; congr 1; ring
    rw [Finset.prod_congr rfl (fun v _ => hfactor v), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    have hsum_oth : ∑ v ∈ S_oth, ramIdx p v.1 * inertiaIdx v.1 * (specGen p).natDegree =
        (3 - e) * (specGen p).natDegree := by
      have h1 : ∑ v ∈ S_oth, ramIdx p v.1 * inertiaIdx v.1 = 3 - e := by
        have htot := sum_ramIdx_mul_inertiaIdx_eq_three p
        have hw_mem : (⟨w, hw⟩ : ↥(placesOver p)) ∈ (placesOver p).attach := Finset.mem_attach _ _
        have htot' : ∑ v ∈ (placesOver p).attach, ramIdx p v.1 * inertiaIdx v.1 = 3 := by
          rw [Finset.sum_attach (placesOver p) (fun v => ramIdx p v * inertiaIdx v), htot]
        have hadd := Finset.add_sum_erase (placesOver p).attach
          (fun v : ↥(placesOver p) => ramIdx p v.1 * inertiaIdx v.1) hw_mem
        rw [htot', hf1, mul_one] at hadd
        change e + ∑ v ∈ S_oth, ramIdx p v.1 * inertiaIdx v.1 = 3 at hadd
        omega
      rw [← Finset.sum_mul, h1]
    rw [hsum_oth]
    have hprod_erase : ∏ v ∈ S_oth, (normRes (Place.fin v.1) uπ.val) ^ ramIdx p v.1 =
        ∏ v ∈ (placesOver p).erase w, (normRes (Place.fin v) uπ.val) ^ ramIdx p v := by
      refine Finset.prod_nbij Subtype.val ?_ ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_erase]
        refine ⟨fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h), v.2⟩
      · intro v1 _ v2 _ h; exact Subtype.ext h
      · intro v hv
        rw [Finset.mem_coe, Finset.mem_erase] at hv
        exact ⟨⟨v, hv.2⟩, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hv.1 (congrArg Subtype.val h),
          Finset.mem_attach _ _⟩), rfl⟩
      · intro _ _; rfl
    exact congrArg (((-1 : F) ^ ((3 - e) * (specGen p).natDegree)) * ·) hprod_erase
  exact ⟨P, Q, hP_c0, hCH, hcoeff_lt, hcoeff_e, hQ0_norm⟩

/-- Uniform Cayley-Hamilton proof for a local uniformizer `π` at `w ∈ placesOver p` with
`inertiaIdx w = 1` (covering ALL ramification indices `e = ramIdx p w ∈ {1, 2, 3}`!). -/
theorem prod_tameSym_fin_ofRF_specGen_unif_f1 {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)} (hw : w ∈ placesOver p)
    (hf1 : inertiaIdx w = 1) {π : QfAffRing F} (hπ : π ≠ 0)
    (hπ_w : ordAt (Place.fin w) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
      (fun h => hπ (affToFuncField_injective F (by rwa [map_zero])))) = 1)
    (hπ_oth : ∀ v ∈ placesOver p, v ≠ w →
      ordAt (Place.fin v) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
        (fun h => hπ (affToFuncField_injective F (by rwa [map_zero])))) = 0) :
    let uSpec : (RatFunc F)ˣ := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen p))
      (fun h => specGen_ne_zero p (IsFractionRing.injective _ _ (by rw [h, map_zero])))
    let uπ : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
      (fun h => hπ (affToFuncField_injective F (by rwa [map_zero])))
    ∏ v ∈ placesOver p, tameSym (Place.fin v) uπ (ofRF uSpec) =
      tameSymRF (PlaceRF.fin p) (normU uπ) uSpec := by
  intro uSpec uπ
  let e : ℕ := ramIdx p w
  have he_pos : 1 ≤ e := ramIdx_pos hw
  have he_le : e ≤ 3 := by
    have hsum := sum_ramIdx_mul_inertiaIdx_eq_three p
    have hle := Finset.single_le_sum (f := fun v => ramIdx p v * inertiaIdx v)
      (fun _ _ => Nat.zero_le _) hw
    rw [hf1, mul_one] at hle
    omega
  have ho_uSpec : ordRF (PlaceRF.fin p) uSpec = 1 := ordRF_fin_specGen_self p
  have ho_ofSpec : ∀ v ∈ placesOver p, ordAt (Place.fin v) (ofRF uSpec) = (ramIdx p v : ℤ) :=
    fun v hv => by rw [ordAt_fin_ofRF hv, ho_uSpec, mul_one]
  obtain ⟨P, Q, hP_c0, hCH, hcoeff_lt, hcoeff_e, hQ0_norm⟩ :=
    unif_f1_ch_poly p hw hf1 hπ hπ_w
  -- Step 6: Divide Cayley-Hamilton by `ofRF uSpec` and take `resAtFin w`!
  have hres_CH :
      let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) :=
        quotKpAlgebra p w.asIdeal (spanSpecGen_le_of_mem_placesOver hw)
      resAtFin w (ofRF (normU uπ * uSpec⁻¹)).val =
        algebraMap (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) (Q.coeff 0) *
          resAtFin w (uπ ^ (e : ℤ) * (ofRF uSpec)⁻¹).val := by
    let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) :=
      quotKpAlgebra p w.asIdeal (spanSpecGen_le_of_mem_placesOver hw)
    let term : ℕ → QfFuncField F := fun j =>
      algebraMap (QfAffRing F) (QfFuncField F)
        (algebraMap (Polynomial F) (QfAffRing F) (P.coeff j) * π ^ j) * (ofRF uSpec)⁻¹.val
    have hsum_term : ∑ j ∈ Finset.range 4, term j = 0 := by
      have h1 := congrArg (fun z => algebraMap (QfAffRing F) (QfFuncField F) z * (ofRF uSpec)⁻¹.val) hCH
      rw [map_zero, zero_mul, map_sum, Finset.sum_mul] at h1
      exact h1
    have hterm_nn : ∀ j ∈ Finset.range 4, ∀ h0 : term j ≠ 0,
        0 ≤ ordAt (Place.fin w) (Units.mk0 (term j) h0) := by
      intro j hj h0
      have hcj : P.coeff j ≠ 0 := by
        intro hc0; apply h0; dsimp only [term]; rw [hc0, map_zero, zero_mul, map_zero, zero_mul]
      have hcj_aff : algebraMap (Polynomial F) (QfAffRing F) (P.coeff j) ≠ 0 := by
        intro hc0; apply h0; dsimp only [term]; rw [hc0, zero_mul, map_zero, zero_mul]
      let u_cj := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F)
          (algebraMap (Polynomial F) (QfAffRing F) (P.coeff j)))
        (fun h => hcj_aff (affToFuncField_injective F (h.trans (map_zero _).symm)))
      have hu_t : Units.mk0 (term j) h0 = u_cj * uπ ^ j * (ofRF uSpec)⁻¹ := by
        ext
        dsimp only [term, u_cj, uπ]
        simp only [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
          map_mul, map_pow]
      rw [hu_t, ordAt_mul, ordAt_mul, ordAt_pow, ordAt_inv, hπ_w, ho_ofSpec w hw, mul_one]
      change 0 ≤ ordAt (Place.fin w) u_cj + (j : ℤ) + -(e : ℤ)
      by_cases hje : j < e
      · obtain ⟨q, hq⟩ := hcoeff_lt j hje
        have hq_ne : q ≠ 0 := fun h => hcj (by rw [hq, h, mul_zero])
        have hcj_ord : (e : ℤ) ≤ ordAt (Place.fin w) u_cj := by
          have hcj_rf : u_cj = ofRF (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (P.coeff j))
              (fun h => hcj (IsFractionRing.injective _ _ (by rw [h, map_zero])))) := by
            ext; change algebraMap (QfAffRing F) (QfFuncField F) _ = _
            rw [← IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F) (QfFuncField F),
              IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (QfFuncField F)]
            rfl
          rw [hcj_rf, ordAt_fin_ofRF hw, ordRF_fin_algebraMap p hcj]
          have hfin := FiniteMultiplicity.of_prime_left p.prime (mt Ideal.span_singleton_eq_bot.mp hcj)
          have hge1 : 1 ≤ multiplicity p.asIdeal (Ideal.span ({P.coeff j} : Set (Polynomial F))) :=
            (hfin.pow_dvd_iff_le_multiplicity).mp (by
              rw [pow_one, asIdeal_eq_span_specGen p, Ideal.dvd_iff_le,
                Ideal.span_singleton_le_span_singleton]; exact ⟨q, hq⟩)
          have : (1 : ℤ) ≤ (multiplicity p.asIdeal (Ideal.span ({P.coeff j} : Set (Polynomial F))) : ℤ) := by omega
          have he0 : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg e
          nlinarith
        omega
      · have hcj_nn : 0 ≤ ordAt (Place.fin w) u_cj := by
          rw [ordAt_fin_algebraMap w hcj_aff]; exact Nat.cast_nonneg _
        omega
    have hterm_res0 : ∀ j ∈ Finset.range 4, j ≠ 0 → j ≠ e → resAtFin w (term j) = 0 := by
      intro j hj hj0 hje
      rw [resAtFin_eq_zero_iff w (hterm_nn j hj)]
      intro h0
      have hcj : P.coeff j ≠ 0 := by
        intro hc0; apply h0; dsimp only [term]; rw [hc0, map_zero, zero_mul, map_zero, zero_mul]
      have hcj_aff : algebraMap (Polynomial F) (QfAffRing F) (P.coeff j) ≠ 0 := by
        intro hc0; apply h0; dsimp only [term]; rw [hc0, zero_mul, map_zero, zero_mul]
      let u_cj := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F)
          (algebraMap (Polynomial F) (QfAffRing F) (P.coeff j)))
        (fun h => hcj_aff (affToFuncField_injective F (h.trans (map_zero _).symm)))
      have hu_t : Units.mk0 (term j) h0 = u_cj * uπ ^ j * (ofRF uSpec)⁻¹ := by
        ext
        dsimp only [term, u_cj, uπ]
        simp only [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
          map_mul, map_pow]
      rw [hu_t, ordAt_mul, ordAt_mul, ordAt_pow, ordAt_inv, hπ_w, ho_ofSpec w hw, mul_one]
      change 1 ≤ ordAt (Place.fin w) u_cj + (j : ℤ) + -(e : ℤ)
      by_cases hlt : j < e
      · obtain ⟨q, hq⟩ := hcoeff_lt j hlt
        have hcj_rf : u_cj = ofRF (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (P.coeff j))
            (fun h => hcj (IsFractionRing.injective _ _ (by rw [h, map_zero])))) := by
          ext; change algebraMap (QfAffRing F) (QfFuncField F) _ = _
          rw [← IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F) (QfFuncField F),
            IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (QfFuncField F)]
          rfl
        rw [hcj_rf, ordAt_fin_ofRF hw, ordRF_fin_algebraMap p hcj]
        have hfin := FiniteMultiplicity.of_prime_left p.prime (mt Ideal.span_singleton_eq_bot.mp hcj)
        have hge1 : 1 ≤ multiplicity p.asIdeal (Ideal.span ({P.coeff j} : Set (Polynomial F))) :=
          (hfin.pow_dvd_iff_le_multiplicity).mp (by
            rw [pow_one, asIdeal_eq_span_specGen p, Ideal.dvd_iff_le,
              Ideal.span_singleton_le_span_singleton]; exact ⟨q, hq⟩)
        have : (1 : ℤ) ≤ (multiplicity p.asIdeal (Ideal.span ({P.coeff j} : Set (Polynomial F))) : ℤ) := by omega
        have he0 : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg e
        have hj1 : (1 : ℤ) ≤ (j : ℤ) := by omega
        nlinarith
      · have hcj_nn : 0 ≤ ordAt (Place.fin w) u_cj := by
          rw [ordAt_fin_algebraMap w hcj_aff]; exact Nat.cast_nonneg _
        omega
    -- Apply `resAtFin w` to `∑ j ∈ range 4, term j = 0`
    have hsum_res : ∑ j ∈ Finset.range 4, resAtFin w (term j) = 0 := by
      have hres_sum : ∀ (T : Finset ℕ), (∀ j ∈ T, ∀ h0 : term j ≠ 0,
          0 ≤ ordAt (Place.fin w) (Units.mk0 (term j) h0)) →
          resAtFin w (∑ j ∈ T, term j) = ∑ j ∈ T, resAtFin w (term j) := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp [resAtFin_zero]
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hta : ∀ h0 : term a ≠ 0, 0 ≤ ordAt (Place.fin w) (Units.mk0 (term a) h0) :=
            hT a (Finset.mem_insert_self a t)
          have htt : ∀ h0 : (∑ j ∈ t, term j) ≠ 0,
              0 ≤ ordAt (Place.fin w) (Units.mk0 (∑ j ∈ t, term j) h0) := by
            clear ih
            induction t using Finset.induction_on with
            | empty => intro h0; exact absurd Finset.sum_empty h0
            | insert b s hb ihs =>
              rw [Finset.sum_insert hb]
              intro h0
              by_cases hb0 : term b = 0
              · have h0' : ∑ j ∈ s, term j ≠ 0 := by rwa [hb0, zero_add] at h0
                have heq : Units.mk0 (term b + ∑ j ∈ s, term j) h0 =
                    Units.mk0 (∑ j ∈ s, term j) h0' := by ext; simp [hb0]
                rw [heq]
                exact ihs (fun ha' => ha (Finset.mem_insert_of_mem ha'))
                  (fun j hj => hT j (by
                    rcases Finset.mem_insert.mp hj with rfl | hjs
                    · exact Finset.mem_insert_self _ _
                    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hjs))) h0'
              · by_cases hs0 : ∑ j ∈ s, term j = 0
                · have heq : Units.mk0 (term b + ∑ j ∈ s, term j) h0 = Units.mk0 (term b) hb0 := by
                    ext; simp [hs0]
                  rw [heq]
                  exact hT b (Finset.mem_insert_of_mem (Finset.mem_insert_self b s)) hb0
                · exact le_trans (le_min
                    (hT b (Finset.mem_insert_of_mem (Finset.mem_insert_self b s)) hb0)
                    (ihs (fun ha' => ha (Finset.mem_insert_of_mem ha'))
                      (fun j hj => hT j (by
                        rcases Finset.mem_insert.mp hj with rfl | hjs
                        · exact Finset.mem_insert_self _ _
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hjs))) hs0))
                    (ordAt_add_ge (Place.fin w) hb0 hs0 h0)
          rw [resAtFin_add w hta htt, ih (fun j hj => hT j (Finset.mem_insert_of_mem hj))]
      rw [← hres_sum (Finset.range 4) hterm_nn, hsum_term, resAtFin_zero]
    have hpair : ∑ j ∈ Finset.range 4, resAtFin w (term j) =
        resAtFin w (term 0) + resAtFin w (term e) := by
      have h0_mem : 0 ∈ Finset.range 4 := by simp
      have he_mem : e ∈ (Finset.range 4).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ he_mem]
      have hrest : ∑ j ∈ ((Finset.range 4).erase 0).erase e, resAtFin w (term j) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hj1 := Finset.mem_erase.mp hj
          have hj2 := Finset.mem_erase.mp hj1.2
          exact hterm_res0 j hj2.2 hj2.1 hj1.1
      rw [hrest, add_zero]
    rw [hpair] at hsum_res
    -- Identify `term 0 = -(ofRF (normU uπ * uSpec⁻¹))` and `term e = of(P.coeff e) * (uπ^e / ofRF uSpec)`
    have ht0 : term 0 = -(ofRF (normU uπ * uSpec⁻¹)).val := by
      simp only [term, pow_zero, mul_one, hP_c0, map_neg, neg_mul]
      congr 1
      change algebraMap (QfAffRing F) (QfFuncField F)
        (algebraMap (Polynomial F) (QfAffRing F) (Algebra.intNorm (Polynomial F) (QfAffRing F) π)) *
        (ofRF uSpec)⁻¹.val = algebraMap (RatFunc F) (QfFuncField F) ((normU uπ).val * uSpec⁻¹.val)
      rw [← IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F) (QfFuncField F),
        IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (QfFuncField F),
        algebraMap_intNorm_eq_norm, map_mul]
      rfl
    have hres_t0 : resAtFin w (term 0) = -resAtFin w (ofRF (normU uπ * uSpec⁻¹)).val := by
      rw [ht0]
      have hnn : ∀ h0 : (ofRF (normU uπ * uSpec⁻¹)).val ≠ 0,
          0 ≤ ordAt (Place.fin w) (Units.mk0 (ofRF (normU uπ * uSpec⁻¹)).val h0) := by
        intro h0
        have h1 : Units.mk0 (ofRF (normU uπ * uSpec⁻¹)).val h0 = ofRF (normU uπ * uSpec⁻¹) := by ext; rfl
        rw [h1, map_mul, map_inv, ordAt_mul, ordAt_inv, ordAt_fin_ofRF hw, ho_ofSpec w hw]
        have hord_N : ordRF (PlaceRF.fin p) (normU uπ) = 1 := by
          rw [← sum_inertiaIdx_mul_ordAt_eq_ordRF_norm p uπ, Finset.sum_eq_single w]
          · rw [hf1, hπ_w]; norm_num
          · intro v hv hvw; rw [hπ_oth v hv hvw, mul_zero]
          · intro h; exact absurd hw h
        rw [hord_N, mul_one]; omega
      have hneg1 := resAtFin_mul w (g1 := -1) (g2 := (ofRF (normU uπ * uSpec⁻¹)).val)
        (fun h0 => by
          have : Units.mk0 (-1 : QfFuncField F) h0 = -1 := by ext; rfl
          rw [this, ordAt_neg, ordAt_one]) hnn
      have hm1 : resAtFin w (-1 : QfFuncField F) = -1 := by
        have : (-1 : QfFuncField F) = algebraMap (QfAffRing F) (QfFuncField F) (-1) := by simp
        rw [this, resAtFin_algebraMap, map_neg, map_one]
      simpa [hm1] using hneg1
    have hres_te : resAtFin w (term e) =
        algebraMap (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) (Q.coeff 0) *
          resAtFin w (uπ ^ (e : ℤ) * (ofRF uSpec)⁻¹).val := by
      have hte_eq : term e = algebraMap (QfAffRing F) (QfFuncField F)
          (algebraMap (Polynomial F) (QfAffRing F) (P.coeff e)) *
          (uπ ^ (e : ℤ) * (ofRF uSpec)⁻¹).val := by
        simp only [term, map_mul, map_pow, Units.val_mul, zpow_natCast, mul_assoc]
        rfl
      have hnn1 : ∀ h0 : algebraMap (QfAffRing F) (QfFuncField F)
          (algebraMap (Polynomial F) (QfAffRing F) (P.coeff e)) ≠ 0,
          0 ≤ ordAt (Place.fin w) (Units.mk0 _ h0) := by
        intro h0
        have ha : algebraMap (Polynomial F) (QfAffRing F) (P.coeff e) ≠ 0 :=
          fun h => h0 (by rw [h, map_zero])
        rw [ordAt_fin_algebraMap w ha]; exact Nat.cast_nonneg _
      have hnn2 : ∀ h0 : (uπ ^ (e : ℤ) * (ofRF uSpec)⁻¹).val ≠ 0,
          0 ≤ ordAt (Place.fin w) (Units.mk0 _ h0) := by
        intro h0
        have hu' : Units.mk0 (uπ ^ (e : ℤ) * (ofRF uSpec)⁻¹).val h0 = uπ ^ (e : ℤ) * (ofRF uSpec)⁻¹ := by
          ext; rfl
        rw [hu', ordAt_mul, ordAt_zpow, ordAt_inv, hπ_w, ho_ofSpec w hw]; omega
      rw [hte_eq, resAtFin_mul w hnn1 hnn2, resAtFin_algebraMap, ← hcoeff_e]
      rfl
    rw [hres_t0, hres_te] at hsum_res
    exact eq_of_sub_eq_zero (by linear_combination -hsum_res)
  -- Step 7: Take `Algebra.norm F` of `hres_CH` and match signs!
  have hord_N : ordRF (PlaceRF.fin p) (normU uπ) = 1 := by
    rw [← sum_inertiaIdx_mul_ordAt_eq_ordRF_norm p uπ, Finset.sum_eq_single w]
    · rw [hf1, hπ_w]; norm_num
    · intro v hv hvw; rw [hπ_oth v hv hvw, mul_zero]
    · intro h; exact absurd hw h
  have hord_Nu_div : ordRF (PlaceRF.fin p) (normU uπ * uSpec⁻¹) = 0 := by
    rw [ordRF_mul, ordRF_inv, hord_N, ho_uSpec, add_neg_cancel]
  have hnorm_CH : normResRF (PlaceRF.fin p) (normU uπ * uSpec⁻¹).val =
      Algebra.norm F (Q.coeff 0) * normRes (Place.fin w) (uπ ^ (e : ℤ) * (ofRF uSpec)⁻¹).val := by
    let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) :=
      quotKpAlgebra p w.asIdeal (spanSpecGen_le_of_mem_placesOver hw)
    have := quotKpAlgebra_isScalarTower p w.asIdeal (spanSpecGen_le_of_mem_placesOver hw)
    have : Module.Finite F (Polynomial F ⧸ p.asIdeal) := by
      rw [asIdeal_eq_span_specGen p]; exact polyQuot_finiteDimensional (specGen_ne_zero p)
    have : Module.Finite F (QfAffRing F ⧸ w.asIdeal) :=
      qfAffRing_quot_finite_of_ne_bot w.asIdeal w.ne_bot
    have : Module.Finite (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) :=
      Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p.asIdeal) _
    have hL : Algebra.norm F (resAtFin w (ofRF (normU uπ * uSpec⁻¹)).val) =
        normResRF (PlaceRF.fin p) (normU uπ * uSpec⁻¹).val := by
      have h1 := normRes_fin_ofRF_eq_pow hw (le_of_eq hord_Nu_div.symm)
      rw [hf1, pow_one] at h1
      exact h1
    have hQ : Algebra.norm F (algebraMap (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) (Q.coeff 0)) =
        Algebra.norm F (Q.coeff 0) := by
      rw [← Algebra.norm_norm (R := F) (S := Polynomial F ⧸ p.asIdeal),
        Algebra.norm_algebraMap, finrank_quotKp_eq_inertiaIdx hw, hf1, pow_one]
    have h2 := congrArg (Algebra.norm F) hres_CH
    conv_rhs at h2 => rw [map_mul]
    rw [hL, hQ] at h2
    exact h2
  -- Assemble LHS and RHS!
  have huπ_w : ordAt (Place.fin w) uπ = 1 := hπ_w
  have huπ_oth : ∀ v ∈ placesOver p, v ≠ w → ordAt (Place.fin v) uπ = 0 := hπ_oth
  rw [← Finset.mul_prod_erase _ _ hw]
  have htw : tameSym (Place.fin w) uπ (ofRF uSpec) =
      (-1 : F) ^ (e * (specGen p).natDegree) *
        normRes (Place.fin w) (uπ ^ (e : ℤ) * (ofRF uSpec)⁻¹).val := by
    simp only [tameSym, huπ_w, ho_ofSpec w hw, one_mul, zpow_neg_one,
      placeDeg_fin_eq_mul_inertiaIdx hw, hf1, mul_one, placeDegRF, zpow_natCast, ← pow_mul]
    rfl
  have ht_oth : ∏ v ∈ (placesOver p).erase w, tameSym (Place.fin v) uπ (ofRF uSpec) =
      ∏ v ∈ (placesOver p).erase w, (normRes (Place.fin v) uπ.val) ^ ramIdx p v := by
    refine Finset.prod_congr rfl fun v hv => ?_
    have hv' := Finset.mem_erase.mp hv
    simp only [tameSym, huπ_oth v hv'.2 hv'.1, ho_ofSpec v hv'.2, zero_mul, zpow_zero, one_pow,
      one_mul, neg_zero, mul_one]
    rw [normRes_zpow (Place.fin v) (huπ_oth v hv'.2 hv'.1), zpow_natCast]
  have hrhs : tameSymRF (PlaceRF.fin p) (normU uπ) uSpec =
      (-1 : F) ^ (specGen p).natDegree * normResRF (PlaceRF.fin p) (normU uπ * uSpec⁻¹).val := by
    simp only [tameSymRF, hord_N, ho_uSpec, mul_one, zpow_one, zpow_neg_one, placeDegRF]
  rw [htw, ht_oth, hrhs, hnorm_CH, hQ0_norm]
  have hsign : (-1 : F) ^ (specGen p).natDegree * (-1 : F) ^ ((3 - e) * (specGen p).natDegree) =
      (-1 : F) ^ (e * (specGen p).natDegree) := by
    rw [← pow_add]
    have hpar : (specGen p).natDegree + (3 - e) * (specGen p).natDegree + e * (specGen p).natDegree =
        2 * (2 * (specGen p).natDegree) := by
      have : (3 - e) + e = 3 := by omega
      have h1 : (specGen p).natDegree + (3 - e) * (specGen p).natDegree + e * (specGen p).natDegree =
          (1 + ((3 - e) + e)) * (specGen p).natDegree := by ring
      rw [h1, this]; ring
    have hmul : (-1 : F) ^ ((specGen p).natDegree + (3 - e) * (specGen p).natDegree) *
        (-1 : F) ^ (e * (specGen p).natDegree) = 1 := by
      rw [← pow_add, hpar, pow_mul]; norm_num
    have hsq : (-1 : F) ^ (e * (specGen p).natDegree) * (-1 : F) ^ (e * (specGen p).natDegree) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination hmul * (-1 : F) ^ (e * (specGen p).natDegree) -
      (-1 : F) ^ ((specGen p).natDegree + (3 - e) * (specGen p).natDegree) * hsq
  calc (-1 : F) ^ (e * (specGen p).natDegree) *
        normRes (Place.fin w) (uπ ^ (e : ℤ) * (ofRF uSpec)⁻¹).val *
        ∏ v ∈ (placesOver p).erase w, normRes (Place.fin v) uπ.val ^ ramIdx p v
      = ((-1 : F) ^ (specGen p).natDegree * (-1 : F) ^ ((3 - e) * (specGen p).natDegree)) *
        (∏ v ∈ (placesOver p).erase w, normRes (Place.fin v) uπ.val ^ ramIdx p v) *
        normRes (Place.fin w) (uπ ^ (e : ℤ) * (ofRF uSpec)⁻¹).val := by rw [hsign]; ring
    _ = (-1 : F) ^ (specGen p).natDegree *
        ((-1 : F) ^ ((3 - e) * (specGen p).natDegree) *
          (∏ v ∈ (placesOver p).erase w, normRes (Place.fin v) uπ.val ^ ramIdx p v) *
          normRes (Place.fin w) (uπ ^ (e : ℤ) * (ofRF uSpec)⁻¹).val) := by ring

/-- Projection formula at finite `p` for `s = specGen p` and ANY local uniformizer `π` at
`w ∈ placesOver p` (handles `inertiaIdx w ∈ {1, 2, 3}`). -/
theorem prod_tameSym_fin_ofRF_specGen_unif {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)} (hw : w ∈ placesOver p)
    {π : QfAffRing F} (hπ : π ≠ 0)
    (hπ_w : ordAt (Place.fin w) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
      (fun h => hπ (affToFuncField_injective F (by rwa [map_zero])))) = 1)
    (hπ_oth : ∀ v ∈ placesOver p, v ≠ w →
      ordAt (Place.fin v) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
        (fun h => hπ (affToFuncField_injective F (by rwa [map_zero])))) = 0) :
    let uSpec : (RatFunc F)ˣ := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen p))
      (fun h => specGen_ne_zero p (IsFractionRing.injective _ _ (by rw [h, map_zero])))
    let uπ : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
      (fun h => hπ (affToFuncField_injective F (by rwa [map_zero])))
    ∏ v ∈ placesOver p, tameSym (Place.fin v) uπ (ofRF uSpec) =
      tameSymRF (PlaceRF.fin p) (normU uπ) uSpec := by
  intro uSpec uπ
  have hsum := sum_ramIdx_mul_inertiaIdx_eq_three p
  have hle3 : ramIdx p w * inertiaIdx w ≤ 3 := by
    have := Finset.single_le_sum (f := fun v => ramIdx p v * inertiaIdx v) (fun _ _ => Nat.zero_le _) hw
    omega
  have he_pos := ramIdx_pos hw
  have hf_pos := inertiaIdx_pos w
  have hf_le : inertiaIdx w ≤ 3 := by nlinarith
  have hf_cases : inertiaIdx w = 1 ∨ inertiaIdx w = 2 ∨ inertiaIdx w = 3 := by omega
  rcases hf_cases with hf1 | hf2 | hf3
  · exact prod_tameSym_fin_ofRF_specGen_unif_f1 p hw hf1 hπ hπ_w hπ_oth
  · -- Case `inertiaIdx w = 2`: `ramIdx p w = 1` and there is a unique `w' ≠ w` with `e = f = 1`!
    have hew : ramIdx p w = 1 := by nlinarith
    have hsum_er : ∑ v ∈ (placesOver p).erase w, ramIdx p v * inertiaIdx v = 1 := by
      have hadd := Finset.add_sum_erase (placesOver p) (fun v => ramIdx p v * inertiaIdx v) hw
      rw [hsum, hew, hf2] at hadd; omega
    have hex_w' : ∃ w' ∈ (placesOver p).erase w, ramIdx p w' = 1 ∧ inertiaIdx w' = 1 := by
      have hne_er : ((placesOver p).erase w).Nonempty := by
        by_contra hmt
        rw [Finset.not_nonempty_iff_eq_empty] at hmt
        rw [hmt, Finset.sum_empty] at hsum_er; omega
      obtain ⟨w', hw'⟩ := hne_er
      have hw'_in : w' ∈ placesOver p := (Finset.mem_erase.mp hw').2
      have hle1 := Finset.single_le_sum (f := fun v => ramIdx p v * inertiaIdx v)
        (fun _ _ => Nat.zero_le _) hw'
      rw [hsum_er] at hle1
      have h1 := ramIdx_pos hw'_in
      have h2 := inertiaIdx_pos w'
      exact ⟨w', hw', by nlinarith, by nlinarith⟩
    obtain ⟨w', hw'_er, hew', hfw'⟩ := hex_w'
    have hw'_in : w' ∈ placesOver p := (Finset.mem_erase.mp hw'_er).2
    have hww' : w' ≠ w := (Finset.mem_erase.mp hw'_er).1
    have huniq : ∀ v ∈ placesOver p, v = w ∨ v = w' := by
      intro v hv
      by_contra hnot
      rw [not_or] at hnot
      have hv_er : v ∈ ((placesOver p).erase w).erase w' :=
        Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hv⟩⟩
      have hadd := Finset.add_sum_erase ((placesOver p).erase w)
        (fun u => ramIdx p u * inertiaIdx u) hw'_er
      rw [hsum_er, hew', hfw', mul_one] at hadd
      have hle0 := Finset.single_le_sum (f := fun u => ramIdx p u * inertiaIdx u)
        (fun _ _ => Nat.zero_le _) hv_er
      have h1 := ramIdx_pos hv
      have h2 := inertiaIdx_pos v
      nlinarith
    obtain ⟨π', hπ', hπ'_w', hπ'_oth⟩ := exists_local_uniformizer_over p hw'_in
    let uπ' : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π')
      (fun h => hπ' (affToFuncField_injective F (by rwa [map_zero])))
    let u := uπ * uπ' * (ofRF uSpec)⁻¹
    have hu0 : ∀ v ∈ placesOver p, ordAt (Place.fin v) u = 0 := by
      intro v hv
      have hos : ordAt (Place.fin v) (ofRF uSpec) = (ramIdx p v : ℤ) := by
        rw [ordAt_fin_ofRF hv, ordRF_fin_specGen_self p, mul_one]
      rw [ordAt_mul, ordAt_mul, ordAt_inv, hos]
      rcases huniq v hv with hv_eq | hv_eq
      · rw [hv_eq, hπ_w, hπ'_oth w hw hww'.symm, hew]; norm_num
      · rw [hv_eq, hπ_oth w' hw'_in hww', hπ'_w', hew']; norm_num
    have huπ_eq : uπ = u * ofRF uSpec * uπ'⁻¹ := by dsimp only [u]; group
    have h1 : ∏ v ∈ placesOver p, tameSym (Place.fin v) u (ofRF uSpec) =
        tameSymRF (PlaceRF.fin p) (normU u) uSpec :=
      prod_tameSym_fin_ofRF_specGen_of_ord_zero p hu0
    have h2 : ∏ v ∈ placesOver p, tameSym (Place.fin v) (ofRF uSpec) (ofRF uSpec) =
        tameSymRF (PlaceRF.fin p) (normU (ofRF uSpec)) uSpec :=
      prod_tameSym_fin_ofRF_specGen_self p
    have h3 : ∏ v ∈ placesOver p, tameSym (Place.fin v) uπ' (ofRF uSpec) =
        tameSymRF (PlaceRF.fin p) (normU uπ') uSpec :=
      prod_tameSym_fin_ofRF_specGen_unif_f1 p hw'_in hfw' hπ' hπ'_w' hπ'_oth
    have hlhs : ∏ v ∈ placesOver p, tameSym (Place.fin v) uπ (ofRF uSpec) =
        (∏ v ∈ placesOver p, tameSym (Place.fin v) u (ofRF uSpec)) *
        (∏ v ∈ placesOver p, tameSym (Place.fin v) (ofRF uSpec) (ofRF uSpec)) *
        (∏ v ∈ placesOver p, tameSym (Place.fin v) uπ' (ofRF uSpec))⁻¹ := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [huπ_eq, tameSym_mul_left, tameSym_mul_left, tameSym_inv_left]
    calc ∏ v ∈ placesOver p, tameSym (Place.fin v) uπ (ofRF uSpec)
        = (∏ v ∈ placesOver p, tameSym (Place.fin v) u (ofRF uSpec)) *
          (∏ v ∈ placesOver p, tameSym (Place.fin v) (ofRF uSpec) (ofRF uSpec)) *
          (∏ v ∈ placesOver p, tameSym (Place.fin v) uπ' (ofRF uSpec))⁻¹ := hlhs
      _ = tameSymRF (PlaceRF.fin p) (normU u) uSpec *
          tameSymRF (PlaceRF.fin p) (normU (ofRF uSpec)) uSpec *
          (tameSymRF (PlaceRF.fin p) (normU uπ') uSpec)⁻¹ := by rw [h1, h2, h3]
      _ = tameSymRF (PlaceRF.fin p) (normU (u * ofRF uSpec * uπ'⁻¹)) uSpec := by
          rw [← tameSymRF_inv_left, ← tameSymRF_mul_left, ← tameSymRF_mul_left,
            ← map_inv, ← map_mul, ← map_mul]
      _ = tameSymRF (PlaceRF.fin p) (normU uπ) uSpec := by rw [← huπ_eq]
  · -- Case `inertiaIdx w = 3`: `ramIdx p w = 1` and `placesOver p = {w}`!
    have hew : ramIdx p w = 1 := by nlinarith
    have huniq : ∀ v ∈ placesOver p, v = w := by
      intro v hv
      by_contra hne
      have hadd := Finset.add_sum_erase (placesOver p) (fun u => ramIdx p u * inertiaIdx u) hw
      rw [hsum, hew, hf3, one_mul] at hadd
      have hle0 := Finset.single_le_sum (f := fun u => ramIdx p u * inertiaIdx u)
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, hv⟩)
      have h1 := ramIdx_pos hv
      have h2 := inertiaIdx_pos v
      nlinarith
    let u := uπ * (ofRF uSpec)⁻¹
    have hu0 : ∀ v ∈ placesOver p, ordAt (Place.fin v) u = 0 := by
      intro v hv
      rw [huniq v hv, ordAt_mul, ordAt_inv, hπ_w, ordAt_fin_ofRF hw, ordRF_fin_specGen_self p, hew]
      norm_num
    have huπ_eq : uπ = u * ofRF uSpec := by dsimp only [u]; group
    have h1 : ∏ v ∈ placesOver p, tameSym (Place.fin v) u (ofRF uSpec) =
        tameSymRF (PlaceRF.fin p) (normU u) uSpec :=
      prod_tameSym_fin_ofRF_specGen_of_ord_zero p hu0
    have h2 : ∏ v ∈ placesOver p, tameSym (Place.fin v) (ofRF uSpec) (ofRF uSpec) =
        tameSymRF (PlaceRF.fin p) (normU (ofRF uSpec)) uSpec :=
      prod_tameSym_fin_ofRF_specGen_self p
    have hlhs : ∏ v ∈ placesOver p, tameSym (Place.fin v) uπ (ofRF uSpec) =
        (∏ v ∈ placesOver p, tameSym (Place.fin v) u (ofRF uSpec)) *
        (∏ v ∈ placesOver p, tameSym (Place.fin v) (ofRF uSpec) (ofRF uSpec)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [huπ_eq, tameSym_mul_left]
    calc ∏ v ∈ placesOver p, tameSym (Place.fin v) uπ (ofRF uSpec)
        = (∏ v ∈ placesOver p, tameSym (Place.fin v) u (ofRF uSpec)) *
          (∏ v ∈ placesOver p, tameSym (Place.fin v) (ofRF uSpec) (ofRF uSpec)) := hlhs
      _ = tameSymRF (PlaceRF.fin p) (normU u) uSpec *
          tameSymRF (PlaceRF.fin p) (normU (ofRF uSpec)) uSpec := by rw [h1, h2]
      _ = tameSymRF (PlaceRF.fin p) (normU (u * ofRF uSpec)) uSpec := by
          rw [← tameSymRF_mul_left, ← map_mul]
      _ = tameSymRF (PlaceRF.fin p) (normU uπ) uSpec := by rw [← huπ_eq]

/-- **Projection formula at every finite place `p`**:
`∏ w ∈ placesOver p, tameSym (Place.fin w) f (ofRF s) = tameSymRF (PlaceRF.fin p) (normU f) s`. -/
theorem prod_tameSym_fin_ofRF {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    (f : (QfFuncField F)ˣ) (s : (RatFunc F)ˣ) :
    ∏ w ∈ placesOver p, tameSym (Place.fin w) f (ofRF s) =
      tameSymRF (PlaceRF.fin p) (normU f) s := by
  let uSpec : (RatFunc F)ˣ := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen p))
    (fun h => specGen_ne_zero p (IsFractionRing.injective _ _ (by rw [h, map_zero])))
  -- First prove for `s = uSpec` and arbitrary `f` via CRT factorization over `placesOver p`
  have hspec : ∀ g : (QfFuncField F)ˣ,
      ∏ w ∈ placesOver p, tameSym (Place.fin w) g (ofRF uSpec) =
        tameSymRF (PlaceRF.fin p) (normU g) uSpec := by
    intro g
    let S : Subgroup (QfFuncField F)ˣ :=
      { carrier := {x | ∏ w ∈ placesOver p, tameSym (Place.fin w) x (ofRF uSpec) =
          tameSymRF (PlaceRF.fin p) (normU x) uSpec}
        one_mem' := by
          change ∏ w ∈ placesOver p, tameSym (Place.fin w) 1 (ofRF uSpec) =
            tameSymRF (PlaceRF.fin p) (normU 1) uSpec
          rw [map_one, tameSymRF_one_left]
          exact Finset.prod_eq_one fun w _ => tameSym_one_left _ _
        mul_mem' := by
          intro x y hx hy
          change ∏ w ∈ placesOver p, tameSym (Place.fin w) (x * y) (ofRF uSpec) =
            tameSymRF (PlaceRF.fin p) (normU (x * y)) uSpec
          rw [map_mul, tameSymRF_mul_left, ← hx, ← hy, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun w _ => tameSym_mul_left _ x y _
        inv_mem' := by
          intro x hx
          change ∏ w ∈ placesOver p, tameSym (Place.fin w) x⁻¹ (ofRF uSpec) =
            tameSymRF (PlaceRF.fin p) (normU x⁻¹) uSpec
          rw [map_inv, tameSymRF_inv_left, ← hx, ← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun w _ => tameSym_inv_left _ x _ }
    let unifU : ↥(placesOver p) → (QfFuncField F)ˣ := fun w =>
      let ex := exists_local_uniformizer_over p w.2
      Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (Classical.choose ex))
        (fun h => (Classical.choose (Classical.choose_spec ex))
          (affToFuncField_injective F (h.trans (map_zero _).symm)))
    have hunif_self : ∀ w : ↥(placesOver p), ordAt (Place.fin w.1) (unifU w) = 1 :=
      fun w => (Classical.choose_spec (Classical.choose_spec (exists_local_uniformizer_over p w.2))).1
    have hunif_oth : ∀ w : ↥(placesOver p), ∀ v ∈ placesOver p, v ≠ w.1 →
        ordAt (Place.fin v) (unifU w) = 0 :=
      fun w => (Classical.choose_spec (Classical.choose_spec (exists_local_uniformizer_over p w.2))).2
    have hunif_mem : ∀ w : ↥(placesOver p), unifU w ∈ S := fun w =>
      prod_tameSym_fin_ofRF_specGen_unif p w.2
        (Classical.choose (Classical.choose_spec (exists_local_uniformizer_over p w.2)))
        (hunif_self w) (hunif_oth w)
    let P_u : (QfFuncField F)ˣ := ∏ w ∈ (placesOver p).attach, (unifU w) ^ ordAt (Place.fin w.1) g
    have hP_mem : P_u ∈ S := S.prod_mem fun w _ => S.zpow_mem (hunif_mem w) _
    let u := g * P_u⁻¹
    have hu0 : ∀ v ∈ placesOver p, ordAt (Place.fin v) u = 0 := by
      intro v hv
      have hord_prod : ∀ (T : Finset ↥(placesOver p)),
          ordAt (Place.fin v) (∏ w ∈ T, (unifU w) ^ ordAt (Place.fin w.1) g) =
            ∑ w ∈ T, ordAt (Place.fin w.1) g * ordAt (Place.fin v) (unifU w) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [ordAt_one]
        | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ordAt_mul, ordAt_zpow, ih]
      rw [ordAt_mul, ordAt_inv, hord_prod]
      have hsum_v : ∑ w ∈ (placesOver p).attach,
          ordAt (Place.fin w.1) g * ordAt (Place.fin v) (unifU w) = ordAt (Place.fin v) g := by
        rw [Finset.sum_eq_single ⟨v, hv⟩]
        · rw [hunif_self ⟨v, hv⟩, mul_one]
        · intro w _ hne
          rw [hunif_oth w v hv (fun h => hne (Subtype.ext h.symm)), mul_zero]
        · intro h; exact absurd (Finset.mem_attach _ _) h
      rw [hsum_v, add_neg_cancel]
    have hu_mem : u ∈ S := prod_tameSym_fin_ofRF_specGen_of_ord_zero p hu0
    have hg_eq : g = u * P_u := by dsimp only [u]; group
    rw [hg_eq]
    exact S.mul_mem hu_mem hP_mem
  -- Factor `s = s0 * uSpec ^ ord_p(s)`
  let m := ordRF (PlaceRF.fin p) s
  let s0 := s * uSpec ^ (-m)
  have hs0_ord : ordRF (PlaceRF.fin p) s0 = 0 := by
    rw [ordRF_mul, ordRF_zpow, ordRF_fin_specGen_self p]; ring
  have hs_eq : s = s0 * uSpec ^ m := by dsimp only [s0]; group
  have h1 := prod_tameSym_fin_ofRF_ord_zero p f hs0_ord
  have h2 := hspec f
  have hpow : ∀ k : ℤ, ∏ w ∈ placesOver p, tameSym (Place.fin w) f (ofRF (uSpec ^ k)) =
      tameSymRF (PlaceRF.fin p) (normU f) (uSpec ^ k) := by
    intro k
    have hnat : ∀ n : ℕ, ∏ w ∈ placesOver p, tameSym (Place.fin w) f (ofRF (uSpec ^ n)) =
        tameSymRF (PlaceRF.fin p) (normU f) (uSpec ^ n) := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, map_one, tameSymRF_symm, tameSymRF_one_left, inv_one]
        exact Finset.prod_eq_one fun w _ => by rw [tameSym_symm, tameSym_one_left, inv_one]
      | succ j ih =>
        rw [pow_succ, map_mul, tameSymRF_mul_right, ← ih, ← h2, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun w _ => tameSym_mul_right _ f _ _
    cases k with
    | ofNat n =>
      change ∏ w ∈ placesOver p, tameSym (Place.fin w) f (ofRF (uSpec ^ (n : ℤ))) =
        tameSymRF (PlaceRF.fin p) (normU f) (uSpec ^ (n : ℤ))
      rw [zpow_natCast]; exact hnat n
    | negSucc n =>
      rw [zpow_negSucc, map_inv, tameSymRF_inv_right, ← hnat (n + 1), ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun w _ => tameSym_inv_right _ f _
  rw [hs_eq, map_mul, tameSymRF_mul_right, ← h1, ← hpow m, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => tameSym_mul_right _ f _ _

/-! ## 4. Global Projection Formula, Degree-3 Generator Reduction & Main Theorems -/

/-- **Global projection formula**: `∏ᶠ v : Place F, tameSym v f (ofRF s) = 1` for all
`f : (QfFuncField F)ˣ` and `s : (RatFunc F)ˣ`. -/
theorem finprod_tameSym_ofRF_eq_one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (QfFuncField F)ˣ) (s : (RatFunc F)ˣ) :
    ∏ᶠ v : Place F, tameSym v f (ofRF s) = 1 := by
  have hfin_supp := hasFiniteMulSupport_tameSym f (ofRF s)
  let S_place : Finset (Place F) := hfin_supp.toFinset
  let S_poly : Finset (IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :=
    (S_place.image fun v => match v with | Sum.inl w => some (underPoly w) | Sum.inr _ => none).biUnion
      fun o => match o with | some p => {p} | none => ∅
  let S_rf : Finset (PlaceRF F) :=
    S_poly.image PlaceRF.fin ∪ {PlaceRF.inf F} ∪ (hasFiniteMulSupport_tameSymRF (normU f) s).toFinset
  let S_p : Finset (IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :=
    S_poly ∪ (S_rf.biUnion fun v => match v with | Sum.inl p => {p} | Sum.inr _ => ∅)
  let S_fin : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :=
    S_p.biUnion placesOver
  let S_all : Finset (Place F) :=
    S_fin.image Place.fin ∪ {Place.inf .P0, Place.inf .P1, Place.inf .P2}
  have hsub_all : Function.mulSupport (fun v : Place F => tameSym v f (ofRF s)) ⊆ ↑S_all := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_union]
    cases v with
    | inr q => right; cases q <;> simp
    | inl w =>
      left
      rw [Finset.mem_image]
      refine ⟨w, Finset.mem_biUnion.mpr ⟨underPoly w, ?_, (mem_placesOver_iff (underPoly w) w).mpr rfl⟩, rfl⟩
      rw [Finset.mem_union]; left
      rw [Finset.mem_biUnion]
      refine ⟨some (underPoly w), Finset.mem_image.mpr ⟨Place.fin w, hfin_supp.mem_toFinset.mpr hv, rfl⟩,
        Finset.mem_singleton_self _⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub_all]
  have hdisj_inf : Disjoint (S_fin.image Place.fin) ({Place.inf .P0, Place.inf .P1, Place.inf .P2} : Finset (Place F)) := by
    rw [Finset.disjoint_left]
    intro x hx hinf
    rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
    simp [Place.fin, Place.inf] at hinf
  rw [Finset.prod_union hdisj_inf]
  have hinf_prod : ∏ v ∈ ({Place.inf .P0, Place.inf .P1, Place.inf .P2} : Finset (Place F)),
      tameSym v f (ofRF s) = tameSymRF (PlaceRF.inf F) (normU f) s := by
    have h01 : Place.inf (F := F) .P0 ∉ ({Place.inf .P1, Place.inf .P2} : Finset (Place F)) := by
      simp [Place.inf]
    have h12 : Place.inf (F := F) .P1 ≠ Place.inf .P2 := by simp [Place.inf]
    rw [Finset.prod_insert h01, Finset.prod_pair h12, ← mul_assoc]
    exact prod_tameSym_inf_ofRF f s
  have hfin_prod : ∏ v ∈ S_fin.image Place.fin, tameSym v f (ofRF s) =
      ∏ p ∈ S_p, tameSymRF (PlaceRF.fin p) (normU f) s := by
    rw [Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h)]
    have hpw : Set.PairwiseDisjoint (↑S_p : Set (IsDedekindDomain.HeightOneSpectrum (Polynomial F))) placesOver := by
      intro p1 _ p2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw1 hw2
      exact hne (((mem_placesOver_iff p1 w).mp hw1).symm.trans ((mem_placesOver_iff p2 w).mp hw2))
    rw [Finset.prod_biUnion hpw]
    exact Finset.prod_congr rfl fun p _ => prod_tameSym_fin_ofRF p f s
  rw [hinf_prod, hfin_prod]
  -- Match with `∏ᶠ v : PlaceRF F, tameSymRF v (normU f) s = 1`
  have hsub_rf : Function.mulSupport (fun v : PlaceRF F => tameSymRF v (normU f) s) ⊆
      ↑(S_p.image PlaceRF.fin ∪ {PlaceRF.inf F}) := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_union]
    cases v with
    | inr u => cases u; right; exact Finset.mem_singleton_self _
    | inl p =>
      left
      rw [Finset.mem_image]
      refine ⟨p, ?_, rfl⟩
      rw [Finset.mem_union]; right
      rw [Finset.mem_biUnion]
      refine ⟨PlaceRF.fin p, ?_, Finset.mem_singleton_self _⟩
      rw [Finset.mem_union]; right
      exact (hasFiniteMulSupport_tameSymRF (normU f) s).mem_toFinset.mpr hv
  have hdisj_rf : Disjoint (S_p.image PlaceRF.fin) ({PlaceRF.inf F} : Finset (PlaceRF F)) := by
    rw [Finset.disjoint_left]
    intro x hx hinf
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    simp [PlaceRF.fin, PlaceRF.inf] at hinf
  have hrf1 := prod_tameSymRF_eq_one (normU f) s
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub_rf, Finset.prod_union hdisj_rf,
    Finset.prod_singleton, Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h)] at hrf1
  exact hrf1

/-- Helper: `AdjoinRoot.root (qfPolyY_ratFunc F) - algebraMap r ≠ 0` for every `r : RatFunc F`. -/
theorem root_sub_ofRF_ne_zero {F : Type*} [Field F] (r : RatFunc F) :
    AdjoinRoot.root (qfPolyY_ratFunc F) - algebraMap (RatFunc F) (QfFuncField F) r ≠ 0 := by
  intro h0
  have hroot : AdjoinRoot.root (qfPolyY_ratFunc F) = algebraMap (RatFunc F) (QfFuncField F) r :=
    sub_eq_zero.mp h0
  have heval : Polynomial.eval r (qfPolyY_ratFunc F) = 0 := by
    apply (algebraMap (RatFunc F) (QfFuncField F)).injective
    have haev : algebraMap (RatFunc F) (QfFuncField F) (Polynomial.eval r (qfPolyY_ratFunc F)) =
        Polynomial.aeval (algebraMap (RatFunc F) (QfFuncField F) r) (qfPolyY_ratFunc F) := by
      rw [Polynomial.aeval_def, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]
    rw [map_zero, haev, ← hroot]
    exact (AdjoinRoot.aeval_eq (qfPolyY_ratFunc F)).trans (by simp [AdjoinRoot.mk_self])
  exact qfPolyY_ratFunc_no_root F r heval

/-- Degree-3 generator reduction: `(QfFuncField F)ˣ` is generated by `ofRF r` (`r : (RatFunc F)ˣ`)
and linear elements `x - of r` (`r : RatFunc F`). -/
theorem mem_subgroup_of_ofRF_and_linear {F : Type*} [Field F] {S : Subgroup (QfFuncField F)ˣ}
    (hRF : ∀ r : (RatFunc F)ˣ, ofRF r ∈ S)
    (hLin : ∀ r : RatFunc F,
      Units.mk0 (AdjoinRoot.root (qfPolyY_ratFunc F) - algebraMap (RatFunc F) (QfFuncField F) r)
        (root_sub_ofRF_ne_zero r) ∈ S)
    (f : (QfFuncField F)ˣ) : f ∈ S := by
  let x := AdjoinRoot.root (qfPolyY_ratFunc F)
  have hdeg_le1 : ∀ (P : Polynomial (RatFunc F)) (hP : P ≠ 0) (hd : P.natDegree ≤ 1)
      (hval : Polynomial.aeval x P ≠ 0), Units.mk0 (Polynomial.aeval x P) hval ∈ S := by
    intro P hP hd hval
    by_cases hd0 : P.natDegree = 0
    · have hPC := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0 : P.coeff 0 ≠ 0 := fun h => hP (by rw [hPC, h, Polynomial.C_0])
      have hu : Units.mk0 (Polynomial.aeval x P) hval = ofRF (Units.mk0 (P.coeff 0) hc0) := by
        ext; simp only [Units.val_mk0]; conv_lhs => rw [hPC]
        simp [ofRF]
      rw [hu]; exact hRF _
    · have hd1 : P.natDegree = 1 := by omega
      have hP1 : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) :=
        Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hd)
      have hc1 : P.coeff 1 ≠ 0 := by
        rw [← hd1]; exact Polynomial.leadingCoeff_ne_zero.mpr hP
      let r : RatFunc F := -(P.coeff 0 / P.coeff 1)
      have hu : Units.mk0 (Polynomial.aeval x P) hval =
          ofRF (Units.mk0 (P.coeff 1) hc1) *
            Units.mk0 (x - algebraMap (RatFunc F) (QfFuncField F) r) (root_sub_ofRF_ne_zero r) := by
        ext
        simp only [Units.val_mk0, Units.val_mul, ofRF, Units.coe_map]
        conv_lhs => rw [hP1]
        change Polynomial.aeval x (Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0)) =
          algebraMap (RatFunc F) (QfFuncField F) (P.coeff 1) *
            (x - algebraMap (RatFunc F) (QfFuncField F) r)
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, r, map_neg, map_div₀]
        have hc1_ff : algebraMap (RatFunc F) (QfFuncField F) (P.coeff 1) ≠ 0 :=
          fun h => hc1 ((algebraMap (RatFunc F) (QfFuncField F)).injective (by rw [h, map_zero]))
        field_simp [hc1_ff]
        ring
      rw [hu]; exact S.mul_mem (hRF _) (hLin r)
  let pbK := AdjoinRoot.powerBasis (qfPolyY_ratFunc_monic F).ne_zero
  have hdimK : pbK.dim = 3 := by simp [pbK, qfPolyY_ratFunc_natDegree]
  let bK : Module.Basis (Fin 3) (RatFunc F) (QfFuncField F) := pbK.basis.reindex (finCongr hdimK)
  let P : Polynomial (RatFunc F) :=
    Polynomial.C (bK.repr f.val 0) + Polynomial.C (bK.repr f.val 1) * Polynomial.X +
    Polynomial.C (bK.repr f.val 2) * Polynomial.X ^ 2
  have hPf : Polynomial.aeval x P = f.val := by
    conv_rhs => rw [← bK.sum_repr f.val]
    rw [Fin.sum_univ_three]
    have hb0 : bK 0 = 1 := by simp [bK, pbK, AdjoinRoot.powerBasis_gen]
    have hb1 : bK 1 = x := by simp [bK, pbK, AdjoinRoot.powerBasis_gen, x]
    have hb2 : bK 2 = x ^ 2 := by simp [bK, pbK, AdjoinRoot.powerBasis_gen, x]
    simp only [P, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      hb0, hb1, hb2, Algebra.smul_def, mul_one]
  have hP_ne : P ≠ 0 := fun h0 => f.ne_zero (by rw [← hPf, h0, map_zero])
  have hP_deg : P.natDegree ≤ 2 := by
    dsimp only [P]
    compute_degree!
  by_cases hd1 : P.natDegree ≤ 1
  · have hu : f = Units.mk0 (Polynomial.aeval x P) (by rw [hPf]; exact f.ne_zero) := by
      ext; exact hPf.symm
    rw [hu]; exact hdeg_le1 P hP_ne hd1 _
  · have hd2 : P.natDegree = 2 := by omega
    let Pm : Polynomial (RatFunc F) := monicNorm P
    have hPm_mon : Pm.Monic := monicNorm_monic hP_ne
    have hPm_deg : Pm.natDegree = 2 := (monicNorm_natDegree hP_ne).trans hd2
    let Q := Polynomial.divByMonic (qfPolyY_ratFunc F) Pm
    let R := Polynomial.modByMonic (qfPolyY_ratFunc F) Pm
    have hdiv : R + Pm * Q = qfPolyY_ratFunc F := Polynomial.modByMonic_add_div _ Pm
    have hR_ne : R ≠ 0 := by
      intro hR0
      rw [hR0, zero_add] at hdiv
      have hirr := qfPolyY_ratFunc_irreducible F
      rcases hirr.isUnit_or_isUnit hdiv.symm with hPm_u | hQ_u
      · have := Polynomial.natDegree_eq_zero_of_isUnit hPm_u; omega
      · have hQ_ne : Q ≠ 0 := hQ_u.ne_zero
        have hsum := Polynomial.natDegree_mul hPm_mon.ne_zero hQ_ne
        rw [hdiv, qfPolyY_ratFunc_natDegree, hPm_deg, Polynomial.natDegree_eq_zero_of_isUnit hQ_u] at hsum
        omega
    have hR_deg : R.natDegree ≤ 1 := by
      have hlt : R.natDegree < Pm.natDegree :=
        Polynomial.natDegree_modByMonic_lt (qfPolyY_ratFunc F) hPm_mon
          (fun h1 => by have := congrArg Polynomial.natDegree h1; rw [hPm_deg, Polynomial.natDegree_one] at this; omega)
      omega
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      rw [hQ0, mul_zero, add_zero] at hdiv
      have := congrArg Polynomial.natDegree hdiv
      rw [qfPolyY_ratFunc_natDegree] at this; omega
    have hQ_deg : Q.natDegree ≤ 1 := by
      have hPmQ_deg : (Pm * Q).natDegree = 3 := by
        have hPmQ_eq : Pm * Q = qfPolyY_ratFunc F - R := eq_sub_of_add_eq' hdiv
        rw [hPmQ_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [qfPolyY_ratFunc_natDegree]; omega),
          qfPolyY_ratFunc_natDegree]
      rw [Polynomial.natDegree_mul hPm_mon.ne_zero hQ_ne, hPm_deg] at hPmQ_deg
      omega
    have hR_val_ne : Polynomial.aeval x R ≠ 0 := by
      intro h0
      have hdvd : minpoly (RatFunc F) x ∣ R := minpoly.dvd (RatFunc F) x h0
      have hmin : minpoly (RatFunc F) x = qfPolyY_ratFunc F :=
        (minpoly.eq_of_irreducible_of_monic (qfPolyY_ratFunc_irreducible F)
          (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) (qfPolyY_ratFunc_monic F)).symm
      rw [hmin] at hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd hR_ne
      rw [qfPolyY_ratFunc_natDegree] at hle; omega
    have hQ_val_ne : Polynomial.aeval x Q ≠ 0 := by
      intro h0
      have hdvd : minpoly (RatFunc F) x ∣ Q := minpoly.dvd (RatFunc F) x h0
      have hmin : minpoly (RatFunc F) x = qfPolyY_ratFunc F :=
        (minpoly.eq_of_irreducible_of_monic (qfPolyY_ratFunc_irreducible F)
          (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) (qfPolyY_ratFunc_monic F)).symm
      rw [hmin] at hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd hQ_ne
      rw [qfPolyY_ratFunc_natDegree] at hle; omega
    have heval0 : Polynomial.aeval x R + Polynomial.aeval x Pm * Polynomial.aeval x Q = 0 := by
      rw [← map_mul, ← map_add, hdiv, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hPm_val : Polynomial.aeval x Pm =
        (algebraMap (RatFunc F) (QfFuncField F) P.leadingCoeff)⁻¹ * f.val := by
      simp only [Pm, monicNorm, map_mul, Polynomial.aeval_C, map_inv₀, hPf]
    have hf_eq : f = ofRF (Units.mk0 (-P.leadingCoeff) (neg_ne_zero.mpr hlc_ne)) *
        Units.mk0 (Polynomial.aeval x R) hR_val_ne *
        (Units.mk0 (Polynomial.aeval x Q) hQ_val_ne)⁻¹ := by
      ext
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, ofRF, Units.coe_map]
      change f.val = algebraMap (RatFunc F) (QfFuncField F) (-P.leadingCoeff) *
          Polynomial.aeval x R * (Polynomial.aeval x Q)⁻¹
      rw [map_neg]
      rw [hPm_val] at heval0
      have hlc_ff : algebraMap (RatFunc F) (QfFuncField F) P.leadingCoeff ≠ 0 :=
        fun h => hlc_ne ((algebraMap (RatFunc F) (QfFuncField F)).injective (by rw [h, map_zero]))
      have h1 : f.val * Polynomial.aeval x Q =
          -(algebraMap (RatFunc F) (QfFuncField F) P.leadingCoeff) * Polynomial.aeval x R := by
        have h2 := congrArg (algebraMap (RatFunc F) (QfFuncField F) P.leadingCoeff * ·) heval0
        rw [mul_zero, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hlc_ff, one_mul] at h2
        linear_combination h2
      calc f.val = (f.val * Polynomial.aeval x Q) * (Polynomial.aeval x Q)⁻¹ := by
            rw [mul_inv_cancel_right₀ hQ_val_ne]
        _ = -algebraMap (RatFunc F) (QfFuncField F) P.leadingCoeff * Polynomial.aeval x R *
            (Polynomial.aeval x Q)⁻¹ := by rw [h1]
    rw [hf_eq]
    exact S.mul_mem (S.mul_mem (hRF _) (hdeg_le1 R hR_ne hR_deg hR_val_ne))
      (S.inv_mem (hdeg_le1 Q hQ_ne hQ_deg hQ_val_ne))

/-- **Weil Reciprocity (Tame Symbol Product Formula)** on `Q_f` over ANY field `F` with
`(13 : F) ≠ 0`: for all `f, g ∈ (QfFuncField F)ˣ`, `∏ᶠ v : Place F, tameSym v f g = 1`. -/
theorem weil_reciprocity_tame {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f g : (QfFuncField F)ˣ) :
    ∏ᶠ v : Place F, tameSym v f g = 1 := by
  have hsymm : ∀ a b : (QfFuncField F)ˣ,
      (∏ᶠ v : Place F, tameSym v a b = 1) → ∏ᶠ v : Place F, tameSym v b a = 1 := by
    intro a b hab
    have hprod : (∏ᶠ v : Place F, tameSym v a b) * (∏ᶠ v : Place F, tameSym v b a) = 1 := by
      rw [← finprod_mul_distrib (hasFiniteMulSupport_tameSym a b) (hasFiniteMulSupport_tameSym b a)]
      have h1 : ∀ v : Place F, tameSym v a b * tameSym v b a = 1 := fun v => by
        rw [tameSym_symm v a b, inv_mul_cancel₀ (tameSym_ne_zero v b a)]
      exact finprod_eq_one_of_forall_eq_one h1
    rw [hab, one_mul] at hprod
    exact hprod
  have hsub_left : ∀ b : (QfFuncField F)ˣ,
      (∀ r : (RatFunc F)ˣ, ∏ᶠ v : Place F, tameSym v (ofRF r) b = 1) →
      (∀ r : RatFunc F, ∏ᶠ v : Place F, tameSym v
        (Units.mk0 (AdjoinRoot.root (qfPolyY_ratFunc F) - algebraMap (RatFunc F) (QfFuncField F) r)
          (root_sub_ofRF_ne_zero r)) b = 1) →
      ∀ a : (QfFuncField F)ˣ, ∏ᶠ v : Place F, tameSym v a b = 1 := by
    intro b hRF hLin a
    let S : Subgroup (QfFuncField F)ˣ :=
      { carrier := {x | ∏ᶠ v : Place F, tameSym v x b = 1}
        one_mem' := finprod_eq_one_of_forall_eq_one fun v => tameSym_one_left v b
        mul_mem' := fun {x y} hx hy => by
          change ∏ᶠ v : Place F, tameSym v (x * y) b = 1
          have hmul : (fun v => tameSym v (x * y) b) = fun v => tameSym v x b * tameSym v y b :=
            funext fun v => tameSym_mul_left v x y b
          rw [hmul, finprod_mul_distrib (hasFiniteMulSupport_tameSym x b)
            (hasFiniteMulSupport_tameSym y b), hx, hy, mul_one]
        inv_mem' := fun {x} hx => by
          change ∏ᶠ v : Place F, tameSym v x⁻¹ b = 1
          have hprod : (∏ᶠ v, tameSym v x b) * (∏ᶠ v, tameSym v x⁻¹ b) = 1 := by
            rw [← finprod_mul_distrib (hasFiniteMulSupport_tameSym x b)
              (hasFiniteMulSupport_tameSym x⁻¹ b)]
            exact finprod_eq_one_of_forall_eq_one fun v => by
              rw [← tameSym_mul_left, mul_inv_cancel, tameSym_one_left]
          rw [hx, one_mul] at hprod
          exact hprod }
    exact mem_subgroup_of_ofRF_and_linear (S := S) hRF hLin a
  apply hsub_left g
  · intro r; exact hsymm _ _ (finprod_tameSym_ofRF_eq_one g r)
  · intro r1
    apply hsymm
    apply hsub_left
    · intro r2; exact hsymm _ _ (finprod_tameSym_ofRF_eq_one _ r2)
    · intro r2
      let u1 := Units.mk0 (AdjoinRoot.root (qfPolyY_ratFunc F) - algebraMap (RatFunc F) (QfFuncField F) r1)
        (root_sub_ofRF_ne_zero r1)
      let u2 := Units.mk0 (AdjoinRoot.root (qfPolyY_ratFunc F) - algebraMap (RatFunc F) (QfFuncField F) r2)
        (root_sub_ofRF_ne_zero r2)
      change ∏ᶠ v : Place F, tameSym v u2 u1 = 1
      by_cases hr : r1 = r2
      · subst hr
        have hu : u1 = (-1 : (QfFuncField F)ˣ) * (-u1) := by ext; simp
        have hsplit : (fun v : Place F => tameSym v u1 u1) =
            fun v => tameSym v u1 (ofRF (-1)) := funext fun v => by
          conv_lhs => arg 3; rw [hu]
          rw [tameSym_mul_right, tameSym_neg_self, mul_one]
          congr 1; ext; simp [ofRF]
        rw [hsplit]
        exact finprod_tameSym_ofRF_eq_one u1 (-1)
      · have hd : r2 - r1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
        let ud : (RatFunc F)ˣ := Units.mk0 (r2 - r1) hd
        let w : (QfFuncField F)ˣ := u1 * (ofRF ud)⁻¹
        have h1mw : 1 - w.val ≠ 0 := by
          have heq : 1 - w.val = -(u2 * (ofRF ud)⁻¹).val := by
            simp only [w, u1, u2, ud, ofRF, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
              Units.coe_map]
            change 1 - (AdjoinRoot.root (qfPolyY_ratFunc F) - algebraMap (RatFunc F) (QfFuncField F) r1) *
                (algebraMap (RatFunc F) (QfFuncField F) (r2 - r1))⁻¹ =
              -((AdjoinRoot.root (qfPolyY_ratFunc F) - algebraMap (RatFunc F) (QfFuncField F) r2) *
                (algebraMap (RatFunc F) (QfFuncField F) (r2 - r1))⁻¹)
            rw [map_sub]
            have hd_ff : algebraMap (RatFunc F) (QfFuncField F) r2 -
                algebraMap (RatFunc F) (QfFuncField F) r1 ≠ 0 := by
              rw [← map_sub]; exact fun h => hd ((algebraMap (RatFunc F) (QfFuncField F)).injective (by rw [h, map_zero]))
            field_simp [hd_ff]; ring
          rw [heq]; exact neg_ne_zero.mpr (u2 * (ofRF ud)⁻¹).ne_zero
        let u1mw := Units.mk0 (1 - w.val) h1mw
        have hu1_eq : u1 = ofRF ud * w := by dsimp only [w]; rw [mul_comm (ofRF ud), inv_mul_cancel_right]
        have hu2_eq : u2 = ofRF (-ud) * u1mw := by
          ext
          simp only [u1mw, w, u1, u2, ud, ofRF, Units.val_mul, Units.val_inv_eq_inv_val,
            Units.val_neg, Units.val_mk0, Units.coe_map]
          change AdjoinRoot.root (qfPolyY_ratFunc F) - algebraMap (RatFunc F) (QfFuncField F) r2 =
            algebraMap (RatFunc F) (QfFuncField F) (-(r2 - r1)) *
              (1 - (AdjoinRoot.root (qfPolyY_ratFunc F) - algebraMap (RatFunc F) (QfFuncField F) r1) *
                (algebraMap (RatFunc F) (QfFuncField F) (r2 - r1))⁻¹)
          rw [map_neg, map_sub]
          have hd_ff : algebraMap (RatFunc F) (QfFuncField F) r2 -
              algebraMap (RatFunc F) (QfFuncField F) r1 ≠ 0 := by
            rw [← map_sub]; exact fun h => hd ((algebraMap (RatFunc F) (QfFuncField F)).injective (by rw [h, map_zero]))
          field_simp [hd_ff]; ring
        have hmul_fn : (fun v : Place F => tameSym v u2 u1) =
            fun v => tameSym v u2 (ofRF ud) * (tameSym v (ofRF (-ud)) w * tameSym v u1mw w) :=
          funext fun v => by
            conv_lhs => rw [hu1_eq, tameSym_mul_right]
            congr 1
            rw [hu2_eq, tameSym_mul_left]
        have hfin2 : (fun v : Place F => tameSym v (ofRF (-ud)) w * tameSym v u1mw w).HasFiniteMulSupport :=
          (hasFiniteMulSupport_tameSym (ofRF (-ud)) w).mul (hasFiniteMulSupport_tameSym u1mw w)
        rw [hmul_fn,
          finprod_mul_distrib (f := fun v => tameSym v u2 (ofRF ud))
            (g := fun v => tameSym v (ofRF (-ud)) w * tameSym v u1mw w)
            (hasFiniteMulSupport_tameSym u2 (ofRF ud)) hfin2,
          finprod_mul_distrib (f := fun v => tameSym v (ofRF (-ud)) w)
            (g := fun v => tameSym v u1mw w)
            (hasFiniteMulSupport_tameSym (ofRF (-ud)) w)
            (hasFiniteMulSupport_tameSym u1mw w),
          finprod_tameSym_ofRF_eq_one u2 ud, hsymm _ _ (finprod_tameSym_ofRF_eq_one w (-ud)),
          one_mul, one_mul]
        exact finprod_eq_one_of_forall_eq_one fun v => by
          rw [tameSym_symm, tameSym_steinberg v w h1mw, inv_one]

/-- **Weil Reciprocity** on `Q_f`: if `f, g ∈ (QfFuncField F)ˣ` have disjoint divisor supports,
then `evalDiv f (divFuncRaw g) = evalDiv g (divFuncRaw f)`. -/
theorem weil_reciprocity {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {f g : (QfFuncField F)ˣ}
    (hdisj : Disjoint (divFuncRaw f).support (divFuncRaw g).support) :
    evalDiv f (divFuncRaw g) = evalDiv g (divFuncRaw f) := by
  have h1 := weil_reciprocity_tame f g
  rw [finprod_tameSym_of_disjoint hdisj] at h1
  have hne : evalDiv g (divFuncRaw f) ≠ 0 := by
    unfold evalDiv
    refine Finset.prod_ne_zero_iff.mpr fun v hv => zpow_ne_zero _ ?_
    have hg0 : ordAt v g = 0 := by
      have hnot := Finset.disjoint_left.mp hdisj hv
      simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot
    exact normRes_ne_zero v hg0
  have h2 := congrArg (· * evalDiv g (divFuncRaw f)) h1
  rw [one_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one] at h2
  exact h2

/-- **Stage-3 Weil Reciprocity Corollary (7th-power descent)**: if `divFuncRaw g = (7 : ℤ) • D₀`
and `supp(divFuncRaw f)` is disjoint from `supp(D₀)`, then
`evalDiv g (divFuncRaw f) = (evalDiv f D₀) ^ 7`. -/
theorem weil_reciprocity_pow7 {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {f g : (QfFuncField F)ˣ} {D0 : Div F}
    (hg : divFuncRaw g = (7 : ℤ) • D0)
    (hdisj : Disjoint (divFuncRaw f).support D0.support) :
    evalDiv g (divFuncRaw f) = (evalDiv f D0) ^ 7 := by
  have hsupp : (divFuncRaw g).support = D0.support := by
    rw [hg]
    ext v
    simp only [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero,
      not_or]
    exact ⟨fun h => h.2, fun h => ⟨by norm_num, h⟩⟩
  have hdisj' : Disjoint (divFuncRaw f).support (divFuncRaw g).support := by rwa [hsupp]
  rw [← weil_reciprocity hdisj', hg, evalDiv_zsmul f (7 : ℤ) (fun v hv => by
    have hnot := Finset.disjoint_right.mp hdisj hv
    simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot)]
  norm_cast

end Stage2
end BdmtvSplitCartan13
