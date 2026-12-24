import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionEquation.GenericModel

/- SPDX-License-Identifier: Apache-2.0 -/

noncomputable section

namespace Conjectures.CenterManuscripts.ModelProjectionEquation

open MvPolynomial IntermediateField

lemma bv_aeval {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (p : Polynomial (Polynomial E₁)) (x y : E₂) :
    aeval ![x, y] (Polynomial.Bivariate.equivMvPolynomial E₁ p) =
      Polynomial.aeval y (p.map (Polynomial.aeval x).toRingHom) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Polynomial.map_add, ha, hb]
  | monomial k a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add (Polynomial.monomial k), map_add, map_add, Polynomial.map_add, map_add, ha, hb]
    | monomial j r =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        Polynomial.Bivariate.equivMvPolynomial_C_C,
        Polynomial.Bivariate.equivMvPolynomial_C_X,
        Polynomial.Bivariate.equivMvPolynomial_X,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Polynomial.aeval_C, Polynomial.aeval_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.algebraMap_self, RingHom.id_apply]

lemma bv_C_degreeOf_1 {E : Type*} [Field E] (a : Polynomial E) :
    (Polynomial.Bivariate.equivMvPolynomial E (Polynomial.C a)).degreeOf 1 = 0 := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by simp [ha, hb]))
  | monomial j r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      Polynomial.Bivariate.equivMvPolynomial_C_C, Polynomial.Bivariate.equivMvPolynomial_C_X]
    exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans (degreeOf_X_pow_of_ne j (by decide)).le)

private lemma degreeOf_X_one_pow_le {E : Type*} [Field E] (k : ℕ) :
    ((X 1 : MvPolynomial (Fin 2) E) ^ k).degreeOf 1 ≤ k := by
  induction k with
  | zero => simp
  | succ m ihm =>
    rw [pow_succ]
    refine (degreeOf_mul_le _ _ _).trans ?_
    have hX1 : (X 1 : MvPolynomial (Fin 2) E).degreeOf 1 ≤ 1 := by
      rw [degreeOf_X]; simp
    exact Nat.add_le_add ihm hX1

lemma bv_degreeOf_1_le {E : Type*} [Field E] (p : Polynomial (Polynomial E)) :
    (Polynomial.Bivariate.equivMvPolynomial E p).degreeOf 1 ≤ p.natDegree := by
  classical
  have hsum : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ p.natDegree) →
      (∑ k ∈ s, Polynomial.Bivariate.equivMvPolynomial E (Polynomial.monomial k (p.coeff k))).degreeOf 1 ≤
        p.natDegree := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      refine (degreeOf_add_le _ _ _).trans (max_le ?_ (ih fun k hk => hs k (Finset.mem_insert_of_mem hk)))
      have hle : a ≤ p.natDegree := hs a (Finset.mem_insert_self a s)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.Bivariate.equivMvPolynomial_X]
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [bv_C_degreeOf_1, zero_add]
      exact (degreeOf_X_one_pow_le a).trans hle
  conv_lhs => rw [p.as_sum_support, map_sum]
  exact hsum p.support (fun k hk => Polynomial.le_natDegree_of_mem_supp k hk)

lemma ratFunc_aeval_comp {E M : Type*} [Field E] [Field M] [Algebra E M]
    (y : M) (hy : Transcendental E y) :
    let e : RatFunc E ≃ₐ[E] E⟮y⟯ := RatFunc.algEquivOfTranscendental y hy
    (Polynomial.aeval y : Polynomial E →ₐ[E] M).toRingHom =
      (algebraMap E⟮y⟯ M).comp (e.toRingHom.comp (algebraMap (Polynomial E) (RatFunc E))) := by
  intro e
  apply RingHom.ext
  intro g
  change Polynomial.aeval y g = (algebraMap E⟮y⟯ M) (e (algebraMap (Polynomial E) (RatFunc E) g))
  rw [RatFunc.algEquivOfTranscendental_algebraMap]
  change Polynomial.aeval y g = (E⟮y⟯.val : E⟮y⟯ →ₐ[E] M) (Polynomial.aeval (AdjoinSimple.gen E y) g)
  rw [← Polynomial.aeval_algHom_apply]
  rfl

lemma algHom_aeval_map {E₁ E₂ M₁ M₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    [Field M₁] [Field M₂] [Algebra E₁ M₁] [Algebra E₂ M₂] [Algebra E₁ M₂]
    (φ : M₁ →ₐ[E₁] M₂)
    (hcomm : ∀ a : E₁, φ (algebraMap E₁ M₁ a) = algebraMap E₂ M₂ (algebraMap E₁ E₂ a))
    (x₁ y₁ : M₁) (x₂ y₂ : M₂) (hx : φ x₁ = x₂) (hy : φ y₁ = y₂)
    (q : MvPolynomial (Fin 2) E₁) :
    φ (aeval ![x₁, y₁] q) = aeval ![x₂, y₂] (MvPolynomial.map (algebraMap E₁ E₂) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, map_C, aeval_C, hcomm]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, map_mul, map_mul, map_X, aeval_X, aeval_X, ha]
    fin_cases i
    · change _ * φ x₁ = _ * x₂; rw [hx]
    · change _ * φ y₁ = _ * y₂; rw [hy]

lemma algHom_add_mul {E M₁ M₂ : Type*} [CommRing E] [CommRing M₁] [CommRing M₂]
    [Algebra E M₁] [Algebra E M₂] (φ : M₁ →ₐ[E] M₂) (a b c : M₁) :
    φ (a + b * c) = φ a + φ b * φ c := by
  rw [map_add, map_mul]

lemma adjoin_pair_eq_top_of_mem {E M : Type*} [Field E] [Field M] [Algebra E M]
    (y z : M)
    (hmem : ∀ w : M, w ∈ IntermediateField.adjoin E⟮y⟯ ({z} : Set M)) :
    E⟮y, z⟯ = ⊤ := by
  have hEy : E⟮y⟯ ≤ E⟮y, z⟯ :=
    IntermediateField.adjoin_simple_le_iff.mpr (subset_adjoin E ({y, z} : Set M) (by simp))
  let K : IntermediateField E⟮y⟯ M :=
    { E⟮y, z⟯.toSubfield with
      algebraMap_mem' := fun a => hEy a.2 }
  have hle : IntermediateField.adjoin E⟮y⟯ ({z} : Set M) ≤ K :=
    IntermediateField.adjoin_le_iff.mpr (fun t ht => by
      rw [Set.mem_singleton_iff.mp ht]
      exact subset_adjoin E ({y, z} : Set M) (by simp))
  rw [eq_top_iff]
  intro w _
  exact hle (hmem w)

lemma adjoin_pair_eq_top_of_finrank_le {E M : Type*} [Field E] [Field M] [Algebra E M]
    (y z : M) [FiniteDimensional E⟮y⟯ M]
    (hge : Module.finrank E⟮y⟯ M ≤
      Module.finrank E⟮y⟯ (IntermediateField.adjoin E⟮y⟯ ({z} : Set M))) :
    E⟮y, z⟯ = ⊤ := by
  let KZ := IntermediateField.adjoin E⟮y⟯ ({z} : Set M)
  let fZ : KZ →ₗ[E⟮y⟯] M := KZ.val.toLinearMap
  have hfZ_inj : Function.Injective fZ := Subtype.val_injective
  have hle : Module.finrank E⟮y⟯ KZ ≤ Module.finrank E⟮y⟯ M :=
    LinearMap.finrank_le_finrank_of_injective hfZ_inj
  change Module.finrank E⟮y⟯ M ≤ Module.finrank E⟮y⟯ KZ at hge
  have hrange_top : LinearMap.range fZ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [LinearMap.finrank_range_of_inj hfZ_inj]; omega)
  refine adjoin_pair_eq_top_of_mem y z fun w => ?_
  have hw : w ∈ LinearMap.range fZ := hrange_top.symm ▸ Submodule.mem_top
  obtain ⟨u, rfl⟩ := hw
  exact u.2

lemma mem_adjoin_of_mem_adjoin_pair {E M : Type*} [Field E] [Field M] [Algebra E M]
    (y z w : M) (hw : w ∈ E⟮y, z⟯) :
    w ∈ IntermediateField.adjoin E⟮y⟯ ({z} : Set M) := by
  let K : IntermediateField E M :=
    (IntermediateField.adjoin E⟮y⟯ ({z} : Set M)).restrictScalars E
  have hle : E⟮y, z⟯ ≤ K := by
    rw [IntermediateField.adjoin_le_iff]
    intro t ht
    rcases ht with hty | htz
    · rw [hty]
      exact IntermediateField.algebraMap_mem (IntermediateField.adjoin E⟮y⟯ ({z} : Set M))
        ⟨y, mem_adjoin_simple_self E y⟩
    · rw [Set.mem_singleton_iff.mp htz]
      exact subset_adjoin E⟮y⟯ ({z} : Set M) rfl
  exact hle hw

lemma finrank_adjoin_eq_of_adjoin_pair_top {E M : Type*} [Field E] [Field M] [Algebra E M]
    (y z : M) (htop : E⟮y, z⟯ = ⊤) :
    Module.finrank E⟮y⟯ (IntermediateField.adjoin E⟮y⟯ ({z} : Set M)) =
      Module.finrank E⟮y⟯ M := by
  let KZ := IntermediateField.adjoin E⟮y⟯ ({z} : Set M)
  have hsurj : Function.Surjective (KZ.val.toLinearMap : KZ →ₗ[E⟮y⟯] M) := fun w =>
    ⟨⟨w, mem_adjoin_of_mem_adjoin_pair y z w (htop.symm ▸ IntermediateField.mem_top)⟩, rfl⟩
  exact LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective KZ.val.toLinearMap ⟨Subtype.val_injective, hsurj⟩)

namespace CurveData

variable (cd : CurveData)

lemma coordXY_not_both_alg :
    letI := planeCoord_isPrime cd.hl_absq
    ¬ (IsAlgebraic KQ (cd.coordX KQ cd.hl_absq) ∧ IsAlgebraic KQ (cd.coordY KQ cd.hl_absq)) := by
  have := planeCoord_isPrime cd.hl_absq
  intro hboth
  have hker : ∀ r : MvPolynomial (Fin 2) KQ, cd.evalPoly KQ cd.hl_absq r = 0 → fE KQ cd.l ∣ r :=
    fun r hr => (cd.evalPoly_eq_zero_iff KQ cd.hl_absq r).mp hr
  have hdrop (i j : Fin 2) (hij : j ≠ i)
      (hi : IsAlgebraic KQ (![cd.coordX KQ cd.hl_absq, cd.coordY KQ cd.hl_absq] i)) :
      (fE KQ cd.l).degreeOf j = 0 := by
    obtain ⟨p, hp_ne, hp0⟩ := hi
    have hp_ev : cd.evalPoly KQ cd.hl_absq (Polynomial.aeval (X i : MvPolynomial (Fin 2) KQ) p) = 0 := by
      unfold evalPoly
      rw [← Polynomial.aeval_algHom_apply]
      simpa using hp0
    obtain ⟨q, hq⟩ := hker _ hp_ev
    have hpX_ne : Polynomial.aeval (X i : MvPolynomial (Fin 2) KQ) p ≠ 0 := by
      intro h0
      exact hp_ne (transcendental_iff_injective.mp
        ((algebraicIndependent_X (Fin 2) KQ).transcendental i) (h0.trans (map_zero _).symm))
    have hq_ne : q ≠ 0 := fun h0 => hpX_ne (by rw [hq, h0, mul_zero])
    have hdeg0 := univariate_degreeOf_eq_zero i j hij p
    rw [hq, degreeOf_mul_eq cd.hl_absq.ne_zero hq_ne] at hdeg0
    omega
  have h0 : (fE KQ cd.l).degreeOf 0 = 0 := hdrop 1 0 (by decide) hboth.2
  have h1 : (fE KQ cd.l).degreeOf 1 = 0 := hdrop 0 1 (by decide) hboth.1
  have htot : (fE KQ cd.l).totalDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [totalDegree]
    apply Finset.sup_le
    intro α hα
    have hα0 : α 0 ≤ (fE KQ cd.l).degreeOf 0 := by
      rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hα
    have hα1 : α 1 ≤ (fE KQ cd.l).degreeOf 1 := by
      rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hα
    have hs : α.sum (fun _ e => e) = α 0 + α 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  exact cd.hl_absq.not_isUnit (isUnit_mvPoly_iff_totalDegree_zero.mpr ⟨cd.hl_absq.ne_zero, htot⟩)

lemma planeFuncMapEq_algebraMap_scalar {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (hf₁ : Irreducible (fE E₁ cd.l)) (hf₂ : Irreducible (fE E₂ cd.l)) (a : E₁) :
    letI := planeCoord_isPrime hf₁
    letI := planeCoord_isPrime hf₂
    planeFuncMapEq hf₁ hf₂ (fE_map cd.l) (algebraMap E₁ (PlaneFunc E₁ (fE E₁ cd.l)) a) =
      algebraMap E₂ (PlaneFunc E₂ (fE E₂ cd.l)) (algebraMap E₁ E₂ a) := by
  have := planeCoord_isPrime hf₁
  have := planeCoord_isPrime hf₂
  have h := cd.planeFuncMapEq_evalPoly hf₁ hf₂ (C a)
  rw [map_C] at h
  unfold evalPoly at h
  rw [aeval_C, aeval_C] at h
  exact h

private lemma exists_specialized_vanishing_Q (P : MvPolynomial (Fin 2) cd.R) (hP : P ≠ 0)
    (hP0 : letI := planeCoord_isPrime cd.fF_irred
      aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) P) = 0)
    (c : ℚ) :
    letI := planeCoord_isPrime cd.fQ_irred
    ∃ Q₀_0 : MvPolynomial (Fin 2) ℚ,
      Q₀_0 ≠ 0 ∧ Q₀_0.support ⊆ P.support ∧
      aeval ![cd.coordX ℚ cd.fQ_irred +
        algebraMap ℚ (PlaneFunc ℚ (fE ℚ cd.l)) c * cd.coordY ℚ cd.fQ_irred,
        cd.coordY ℚ cd.fQ_irred] Q₀_0 = 0 := by
  classical
  have := planeCoord_isPrime cd.fQ_irred
  have := planeCoord_isPrime cd.fF_irred
  let dP := P.totalDegree
  let HR : MvPolynomial (Fin 2) cd.R := pullWith dP P cd.DR cd.Ynum cd.Znum
  have hHF_dvd : fE cd.F cd.l ∣ MvPolynomial.map (algebraMap cd.R cd.F) HR := by
    rw [← cd.evalPoly_eq_zero_iff cd.F cd.fF_irred]
    rw [map_pullWith]
    have hPF_deg : (MvPolynomial.map (algebraMap cd.R cd.F) P).totalDegree ≤ dP := totalDegree_map _ P
    have hDF_ne : cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR) ≠ 0 := by
      rw [cd.DR_map_F]; exact cd.evalC_D_ne_zero cd.F cd.fF_irred
    have hev := aeval_pullWith dP (MvPolynomial.map (algebraMap cd.R cd.F) P)
      (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR)
      (MvPolynomial.map (algebraMap cd.R cd.F) cd.Ynum)
      (MvPolynomial.map (algebraMap cd.R cd.F) cd.Znum)
      hPF_deg ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred] hDF_ne
    change aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred] _ = 0
    rw [hev]
    have hvec : ![aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
          (MvPolynomial.map (algebraMap cd.R cd.F) cd.Ynum) /
          aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
            (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR),
        aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
          (MvPolynomial.map (algebraMap cd.R cd.F) cd.Znum) /
          aeval ![cd.coordX cd.F cd.fF_irred, cd.coordY cd.F cd.fF_irred]
            (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR)] = ![cd.genY, cd.genZ] := by
      funext i
      fin_cases i
      · exact cd.genY_eq_div.symm
      · exact cd.genZ_eq_div.symm
    rw [hvec, hP0, mul_zero]
  obtain ⟨SF, hSF⟩ := hHF_dvd
  obtain ⟨c0, SR, hc0_ne, hSR⟩ := clear_denom_mvPoly_frac (R := cd.R) (F := cd.F) SF
  have hdivR : C c0 * HR = cd.fR * SR := by
    apply MvPolynomial.map_injective (algebraMap cd.R cd.F) (IsFractionRing.injective cd.R cd.F)
    rw [map_mul, map_C, map_mul, hSR, hSF, cd.fR_map_F]
    ring
  obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hP
  have hprod_ne : c0 * P.coeff α₀ ≠ 0 := mul_ne_zero hc0_ne (mem_support_iff.mp hα₀)
  obtain ⟨w, hw⟩ := exists_eval_ne_zero_rat (c0 * P.coeff α₀) hprod_ne
  let x₀ : Fin cd.m → ℚ := Fin.addCases
    (fun i => (if i = cd.ix then (1 : ℚ) else 0) + (if i = cd.iy then c else 0))
    (fun i => if i = cd.iy then (1 : ℚ) else 0)
  let v : Fin cd.m → ℚ := fun k => w k - x₀ k
  let lineHom : cd.R →+* Polynomial ℚ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun k => Polynomial.C (x₀ k) + Polynomial.C (v k) * Polynomial.X)
  have heval1_lineHom (q : cd.R) : (lineHom q).eval 1 = MvPolynomial.eval w q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [lineHom]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a k ha =>
      simp only [map_mul, Polynomial.eval_mul, ha, eval_X, lineHom, eval₂Hom_X',
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, mul_one, v, add_sub_cancel]
  have heval0_lineHom (q : cd.R) : (lineHom q).eval 0 = MvPolynomial.eval x₀ q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [lineHom]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a k ha =>
      simp only [map_mul, Polynomial.eval_mul, ha, eval_X, lineHom, eval₂Hom_X',
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero]
  have hline_c0 : lineHom c0 ≠ 0 := by
    intro h0
    apply left_ne_zero_of_mul (show MvPolynomial.eval w c0 * MvPolynomial.eval w (P.coeff α₀) ≠ 0 by
      simpa [map_mul] using hw)
    rw [← heval1_lineHom, h0, Polynomial.eval_zero]
  have hline_Pα : lineHom (P.coeff α₀) ≠ 0 := by
    intro h0
    apply right_ne_zero_of_mul (show MvPolynomial.eval w c0 * MvPolynomial.eval w (P.coeff α₀) ≠ 0 by
      simpa [map_mul] using hw)
    rw [← heval1_lineHom, h0, Polynomial.eval_zero]
  let Q : MvPolynomial (Fin 2) (Polynomial ℚ) := MvPolynomial.map lineHom P
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : MvPolynomial (Fin 2) (Polynomial ℚ) => f.coeff α₀) h0
    rw [coeff_map, coeff_zero] at hc
    exact hline_Pα hc
  let r : ℕ := Q.support.inf' (MvPolynomial.support_nonempty.mpr hQ_ne)
    (fun α => (Q.coeff α).natTrailingDegree)
  obtain ⟨α₁, hα₁_mem, hα₁_eq⟩ := Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hQ_ne)
    (fun α => (Q.coeff α).natTrailingDegree)
  have hXr_dvd (α : Fin 2 →₀ ℕ) : Polynomial.X ^ r ∣ Q.coeff α := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    by_cases hα : α ∈ Q.support
    · have hle : r ≤ (Q.coeff α).natTrailingDegree := Finset.inf'_le _ hα
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hk hle)
    · rw [MvPolynomial.notMem_support_iff.mp hα, Polynomial.coeff_zero]
  choose qα hqα using hXr_dvd
  let Q₀ : MvPolynomial (Fin 2) (Polynomial ℚ) := ∑ α ∈ Q.support, monomial α (qα α)
  have hQ_eq : Q = C (Polynomial.X ^ r) * Q₀ := by
    apply MvPolynomial.ext
    intro α
    rw [coeff_C_mul]
    simp only [Q₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hα
    · exact hqα α
    · rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero]
  let Q₀_0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.map (Polynomial.evalRingHom 0) Q₀
  have hQ₀_0_supp : Q₀_0.support ⊆ P.support := by
    intro α hα
    have h1 : α ∈ Q₀.support := MvPolynomial.support_map_subset _ Q₀ hα
    have h2 : α ∈ Q.support := by
      by_contra hna
      have h0 : Q₀.coeff α = 0 := by
        simp only [Q₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
          ite_eq_right (fun h => (hna h).elim)]
      exact (mem_support_iff.mp h1) h0
    exact MvPolynomial.support_map_subset lineHom P h2
  have hQ₀_0_ne : Q₀_0 ≠ 0 := by
    intro h0
    have hcoeff0 : Q₀_0.coeff α₁ = 0 := by rw [h0, coeff_zero]
    rw [coeff_map] at hcoeff0
    have hQ₀_α₁ : Q₀.coeff α₁ = qα α₁ := by
      simp only [Q₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
        hα₁_mem, ↓reduceIte]
    rw [hQ₀_α₁] at hcoeff0
    change (qα α₁).eval 0 = 0 at hcoeff0
    have hcr : (Q.coeff α₁).coeff r = (qα α₁).coeff 0 := by
      rw [hqα α₁]
      simpa using Polynomial.coeff_X_pow_mul (qα α₁) r 0
    rw [Polynomial.coeff_zero_eq_eval_zero, hcoeff0] at hcr
    have hntd : (Q.coeff α₁).coeff (Q.coeff α₁).natTrailingDegree ≠ 0 :=
      Polynomial.coeff_natTrailingDegree_ne_zero.mpr (mem_support_iff.mp hα₁_mem)
    rw [← hα₁_eq] at hntd
    exact hntd hcr
  let liftP : Polynomial ℚ →+* Polynomial (PlaneFunc ℚ (fE ℚ cd.l)) :=
    Polynomial.mapRingHom (algebraMap ℚ (PlaneFunc ℚ (fE ℚ cd.l)))
  let evP : MvPolynomial (Fin 2) (Polynomial ℚ) →+* Polynomial (PlaneFunc ℚ (fE ℚ cd.l)) :=
    MvPolynomial.eval₂Hom liftP
      ![Polynomial.C (cd.coordX ℚ cd.fQ_irred), Polynomial.C (cd.coordY ℚ cd.fQ_irred)]
  have hevP_int (a : AList) :
      evP (MvPolynomial.map lineHom (MvPolynomial.map (Int.castRingHom cd.R) (mpoly a))) =
        Polynomial.C (cd.evalC ℚ cd.fQ_irred a) := by
    have hmap : MvPolynomial.map lineHom (MvPolynomial.map (Int.castRingHom cd.R) (mpoly a)) =
        MvPolynomial.map (Polynomial.C.comp (Int.castRingHom ℚ)) (mpoly a) := by
      rw [MvPolynomial.map_map]
      rw [show lineHom.comp (Int.castRingHom cd.R) = Polynomial.C.comp (Int.castRingHom ℚ) from
        Subsingleton.elim _ _]
    rw [hmap]
    have h1 : ∀ p : MvPolynomial (Fin 2) ℤ,
        evP (MvPolynomial.map (Polynomial.C.comp (Int.castRingHom ℚ)) p) =
          Polynomial.C (aeval ![cd.coordX ℚ cd.fQ_irred, cd.coordY ℚ cd.fQ_irred]
            (MvPolynomial.map (Int.castRingHom ℚ) p)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C z => simp [evP, liftP]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha =>
        simp only [map_mul, map_X, ha, evP, eval₂Hom_X', aeval_X]
        fin_cases i <;> simp
    exact h1 (mpoly a)
  have hdivP := congrArg (fun p => evP (MvPolynomial.map lineHom p)) hdivR
  simp only [map_mul] at hdivP
  have hfP0 : evP (MvPolynomial.map lineHom cd.fR) = 0 := by
    rw [fR, hevP_int, evalC, (cd.evalPoly_eq_zero_iff ℚ cd.fQ_irred _).mpr dvd_rfl, map_zero]
  rw [hfP0, zero_mul] at hdivP
  have hc0P : evP (MvPolynomial.map lineHom (C c0)) ≠ 0 := by
    rw [map_C]
    simp only [evP, eval₂Hom_C, liftP]
    intro h0
    exact hline_c0 (Polynomial.map_injective (algebraMap ℚ (PlaneFunc ℚ (fE ℚ cd.l)))
      (algebraMap ℚ (PlaneFunc ℚ (fE ℚ cd.l))).injective
      (h0.trans (Polynomial.map_zero _).symm))
  have hHP0 : evP (MvPolynomial.map lineHom HR) = 0 := (mul_eq_zero.mp hdivP).resolve_left hc0P
  let Yt : Polynomial (PlaneFunc ℚ (fE ℚ cd.l)) :=
    ∑ i : Fin cd.n, liftP (lineHom (X (Fin.castAdd cd.n i))) * Polynomial.C (cd.sig ℚ cd.fQ_irred i)
  let Zt : Polynomial (PlaneFunc ℚ (fE ℚ cd.l)) :=
    ∑ i : Fin cd.n, liftP (lineHom (X (Fin.natAdd cd.n i))) * Polynomial.C (cd.sig ℚ cd.fQ_irred i)
  have hDQ_ne : cd.evalC ℚ cd.fQ_irred cd.D ≠ 0 := cd.evalC_D_ne_zero ℚ cd.fQ_irred
  have hYt_mul : Polynomial.C (cd.evalC ℚ cd.fQ_irred cd.D) * Yt =
      evP (MvPolynomial.map lineHom cd.Ynum) := by
    simp only [Yt, Ynum, map_sum, map_mul, map_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hevP_int]
    simp only [evP, eval₂Hom_C]
    rw [mul_left_comm, ← map_mul, sig, mul_div_cancel₀ _ hDQ_ne]
  have hZt_mul : Polynomial.C (cd.evalC ℚ cd.fQ_irred cd.D) * Zt =
      evP (MvPolynomial.map lineHom cd.Znum) := by
    simp only [Zt, Znum, map_sum, map_mul, map_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hevP_int]
    simp only [evP, eval₂Hom_C]
    rw [mul_left_comm, ← map_mul, sig, mul_div_cancel₀ _ hDQ_ne]
  have hQ_eval_zero : MvPolynomial.eval₂Hom liftP ![Yt, Zt] Q = 0 := by
    have hmul : Polynomial.C (cd.evalC ℚ cd.fQ_irred cd.D) ^ dP *
        MvPolynomial.eval₂Hom liftP ![Yt, Zt] Q = evP (MvPolynomial.map lineHom HR) := by
      simp only [HR, pullWith, map_sum]
      conv_lhs => rw [Q.as_sum, map_sum, Finset.mul_sum]
      have hsupp : Q.support ⊆ P.support := MvPolynomial.support_map_subset lineHom P
      refine Finset.sum_subset_zero_on_sdiff hsupp ?_ ?_
      · intro α hα
        have hna : α ∉ Q.support := (Finset.mem_sdiff.mp hα).2
        have h0 : lineHom (P.coeff α) = 0 := by
          rw [← coeff_map]
          exact MvPolynomial.notMem_support_iff.mp hna
        simp only [map_mul, map_pow, map_C, evP, h0, map_zero, zero_mul]
      · intro α hα
        have hαP : α ∈ P.support := hsupp hα
        have hle : α 0 + α 1 ≤ dP := by
          have h1 := le_totalDegree hαP
          have h2 : α.sum (fun _ e => e) = α 0 + α 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
          omega
        simp only [map_mul, map_pow, map_C, eval₂Hom_monomial,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          ← hYt_mul, ← hZt_mul, mul_pow]
        have hDmap : evP (MvPolynomial.map lineHom cd.DR) = Polynomial.C (cd.evalC ℚ cd.fQ_irred cd.D) :=
          hevP_int cd.D
        rw [hDmap]
        have hCcoeff : evP (C (lineHom (P.coeff α))) = liftP (Q.coeff α) := by
          simp only [evP, eval₂Hom_C, Q, coeff_map]
        rw [hCcoeff]
        have hpow : Polynomial.C (cd.evalC ℚ cd.fQ_irred cd.D) ^ dP =
            Polynomial.C (cd.evalC ℚ cd.fQ_irred cd.D) ^ (α 0) *
            Polynomial.C (cd.evalC ℚ cd.fQ_irred cd.D) ^ (α 1) *
            Polynomial.C (cd.evalC ℚ cd.fQ_irred cd.D) ^ (dP - (α 0 + α 1)) := by
          rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle]
        rw [hpow]
        ring
    rw [hHP0] at hmul
    have hCne : Polynomial.C (cd.evalC ℚ cd.fQ_irred cd.D) ^ dP ≠ 0 :=
      pow_ne_zero dP (Polynomial.C_ne_zero.mpr hDQ_ne)
    exact (mul_eq_zero.mp hmul).resolve_left hCne
  rw [hQ_eq, map_mul, eval₂Hom_C] at hQ_eval_zero
  have hXr_ne : liftP (Polynomial.X ^ r) ≠ 0 := by
    have hX : liftP (Polynomial.X ^ r) = Polynomial.X ^ r := by
      simp only [liftP, map_pow, Polynomial.coe_mapRingHom, Polynomial.map_X]
    rw [hX]
    exact pow_ne_zero r Polynomial.X_ne_zero
  have hQ₀_eval_zero : MvPolynomial.eval₂Hom liftP ![Yt, Zt] Q₀ = 0 :=
    (mul_eq_zero.mp hQ_eval_zero).resolve_left hXr_ne
  have hev0_liftP (q : Polynomial ℚ) :
      (liftP q).eval 0 = algebraMap ℚ (PlaneFunc ℚ (fE ℚ cd.l)) (q.eval 0) := by
    simp only [liftP, Polynomial.coe_mapRingHom, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
  have hev0_Yt : Yt.eval 0 = cd.coordX ℚ cd.fQ_irred +
      algebraMap ℚ (PlaneFunc ℚ (fE ℚ cd.l)) c * cd.coordY ℚ cd.fQ_irred := by
    simp only [Yt, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      hev0_liftP, heval0_lineHom, eval_X, x₀, Fin.addCases_left, map_add, add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single cd.ix]
      · simp [cd.sig_ix ℚ cd.fQ_irred]
      · intro i _ hne; simp [hne]
      · intro hna; exact (hna (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single cd.iy]
      · simp [cd.sig_iy ℚ cd.fQ_irred]
      · intro i _ hne; simp [hne]
      · intro hna; exact (hna (Finset.mem_univ _)).elim
  have hev0_Zt : Zt.eval 0 = cd.coordY ℚ cd.fQ_irred := by
    simp only [Zt, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      hev0_liftP, heval0_lineHom, eval_X, x₀, Fin.addCases_right]
    rw [Finset.sum_eq_single cd.iy]
    · simp [cd.sig_iy ℚ cd.fQ_irred]
    · intro i _ hne; simp [hne]
    · intro hna; exact (hna (Finset.mem_univ _)).elim
  have hQ₀_0_evalQ : aeval ![cd.coordX ℚ cd.fQ_irred +
      algebraMap ℚ (PlaneFunc ℚ (fE ℚ cd.l)) c * cd.coordY ℚ cd.fQ_irred,
      cd.coordY ℚ cd.fQ_irred] Q₀_0 = 0 := by
    have h0 := congrArg (Polynomial.evalRingHom (0 : PlaneFunc ℚ (fE ℚ cd.l))) hQ₀_eval_zero
    rw [map_zero] at h0
    have hcomp : (Polynomial.evalRingHom (0 : PlaneFunc ℚ (fE ℚ cd.l))).comp
          (MvPolynomial.eval₂Hom liftP ![Yt, Zt]) =
        (aeval ![Yt.eval 0, Zt.eval 0] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] PlaneFunc ℚ (fE ℚ cd.l)).toRingHom.comp
          (MvPolynomial.map (Polynomial.evalRingHom 0)) := by
      apply MvPolynomial.ringHom_ext
      · intro q
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          eval₂Hom_C, map_C, aeval_C, Polynomial.coe_evalRingHom, hev0_liftP]
      · intro i
        fin_cases i <;> simp
    have h1 := RingHom.congr_fun hcomp Q₀
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    rw [h0] at h1
    rw [← hev0_Yt, ← hev0_Zt]
    exact h1.symm
  exact ⟨Q₀_0, hQ₀_0_ne, hQ₀_0_supp, hQ₀_0_evalQ⟩

theorem deg_ge_n_of_aeval_genYZ_eq_zero (P : MvPolynomial (Fin 2) cd.R) (hP : P ≠ 0)
    (hP0 : letI := planeCoord_isPrime cd.fF_irred
      aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) P) = 0) :
    cd.n ≤ P.degreeOf 1 ∧ cd.n ≤ P.totalDegree := by
  classical
  have := planeCoord_isPrime cd.fQ_irred
  have := planeCoord_isPrime cd.hl_absq
  have := planeCoord_isPrime cd.fF_irred
  obtain ⟨c, hc_deg1, hc_tot⟩ := exists_shear_degreeOf_eq_totalDegree (fE KQ cd.l) cd.hl_absq.ne_zero
  obtain ⟨Q₀_0, hQ₀_0_ne, hQ₀_0_supp, hQ₀_0_evalQ⟩ := cd.exists_specialized_vanishing_Q P hP hP0 c
  let cK : KQ := algebraMap ℚ KQ c
  let shearFwd : MvPolynomial (Fin 2) KQ →ₐ[KQ] MvPolynomial (Fin 2) KQ :=
    aeval ![X 0 - C cK * X 1, X 1]
  let shearBwd : MvPolynomial (Fin 2) KQ →ₐ[KQ] MvPolynomial (Fin 2) KQ :=
    aeval ![X 0 + C cK * X 1, X 1]
  have hshear_inv : shearBwd.comp shearFwd = AlgHom.id KQ _ := by
    ext i; fin_cases i <;> simp [shearFwd, shearBwd]
  have hshear_inv' : shearFwd.comp shearBwd = AlgHom.id KQ _ := by
    ext i; fin_cases i <;> simp [shearFwd, shearBwd]
  let shearEquiv : MvPolynomial (Fin 2) KQ ≃ₐ[KQ] MvPolynomial (Fin 2) KQ :=
    AlgEquiv.ofAlgHom shearFwd shearBwd hshear_inv' hshear_inv
  let G : MvPolynomial (Fin 2) KQ := shearFwd (fE KQ cd.l)
  have hG_irr : Irreducible G := cd.hl_absq.map shearEquiv.toMulEquiv
  have hG_deg1 : G.degreeOf 1 = cd.n := hc_deg1.trans (totalDegree_fE cd.l)
  have hG_tot : G.totalDegree = cd.n := hc_tot.trans (totalDegree_fE cd.l)
  let φK := planeFuncMapEq cd.fQ_irred cd.hl_absq (fE_map cd.l)
  let xK := cd.coordX KQ cd.hl_absq
  let yK := cd.coordY KQ cd.hl_absq
  have hQ₀_0_evalK : aeval ![xK + algebraMap KQ _ cK * yK, yK]
      (MvPolynomial.map (algebraMap ℚ KQ) Q₀_0) = 0 := by
    have h1 := congrArg φK hQ₀_0_evalQ
    rw [map_zero] at h1
    have hX : φK (cd.coordX ℚ cd.fQ_irred) = xK := by
      simpa [evalPoly, xK] using cd.planeFuncMapEq_evalPoly cd.fQ_irred cd.hl_absq (X 0)
    have hY : φK (cd.coordY ℚ cd.fQ_irred) = yK := by
      simpa [evalPoly, yK] using cd.planeFuncMapEq_evalPoly cd.fQ_irred cd.hl_absq (X 1)
    have hcomm := cd.planeFuncMapEq_algebraMap_scalar cd.fQ_irred cd.hl_absq
    have hx_eq : φK (cd.coordX ℚ cd.fQ_irred +
          algebraMap ℚ (PlaneFunc ℚ (fE ℚ cd.l)) c * cd.coordY ℚ cd.fQ_irred) =
        xK + algebraMap KQ (PlaneFunc KQ (fE KQ cd.l)) cK * yK := by
      rw [algHom_add_mul φK, hX, hY, hcomm c]
    have hev_φK := algHom_aeval_map φK hcomm
      (cd.coordX ℚ cd.fQ_irred + algebraMap ℚ (PlaneFunc ℚ (fE ℚ cd.l)) c * cd.coordY ℚ cd.fQ_irred)
      (cd.coordY ℚ cd.fQ_irred)
      (xK + algebraMap KQ (PlaneFunc KQ (fE KQ cd.l)) cK * yK)
      yK hx_eq hY Q₀_0
    rw [← hev_φK]
    exact h1
  have hG_eval : aeval ![xK + algebraMap KQ _ cK * yK, yK] G = 0 := by
    have hcomp : (aeval ![xK + algebraMap KQ _ cK * yK, yK] : MvPolynomial (Fin 2) KQ →ₐ[KQ] _).comp shearFwd =
        aeval ![xK, yK] := by
      ext i
      fin_cases i <;> simp [shearFwd]
    have h1 := AlgHom.congr_fun hcomp (fE KQ cd.l)
    change aeval ![xK + algebraMap KQ _ cK * yK, yK] G = cd.evalPoly KQ cd.hl_absq (fE KQ cd.l) at h1
    rw [h1, (cd.evalPoly_eq_zero_iff KQ cd.hl_absq _).mpr dvd_rfl]
  have hmoving : GenericCharts.Moving KQ (xK + algebraMap KQ _ cK * yK, yK) := by
    rintro ⟨h1, h2⟩
    apply cd.coordXY_not_both_alg
    refine ⟨?_, h2⟩
    have hx_eq : cd.coordX KQ cd.hl_absq =
        (xK + algebraMap KQ _ cK * yK) - algebraMap KQ _ cK * yK := by
      change xK = _
      ring
    rw [hx_eq]
    exact h1.sub ((isAlgebraic_algebraMap cK).mul h2)
  have hkerG := GenericCharts.generic hG_irr _ _ hG_eval hmoving
  have hG_dvd : G ∣ MvPolynomial.map (algebraMap ℚ KQ) Q₀_0 := by
    rw [← Ideal.mem_span_singleton, ← hkerG, RingHom.mem_ker]
    exact hQ₀_0_evalK
  obtain ⟨qG, hqG⟩ := hG_dvd
  have hQ₀_K_ne : MvPolynomial.map (algebraMap ℚ KQ) Q₀_0 ≠ 0 := fun h0 =>
    hQ₀_0_ne (MvPolynomial.map_injective _ (algebraMap ℚ KQ).injective (h0.trans (map_zero _).symm))
  have hqG_ne : qG ≠ 0 := fun h0 => hQ₀_K_ne (by rw [hqG, h0, mul_zero])
  have hdeg1_K : cd.n ≤ (MvPolynomial.map (algebraMap ℚ KQ) Q₀_0).degreeOf 1 := by
    rw [hqG, degreeOf_mul_eq hG_irr.ne_zero hqG_ne, hG_deg1]
    omega
  have htot_K : cd.n ≤ (MvPolynomial.map (algebraMap ℚ KQ) Q₀_0).totalDegree := by
    rw [hqG, totalDegree_mul_of_isDomain hG_irr.ne_zero hqG_ne, hG_tot]
    omega
  have hdeg1_Q : (MvPolynomial.map (algebraMap ℚ KQ) Q₀_0).degreeOf 1 = Q₀_0.degreeOf 1 := by
    simp only [degreeOf_eq_sup, support_map_of_injective _ (algebraMap ℚ KQ).injective]
  have htot_Q : (MvPolynomial.map (algebraMap ℚ KQ) Q₀_0).totalDegree = Q₀_0.totalDegree := by
    simp only [totalDegree, support_map_of_injective _ (algebraMap ℚ KQ).injective]
  rw [hdeg1_Q] at hdeg1_K
  rw [htot_Q] at htot_K
  have hdeg1_le : Q₀_0.degreeOf 1 ≤ P.degreeOf 1 := by
    rw [degreeOf_eq_sup, degreeOf_eq_sup]
    exact Finset.sup_mono hQ₀_0_supp
  have htot_le : Q₀_0.totalDegree ≤ P.totalDegree := by
    rw [totalDegree, totalDegree]
    exact Finset.sup_mono hQ₀_0_supp
  exact ⟨hdeg1_K.trans hdeg1_le, htot_K.trans htot_le⟩

theorem genY_transcendental :
    letI := planeCoord_isPrime cd.fF_irred
    Transcendental cd.F cd.genY := by
  have := planeCoord_isPrime cd.fF_irred
  intro halg
  obtain ⟨p, hp_ne, hp0⟩ := halg
  let pMv : MvPolynomial (Fin 2) cd.F := Polynomial.aeval (X 0 : MvPolynomial (Fin 2) cd.F) p
  have hpMv_ne : pMv ≠ 0 := by
    intro h0
    exact hp_ne (transcendental_iff_injective.mp
      ((algebraicIndependent_X (Fin 2) cd.F).transcendental 0) (h0.trans (map_zero _).symm))
  have hpMv_deg1 : pMv.degreeOf 1 = 0 := univariate_degreeOf_eq_zero 0 1 (by decide) p
  obtain ⟨c, P, hc_ne, hP_eq⟩ := clear_denom_mvPoly_frac (R := cd.R) (F := cd.F) pMv
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hP_eq
    have hCc : (C (algebraMap cd.R cd.F c) : MvPolynomial (Fin 2) cd.F) ≠ 0 :=
      C_ne_zero.mpr (fun h0 => hc_ne (IsFractionRing.injective cd.R cd.F (h0.trans (map_zero _).symm)))
    exact hpMv_ne ((mul_eq_zero.mp hP_eq.symm).resolve_left hCc)
  have hP0 : aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) P) = 0 := by
    rw [hP_eq, map_mul, show aeval ![cd.genY, cd.genZ] pMv = Polynomial.aeval cd.genY p from by
      unfold pMv; rw [← Polynomial.aeval_algHom_apply]; simp, hp0, mul_zero]
  have hge := (cd.deg_ge_n_of_aeval_genYZ_eq_zero P hP_ne hP0).1
  have hP_deg1 : P.degreeOf 1 = 0 := by
    have h1 : (MvPolynomial.map (algebraMap cd.R cd.F) P).degreeOf 1 = P.degreeOf 1 := by
      simp only [degreeOf_eq_sup, support_map_of_injective _ (IsFractionRing.injective cd.R cd.F)]
    rw [← h1, hP_eq]
    have hle := degreeOf_C_mul_le pMv 1 (algebraMap cd.R cd.F c)
    omega
  have hn := cd.n_pos
  omega

lemma genYZ_birational_F :
    letI := planeCoord_isPrime cd.fF_irred
    FiniteDimensional cd.F⟮cd.genY⟯ (PlaneFunc cd.F (fE cd.F cd.l)) ∧
    Module.finrank cd.F⟮cd.genY⟯ (PlaneFunc cd.F (fE cd.F cd.l)) = cd.n ∧
    cd.F⟮cd.genY, cd.genZ⟯ = ⊤ := by
  have := planeCoord_isPrime cd.fF_irred
  obtain ⟨hfd, hle⟩ := cd.finrank_le_n cd.F cd.fF_irred cd.genY_mem_W1 cd.genY_transcendental
  let FY := cd.F⟮cd.genY⟯
  have : FiniteDimensional FY (PlaneFunc cd.F (fE cd.F cd.l)) := hfd
  have hZ_int : IsIntegral FY cd.genZ := (Algebra.IsIntegral.of_finite FY _).isIntegral cd.genZ
  let mp : Polynomial FY := minpoly FY cd.genZ
  let e : RatFunc cd.F ≃ₐ[cd.F] FY := RatFunc.algEquivOfTranscendental cd.genY cd.genY_transcendental
  let mpR : Polynomial (RatFunc cd.F) := mp.map e.symm.toRingHom
  let pInt : Polynomial (Polynomial cd.F) :=
    IsLocalization.integerNormalization (nonZeroDivisors (Polynomial cd.F)) mpR
  obtain ⟨aD, haD, haD_eq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial cd.F)) mpR
  change pInt.map (algebraMap (Polynomial cd.F) (RatFunc cd.F)) = aD • mpR at haD_eq
  let bvF := Polynomial.Bivariate.equivMvPolynomial cd.F
  let pMvF : MvPolynomial (Fin 2) cd.F := bvF pInt
  have hpMvF_ne : pMvF ≠ 0 := by
    intro h0
    have hpInt0 : pInt = 0 := bvF.injective (h0.trans (map_zero _).symm)
    rw [hpInt0, Polynomial.map_zero] at haD_eq
    have haD_u : algebraMap (Polynomial cd.F) (RatFunc cd.F) aD ≠ 0 :=
      (IsLocalization.map_units (RatFunc cd.F) ⟨aD, haD⟩).ne_zero
    have hmpR_ne : mpR ≠ 0 := by
      intro hm0
      exact (minpoly.ne_zero hZ_int)
        (Polynomial.map_injective e.symm.toRingHom e.symm.injective (hm0.trans (Polynomial.map_zero _).symm))
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at haD_eq
    exact hmpR_ne ((mul_eq_zero.mp haD_eq.symm).resolve_left (Polynomial.C_ne_zero.mpr haD_u))
  have hpInt_deg : pInt.natDegree = mp.natDegree := by
    have hmpR_deg : mpR.natDegree = mp.natDegree :=
      Polynomial.natDegree_map_eq_of_injective e.symm.injective mp
    have hinj := IsFractionRing.injective (Polynomial cd.F) (RatFunc cd.F)
    have h1 := Polynomial.natDegree_map_eq_of_injective hinj pInt
    rw [haD_eq, Algebra.smul_def, Polynomial.algebraMap_apply,
      Polynomial.natDegree_C_mul (IsLocalization.map_units (RatFunc cd.F) ⟨aD, haD⟩).ne_zero,
      hmpR_deg] at h1
    exact h1.symm
  have hpMvF_deg1 : pMvF.degreeOf 1 ≤ mp.natDegree :=
    (bv_degreeOf_1_le pInt).trans hpInt_deg.le
  have hpMvF_eval : aeval ![cd.genY, cd.genZ] pMvF = 0 := by
    rw [bv_aeval, ratFunc_aeval_comp cd.genY cd.genY_transcendental,
      ← Polynomial.map_map, ← Polynomial.map_map, haD_eq, Algebra.smul_def,
      Polynomial.algebraMap_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.map_C]
    have hmp_back : mpR.map e.toRingHom = mp := by
      simp only [mpR, Polynomial.map_map]
      have hid : e.toRingHom.comp e.symm.toRingHom = RingHom.id FY := by ext x; simp
      rw [hid, Polynomial.map_id]
    rw [hmp_back, Polynomial.aeval_mul, Polynomial.aeval_map_algebraMap, minpoly.aeval, mul_zero]
  obtain ⟨c, P, hc_ne, hP_eq⟩ := clear_denom_mvPoly_frac (R := cd.R) (F := cd.F) pMvF
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hP_eq
    have hCc : (C (algebraMap cd.R cd.F c) : MvPolynomial (Fin 2) cd.F) ≠ 0 :=
      C_ne_zero.mpr (fun h0 => hc_ne (IsFractionRing.injective cd.R cd.F (h0.trans (map_zero _).symm)))
    exact hpMvF_ne ((mul_eq_zero.mp hP_eq.symm).resolve_left hCc)
  have hP0 : aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) P) = 0 := by
    rw [hP_eq, map_mul, hpMvF_eval, mul_zero]
  have hge := (cd.deg_ge_n_of_aeval_genYZ_eq_zero P hP_ne hP0).1
  have hP_deg1 : P.degreeOf 1 ≤ mp.natDegree := by
    have h1 : (MvPolynomial.map (algebraMap cd.R cd.F) P).degreeOf 1 = P.degreeOf 1 := by
      simp only [degreeOf_eq_sup, support_map_of_injective _ (IsFractionRing.injective cd.R cd.F)]
    rw [← h1, hP_eq]
    exact (degreeOf_C_mul_le pMvF 1 (algebraMap cd.R cd.F c)).trans hpMvF_deg1
  let KZ : IntermediateField FY (PlaneFunc cd.F (fE cd.F cd.l)) :=
    IntermediateField.adjoin FY ({cd.genZ} : Set (PlaneFunc cd.F (fE cd.F cd.l)))
  let fZ : KZ →ₗ[FY] PlaneFunc cd.F (fE cd.F cd.l) := KZ.val.toLinearMap
  have hfZ_inj : Function.Injective fZ := Subtype.val_injective
  have hfin_adj : Module.finrank FY KZ = mp.natDegree :=
    IntermediateField.adjoin.finrank hZ_int
  have hfin_le_tot : Module.finrank FY KZ ≤ Module.finrank FY (PlaneFunc cd.F (fE cd.F cd.l)) :=
    LinearMap.finrank_le_finrank_of_injective hfZ_inj
  change Module.finrank FY (PlaneFunc cd.F (fE cd.F cd.l)) ≤ cd.n at hle
  have hfin_eq : Module.finrank FY (PlaneFunc cd.F (fE cd.F cd.l)) = cd.n := by omega
  have htop_F : cd.F⟮cd.genY, cd.genZ⟯ = ⊤ :=
    adjoin_pair_eq_top_of_finrank_le cd.genY cd.genZ (by change Module.finrank FY _ ≤ Module.finrank FY KZ; omega)
  exact ⟨hfd, hfin_eq, htop_F⟩

def genYL : PlaneFunc cd.L (fE cd.L cd.l) :=
  letI := planeCoord_isPrime cd.fF_irred
  letI := planeCoord_isPrime cd.fL_irred
  planeFuncMapEq cd.fF_irred cd.fL_irred (fE_map cd.l) cd.genY

def genZL : PlaneFunc cd.L (fE cd.L cd.l) :=
  letI := planeCoord_isPrime cd.fF_irred
  letI := planeCoord_isPrime cd.fL_irred
  planeFuncMapEq cd.fF_irred cd.fL_irred (fE_map cd.l) cd.genZ

lemma genYL_mem_W1 : letI := planeCoord_isPrime cd.fL_irred; cd.genYL ∈ cd.W cd.L cd.fL_irred 1 := by
  have := planeCoord_isPrime cd.fF_irred
  have := planeCoord_isPrime cd.fL_irred
  unfold genYL genY
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_mul, cd.planeFuncMapEq_sig cd.fF_irred cd.fL_irred i]
  have hcomm : planeFuncMapEq cd.fF_irred cd.fL_irred (fE_map cd.l)
      (algebraMap cd.F (PlaneFunc cd.F (fE cd.F cd.l)) (algebraMap cd.R cd.F (X (Fin.castAdd cd.n i)))) =
      algebraMap cd.L (PlaneFunc cd.L (fE cd.L cd.l))
        (algebraMap cd.F cd.L (algebraMap cd.R cd.F (X (Fin.castAdd cd.n i)))) :=
    (planeFuncMapEq cd.fF_irred cd.fL_irred (fE_map cd.l)).commutes _
  rw [hcomm, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (cd.sig_mem_W1 cd.L cd.fL_irred i)

lemma genYL_transcendental :
    letI := planeCoord_isPrime cd.fL_irred
    Transcendental cd.L cd.genYL := by
  have := planeCoord_isPrime cd.fF_irred
  have := planeCoord_isPrime cd.fL_irred
  intro halg
  obtain ⟨p, hp_ne, hp0⟩ := halg
  let φ := planeFuncMapEq cd.fF_irred cd.fL_irred (fE_map cd.l)
  obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr (Polynomial.support_eq_empty.not.mpr hp_ne)
  have hc0 : p.coeff k₀ ≠ 0 := Polynomial.mem_support_iff.mp hk₀
  obtain ⟨π, hπ⟩ := exists_linearMap_apply_eq_one (E₁ := cd.F) (E₂ := cd.L) hc0
  have hsumL : ∑ k ∈ p.support, p.coeff k • φ (cd.genY ^ k) = 0 := by
    rw [p.as_sum_support, map_sum] at hp0
    rw [← hp0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.aeval_monomial, map_pow, ← Algebra.smul_def]
    rfl
  have hsumF : ∑ k ∈ p.support, π (p.coeff k) • (cd.genY ^ k) = 0 :=
    linearDisjoint_frac_eq cd.fF_irred cd.fL_irred (fE_map cd.l) p.support (fun k => cd.genY ^ k)
      (fun k => p.coeff k) hsumL π
  let q : Polynomial cd.F := ∑ k ∈ p.support, Polynomial.monomial k (π (p.coeff k))
  have hq_ne : q ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial cd.F => f.coeff k₀) h0
    rw [Polynomial.coeff_zero] at hc
    unfold q at hc
    rw [← Polynomial.lcoeff_apply, map_sum] at hc
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial] at hc
    rw [Finset.sum_eq_single k₀] at hc
    · simp [hπ] at hc
    · intro k _ hne; exact Finsupp.single_eq_of_ne hne.symm
    · intro hna; exact (hna hk₀).elim
  have hq0 : Polynomial.aeval cd.genY q = 0 := by
    simp only [q, map_sum, Polynomial.aeval_monomial]
    simpa only [Algebra.smul_def] using hsumF
  exact cd.genY_transcendental ⟨q, hq_ne, hq0⟩

lemma genYZ_minpoly_deg_L :
    letI := planeCoord_isPrime cd.fL_irred
    IsIntegral cd.L⟮cd.genYL⟯ cd.genZL ∧
    (minpoly cd.L⟮cd.genYL⟯ cd.genZL).natDegree = cd.n := by
  have := planeCoord_isPrime cd.fF_irred
  have := planeCoord_isPrime cd.fL_irred
  obtain ⟨hfd, hle⟩ := cd.finrank_le_n cd.L cd.fL_irred cd.genYL_mem_W1 cd.genYL_transcendental
  let LY := cd.L⟮cd.genYL⟯
  have : FiniteDimensional LY (PlaneFunc cd.L (fE cd.L cd.l)) := hfd
  have hZ_int : IsIntegral LY cd.genZL := (Algebra.IsIntegral.of_finite LY _).isIntegral cd.genZL
  refine ⟨hZ_int, ?_⟩
  let mp : Polynomial LY := minpoly LY cd.genZL
  have hmp_le : mp.natDegree ≤ cd.n := by
    let KZ : IntermediateField LY (PlaneFunc cd.L (fE cd.L cd.l)) :=
      IntermediateField.adjoin LY ({cd.genZL} : Set (PlaneFunc cd.L (fE cd.L cd.l)))
    have h1 : Module.finrank LY KZ = mp.natDegree := IntermediateField.adjoin.finrank hZ_int
    have h2 : Module.finrank LY KZ ≤ Module.finrank LY (PlaneFunc cd.L (fE cd.L cd.l)) :=
      LinearMap.finrank_le_finrank_of_injective (f := KZ.val.toLinearMap) Subtype.val_injective
    change Module.finrank LY (PlaneFunc cd.L (fE cd.L cd.l)) ≤ cd.n at hle
    omega
  let e : RatFunc cd.L ≃ₐ[cd.L] LY := RatFunc.algEquivOfTranscendental cd.genYL cd.genYL_transcendental
  let mpR : Polynomial (RatFunc cd.L) := mp.map e.symm.toRingHom
  let pInt : Polynomial (Polynomial cd.L) :=
    IsLocalization.integerNormalization (nonZeroDivisors (Polynomial cd.L)) mpR
  obtain ⟨aD, haD, haD_eq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial cd.L)) mpR
  change pInt.map (algebraMap (Polynomial cd.L) (RatFunc cd.L)) = aD • mpR at haD_eq
  let bvL := Polynomial.Bivariate.equivMvPolynomial cd.L
  let pMvL : MvPolynomial (Fin 2) cd.L := bvL pInt
  have hpMvL_ne : pMvL ≠ 0 := by
    intro h0
    have hpInt0 : pInt = 0 := bvL.injective (h0.trans (map_zero _).symm)
    rw [hpInt0, Polynomial.map_zero] at haD_eq
    have haD_u : algebraMap (Polynomial cd.L) (RatFunc cd.L) aD ≠ 0 :=
      (IsLocalization.map_units (RatFunc cd.L) ⟨aD, haD⟩).ne_zero
    have hmpR_ne : mpR ≠ 0 := by
      intro hm0
      exact (minpoly.ne_zero hZ_int)
        (Polynomial.map_injective e.symm.toRingHom e.symm.injective (hm0.trans (Polynomial.map_zero _).symm))
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at haD_eq
    exact hmpR_ne ((mul_eq_zero.mp haD_eq.symm).resolve_left (Polynomial.C_ne_zero.mpr haD_u))
  have hpInt_deg : pInt.natDegree = mp.natDegree := by
    have hmpR_deg : mpR.natDegree = mp.natDegree :=
      Polynomial.natDegree_map_eq_of_injective e.symm.injective mp
    have hinj := IsFractionRing.injective (Polynomial cd.L) (RatFunc cd.L)
    have h1 := Polynomial.natDegree_map_eq_of_injective hinj pInt
    rw [haD_eq, Algebra.smul_def, Polynomial.algebraMap_apply,
      Polynomial.natDegree_C_mul (IsLocalization.map_units (RatFunc cd.L) ⟨aD, haD⟩).ne_zero,
      hmpR_deg] at h1
    exact h1.symm
  have hpMvL_deg1 : pMvL.degreeOf 1 ≤ mp.natDegree :=
    (bv_degreeOf_1_le pInt).trans hpInt_deg.le
  have hpMvL_eval : aeval ![cd.genYL, cd.genZL] pMvL = 0 := by
    rw [bv_aeval, ratFunc_aeval_comp cd.genYL cd.genYL_transcendental,
      ← Polynomial.map_map, ← Polynomial.map_map, haD_eq, Algebra.smul_def,
      Polynomial.algebraMap_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.map_C]
    have hmp_back : mpR.map e.toRingHom = mp := by
      simp only [mpR, Polynomial.map_map]
      have hid : e.toRingHom.comp e.symm.toRingHom = RingHom.id LY := by ext x; simp
      rw [hid, Polynomial.map_id]
    rw [hmp_back, Polynomial.aeval_mul, Polynomial.aeval_map_algebraMap, minpoly.aeval, mul_zero]
  obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hpMvL_ne
  obtain ⟨π, hπ⟩ := exists_linearMap_apply_eq_one (E₁ := cd.F) (E₂ := cd.L) (mem_support_iff.mp hα₀)
  let pMvF : MvPolynomial (Fin 2) cd.F := mapLin π pMvL
  have hpMvF_ne : pMvF ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : MvPolynomial (Fin 2) cd.F => q.coeff α₀) h0
    rw [coeff_zero, coeff_mapLin, hπ] at hc
    exact one_ne_zero hc
  let φ := planeFuncMapEq cd.fF_irred cd.fL_irred (fE_map cd.l)
  have hsumL : ∑ α ∈ pMvL.support, pMvL.coeff α • φ (cd.genY ^ (α 0) * cd.genZ ^ (α 1)) = 0 := by
    rw [pMvL.as_sum, map_sum] at hpMvL_eval
    rw [← hpMvL_eval]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_mul, map_pow, ← Algebra.smul_def]
    rfl
  have hsumF := linearDisjoint_frac_eq cd.fF_irred cd.fL_irred (fE_map cd.l) pMvL.support
    (fun α => cd.genY ^ (α 0) * cd.genZ ^ (α 1)) (fun α => pMvL.coeff α) hsumL π
  have hpMvF_eval : aeval ![cd.genY, cd.genZ] pMvF = 0 := by
    rw [pMvF.as_sum, map_sum]
    have hsub : pMvF.support ⊆ pMvL.support := by
      intro α hα
      by_contra hna
      have h0 : pMvF.coeff α = 0 := by
        rw [coeff_mapLin, MvPolynomial.notMem_support_iff.mp hna, map_zero]
      exact (mem_support_iff.mp hα) h0
    rw [← hsumF]
    refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
    · intro α hα
      have hna : α ∉ pMvF.support := (Finset.mem_sdiff.mp hα).2
      have h0 : π (pMvL.coeff α) = 0 := by
        rw [← coeff_mapLin]
        exact MvPolynomial.notMem_support_iff.mp hna
      rw [h0, zero_smul]
    · intro α _
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ← Algebra.smul_def, pMvF, coeff_mapLin]
  have hpMvF_deg1 : pMvF.degreeOf 1 ≤ pMvL.degreeOf 1 := by
    rw [degreeOf_eq_sup, degreeOf_eq_sup]
    apply Finset.sup_mono
    intro α hα
    by_contra hna
    have h0 : pMvF.coeff α = 0 := by
      rw [coeff_mapLin, MvPolynomial.notMem_support_iff.mp hna, map_zero]
    exact (mem_support_iff.mp hα) h0
  obtain ⟨c, P, hc_ne, hP_eq⟩ := clear_denom_mvPoly_frac (R := cd.R) (F := cd.F) pMvF
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hP_eq
    have hCc : (C (algebraMap cd.R cd.F c) : MvPolynomial (Fin 2) cd.F) ≠ 0 :=
      C_ne_zero.mpr (fun h0 => hc_ne (IsFractionRing.injective cd.R cd.F (h0.trans (map_zero _).symm)))
    exact hpMvF_ne ((mul_eq_zero.mp hP_eq.symm).resolve_left hCc)
  have hP0 : aeval ![cd.genY, cd.genZ] (MvPolynomial.map (algebraMap cd.R cd.F) P) = 0 := by
    rw [hP_eq, map_mul, hpMvF_eval, mul_zero]
  have hge := (cd.deg_ge_n_of_aeval_genYZ_eq_zero P hP_ne hP0).1
  have hP_deg1 : P.degreeOf 1 ≤ mp.natDegree := by
    have h1 : (MvPolynomial.map (algebraMap cd.R cd.F) P).degreeOf 1 = P.degreeOf 1 := by
      simp only [degreeOf_eq_sup, support_map_of_injective _ (IsFractionRing.injective cd.R cd.F)]
    rw [← h1, hP_eq]
    exact ((degreeOf_C_mul_le pMvF 1 (algebraMap cd.R cd.F c)).trans hpMvF_deg1).trans hpMvL_deg1
  change mp.natDegree = cd.n
  omega

end CurveData

end Conjectures.CenterManuscripts.ModelProjectionEquation
