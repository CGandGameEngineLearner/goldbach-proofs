import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.BoxMemSubmoduleDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.SubmoduleDepMembership
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.IsoLinMemSubmoduleDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.SubfieldArithmetic

section

noncomputable section

namespace ExplicitBounds.DepRelTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ExplicitBounds.DepFactTheory
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

private theorem monomialMemSubmoduleDep_8 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [Field K] {ω : ι → ℝ} {a : ProjectiveVarietiesCondition dep} {γ : ℝ} (h : asIdealEqP p ω a ≤ γ) :
    (monomial a (1 : K) : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω γ :=
  depIffSupport.2 fun b hb => by rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem finsuppWeightApplyEq {p : ℕ} {ι : Type} {dep : ι → ℕ} {ω ω' : ι → ℝ} {a : ProjectiveVarietiesCondition dep}
    (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) : asIdealEqP p ω a = asIdealEqP p ω' a := by
  simp only [asIdealEqP, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v hvImpl => by rw [h v hvImpl]

private def elimInr_81 {r m : ℕ} (w : elimInr (arithmeticInProof_62 r m)) :
    elimInr (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = Arithmetic.modularFormCard.LtImpl.b0Impl then 1 else 0, w.1.2), w.2⟩

private theorem mapDomainIdentity_10 (p : ℕ) {r m : ℕ} (A : ProjectiveVarietiesCondition (arithmeticInProof_62 r m)) :
    asIdealEqP p 1 (A.mapDomain elimInr_81) = asIdealEqP p 1 A := by
  simp only [asIdealEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
  rfl

private def arithmeticAllDegreesForm_62 (p r m : ℕ) : ProjectiveVarietiesCondition (arithmeticInProof_62 r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1),
    Finsupp.single (elimInrArithmetic (Arithmetic.modularFormCard.LtImpl.u v j)) ((ex r j - 1) * p ^ m)

private theorem grpOverEqMonomial_2 (p : ℕ) [Fact p.Prime] (r m : ℕ) :
    grpOver p (arithmeticInProof_62 r m) (PrimeFieldClosure p) (map (Int.castRingHom _) (Arithmetic.modularFormCard.mvPolynomialInProof_4 r)) =
      monomial (arithmeticAllDegreesForm_62 p r m) 1 := by
  simp only [arithmeticAllDegreesForm_62, monomial_sum_one, ← X_pow_eq_monomial, Arithmetic.modularFormCard.mvPolynomialInProof_4, map_prod, map_pow,
      map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [grpOver, aeval_X, aevalIdentity, WittVector.coeff_mk, arithmeticInProof_62, Nat.add_sub_cancel,
    Nat.zero_lt_succ, ↓reduceDIte]
  rw [← pow_mul, mul_comm]
  rfl

private theorem rBound_33 (p r m G : ℕ) {R : ProjectiveVarietiesCondition (arithmeticInProof_62 r m)}
    (hR : ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ ex r j →
      (ex r j - 1) * G * p ^ m ≤ R (elimInrArithmetic (Arithmetic.modularFormCard.LtImpl.u v j))) :
    G • arithmeticAllDegreesForm_62 p r m ≤ R := by
  intro w
  simp only [Finsupp.smul_apply, smul_eq_mul, arithmeticAllDegreesForm_62, Finsupp.finsetSum_apply]
  by_cases hw : ∃ v j, elimInrArithmetic (Arithmetic.modularFormCard.LtImpl.u v j) = w
  · obtain ⟨v, j, rfl⟩ := hw
    have hinj : ∀ v' j', elimInrArithmetic (m := m) (Arithmetic.modularFormCard.LtImpl.u v' j') = elimInrArithmetic
        (Arithmetic.modularFormCard.LtImpl.u v j) ↔
        v' = v ∧ j' = j := by
      refine fun v' j' => ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
      simpa [elimInrArithmetic] using congrArg (fun w : elimInr (arithmeticInProof_62 r m) => w.1.1) h
    simp only [Finsupp.single_apply, hinj]
    rw [Fintype.sum_eq_single v fun v' hvImpl => by simp [hvImpl],
      Fintype.sum_eq_single j fun j' hj => by simp [hj]]
    simp only [and_self, ↓reduceIte]
    rcases lt_or_ge (ex r j) 2 with he | he
    · simp [show ex r j - 1 = 0 by omega]
    · exact (le_of_eq (by ring)).trans (hR v j he)
  · simp only [not_exists] at hw
    simp [hw]

private theorem arithmeticEqMonomial (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (b : ProjectiveVarietiesCondition (arithmeticInProof_62 r m))
    (hb : ∀ w ∈ b.support, w.1.1 ∉ ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl} : Finset
        (Arithmetic.modularFormCard.LtImpl r))) :
    arithmeticInProof_141 p (PrimeFieldClosure p) r m (monomial b 1) = monomial b 1 := by
  rw [aeval_unique (arithmeticInProof_141 p (PrimeFieldClosure p) r m), aeval_monomial, monomial_eq, map_one, C_1,
    one_mul, one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  have hy := hb _ hw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact congrArg (· ^ b w) (subfieldIdentity_26 p r m w.1.1 w.1.2 w.2 hy.1 hy.2)

private theorem subfieldEqArithmetic (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (A : ProjectiveVarietiesCondition (arithmeticInProof_62 r m))
    (hA : ∀ w ∈ A.support, w.1.1 ∈ ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl} : Finset
        (Arithmetic.modularFormCard.LtImpl r))) :
    ev (PrimeFieldClosure p) (fun _ : Fin 7 => m + 1) (placeCarrier p (PrimeFieldClosure p) r m)
      (monomial (A.mapDomain elimInr_81) 1) = arithmeticInProof_141 p (PrimeFieldClosure p) r m (monomial A 1) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    fun _ _ _ => pow_add _ _ _, aeval_unique (arithmeticInProof_141 p (PrimeFieldClosure p) r m), aeval_monomial, map_one,
    one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  obtain ⟨⟨y, j⟩, hj⟩ := w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA _ hw with rfl | rfl
  · exact congrArg (· ^ A _) (subfieldEqPlaceCarrier_2 p r m j hj).symm
  · exact congrArg (· ^ A _) (subfieldEqPlaceCarrier p r m j hj).symm

private theorem arithmeticMemSubmodule (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hk : arithmeticSubmodule_2 r s l m ≤ k) (a : ProjectiveVarietiesCondition (arithmeticInProof_62 r m))
    (h₁ : asIdealEqP p 1 a ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * ((2 * Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s) : ℕ) : ℝ))
    (h₂ : asIdealEqP p (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl}) a ≤ ((2 * Arithmetic.modularFormCard.submoduleInProof_26 m *
        (l + s) : ℕ) : ℝ))
    (ha : ArithmeticSubmoduleCondition p r s l m a) :
    arithmeticInProof_141 p (PrimeFieldClosure p) r m (monomial a 1) ∈
      (Submodule.span (PrimeFieldClosure p) {arithmeticInProof_86 p _ r m Arithmetic.modularFormCard.LtImpl.maxLeRange ^ (Arithmetic.modularFormCard.submoduleInProof_26 m * (l
          - (2 * s + 1)))} ⊔
        submoduleArithmetic_3 p (PrimeFieldClosure p) r m k) *
          submoduleDep p (arithmeticInProof_62 r m) _ 1 (arithmeticSubmodule_2 r s l m) := by
  classical
  set D : ℝ := ((2 * Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s) : ℕ) : ℝ) with hD
  set G := Arithmetic.modularFormCard.submoduleInProof_26 m * (l - (2 * s + 1))
  set A := a.filter
      fun w => w.1.1 ∈ ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl} : Finset (Arithmetic.modularFormCard.LtImpl r))
  set R := a.filter
      fun w => w.1.1 ∉ ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl} : Finset (Arithmetic.modularFormCard.LtImpl r))
  have hAs : ∀ w ∈ A.support, w.1.1 ∈ ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl} : Finset
      (Arithmetic.modularFormCard.LtImpl r)) := fun w hw =>
    by_contra fun h => Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ h)
  have hRs : ∀ w ∈ R.support, w.1.1 ∉ ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl} : Finset
      (Arithmetic.modularFormCard.LtImpl r)) := fun w hw h =>
    Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ (not_not.2 h))
  have supportCoeff_37 : A + R = a := Finsupp.filter_add_filter_not a _
  have honeImpl : ∀ y : Arithmetic.modularFormCard.LtImpl r, (0 : ℝ) ≤ (1 : Arithmetic.modularFormCard.LtImpl r → ℝ) y := fun _ => zero_le_one
  have hAa : asIdealEqP p (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl}) a = asIdealEqP p 1 A := by
    have hR0Impl : asIdealEqP p (valuationLtOne_2 {Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl}) R = 0 := by
      rw [finsuppWeightApplyEq (ω' := 0) fun w hw => by simp [valuationLtOne_2, hRs w hw]]
      simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
    rw [← supportCoeff_37, mLeAdd, hR0Impl, add_zero, finsuppWeightApplyEq (ω' := 1) fun w hw => by simp [valuationLtOne_2, hAs w hw]]
  have hAD : asIdealEqP p 1 A ≤ D := hAa ▸ h₂
  have hdegImpl : asIdealEqP p 1 A + asIdealEqP p 1 R ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * D := by rwa [← mLeAdd, supportCoeff_37]
  have hA0Impl := degreeNonneg (p := p) honeImpl A
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hr4 : (r : ℝ) + 2 ≤ 6 * r ^ 4 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [pow_le_pow_left₀ zero_le_two this 3]
  have hAddBound_22 : (arithmeticSubmodule_2 r s l m : ℝ) = 18 * r ^ 4 * D := by
    rw [hD, arithmeticSubmodule_2]; push_cast; ring
  have hkkImpl : 18 * (r : ℝ) ^ 4 * D ≤ k := hAddBound_22 ▸ (by exact_mod_cast hk)
  have hValueEqZero_19 : D ≤ 18 * (r : ℝ) ^ 4 * D := by nlinarith
  have hsplit : arithmeticInProof_141 p (PrimeFieldClosure p) r m (monomial a 1) =
      arithmeticInProof_141 p (PrimeFieldClosure p) r m (monomial A 1) * monomial R 1 := by
    rw [← supportCoeff_37, ← arithmeticEqMonomial p r m R hRs, ← map_mul, monomial_mul_monomial,
      one_mul]
  have hAevalEqMulLeMulRight : arithmeticInProof_141 p (PrimeFieldClosure p) r m (monomial A 1) ∈
      submoduleDep p (arithmeticInProof_62 r m) (PrimeFieldClosure p) 1 (6 * r ^ 4 * asIdealEqP p 1 A) :=
    subfieldMemSubmoduleDep_14 p r m hr _ _ (monomialMemSubmoduleDep_8 le_rfl)
  rcases ha with hz | hz
  ·
    have hI : arithmeticInProof_141 p (PrimeFieldClosure p) r m (monomial A 1) ∈ submoduleArithmetic_3 p (PrimeFieldClosure p) r m k := by
      rw [← subfieldEqArithmetic p r m A hAs, submoduleArithmetic_3, Arithmetic.submoduleInProof_15]
      refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨depIffSupport_3.2 fun b hb => ?_,
        monomialMemSubmoduleDep_8 ?_⟩)
      · rw [Finset.mem_singleton.1 (support_monomial_subset hb), mapDomainIdentity_10,
          ← hAa]
        exact hz
      · rw [mapDomainIdentity_10]
        linarith
    rw [hsplit]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right hI) (monomialMemSubmoduleDep_8 ?_)
    rw [hAddBound_22]
    nlinarith [mul_nonneg (sub_nonneg.2 hr4) hD0]
  ·
    set E := arithmeticAllDegreesForm_62 p r m
    set ψ := arithmeticInProof_86 p (PrimeFieldClosure p) r m Arithmetic.modularFormCard.LtImpl.maxLeRange
    have hle : G • E ≤ R := rBound_33 p r m G fun v j he =>
      (hz v j he).trans_eq (Finsupp.filter_apply_pos _ _ (by simp [elimInrArithmetic])).symm
    set R' := R - G • E
    have hR' : G • E + R' = R := add_tsub_cancel_of_le hle
    have hE0 := degreeNonneg (p := p) honeImpl E
    have hUnivIdentity_3 : (G : ℝ) * asIdealEqP p 1 E + asIdealEqP p 1 R' = asIdealEqP p 1 R := by
      rw [← hR', mLeAdd]
      simp only [asIdealEqP, map_nsmul, nsmul_eq_mul]
    have hk1Impl : 1 ≤ k := by
      refine le_trans (Nat.pos_of_ne_zero ?_) hk
      unfold arithmeticSubmodule_2 Arithmetic.modularFormCard.submoduleInProof_26
      have : 0 < l + s := by omega
      positivity
    have hrel : ψ - monomial E 1 ∈ submoduleArithmetic_3 p (PrimeFieldClosure p) r m k := by
      have := grpOverMemSubfield p r m k 6 hk1Impl
      rw [show Arithmetic.modularFormCard.rel r 6 = X Arithmetic.modularFormCard.LtImpl.maxLeRange - Arithmetic.modularFormCard.mvPolynomialInProof_4 r from rfl, map_sub,
          map_X, map_sub, grpOverEqMonomial_2] at this
      exact this
    have hψ : ψ ∈ submoduleDep p (arithmeticInProof_62 r m) (PrimeFieldClosure p) 1 1 := by
      simpa [ψ, arithmeticInProof_86] using grpOverMemSubmoduleDep_7 (p := p) (dep := arithmeticInProof_62 r m)
        (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (PrimeFieldClosure p) (Arithmetic.modularFormCard.LtImpl.maxLeRange : Arithmetic.modularFormCard.LtImpl r))
    have hMonomialIdentity_3 : (monomial R (1 : PrimeFieldClosure p)) = monomial E 1 ^ G * monomial R' 1 := by
      rw [monomial_pow, one_pow, monomial_mul_monomial, one_mul, hR']
    set S := ∑ i ∈ Finset.range G, ψ ^ i * monomial E 1 ^ (G - 1 - i)
    have hgeom : S * (ψ - monomial E 1) = ψ ^ G - monomial E 1 ^ G := geom_sum₂_mul _ _ _
    have hS : S ∈ submoduleDep p (arithmeticInProof_62 r m) (PrimeFieldClosure p) 1 (G + G * asIdealEqP p 1 E) := by
      refine Submodule.sum_mem _ fun i hi => qMemDep
        (mulMemDep (powMemDep hψ i) (powMemDep (monomialMemSubmoduleDep_8 le_rfl) _)) ?_
      have h₁ : (i : ℝ) ≤ G := by exact_mod_cast (Finset.mem_range.1 hi).le
      have h₂ : ((G - 1 - i : ℕ) : ℝ) ≤ G := by exact_mod_cast by omega
      nlinarith
    set c := arithmeticInProof_141 p (PrimeFieldClosure p) r m (monomial A 1) * monomial R' 1
    have hc : c ∈ submoduleDep p (arithmeticInProof_62 r m) (PrimeFieldClosure p) 1 (6 * r ^ 4 * asIdealEqP p 1 A + asIdealEqP p 1 R') :=
      mulMemDep hAevalEqMulLeMulRight (monomialMemSubmoduleDep_8 le_rfl)
    have mDifferentiableAt : (G : ℝ) ≤ D := by
      rw [hD]
      exact_mod_cast (Nat.mul_le_mul_left (Arithmetic.modularFormCard.submoduleInProof_26 m)
          (by omega : l - (2 * s + 1) ≤ 2 * (l + s))).trans
        (by ring_nf; rfl)
    have heq : arithmeticInProof_141 p (PrimeFieldClosure p) r m (monomial a 1) =
        ψ ^ G * c - (ψ - monomial E 1) * (S * c) := by
      rw [hsplit, hMonomialIdentity_3]
      linear_combination c * hgeom
    rw [heq, hAddBound_22]
    have hPowLeA_2 := mul_nonneg (sub_nonneg.2 hAD) (by linarith : (0 : ℝ) ≤ 6 * r ^ 4 - 1)
    have hRangeIdentity_4 := mul_nonneg (sub_nonneg.2 hr4) hD0
    have hGE := mul_nonneg (Nat.cast_nonneg G) hE0
    refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) (qMemDep hc ?_))
      (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (qMemDep (mulMemDep hS hc) ?_))
    · nlinarith
    · nlinarith

theorem subfieldArithmetic_2 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ)
    (P : idealMvPowerSeries (PrimeFieldClosure p) (depInProof 2 (m + 1))) (Pt : idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_62 r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : arithmeticSubmodule_2 r s l m ≤ k)
    (hP : P ∈ submoduleInProof_14 p (PrimeFieldClosure p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s)
    (hE : ev (p := p) (PrimeFieldClosure p) (depInProof 2 (m + 1)) (arithmeticInProof_112 p (PrimeFieldClosure p) r m) P =
      (arithmeticInProof_86 p _ r m Arithmetic.modularFormCard.LtImpl.coeffGt * arithmeticInProof_86 p _ r m Arithmetic.modularFormCard.LtImpl.equivPerm_2) ^ arithmeticSubmodule
          r s l m * Pt) :
    Pt ∈ (Submodule.span (PrimeFieldClosure p) {arithmeticInProof_86 p _ r m Arithmetic.modularFormCard.LtImpl.maxLeRange ^ (Arithmetic.modularFormCard.submoduleInProof_26 m *
        (l - (2 * s + 1)))} ⊔
        submoduleArithmetic_3 p (PrimeFieldClosure p) r m k) *
      submoduleDep p (arithmeticInProof_62 r m) _ 1 (arithmeticSubmodule_2 r s l m) := by
  obtain ⟨succPos_3, hEImpl, h₁, h₂, h₃, h₄, h₅⟩ := existsSubfield_2 p r s l m P hr hl hp hP
  obtain rfl := mulLeftCancelPowNeZeroEq_3 p r m _ Pt succPos_3 (hE.symm.trans hEImpl)
  obtain ⟨hd, hDistEqBy_15⟩ := submoduleDepMembership_10 p r s l m Pt hr hl h₁ h₂ h₃ h₄ h₅
  obtain ⟨hs, hsab⟩ := isoLinMemSubmoduleDep p r m hr _ _ Pt (Nat.cast_nonneg _) hd hDistEqBy_15
  have hZImpl := subfieldArithmetic p r s l m P Pt hr hl hp hP hE
  rw [← subfieldEqQ p r m Pt, (isoLin p (PrimeFieldClosure p) r m Pt).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [show ∀ c : PrimeFieldClosure p, monomial a c = c • monomial a 1 from fun c => by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  refine Submodule.smul_mem _ _ (arithmeticMemSubmodule p r s l m k hr hl hk a ?_
    (depIffSupport.1 hsab a ha) (hZImpl a ha))
  have := depIffSupport.1 hs a ha
  push_cast at this ⊢
  linarith

end ExplicitBounds.DepRelTheory
