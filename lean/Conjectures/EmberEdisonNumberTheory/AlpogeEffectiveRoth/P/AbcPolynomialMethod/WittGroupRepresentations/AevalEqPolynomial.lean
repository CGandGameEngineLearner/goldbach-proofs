module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.EndSpecialLinearGroupRangeRatFunc
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def aevalEqPolynomial_2 (I J L : ProjectiveVarietiesCondition dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem monomialIdentity_25 (I J L : ProjectiveVarietiesCondition dep) : (D p A J (monomial L 1)).coeff I = (aevalEqPolynomial_2 p I J L : A) := by
  have h := mvPolynomialIdentity_45 (p := p) (Int.castRingHom A) J (monomial L (1 : ℤ))
  rw [map_monomial, map_one] at h
  rw [h, coeff_map]
  rfl

theorem addIdentity_471 [DecidableEq ι] {I J L : ProjectiveVarietiesCondition dep} (h : aevalEqPolynomial_2 p I J L ≠ 0) : mapDomainEqDegree p L = mapDomainEqDegree p I + mapDomainEqDegree p J := by
  obtain ⟨b, hb, hw⟩ := addIdentity_12 (p := p) (mem_support_iff.mpr h)
  have : b = L := by simpa [support_monomial] using hb
  rwa [this] at hw

theorem unfoldEndEq (I J L : ProjectiveVarietiesCondition dep) : aevalEqPolynomial_2 p I J L = aevalEqPolynomial_2 p J I L := by
  unfold aevalEqPolynomial_2
  rw [← constantCoeffEqCoeff (p := p) I, ← constantCoeffEqCoeff (p := p) J, ← Module.End.mul_apply, ← Module.End.mul_apply,
    (commuteInProof_19 I J).eq]

theorem coeffIdentity_32 (I J : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries A dep) {s : Finset (ProjectiveVarietiesCondition dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, aevalEqPolynomial_2 p I J L • Q.coeff L := by
  have hQ : Q = ∑ L ∈ s, Q.coeff L • monomial L (1 : A) := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero]]
    exact Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hQ]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, monomialIdentity_25, smul_eq_mul, zsmul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem supportIdentity_7 (z : Pt p ι S) (Q : idealMvPowerSeries A dep) {s : Finset (ProjectiveVarietiesCondition dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero], map_sum]
  exact Finset.sum_congr rfl fun L _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem depEqAlgebraMap {B : Type} [CommRing B] [Algebra B S] (y : Pt p ι A) (I : ProjectiveVarietiesCondition dep) :
    ev B dep (Pt.map (algebraMap A S) y) (monomial I 1) = algebraMap A S (ev A dep y (monomial I 1)) := by
  simp [ev, aeval_monomial, Pt.map, map_finsuppProd]

theorem depEqAlgebraMap_2 (Q : idealMvPowerSeries A dep) : ev A dep (0 : Pt p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have h := subfieldIdentity (Algebra.ofId A S) (0 : Pt p ι A) Q
  have h0 : Pt.map (Algebra.ofId A S : A →+* S) (0 : Pt p ι A) = 0 := by
    funext l
    exact map_zero _
  rw [h0, depEqConstantCoeff] at h
  exact h.symm

theorem coeffIdentity_77 {T : idealMvPowerSeries A dep}
    (h : ∀ x y : Pt p ι (idealMvPowerSeries (idealMvPowerSeries A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (I : ProjectiveVarietiesCondition dep) :
    D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (Pt.map (C : idealMvPowerSeries A dep →+* idealMvPowerSeries (idealMvPowerSeries A dep) dep) (aevalIdentity p dep A)) T = C T := by
    have := subfieldIdentity (IsScalarTower.toAlgHom A (idealMvPowerSeries A dep) (idealMvPowerSeries (idealMvPowerSeries A dep) dep)) (aevalIdentity p dep A) T
    rw [depEqQ] at this
    exact this.symm
  have h2 : ev A dep (aevalIdentity p dep (idealMvPowerSeries A dep)) T = MvPolynomial.map C T := by
    have : ev A dep (aevalIdentity p dep (idealMvPowerSeries A dep)) = mapAlgHom (Algebra.ofId A (idealMvPowerSeries A dep)) := by
      refine algHom_ext fun v => ?_
      rw [depEqCoeff]
      simp [aevalIdentity, v.2]
      rfl
    rw [this]
    rfl
  rw [pderivIdentity_2, isRelPrimeBind, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem depIdentity_45 {T : idealMvPowerSeries A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : Pt p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  rw [aevalIdentity_10 x y T (s := (isRelPrimeBind p dep A T).support ∪ T.support) Finset.subset_union_left,
    supportIdentity_7 y T (s := (isRelPrimeBind p dep A T).support ∪ T.support) Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h, ← smul_eq_C_mul, map_smul, smul_mul_assoc, mul_smul_comm]

end points

theorem monoMemSubmodule {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E} {M : Submodule K E}
    (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E} (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') :
    x * y ∈ M := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_le.mpr ?_ this
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

theorem sumMembership_17 [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E] {M : Submodule K E}
    (I J : ProjectiveVarietiesCondition dep) (s : Finset (ProjectiveVarietiesCondition dep)) {t : ProjectiveVarietiesCondition dep → E} (h : ∀ L, mapDomainEqDegree p L = mapDomainEqDegree p I + mapDomainEqDegree p J → t L ∈ M) :
    ∑ L ∈ s, aevalEqPolynomial_2 p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  by_cases h0 : aevalEqPolynomial_2 p I J L = 0
  · rw [h0, zero_smul]
    exact M.zero_mem
  · exact zsmul_mem (h L (addIdentity_471 h0)) _

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.EndSpecialLinearGroupRangeRatFunc
