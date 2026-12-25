module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.DepExpand
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.DepRestrictSupportEqSpan

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
  {A : Type} [CommRing A] [Algebra K A] {T : idealMvPowerSeries A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : idealMvPowerSeries K dep →ₐ[K] A := aeval fun β => ν β.1.1 (evalEqZero_8 β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem genIdentity_19 (β : elimInr dep) : gen dep K ν (X β) = ν β.1.1 (evalEqZero_8 β).1.2 := aeval_X _ _

omit [Fintype ι] in
theorem submoduleSubsetSpanMem_4 (h : DepConstantCoeffDepData p T) : (1 : A) ∈ submoduleInProof_113 p K T 0 :=
  Submodule.subset_span ⟨0, depEqZero, h.zero.symm⟩

theorem powMembership_48 (h : DepConstantCoeffDepData p T) {x : A} {w : ι → ℕ} (hx : x ∈ submoduleInProof_113 p K T w) (s : ℕ) :
    x ^ s ∈ submoduleInProof_113 p K T (s • w) := by
  induction s with
  | zero => simpa using submoduleSubsetSpanMem_4 h
  | succ s ih => rw [pow_succ, succ_nsmul]; exact h.mulMemIteratedPreimage K ih hx

theorem genMembership_4 (h : DepConstantCoeffDepData p T) (hν : ∀ l i, ν l i ∈ submoduleInProof_113 p K T (Pi.single l (p ^ i))) (a : ProjectiveVarietiesCondition dep) :
    gen dep K ν (monomial a 1) ∈ submoduleInProof_113 p K T (mapDomainInProof p a) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [mapDomainEqZero, monomial_zero', map_one, map_one]
    exact submoduleSubsetSpanMem_4 h
  | add a b ha hb =>
    rw [mapDomainIdentity_3, ← one_mul (1 : K), ← monomial_mul_monomial, map_mul]
    exact h.mulMemIteratedPreimage K ha hb
  | single v s =>
    rw [mapDomainEqSingle, ← X_pow_eq_monomial, map_pow, genIdentity_19, mul_comm, ← smul_eq_mul, Pi.single_smul]
    exact powMembership_48 h (hν _ _) s

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A := (restrictSupport K {a : ProjectiveVarietiesCondition dep | mapDomainInProof p a = w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem genMemDep (a : ProjectiveVarietiesCondition dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (mapDomainInProof p a) :=
  ⟨monomial a 1, (monomial_mem_restrictSupport K).2 (Or.inl rfl), rfl⟩

omit [Fact p.Prime] [Fintype ι] in
theorem depMembership_30 : (1 : A) ∈ hom p dep K ν 0 := by
  have := genMemDep (p := p) (K := K) (ν := ν) (0 : ProjectiveVarietiesCondition dep)
  rwa [mapDomainEqZero, monomial_zero', map_one, map_one] at this

omit [Fact p.Prime] [Fintype ι] in
theorem mulMemDep_13 {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w) (hy : y ∈ hom p dep K ν w') :
    x * y ∈ hom p dep K ν (w + w') := by
  obtain ⟨Q, hQ, rfl⟩ := hx
  obtain ⟨R, hR, rfl⟩ := hy
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := supportEqAdd ha
  rw [Set.mem_ofPred_eq, mapDomainIdentity_3, show mapDomainInProof p b = w from hQ hb, show mapDomainInProof p b' = w' from hR hb']

omit [Fact p.Prime] [Fintype ι] in
theorem powMemDep_8 (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  by_cases hi : i < dep l
  · have key : ∀ v : elimInr dep, ν v.1.1 v.1.2 ^ s ∈ hom p dep K ν (Pi.single v.1.1 (p ^ v.1.2 * s)) := fun v => by
      have := genMemDep (p := p) (K := K) (ν := ν) (Finsupp.single (evalEqZero_8 v) s)
      rwa [mapDomainEqSingle, ← X_pow_eq_monomial, map_pow, genIdentity_19, vIdentity_10] at this
    exact key ⟨(l, i), hi⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using depMembership_30
    · rw [hν l i (not_lt.1 hi), zero_pow hs.ne']
      exact Submodule.zero_mem _

variable (p K ν) in
def IsLocalRingIdealCondition (P : idealMvPowerSeries A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (mapDomainEqDegree p I)

omit [Fact p.Prime] [Fintype ι] in
theorem depInProof_34 : IsLocalRingIdealCondition p K ν (1 : idealMvPowerSeries A dep) := by
  intro I
  rw [coeff_one]
  split_ifs with h
  · rw [← h, depEqZero]
    exact depMembership_30
  · exact Submodule.zero_mem _

omit [Fact p.Prime] [Fintype ι] in
theorem IsLocalRingIdealCondition.mul {P R : idealMvPowerSeries A dep} (hP : IsLocalRingIdealCondition p K ν P) (hR : IsLocalRingIdealCondition p K ν R) : IsLocalRingIdealCondition p K ν (P * R) := by
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, addIdentity_15]
  exact mulMemDep_13 (hP _) (hR _)

theorem depInProof_45 (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    IsLocalRingIdealCondition p K ν (cardEqAlgebraMap p dep c l i (ν l i)) := by
  intro I
  by_cases hI : (cardEqAlgebraMap p dep c l i (ν l i)).coeff I = 0
  · rw [hI]
    exact Submodule.zero_mem _
  · obtain ⟨s, z, hs, hz⟩ := singleIdentity_34 c hp l i _ I hI
    rw [hs, hz, ← nsmul_eq_mul]
    exact nsmul_mem (powMemDep_8 hν l i s) z

theorem prodMemRange (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    IsLocalRingIdealCondition p K ν (∏ l, ∏ i ∈ Finset.range M, cardEqAlgebraMap p dep c l i (ν l i)) :=
  Finset.prod_induction _ _ (fun _ _ => IsLocalRingIdealCondition.mul) depInProof_34 fun l _ =>
    Finset.prod_induction _ _ (fun _ _ => IsLocalRingIdealCondition.mul) depInProof_34 fun i _ => depInProof_45 hp hν l i

theorem oneIdentity_81 (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) : rangeCoeff_3 c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single 0]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (pow_pos hp n)) h

omit [Fact p.Prime] in
theorem prodCongrMemRangeEq {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} (h : ∀ k < n, ξ.coeff k = η.coeff k)
    (x : S) : rangeCoeff_3 c n ξ x = rangeCoeff_3 c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem wittVectorFrobenius_3 {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

omit [Fintype ι] [DecidableEq ι] in
theorem depIdentity_59 [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (wittVector_2 p A z) (cardEqAlgebraMap p dep c l i x) = rangeCoeff_3 c (dep l) (wittVector_2 p A z l) x := by
  have hx : (ev A dep (wittVector_2 p A z) : idealMvPowerSeries A dep →+* A) (C x) = x := (ev A dep (wittVector_2 p A z)).commutes x
  refine (rangeCoeffIdentity c _ (ev A dep (wittVector_2 p A z) : idealMvPowerSeries A dep →+* A) _ _).trans ?_
  rw [hx]
  refine prodCongrMemRangeEq (fun k hk => ?_) x
  have hz : (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (wittVector_2 p A z l) = wittVector_2 p A z l :=
    Function.iterate_fixed (map_intCast _ _) i
  rw [WittVector.map_coeff, Pt.valuationBound_3, wittVectorFrobenius_3, map_pow, ← hz, wittVectorFrobenius_3]
  congr 1
  rw [aevalIdentity, WittVector.coeff_mk, dite_eq_left hk]
  exact depEqCoeff _ _

omit [DecidableEq ι] in
theorem depEqRange {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) : ∏ β : elimInr dep, g β.1.1 (evalEqZero_8 β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  classical
  have h1 : ∏ β : elimInr dep, g β.1.1 (evalEqZero_8 β).1.2 = ∏ β : elimInr dep, g β.1.1 β.1.2 :=
    Fintype.prod_equiv (Function.Involutive.toPerm evalEqZero_8 vIdentity_10) _ _ fun _ => rfl
  rw [h1, ← Finset.prod_product', ← Finset.prod_image (s := Finset.univ) (g := fun β : elimInr dep => β.1)
    (f := fun v : ι × ℕ => g v.1 v.2) fun _ _ _ _ h => Subtype.ext h]
  refine Finset.prod_subset (fun v hvImpl => ?_) fun v _ hvImpl => hg _ _ (not_lt.1 fun h => hvImpl ?_)
  · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hvImpl
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (β.2.trans_le (hM _))⟩
  · exact Finset.mem_image.2 ⟨⟨v, h⟩, Finset.mem_univ _, rfl⟩

omit [DecidableEq ι] in
theorem genEqDep [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ} (hM : ∀ l, dep l ≤ M)
    (z : ι → ℤ) : gen dep K ν (depInProof_23 p dep c K z) =
      ev A dep (wittVector_2 p A z) (∏ l, ∏ i ∈ Finset.range M, cardEqAlgebraMap p dep c l i (ν l i)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, depIdentity_59]
  rw [← depEqRange (fun l i => rangeCoeff_3 c (dep l) (wittVector_2 p A z l) (ν l i)) (fun l i hi => by rw [hν l i hi, oneIdentity_81 hc]) hM,
    depInProof_23, map_prod]
  refine Finset.prod_congr rfl fun β _ => (rangeCoeffIdentity c _ (gen dep K ν : idealMvPowerSeries K dep →+* A) _ _).trans ?_
  rw [RingHom.coe_coe, genIdentity_19, ← Pt.wittVectorIdentity_4 (gen dep K ν : idealMvPowerSeries K dep →+* A)]
  rfl

omit [DecidableEq ι] in
theorem constantCoeffEqOne (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (depInProof_23 p dep c K z) = 1 := by
  rw [depInProof_23, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [rangeCoeffIdentity, constantCoeff_X, oneIdentity_81 hc]

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory
