module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.WittVectorRangeCoeffToZModData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.MvPolynomialElimInr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.SubmonoidDep

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def cardEqAlgebraMap (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : idealMvPowerSeries A dep :=
  rangeCoeff_3 c (dep l) (Pt.valuationBound_3 (fun _ => i) (aevalIdentity p dep A) l) (C ν)

section rangeCoeff_3
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem prodCongrMemRangeEq (h : ∀ k < n, ξ.coeff k = η.coeff k) : rangeCoeff_3 c n ξ ν = rangeCoeff_3 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem rangeEqOne_6 (hc : c 0 = 1) (n : ℕ) : ∑ i ∈ Finset.range (p ^ n), (c i : S) * 0 ^ i = 1 := by
  rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, mul_zero])
    fun h => absurd (Finset.mem_range.2 (Nat.pow_pos (Fact.out : p.Prime).pos)) h, hc]
  simp

private theorem oneIdentity_174 (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) : rangeCoeff_3 c n ξ ν = 1 :=
  Finset.prod_eq_one fun k _ => by rw [h k, rangeEqOne_6 hc]

private theorem powEqOne_23 (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) : rangeCoeff_3 c n ξ ν ^ p ^ n = 1 := by
  have h : ν ∣ rangeCoeff_3 c n ξ ν - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, rangeCoeffIdentity,
      oneIdentity_174 hc, sub_self]
    intro k
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ν),
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', mul_zero]
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) 1 (ν * u) n
  rw [eq_add_of_sub_eq' hu, hr, mul_pow, hν, hp]
  simp

end rangeCoeff_3

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem aevalIdentityIdentity_119 (l : ι) (k : ℕ) (h : k < dep l) : (aevalIdentity p dep A l).coeff k = X (ConstantCoeffEqCoeffPderivTheory.existsArithmeticAbelianHeights l k h) :=
  ConstantCoeffEqCoeffPderivTheory.aevalIdentityEqElimInr (ConstantCoeffEqCoeffPderivTheory.existsArithmeticAbelianHeights l k h)

omit [Fintype ι] [DecidableEq ι] in
private theorem depIdentity_69 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S] [Algebra A S]
    (z : Pt p ι S) :
    ev A dep z (cardEqAlgebraMap p dep c l i ν) = rangeCoeff_3 c (dep l) (Pt.valuationBound_3 (fun _ => i) z l) (algebraMap A S ν) := by
  have h := rangeCoeffIdentity c (dep l) (ev A dep z : idealMvPowerSeries A dep →+* S) (Pt.valuationBound_3 (fun _ => i) (aevalIdentity p dep A) l) (C ν)
  have hC : (ev A dep z : idealMvPowerSeries A dep →+* S) (C ν) = algebraMap A S ν := (ev A dep z).commutes ν
  rw [hC] at h
  refine h.trans (prodCongrMemRangeEq fun k hk => ?_)
  rw [WittVector.map_coeff, ConstantCoeffEqCoeffPderivTheory.coeffIdentity_22 (ConstantCoeffEqCoeffPderivTheory.valueEqZero_216 hp _), ConstantCoeffEqCoeffPderivTheory.coeffIdentity_22 (ConstantCoeffEqCoeffPderivTheory.valueEqZero_216 hp _),
    map_pow, aevalIdentityIdentity_119 l k hk, RingHom.coe_coe, depEqCoeff]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem depIdentity_48 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    cardEqAlgebraMap p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (ConstantCoeffEqCoeffPderivTheory.existsArithmeticAbelianHeights l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [cardEqAlgebraMap, rangeCoeff_3, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ConstantCoeffEqCoeffPderivTheory.coeffIdentity_22 (ConstantCoeffEqCoeffPderivTheory.valueEqZero_216 hp _), aevalIdentityIdentity_119 l k k.2, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem depMemSubsemiringDep {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A} (hν : ν ∈ Φ (Pi.single l (p ^ i))) :
    cardEqAlgebraMap p dep c l i ν ∈ ConstantCoeffEqCoeffPderivTheory.subsemiringDep p dep Φ := by
  rw [depIdentity_48 hp]
  refine prod_mem fun k _ => sum_mem fun j _ => ConstantCoeffEqCoeffPderivTheory.monomialMemSubsemiringDep ?_
  have e : mapDomainEqDegree p (Finsupp.single (ConstantCoeffEqCoeffPderivTheory.existsArithmeticAbelianHeights l k k.2) (p ^ i * j)) =
      (p ^ (k : ℕ) * j) • (Pi.single l (p ^ i) : ι → ℕ) := by
    rw [ConstantCoeffEqCoeffPderivTheory.finsuppEqSingle_3, ← Pi.single_smul, smul_eq_mul]
    congr 1
    ring
  rw [e, ← nsmul_eq_mul, ← pow_mul]
  exact nsmul_mem (SetLike.pow_mem_graded _ hν) _

omit [Fintype ι] [DecidableEq ι] in
private theorem depEqOne_2 (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) :
    cardEqAlgebraMap p dep c l i ν ^ p ^ dep l = 1 :=
  powEqOne_23 hc (ConstantCoeffEqCoeffPderivTheory.valueEqZero_216 hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem expandEqDep (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (cardEqAlgebraMap p dep c l i ν) = cardEqAlgebraMap p dep c l (i + 1) ν := by
  rw [← depEqQ (p := p) (expand p _), ← ConstantCoeffEqCoeffPderivTheory.depIdentity_50 hp, depIdentity_69 hp]
  rfl

omit [Fintype ι] in
private theorem depEqPow_5 (hc : WittVectorRangeCoeffToZModData p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : elimInr dep) :
    (cardEqAlgebraMap p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hconst : ∀ k : Fin (dep l), constantCoeff (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (ConstantCoeffEqCoeffPderivTheory.existsArithmeticAbelianHeights l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j)) = 1 := fun k => by
    rw [map_sum, ← rangeEqOne_6 (p := p) hc.zero (dep l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [constantCoeff_monomial, hj]
  have hlinImpl : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (ConstantCoeffEqCoeffPderivTheory.existsArithmeticAbelianHeights l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) : idealMvPowerSeries A dep).coeff
        (Finsupp.single v 1) = if ConstantCoeffEqCoeffPderivTheory.existsArithmeticAbelianHeights l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 := fun k => by
    have h1 : 1 ∈ Finset.range (p ^ dep l) :=
      Finset.mem_range.2 (Nat.one_lt_pow k.pos.ne' (Fact.out : p.Prime).one_lt)
    rw [coeff_sum, Finset.sum_eq_single_of_mem 1 h1]
    · simp [coeff_monomial, hc.one, Finsupp.single_left_inj]
    · intro j _ hj
      simp [coeff_monomial, Finsupp.single_eq_single_iff, hj]
  rw [depIdentity_48 hp, ConstantCoeffEqCoeffPderivTheory.coeffIdentity_63 v _ fun k _ => hconst k, Finset.sum_congr rfl fun k _ => hlinImpl k]
  obtain ⟨⟨l', k'⟩, hvImpl⟩ := v
  split_ifs with h
  · obtain rfl : l' = l := h
    rw [Finset.sum_eq_single_of_mem ⟨k', hvImpl⟩ (Finset.mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun k _ hk => ite_eq_right fun e => hk (Fin.ext (congrArg (fun u : elimInr dep => u.1.2) e))
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => h (congrArg (fun u : elimInr dep => u.1.1) e).symm

end fac

theorem depInProof_39 {c : ℕ → ℕ} (hc : WittVectorRangeCoeffToZModData p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : DepConstantCoeffDepData p (cardEqAlgebraMap p dep c l i ν) := by
  refine ⟨?_, fun S _ _ x y => ?_⟩
  · rw [← depEqConstantCoeff (p := p), depIdentity_69 hp]
    refine oneIdentity_174 hc.zero fun k => ?_
    rw [ConstantCoeffEqCoeffPderivTheory.coeffIdentity_22 hp, Pi.zero_apply, WittVector.zero_coeff,
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', zero_mul]
  · rw [depIdentity_69 hp, depIdentity_69 hp, depIdentity_69 hp, ConstantCoeffEqCoeffPderivTheory.addIdentity_135, Pi.add_apply]
    exact hc.add S (ConstantCoeffEqCoeffPderivTheory.valueEqZero_216 hp S) _ _ (by rw [← map_pow, hν, map_zero]) _ _

theorem singleIdentity_34 (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) (I : ProjectiveVarietiesCondition dep)
    (hI : (cardEqAlgebraMap p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, mapDomainEqDegree p I = Pi.single l (p ^ i * s) ∧ (cardEqAlgebraMap p dep c l i ν).coeff I = z * ν ^ s := by
  have hν : ν ∈ ConstantCoeffEqCoeffPderivTheory.addSubmonoidInProof_6 (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one _).symm⟩
  have h0 : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 :=
    Pi.single_ne_zero_iff.2 (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  obtain ⟨s, z, hs, hz⟩ := ConstantCoeffEqCoeffPderivTheory.wEqPow h0 (depMemSubsemiringDep hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul, smul_eq_mul, mul_comm], hz⟩

theorem DepConstantCoeffDepData.qEqEvalEval {A : Type} [CommRing A] (hp : (p : A) = 0) {T : idealMvPowerSeries A dep} (h : DepConstantCoeffDepData p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : idealMvPowerSeries A dep, DepConstantCoeffDepData p T' ∧ expand p T' = T :=
  ConstantCoeffEqCoeffPderivTheory.qEqEvalEval hp h h1

private theorem DepConstantCoeffDepData.depEqExpand {c : ℕ → ℕ} (hc : WittVectorRangeCoeffToZModData p c) (K : Type) [CommRing K] {A : Type} [CommRing A]
    [Algebra K A] (hp : (p : A) = 0) {T : idealMvPowerSeries A dep} (h : DepConstantCoeffDepData p T) :
    ∃ (ν : ι → A) (T' : idealMvPowerSeries A dep), (∀ l, ν l ∈ submoduleInProof_113 p K T (Pi.single l (p ^ 0))) ∧ (∀ l, ν l ^ p ^ dep l = 0) ∧
      DepConstantCoeffDepData p T' ∧ (∀ I, T'.coeff I ∈ submoduleInProof_113 p K T (p • mapDomainEqDegree p I)) ∧
      T = expand p T' * ∏ l, cardEqAlgebraMap p dep c l 0 (ν l) := by
  have := ConstantCoeffEqCoeffPderivTheory.gradedMonoidSubmodule K h
  let ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (ConstantCoeffEqCoeffPderivTheory.existsArithmeticAbelianHeights l 0 h0) 1) else 0
  have hmem : ∀ l, ν l ∈ submoduleInProof_113 p K T (Pi.single l (p ^ 0)) := fun l => by
    simp only [ν]
    split_ifs with h0
    · have := ConstantCoeffEqCoeffPderivTheory.coeffMemSubmodule (p := p) K T (Finsupp.single (ConstantCoeffEqCoeffPderivTheory.existsArithmeticAbelianHeights l 0 h0) 1)
      rwa [ConstantCoeffEqCoeffPderivTheory.finsuppEqSingle_3, one_mul] at this
    · exact zero_mem _
  have hnil : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    simp only [ν]
    split_ifs with h0
    · exact ConstantCoeffEqCoeffPderivTheory.coeffEqZero_13 hp h l h0
    · exact zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  have hfac : ∀ l, DepConstantCoeffDepData p (cardEqAlgebraMap p dep c l 0 (ν l)) := fun l => depInProof_39 hc hp l 0 (hnil l)
  set G : idealMvPowerSeries A dep := ∏ l, cardEqAlgebraMap p dep c l 0 (ν l) with hG
  have hCoeffIdentity_56 : ∀ v, G.coeff (Finsupp.single v 1) = T.coeff (Finsupp.single v 1) := fun v => by
    have h0 : 0 < dep v.1.1 := Nat.zero_lt_of_lt v.2
    rw [hG, ConstantCoeffEqCoeffPderivTheory.coeffIdentity_63 v _ fun l _ => (hfac l).zero,
      Finset.sum_congr rfl fun l _ => depEqPow_5 hc hp l (ν l) v, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _)]
    simp only [ν, dite_eq_left h0]
    exact (ConstantCoeffEqCoeffPderivTheory.coeffIdentity_75 hp h v.1.1 h0 v.1.2 v.2).symm
  have hG1Impl : constantCoeff G = 1 := by rw [hG, map_prod, Finset.prod_eq_one fun l _ => (hfac l).zero]
  let H : idealMvPowerSeries A dep := ∏ l, cardEqAlgebraMap p dep c l 0 (ν l) ^ (p ^ dep l - 1)
  have hHG : H * G = 1 := by
    rw [hG, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pow_pos (Fact.out : p.Prime).pos), depEqOne_2 hc.zero hp l 0 (hnil l)]
  have hT : T * H * G = T := by rw [mul_assoc, hHG, mul_one]
  have hTsubH : DepConstantCoeffDepData p (T * H) :=
    (ConstantCoeffEqCoeffPderivTheory.submonoidDep p dep A).mul_mem h (prod_mem fun l _ => pow_mem (ConstantCoeffEqCoeffPderivTheory.submonoidDepIff.2 (hfac l)) _)
  have hiso : T * H ∈ ConstantCoeffEqCoeffPderivTheory.subsemiringDep p dep (submoduleInProof_113 p K T) :=
    (ConstantCoeffEqCoeffPderivTheory.subsemiringDep p dep _).mul_mem (ConstantCoeffEqCoeffPderivTheory.coeffMemSubmodule K T) (prod_mem fun l _ => pow_mem (depMemSubsemiringDep hp (hmem l)) _)
  have hlinImpl : ∀ v, (T * H).coeff (Finsupp.single v 1) = 0 := fun v => by
    have := ConstantCoeffEqCoeffPderivTheory.coeffIdentity_67 v (T * H) G
    rw [hT, hG1Impl, hTsubH.zero, mul_one, one_mul, hCoeffIdentity_56] at this
    exact left_eq_add.1 (this.trans (add_comm _ _))
  obtain ⟨T', hT', e⟩ := hTsubH.qEqEvalEval hp hlinImpl
  refine ⟨ν, T', hmem, hnil, hT', fun I => ?_, by rw [e, hT]⟩
  rw [← coeff_expand_smul p (Fact.out : p.Prime).ne_zero, e, ← ConstantCoeffEqCoeffPderivTheory.canonicalHeightsEq]
  exact hiso _

theorem DepConstantCoeffDepData.appIdentity_2 {c : ℕ → ℕ} (hc : WittVectorRangeCoeffToZModData p c) (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A]
    [Algebra K A] {T : idealMvPowerSeries A dep} (h : DepConstantCoeffDepData p T) (M : ℕ) (hM : ∀ I l, p ^ M ≤ mapDomainEqDegree p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ submoduleInProof_113 p K T (Pi.single l (p ^ i))) ∧ (∀ l i, ν l i ^ p ^ dep l = 0) ∧
      T = ∏ l, ∏ i ∈ Finset.range M, cardEqAlgebraMap p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := ConstantCoeffEqCoeffPderivTheory.valueEqZero_216 (CharP.cast_eq_zero K p) A
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  induction M generalizing T with
  | zero =>
    refine ⟨0, fun _ _ => zero_mem _, fun l _ => zero_pow (Nat.pow_pos hp0).ne', ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := ConstantCoeffEqCoeffPderivTheory.oneBound_100 hp0 (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨measureInProof_22, T', hmem, hnil, hT', hcoeff, e⟩ := h.depEqExpand hc K hp
    have hle : ∀ w, submoduleInProof_113 p K T' w ≤ submoduleInProof_113 p K T (p • w) := fun w => Submodule.span_le.2 <| by
      rintro _ ⟨I, rfl, rfl⟩
      exact hcoeff I
    have hM' : ∀ I l, p ^ M ≤ mapDomainEqDegree p I l → T'.coeff I = 0 := fun I l hl => by
      have : submoduleInProof_113 p K T (p • mapDomainEqDegree p I) ≤ ⊥ := Submodule.span_le.2 <| by
        rintro _ ⟨J, hJImpl, rfl⟩
        refine hM J l ?_
        rw [hJImpl, pow_succ', Pi.smul_apply, smul_eq_mul]
        exact Nat.mul_le_mul_left p hl
      exact this (hcoeff I)
    obtain ⟨ν, hν, hHTHM, e'⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn i (measureInProof_22 l) (ν l), fun l i => ?_, fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact hmem l
      | succ i =>
        have := hle _ (hν l i)
        rwa [← Pi.single_smul, smul_eq_mul, ← pow_succ'] at this
    · cases i with
      | zero => exact hnil l
      | succ i => exact hHTHM l i
    · rw [e, e', map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [Finset.prod_range_succ', map_prod, Finset.prod_congr rfl fun i _ => expandEqDep hp l i (ν l i)]
      rfl

variable (p dep) in
def depInProof_23 (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : idealMvPowerSeries K dep :=
  ∏ β : elimInr dep, rangeCoeff_3 c (dep β.1.1) (wittVector_2 p (idealMvPowerSeries K dep) z β.1.1) (X β)

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
