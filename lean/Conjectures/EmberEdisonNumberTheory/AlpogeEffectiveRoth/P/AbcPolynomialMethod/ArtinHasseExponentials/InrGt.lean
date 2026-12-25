module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.DepExpand
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.WittVectorFrobenius
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.ComapSubmodule

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {A : Type} [CommRing A]

def inrGt_3 (l : ι) (k : ℕ) (h : k < dep l) : elimInr dep := ⟨(l, k), h⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aevalIdentityEqElimInr (l : ι) {k : ℕ} (h : k < dep l) : (aevalIdentity p dep A l).coeff k = X (inrGt_3 l k h) := dite_eq_left h

omit [Fintype ι] [DecidableEq ι] in
theorem prodMembership_3 {α : Type} (s : Finset α) {T : α → idealMvPowerSeries A dep} (h : ∀ i ∈ s, DepConstantCoeffDepData p (T i)) :
    DepConstantCoeffDepData p (∏ i ∈ s, T i) where
  zero := by
    rw [map_prod]
    exact Finset.prod_eq_one fun i hi => (h i hi).zero
  add S _ _ x y := by
    simp only [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem prodCongrMemRangeEq {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    rangeCoeff_3 c n ξ ν = rangeCoeff_3 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

omit [Fintype ι] [DecidableEq ι] in
theorem valuationBoundEqInrGt (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (Pt.valuationBound_3 (fun _ => i) (aevalIdentity p dep A) l).coeff k = X (inrGt_3 l k hk) ^ p ^ i := by
  have hp' : (p : idealMvPowerSeries A dep) = 0 := by rw [← map_natCast (C : A →+* idealMvPowerSeries A dep), hp, map_zero]
  rw [Pt.valuationBound_3, wittVectorFrobenius hp', aevalIdentityEqElimInr l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem depIdentity_49 {S : Type} [CommRing S] [Algebra A S] (φ : idealMvPowerSeries A dep →ₐ[A] S) (l : ι) (i : ℕ) (ν : A) :
    φ (cardEqAlgebraMap p dep c l i ν) = rangeCoeff_3 c (dep l)
      (WittVector.map (φ : idealMvPowerSeries A dep →+* S) (Pt.valuationBound_3 (fun _ => i) (aevalIdentity p dep A) l)) (algebraMap A S ν) := by
  have := rangeCoeffIdentity c (dep l) (φ : idealMvPowerSeries A dep →+* S) (Pt.valuationBound_3 (fun _ => i) (aevalIdentity p dep A) l) (C ν)
  rw [RingHom.coe_coe, MvPolynomial.algHom_C] at this
  exact this

omit [Fintype ι] [DecidableEq ι] in
theorem depIdentity_16 (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (wittVector_2 p A z) (cardEqAlgebraMap p dep c l i ν) = rangeCoeff_3 c (dep l) (z l : WittVector p A) ν := by
  rw [depIdentity_49]
  refine prodCongrMemRangeEq (fun k hk => ?_) ν
  rw [WittVector.map_coeff, valuationBoundEqInrGt hp l i hk, RingHom.coe_coe, map_pow, depEqCoeff,
    ← wittVectorFrobenius hp]
  exact congrArg (·.coeff k) (wittVectorFrobenius_2 (p := p) (S := A) (z l) i)

theorem aevalEqCoeff_11 {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∃ u, u ≠ v ∧ a u ≠ 0
    · obtain ⟨u, hu, hau⟩ := ha
      have hz : (a.prod fun i k => (if i = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau) (by simp [hu, hau])
      rw [hz, ite_eq_right, Polynomial.coeff_zero, mul_zero]
      rintro rfl
      exact hau (Finsupp.single_eq_of_ne hu)
    · have hs : a = Finsupp.single v (a v) := by
        ext u
        by_cases hu : u = v
        · simp [hu]
        · rw [Finsupp.single_eq_of_ne hu]
          by_contra h
          exact ha ⟨u, hu, h⟩
      rw [hs, Finsupp.prod_single_index (by simp), ite_eq_left rfl, Polynomial.coeff_X_pow]
      simp [(Finsupp.single_injective v).eq_iff, eq_comm]

omit [Fintype ι] in
theorem depIdentity_66 (hc : WittVectorRangeCoeffToZModData p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) (ν : A) :
    (cardEqAlgebraMap p dep c l i ν).coeff (Finsupp.single (inrGt_3 l 0 hl) (p ^ i)) = ν := by
  rw [← aevalEqCoeff_11, depIdentity_49, rangeIdentity_59 hc.zero hl]
  · rw [WittVector.map_coeff, valuationBoundEqInrGt hp l i hl, RingHom.coe_coe, map_pow (aeval _), aeval_X, ite_eq_left rfl,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · simp [hc.one]
    · intro s _ hs
      have : p ^ i ≠ p ^ i * s := fun e => hs (Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero (powNeZero_4 (p := p) i)) (e.symm.trans (mul_one _).symm))
      rw [Polynomial.algebraMap_eq, mul_pow, ← pow_mul, ← map_pow, ← map_pow, Polynomial.coeff_natCast_mul,
        Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right this, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt)) h
  · intro k hk
    rw [WittVector.map_coeff]
    by_cases hk' : k < dep l
    · have : inrGt_3 l k hk' ≠ inrGt_3 l 0 hl := fun e => hk (congrArg (·.1.2) e)
      rw [valuationBoundEqInrGt hp l i hk', RingHom.coe_coe, map_pow, aeval_X, ite_eq_right this, zero_pow (powNeZero_4 i)]
    · have hp' : (p : idealMvPowerSeries A dep) = 0 := by rw [← map_natCast (C : A →+* idealMvPowerSeries A dep), hp, map_zero]
      have h0 : (aevalIdentity p dep A l).coeff k =   0 := dite_eq_right hk'
      rw [Pt.valuationBound_3, wittVectorFrobenius              hp', h0, zero_pow (powNeZero_4 i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem addIdentity_15 (I J : ProjectiveVarietiesCondition dep) : mapDomainEqDegree p (I + J) = mapDomainEqDegree p I + mapDomainEqDegree p J := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem depEqZero : mapDomainEqDegree p (0 : ProjectiveVarietiesCondition dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem finsuppEqSingle (v : elimInr dep) (e : ℕ) : mapDomainEqDegree p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  funext l
  simp only [mapDomainEqDegree, Finsupp.weight_single, Pi.single_apply, smul_eq_mul, eq_comm (a := l)]
  split_ifs <;> simp [mul_comm]

omit [Fact p.Prime] [Fintype ι] in
theorem finsuppEqSingle_4 {l : ι} (hl : 0 < dep l) (e : ℕ) : mapDomainEqDegree p (Finsupp.single (inrGt_3 l 0 hl) e) = Pi.single l e := by
  simpa [inrGt_3] using finsuppEqSingle (p := p) (inrGt_3 l 0 hl) e

omit [Fintype ι] in
theorem valueNeZero_259 {I : ProjectiveVarietiesCondition dep} (hI : I ≠ 0) : mapDomainEqDegree p I ≠ 0 := by
  obtain ⟨v, hvImpl⟩ := Finsupp.ne_iff.1 hI
  intro h
  rw [← Finsupp.single_add_erase v I, addIdentity_15, finsuppEqSingle] at h
  have := congrFun h v.1.1
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, add_eq_zero, mul_eq_zero] at this
  exact this.1.elim (powNeZero_4 _) hvImpl

section submoduleIdentity
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : FamImpl K A W} {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem depGt_3 (hR : AddCommMonoidData R) : AddCommMonoidData fun I : ProjectiveVarietiesCondition dep => R (mapDomainEqDegree p I) :=
  ⟨by rw [depEqZero]; exact hR.zero, fun a b w w' h h' => by rw [addIdentity_15]; exact hR.add _ _ _ _ h h'⟩

theorem depInProof_45 (hp : (p : A) = 0) (hR : AddCommMonoidData R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) : F.IsLocalRingIdealCondition (fun I => R (mapDomainEqDegree p I)) (cardEqAlgebraMap p dep c l i ν) := by
  intro I
  by_cases hI : (cardEqAlgebraMap p dep c l i ν).coeff I = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := singleIdentity_34 c hp l i ν I hI
  have := F.subfieldMemSubmoduleDep (F.comapLinearMap hR hν s) z
  rwa [← Pi.single_smul, smul_eq_mul, mul_comm s, ← hs, ← hz] at this

theorem depMemSingle_2 (hc : WittVectorRangeCoeffToZModData p c) (hp : (p : A) = 0) (hR : AddCommMonoidData R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {l l' : ι} (hl : 0 < dep l)
    (i : ℕ) {i' : ℕ} {ν : A} (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (cardEqAlgebraMap p dep c l' i' ν).coeff (Finsupp.single (inrGt_3 l 0 hl) (p ^ i)) - (if l' = l ∧ i' = i then ν else 0) ∈
      F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [depIdentity_66 hc hp, sub_self]
    exact zero_mem _
  rw [sub_zero]
  by_cases hI : (cardEqAlgebraMap p dep c l' i' ν).coeff (Finsupp.single (inrGt_3 l 0 hl) (p ^ i)) = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := singleIdentity_34 c hp l' i' ν _ hI
  rw [finsuppEqSingle_4] at hs
  have hll : l' = l := by
    by_contra hNeInProof
    have := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' hNeInProof] at this
    exact powNeZero_4 i this
  subst hll
  have hi : p ^ i = p ^ i' * s := by simpa using congrFun hs l'
  have hNeInProof : ∀ n : ℕ, n ≠ 0 → (Pi.single l' n : ι → ℕ) ≠ 0 := fun n hn e => hn (by simpa using congrFun e l')
  obtain _ | _ | s := s
  · exact absurd hi (powNeZero_4 i)
  · refine absurd ⟨rfl, ?_⟩ h
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le (by simpa using hi)).symm
  · rw [hz, hi, pow_succ, mul_add, mul_one, Pi.single_add]
    refine F.subfieldMemSubmoduleDep (F.mul (fun w w' => hR' _ _ w w' (hNeInProof _ ?_) (hNeInProof _ (powNeZero_4 _))) ?_ hν) z
    · exact mul_ne_zero (powNeZero_4 _) s.succ_ne_zero
    · have := F.comapLinearMap hR hν (s + 1)
      rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at this

theorem depMemSingle (hc : WittVectorRangeCoeffToZModData p c) (hp : (p : A) = 0) (hR : AddCommMonoidData R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {α : Type} (s : Finset α)
    {L : α → ι} {e : α → ℕ} {ν : α → A} (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, cardEqAlgebraMap p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (inrGt_3 l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have h1 := FamImpl.IsLocalRingIdealCondition.coeffMembership_5 (P' := fun I => R' (mapDomainEqDegree p I)) (depGt_3 hR)
    (fun I J w w' hI hJImpl h h' => by rw [addIdentity_15]; exact hR' _ _ _ _ (valueNeZero_259 hI) (valueNeZero_259 hJImpl) h h') s
    (fun a ha => depInProof_45 (c := c) hp hR (hν a ha)) (fun a ha => (depInProof_39 hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (inrGt_3 l 0 hl) (p ^ i)) (by simpa using powNeZero_4 (p := p) i)
  have h2 := Submodule.sum_mem _ fun a (ha : a ∈ s) => depMemSingle_2 hc hp hR hR' hl i (hν a ha)
  rw [finsuppEqSingle_4] at h1
  rw [Finset.sum_sub_distrib] at h2
  simpa using add_mem h1 h2
end submoduleIdentity

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
