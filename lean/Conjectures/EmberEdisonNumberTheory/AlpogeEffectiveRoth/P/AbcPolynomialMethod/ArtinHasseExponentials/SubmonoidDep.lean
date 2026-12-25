module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ConstantCoeffEqCoeffPderivTheory
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def existsArithmeticAbelianHeights (l : ι) (k : ℕ) (h : k < dep l) : elimInr dep := ⟨(l, k), h⟩

theorem depEqZero : mapDomainEqDegree p (0 : ProjectiveVarietiesCondition dep) = 0 := funext fun _ => map_zero _

theorem addIdentity_15 (I J : ProjectiveVarietiesCondition dep) : mapDomainEqDegree p (I + J) = mapDomainEqDegree p I + mapDomainEqDegree p J := funext fun _ => map_add _ _ _

theorem canonicalHeightsEq (n : ℕ) (I : ProjectiveVarietiesCondition dep) : mapDomainEqDegree p (n • I) = n • mapDomainEqDegree p I := funext fun _ => map_nsmul _ _ _

theorem finsuppEqSingle (v : elimInr dep) (s : ℕ) : mapDomainEqDegree p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l
  rw [mapDomainEqDegree, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h]
  · simp [h, Ne.symm h]

theorem finsuppEqSingle_3 (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    mapDomainEqDegree p (Finsupp.single (existsArithmeticAbelianHeights l k h) s) = Pi.single l (s * p ^ k) :=
  finsuppEqSingle _ _

theorem oneBound_100 (hp : 0 < p) {I : ProjectiveVarietiesCondition dep} (hI : I ≠ 0) : ∃ l, 1 ≤ mapDomainEqDegree p I l := by
  obtain ⟨v, hvImpl⟩ := Finsupp.ne_iff.1 hI
  have e : I - Finsupp.single v 1 + Finsupp.single v 1 = I :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hvImpl))
  refine ⟨v.1.1, ?_⟩
  rw [← e, addIdentity_15, finsuppEqSingle, Pi.add_apply, Pi.single_eq_same, one_mul]
  exact le_add_left (Nat.pow_pos hp)

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def subsemiringDep (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (idealMvPowerSeries A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (mapDomainEqDegree p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rw [coeff_one]
    split_ifs with h
    · rw [← h, depEqZero]; exact SetLike.one_mem_graded Φ
    · exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, addIdentity_15]
    exact SetLike.mul_mem_graded (hP _) (hQ _)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem monomialMemSubsemiringDep {J : ProjectiveVarietiesCondition dep} {a : A} (ha : a ∈ Φ (mapDomainEqDegree p J)) : monomial J a ∈ subsemiringDep p dep Φ := fun I => by
  rw [coeff_monomial]
  split_ifs with h
  · exact h ▸ ha
  · exact zero_mem _

end iso

def addSubmonoidInProof_6 (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem gradedMonoidAddSubmonoid (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (addSubmonoidInProof_6 w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, by simp, by simp⟩
  mul_mem := fun w w' x y hx hy => by
    have := AddSubmonoid.mul_mem_mul hx hy
    rw [addSubmonoidInProof_6, addSubmonoidInProof_6, AddSubmonoid.closure_mul_closure] at this
    refine AddSubmonoid.closure_mono ?_ this
    rintro _ ⟨_, ⟨s, rfl, rfl⟩, _, ⟨t, rfl, rfl⟩, rfl⟩
    exact ⟨s + t, (add_smul _ _ _).symm, (pow_add _ _ _).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (addSubmonoidInProof_6 w₀ ν) := gradedMonoidAddSubmonoid w₀ ν

omit [DecidableEq ι] in
theorem wEqPow {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A} (hx : x ∈ addSubmonoidInProof_6 w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  by_cases h : ∃ s : ℕ, w = s • w₀
  · obtain ⟨s, rfl⟩ := h
    have : addSubmonoidInProof_6 w₀ ν (s • w₀) ≤ AddSubmonoid.closure {ν ^ s} := by
      refine AddSubmonoid.closure_mono ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
      rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl) (congrFun ht l), Set.mem_singleton_iff]
    obtain ⟨z, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 (this hx)
    exact ⟨s, z, rfl, nsmul_eq_mul _ _⟩
  · have : addSubmonoidInProof_6 w₀ ν w ≤ ⊥ := AddSubmonoid.closure_le.2 fun _ ⟨s, hs, _⟩ => absurd ⟨s, hs⟩ h
    exact absurd (AddSubmonoid.mem_bot.1 (this hx)) h0

omit [DecidableEq ι] in
theorem coeffIdentity_67 (v : elimInr dep) (P Q : idealMvPowerSeries A dep) :
    (P * Q).coeff (Finsupp.single v 1) =
      P.coeff (Finsupp.single v 1) * constantCoeff Q + constantCoeff P * Q.coeff (Finsupp.single v 1) := by
  have key : ∀ R : idealMvPowerSeries A dep, R.coeff (Finsupp.single v 1) = constantCoeff (pderiv v R) := fun R => by
    rw [constantCoeff_eq, coeff_pderiv]; simp
  rw [key, key, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

omit [DecidableEq ι] in
theorem coeffIdentity_63 {β : Type} (v : elimInr dep) (s : Finset β) {f : β → idealMvPowerSeries A dep}
    (hf : ∀ b ∈ s, constantCoeff (f b) = 1) :
    (∏ b ∈ s, f b).coeff (Finsupp.single v 1) = ∑ b ∈ s, (f b).coeff (Finsupp.single v 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one, (Finsupp.single_ne_zero.2 one_ne_zero).symm]
  | insert b s hb ih =>
    have hs : ∀ b ∈ s, constantCoeff (f b) = 1 := fun b h => hf b (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hb, Finset.sum_insert hb, coeffIdentity_67, ih hs, map_prod,
      Finset.prod_eq_one hs, hf b (Finset.mem_insert_self _ _), mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def submonoidDep : Submonoid (idealMvPowerSeries A dep) where
  carrier := {T | DepConstantCoeffDepData p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, mul_one], fun S _ _ x y => by
      rw [map_mul, map_mul, map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem submonoidDepIff {T : idealMvPowerSeries A dep} : T ∈ submonoidDep p dep A ↔ DepConstantCoeffDepData p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : idealMvPowerSeries A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem coeffMemSubmodule (T : idealMvPowerSeries A dep) (I : ProjectiveVarietiesCondition dep) : T.coeff I ∈ submoduleInProof_113 p K T (mapDomainEqDegree p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem gradedMonoidSubmodule (h : DepConstantCoeffDepData p T) : SetLike.GradedMonoid (submoduleInProof_113 p K T) where
  one_mem := by
    have := coeffMemSubmodule (p := p) K T 0
    rwa [depEqZero, ← constantCoeff_eq, h.zero] at this
  mul_mem := fun _ _ _ _ hx hy => h.mulMemIteratedPreimage K hx hy

theorem coeffIdentity_75 (hp : (p : A) = 0) (h : DepConstantCoeffDepData p T) (l : ι) (h0 : 0 < dep l) (k : ℕ) (hk : k < dep l) :
    T.coeff (Finsupp.single (existsArithmeticAbelianHeights l k hk) 1) = T.coeff (Finsupp.single (existsArithmeticAbelianHeights l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ← ih (by omega)]
    exact (h.coeffIdentity_40 hp l k 1 hk).symm

theorem coeffEqZero_13 (hp : (p : A) = 0) (h : DepConstantCoeffDepData p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (existsArithmeticAbelianHeights l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have := h.coeffEqZero_16 hp (existsArithmeticAbelianHeights l k (by omega)) hk.symm one_ne_zero
  rw [coeffIdentity_75 hp h l h0, ← pow_mul, ← pow_succ, ← hk] at this
  exact this

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ConstantCoeffEqCoeffPderivTheory
