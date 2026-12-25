module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.Comp
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.InductionLinearSupportSum

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.FinsuppWeightTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep naturalInProof_37 : ι → ℕ} {K : Type} [Field K]

def mvPolynomialIdentity_12 (h : ∀ l, naturalInProof_37 l ≤ dep l) (v : elimInr naturalInProof_37) : elimInr dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩

theorem injectiveInProof_68 (h : ∀ l, naturalInProof_37 l ≤ dep l) : Function.Injective (mvPolynomialIdentity_12 h) :=
  fun _ _ huv => Subtype.ext (congrArg (fun w : elimInr dep => w.1) huv)

variable (p) in
def depInProof_51 (h : ∀ l, naturalInProof_37 l ≤ dep l) : ProjectiveVarietiesCondition naturalInProof_37 →+ ProjectiveVarietiesCondition dep :=
  up (mvPolynomialIdentity_12 h) fun v => p ^ (dep v.1.1 - naturalInProof_37 v.1.1)

theorem injectiveDep_3 (h : ∀ l, naturalInProof_37 l ≤ dep l) : Function.Injective (depInProof_51 p h) :=
  injectiveInProof_8 (injectiveInProof_68 h) fun _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem depIdentity_77 (h : ∀ l, naturalInProof_37 l ≤ dep l) (a : ProjectiveVarietiesCondition naturalInProof_37) : asIdealEqP p 1 (depInProof_51 p h a) = asIdealEqP p 1 a := by
  refine finsuppIdentity_9 (fun v => ?_) a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : (p : ℝ) ^ dep v.1.1 = (p : ℝ) ^ (dep v.1.1 - naturalInProof_37 v.1.1) * (p : ℝ) ^ naturalInProof_37 v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (h _)]
  simp only [Pi.one_apply, one_mul, natDegreeBound, mvPolynomialIdentity_12, Nat.cast_pow]
  rw [hd]
  field_simp

def numberFieldEqOne (h0 : ∀ l, 1 ≤ dep l) (l : ι) : elimInr dep := ⟨(l, 0), h0 l⟩

theorem depFinsupp (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    asIdealEqP p 1 (up (numberFieldEqOne h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (finsuppIdentity_9 (w := 1) (fun l => ?_) a).trans ?_
  · have hd : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (h0 l)]
    simp only [Pi.one_apply, one_mul, natDegreeBound, numberFieldEqOne, Nat.cast_pow]
    rw [hd, zero_add, pow_one]
    field_simp
  · simp [Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
theorem updateLeS [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l) {S : ℕ}
    (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧ (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact h0 k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hS ⊢
    rw [Function.update_self,
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    omega

theorem addIdentity_135 {S : Type} [CommRing S] (i : ι → ℕ) (x y : Pt p ι S) :
    Pt.valuationBound_3 i (x + y) = Pt.valuationBound_3 i x + Pt.valuationBound_3 i y := by
  funext l
  exact iterate_map_add (WittVector.frobenius (p := p) (R := S)) (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem aevalIdentityEqZero {A : Type} [CommRing A] (v : elimInr dep) : (aevalIdentity p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [aevalIdentity, WittVector.coeff_mk, v.2, dite_true]
  rfl

variable {h : ∀ l, naturalInProof_37 l ≤ dep l} {φ : idealMvPowerSeries K naturalInProof_37 →ₐ[K] idealMvPowerSeries K dep}

theorem aevalIdentity_11 (hφ : ∀ v, φ (X v) = X (mvPolynomialIdentity_12 h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : Pt p ι S) (Q : idealMvPowerSeries K naturalInProof_37) :
    ev K dep z (φ Q) = ev K naturalInProof_37 (Pt.valuationBound_3 (fun l => dep l - naturalInProof_37 l) z) Q := by
  have : (ev K dep z).comp φ = ev K naturalInProof_37 (Pt.valuationBound_3 (fun l => dep l - naturalInProof_37 l) z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, hφ, map_pow, depEqCoeff, depEqCoeff, Pt.valuationBound_3, WittVector.iterate_frobenius_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem depIdentity_71 (R : idealMvPowerSeries K dep) :
    ev K dep (Pt.map (C : idealMvPowerSeries K dep →+* idealMvPowerSeries (idealMvPowerSeries K dep) dep) (aevalIdentity p dep K)) R = C R := by
  have := subfieldIdentity (IsScalarTower.toAlgHom K (idealMvPowerSeries K dep) (idealMvPowerSeries (idealMvPowerSeries K dep) dep)) (aevalIdentity p dep K) R
  rw [depEqQ] at this
  exact this.symm

theorem depEqMonomial_2 [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPolynomialIdentity_12 h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1)) (Q : idealMvPowerSeries K naturalInProof_37)
    {s : Finset (ProjectiveVarietiesCondition naturalInProof_37)} (hs : (isRelPrimeBind p naturalInProof_37 K Q).support ⊆ s) :
    isRelPrimeBind p dep K (φ Q) = ∑ I ∈ s, monomial (depInProof_51 p h I) (φ (D p K I Q)) := by
  rw [isRelPrimeBind, aevalIdentity_11 hφ, addIdentity_135, aevalIdentity_10 _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : ev K naturalInProof_37 (Pt.valuationBound_3 (fun l => dep l - naturalInProof_37 l) (aevalIdentity p dep (idealMvPowerSeries K dep))) (monomial I 1) =
      monomial (depInProof_51 p h I) 1 := by
    refine monomialIdentity_6 (fun v => ?_) I
    rw [depEqCoeff, Pt.valuationBound_3, WittVector.iterate_frobenius_coeff, ← aevalIdentityEqZero (p := p) (mvPolynomialIdentity_12 h v)]
    rfl
  rw [hm, ← aevalIdentity_11 hφ, depIdentity_71, C_mul_monomial, mul_one]

theorem algebraMapIdentity_80 [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPolynomialIdentity_12 h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1)) (I : ProjectiveVarietiesCondition naturalInProof_37)
    (Q : idealMvPowerSeries K naturalInProof_37) : φ (D p K I Q) = D p K (depInProof_51 p h I) (φ Q) := by
  classical
  rw [pderivIdentity_2 (depInProof_51 p h I), depEqMonomial_2 hφ Q (Finset.subset_insert I _), coeff_sum,
    Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _), coeff_monomial, ite_eq_left rfl]
  intro J _ hJImpl
  rw [coeff_monomial, ite_eq_right ((injectiveDep_3 h).ne hJImpl)]

theorem comapIdealMem [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPolynomialIdentity_12 h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1)) {c : ℝ}
    {Q R : idealMvPowerSeries K naturalInProof_37} (hR : R ∈ idealDep p c Q) : φ R ∈ idealDep p c (φ Q) := by
  have hle : idealDep p c Q ≤ (idealDep p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, algebraMapIdentity_80 hφ]
    exact supportedMembership_3 (by rwa [depIdentity_77]) _
  exact hle hR

theorem existsBaseChangeToAffine [Finite ι] (hφ : ∀ v, φ (X v) = X (mvPolynomialIdentity_12 h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1))
    {R : idealMvPowerSeries K dep} {γ : ℝ} (hγ : R ∈ submoduleDep_2 p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : elimInr dep, naturalInProof_37 w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : elimInr dep, p ^ (dep w.1.1 - naturalInProof_37 w.1.1) ∣ b w) :
    ∃ Q ∈ submoduleDep_2 p naturalInProof_37 K 1 γ, φ Q = R := by
  obtain ⟨Q, hQ, hs⟩ := supportIdentity_3 hφ (R := R) fun b hb =>
    neZeroLeLog (injectiveInProof_68 h)
      (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩)) fun v => hd b hb (mvPolynomialIdentity_12 h v)
  refine ⟨Q, depIffSupport_2.2 fun a ha => ?_, hQ⟩
  rw [← depIdentity_77 h]
  exact depIffSupport_2.1 hγ _ (hs a ha)

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.FinsuppWeightTheory
