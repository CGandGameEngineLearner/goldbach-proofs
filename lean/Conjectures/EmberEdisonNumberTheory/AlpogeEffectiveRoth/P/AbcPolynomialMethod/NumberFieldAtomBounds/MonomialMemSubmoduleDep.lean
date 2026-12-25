module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.Submodule

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : idealMvPowerSeries K dep}

theorem qMemDep_2 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ submoduleDep p dep K ω' γ) : Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => ((supportIdentitySumLeSumLe hω a).trans (depIffSupport.1 h a ha)).trans hγ

theorem qMemSubmoduleDep_11 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ submoduleDep_6 p dep K ω' γ) : Q ∈ submoduleDep_6 p dep K ω γ' :=
  depIffSupport_4.2 fun a ha => ((supportIdentitySumLeSumLe hω a).trans_lt (depIffSupport_4.1 h a ha)).trans_le hγ

theorem qMemSubmoduleDep_12 (h : Q ∈ submoduleDep_6 p dep K ω γ) : Q ∈ submoduleDep p dep K ω γ :=
  depIffSupport.2 fun a ha => (depIffSupport_4.1 h a ha).le

theorem qMemSubmoduleDep (h : Q ∈ submoduleDep_2 p dep K ω γ) : Q ∈ submoduleDep p dep K ω γ :=
  depIffSupport.2 fun a ha => (depIffSupport_2.1 h a ha).le

theorem qMemSubmoduleDep_5 (h : Q ∈ submoduleDep_2 p dep K ω γ) : Q ∈ submoduleDep_3 p dep K ω γ :=
  depIffSupport_3.2 fun a ha => (depIffSupport_2.1 h a ha).ge

theorem qMemSubmoduleDep_2 (hγ : γ' < γ) (h : Q ∈ submoduleDep_3 p dep K ω γ) : Q ∈ submoduleDep_7 p dep K ω γ' :=
  depIffSupport_5.2 fun a ha => hγ.trans_le (depIffSupport_3.1 h a ha)

theorem qMemSubmoduleDep_13 (hω : ∀ l, 0 ≤ ω l) (Q : idealMvPowerSeries K dep) : Q ∈ submoduleDep_3 p dep K ω 0 :=
  depIffSupport_3.2 fun a _ => degreeNonneg hω a

theorem depMembership_12 (ω : ι → ℝ) (v : elimInr dep) : (X v : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω (ω v.1.1 * natDegreeBound p v) :=
  depIffSupport_2.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, asIdealEqP, Finsupp.weight_apply]

omit [Fact p.Prime] in
theorem mulIdentity_103 (τ : ℝ) (a : ProjectiveVarietiesCondition dep) : asIdealEqP p (fun _ => τ) a = τ * asIdealEqP p 1 a := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

variable [DecidableEq ι]

theorem valueNonneg_21 (T : Finset ι) (l : ι) : 0 ≤ valuationLtOne_2 T l := by
  unfold valuationLtOne_2; split_ifs <;> norm_num

theorem unfoldLe_3 (T : Finset ι) (l : ι) : valuationLtOne_2 T l ≤ (1 : ι → ℝ) l := by
  unfold valuationLtOne_2; split_ifs <;> norm_num

theorem univEqOne [Fintype ι] : valuationLtOne_2 (Finset.univ : Finset ι) = 1 := by
  funext l; simp [valuationLtOne_2]

omit [Fact p.Prime] in
private theorem finsuppIdentity_2 (n : ℕ) (T : Finset ι) (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (fun v => (depInProof_3 p n T v : ℤ)) a = (Finsupp.weight (depInProof_3 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

omit [Fact p.Prime] in
private theorem finsuppIdentity_16 (n : ℕ) (T : Finset ι) (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (fun v => -(depInProof_3 p n T v : ℤ)) a = -(Finsupp.weight (depInProof_3 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

theorem qMemSubmoduleDep_4 {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {k : ℤ} (h : Q ∈ (depInProof_4 p dep K n T).F k) :
    Q ∈ submoduleDep p dep K (valuationLtOne_2 T) (k * p / (p : ℝ) ^ n) := depIffSupport.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := WittVectorDegrees.mvPolynomialIffSupport.1 h a ha
  rw [finsuppIdentity_2] at h1
  have h2 : ((Finsupp.weight (depInProof_3 p n T) a : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), ← finsuppEqPow hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem depMemSubmoduleDep_7 {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {y : Pt p ι K} {k : ℤ}
    (h : Q ∈ (depInProof_10 dep K n T y).F (-k)) :
    algebraicIndependentEqZero dep K y Q ∈ submoduleDep_3 p dep K (valuationLtOne_2 T) (k * p / (p : ℝ) ^ n) := depIffSupport_3.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := WittVectorDegrees.mvPolynomialIffSupport.1 h a ha
  rw [finsuppIdentity_16, neg_le_neg_iff] at h1
  have h2 : (k : ℝ) ≤ ((Finsupp.weight (depInProof_3 p n T) a : ℕ) : ℝ) := by exact_mod_cast h1
  rw [div_le_iff₀ (pow_pos hp n), ← finsuppEqPow hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

section point
variable {d m : ℕ}

theorem depMemFinsupp {S : Type} [CommRing S] [Algebra K S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p (Fin d) S} {g : ℤ} (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition Φ g m (z l))
    (I : ProjectiveVarietiesCondition (depInProof d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (mapDomainEqDegree p I l : ℤ)) :=
  depMembership_7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem sumEqMul_5 (g : ℤ) (I : ProjectiveVarietiesCondition (depInProof d (m + 1))) :
    ((g * ∑ l, (mapDomainEqDegree p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * asIdealEqP p 1 I := by
  rw [depIdentity]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem depMemSubmoduleDep_13 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (idealMvPowerSeries K dep)} {g : ℤ}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep K (m + 1) T) g m (z l)) (I : ProjectiveVarietiesCondition (depInProof d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ submoduleDep p dep K (valuationLtOne_2 T) (g * asIdealEqP p 1 I) := by
  rw [← sumEqMul_5]
  exact qMemSubmoduleDep_4 hn (depMemFinsupp (Φ := depInProof_4 p dep K (m + 1) T) (WittVectorDegrees.monotoneMvPolynomial _)
    (fun c => WittVectorDegrees.mvPolynomialMembership _ c) hz I c)

theorem depMemSubmoduleDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (idealMvPowerSeries K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep K (m + 1) T) g m (z l)) {A : idealMvPowerSeries K (depInProof d (m + 1))}
    (hA : A ∈ submoduleDep p _ K 1 γ) : ev K _ z A ∈ submoduleDep p dep K (valuationLtOne_2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => qMemDep_2 (fun _ => le_rfl) ?_ (depMemSubmoduleDep_13 hn hz a _)
  exact mul_le_mul_of_nonneg_left (depIffSupport.1 hA a ha) (by exact_mod_cast hg)

theorem monomialMemSubmoduleDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K} {z : Pt p (Fin d) (idealMvPowerSeries K dep)}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_10 dep K (m + 1) T y) (-1) m (z l)) {I : ProjectiveVarietiesCondition (depInProof d (m + 1))} (hI : γ < asIdealEqP p 1 I) :
    ev K _ z (monomial I 1) ∈ submoduleDep_4 dep K y (valuationLtOne_2 T) γ := by
  have h := depMemFinsupp (K := K) (Φ := depInProof_10 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WittVectorDegrees.monotoneMvPolynomial _ hxy hP)
    (fun c => by
      show algebraicIndependentEqZero dep K y (algebraMap K _ c) ∈ (WittVectorDegrees.mvPolynomialInProof_14 K _).F 0
      rw [AlgHom.commutes]
      exact WittVectorDegrees.mvPolynomialMembership _ c) hz I 1
  rw [neg_mul] at h
  have h' := depMemSubmoduleDep_7 hn h
  rw [sumEqMul_5, Int.cast_one, one_mul] at h'
  exact qMemSubmoduleDep_2 hI h'
end point

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory
