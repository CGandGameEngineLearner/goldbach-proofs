module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {naturalInProof_37 : κ → ℕ} {K : Type} [CommRing K]

def elimInrDep_2 (φ : κ → ι) (h : ∀ k, naturalInProof_37 k = dep (φ k)) (v : elimInr naturalInProof_37) : elimInr dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩

variable {φ : κ → ι} (h : ∀ k, naturalInProof_37 k = dep (φ k))

omit [Fact p.Prime] in
theorem aevalIdentityEqRename : ev K naturalInProof_37 (fun k => aevalIdentity p dep K (φ k)) = rename (elimInrDep_2 φ h) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  have hvImpl : v.1.2 < dep (φ v.1.1) := h v.1.1 ▸ v.2
  rw [depEqCoeff, rename_X, aevalIdentity, WittVector.coeff_mk, dite_eq_left hvImpl]
  rfl

theorem wittVectorEqAevalIdentity (k : κ) :
    WittVector.map (rename (elimInrDep_2 φ h) : idealMvPowerSeries K naturalInProof_37 →ₐ[K] idealMvPowerSeries K dep).toRingHom (aevalIdentity p naturalInProof_37 K k) = aevalIdentity p dep K (φ k) := by
  ext1 j
  rw [WittVector.map_coeff, aevalIdentity, aevalIdentity, WittVector.coeff_mk, WittVector.coeff_mk]
  by_cases hj : j < naturalInProof_37 k
  · rw [dite_eq_left hj, dite_eq_left (h k ▸ hj)]
    exact rename_X _ _
  · rw [dite_eq_right hj, dite_eq_right (h k ▸ hj), map_zero]

omit [Fact p.Prime] in
theorem finsuppIdentity_5 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition naturalInProof_37) :
    asIdealEqP p ω (Finsupp.mapDomain (elimInrDep_2 φ h) a) = asIdealEqP p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add a b ha hb => rw [Finsupp.mapDomain_add, asIdealEqP, asIdealEqP, map_add, map_add]; exact congrArg₂ _ ha hb
  | single v c =>
    rw [Finsupp.mapDomain_single, asIdealEqP, asIdealEqP, Finsupp.weight_single, Finsupp.weight_single]
    simp only [elimInrDep_2, natDegreeBound, h]

omit [Fact p.Prime] in
theorem renameMemSubmoduleDep {ω : ι → ℝ} {γ : ℝ} {Q : idealMvPowerSeries K naturalInProof_37} (hQ : Q ∈ submoduleDep p naturalInProof_37 K (fun k => ω (φ k)) γ) :
    rename (elimInrDep_2 φ h) Q ∈ submoduleDep p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show asIdealEqP p ω _ ≤ γ
  rw [finsuppIdentity_5]
  exact hQ (mem_support_iff.2 hb)

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : idealMvPowerSeries K dep}

omit [Fact p.Prime] in
theorem finsuppEqMul (v : elimInr dep) (k : ℕ) : asIdealEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natDegreeBound p v) := by
  rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]

theorem depMemSubmoduleDep_2 (v : elimInr dep) (k : ℕ) : (X v ^ k : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω (k * (ω v.1.1 * natDegreeBound p v)) := by
  classical
  rw [depIffSupport_2, X_pow_eq_monomial]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqMul]

theorem qMemSubmoduleDep (hQ : Q ∈ submoduleDep_2 p dep K ω γ) : Q ∈ submoduleDep p dep K ω γ :=
  depIffSupport.2 fun a ha => (depIffSupport_2.1 hQ a ha).le

theorem qMemSubmoduleDep_5 (hQ : Q ∈ submoduleDep_2 p dep K ω γ) : Q ∈ submoduleDep_3 p dep K ω γ :=
  depIffSupport_3.2 fun a ha => (depIffSupport_2.1 hQ a ha).ge

theorem qMemSubmoduleDep_2 (hQ : Q ∈ submoduleDep_3 p dep K ω γ) (hγ : γ' < γ) : Q ∈ submoduleDep_7 p dep K ω γ' :=
  depIffSupport_5.2 fun a ha => hγ.trans_le (depIffSupport_3.1 hQ a ha)

theorem qMemSubmoduleDep_3 (hQ : Q ∈ submoduleDep p dep K ω γ) (hγ : γ < γ') : Q ∈ submoduleDep_6 p dep K ω γ' :=
  depIffSupport_4.2 fun a ha => (depIffSupport.1 hQ a ha).trans_lt hγ

theorem mulMemSubmoduleDep (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ submoduleDep_7 p dep K ω γ) (R : idealMvPowerSeries K dep) : Q * R ∈ submoduleDep_7 p dep K ω γ := by
  simpa using mulMemDep_6 hQ (depIffSupport_3.2 fun a _ => degreeNonneg hω a : R ∈ submoduleDep_3 p dep K ω 0)

theorem qMemSubmoduleDep_10 {v : elimInr dep} {k : ℕ} (hQ : X v ^ k * Q ∈ submoduleDep_6 p dep K ω γ) :
    Q ∈ submoduleDep_6 p dep K ω (γ - k * (ω v.1.1 * natDegreeBound p v)) := by
  refine depIffSupport_4.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := depIffSupport_4.1 hQ _ hm
  rw [mLeAdd, finsuppEqMul] at this
  linarith

theorem powDvdA_2 {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ} (hA : ∀ a ∈ A.support, k ≤ a v) :
    X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  refine Finset.dvd_sum fun a ha => monomial_dvd_monomial.2 ⟨Or.inr ?_, one_dvd _⟩
  exact Finsupp.single_le_iff.2 (hA a ha)

theorem valueNonneg_21 [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ valuationLtOne_2 T l := by
  unfold valuationLtOne_2; split_ifs <;> norm_num

theorem univEqOne [Fintype ι] [DecidableEq ι] : valuationLtOne_2 (Finset.univ : Finset ι) = 1 := by
  funext l; simp [valuationLtOne_2]

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

omit [Fact p.Prime] in
theorem monotoneDep : Monotone (depInProof_4 p dep K n T).F := WittVectorDegrees.monotoneMvPolynomial _

omit [Fact p.Prime] in
theorem algebraMapMemDep (c : K) : algebraMap K (idealMvPowerSeries K dep) c ∈ (depInProof_4 p dep K n T).F 0 := WittVectorDegrees.mvPolynomialMembership _ c

theorem monotoneDep_2 (y : Pt p ι K) : Monotone (depInProof_10 dep K n T y).F :=
  fun _ _ hx _ hQ => WittVectorDegrees.monotoneMvPolynomial (R := K) (fun v : elimInr dep => -(depInProof_3 p n T v : ℤ)) hx hQ

theorem algebraMapMemDep_2 (y : Pt p ι K) (c : K) : algebraMap K (idealMvPowerSeries K dep) c ∈ (depInProof_10 dep K n T y).F 0 := by
  show algebraicIndependentEqZero dep K y (algebraMap K (idealMvPowerSeries K dep) c) ∈ (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr dep => -(depInProof_3 p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact WittVectorDegrees.mvPolynomialMembership _ c

theorem qMemSubmoduleDep_4 (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (depInProof_4 p dep K n T).F x) :
    Q ∈ submoduleDep p dep K (valuationLtOne_2 T) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine depIffSupport.2 fun a ha => ?_
  have h1 := WittVectorDegrees.mvPolynomialIffSupport.1 hQ a ha
  rw [WittVectorDegrees.finsuppIdentity_2] at h1
  have h2 : ((Finsupp.weight (depInProof_3 p n T) a : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
  rw [le_div_iff₀ (by positivity), ← finsuppEqPow hn]
  gcongr

theorem depMemSubmoduleDep_7 (hn : ∀ l, dep l ≤ n) {y : Pt p ι K} {s : ℕ} (hQ : Q ∈ (depInProof_10 dep K n T y).F (-s)) :
    algebraicIndependentEqZero dep K y Q ∈ submoduleDep_3 p dep K (valuationLtOne_2 T) (s * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine depIffSupport_3.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (depInProof_3 p n T) a := WittVectorDegrees.mvPolynomialIff_3.1 hQ a ha
  have h2 : (s : ℝ) ≤ (Finsupp.weight (depInProof_3 p n T) a : ℕ) := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), ← finsuppEqPow hn]
  gcongr

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem sumIdentity_14 (a : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    asIdealEqP p 1 a = (∑ l, mapDomainEqDegree p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  rw [depIdentity, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  simp

theorem depMemSubmoduleDep (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : Pt p κ (idealMvPowerSeries K dep)}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep K (m + 1) Finset.univ) c m (z l)) {A : idealMvPowerSeries K fun _ : κ => m + 1}
    (hA : A ∈ submoduleDep p _ K 1 γ) : ev K _ z A ∈ submoduleDep p dep K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := depMembership_7 (Q := A) (depInProof_4 p dep K (m + 1) Finset.univ) monotoneDep algebraMapMemDep (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := depIffSupport.1 hA a ha
      rw [sumIdentity_14, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp, ← Finset.mul_sum]
      push_cast at h2 ⊢
      rw [mul_assoc, mul_assoc]
      gcongr
  have h3 := qMemSubmoduleDep_4 hn h1
  rw [univEqOne] at h3
  refine depIffSupport.2 fun a ha => (depIffSupport.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

omit [Fintype ι] in
theorem depMemSubmoduleDep_5 (hn : ∀ l, dep l ≤ m + 1) {y : Pt p ι K} {η : Pt p κ (idealMvPowerSeries K dep)}
    (hη : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_10 dep K (m + 1) T y) (-1) m (η l)) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    algebraicIndependentEqZero dep K y (ev K _ η (monomial I 1)) ∈ submoduleDep_3 p dep K (valuationLtOne_2 T) (asIdealEqP p 1 I) := by
  classical
  rw [sumIdentity_14]
  refine depMemSubmoduleDep_7 hn (depMembership_7 _ (monotoneDep_2 y) (algebraMapMemDep_2 y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory
