module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.IdealDep

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.FinsuppWeightTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fintype ι] [DecidableEq ι] in
theorem idealDepBound {c c' : ℝ} (h : c ≤ c') (Q : idealMvPowerSeries K dep) : idealDep p c Q ≤ idealDep p c' Q :=
  Ideal.span_mono fun _ ⟨I, hI, hx⟩ => ⟨I, hI.trans h, hx⟩

omit [Fintype ι] [DecidableEq ι] in
theorem supportedMembership_3 {c : ℝ} {I : ProjectiveVarietiesCondition dep} (h : asIdealEqP p 1 I ≤ c) (Q : idealMvPowerSeries K dep) : D p K I Q ∈ idealDep p c Q :=
  Ideal.subset_span ⟨I, h, rfl⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem depEqZero_3 (ω : ι → ℝ) : asIdealEqP p ω (0 : ProjectiveVarietiesCondition dep) = 0 := map_zero _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem finsuppEqMul (v : elimInr dep) (k : ℕ) : asIdealEqP p 1 (Finsupp.single v k) = k * natDegreeBound p v :=
  (Finsupp.weight_single _ v k).trans (by rw [nsmul_eq_mul, Pi.one_apply, one_mul])

omit [Fintype ι] [DecidableEq ι] in
theorem qMemIdealDep {c : ℝ} (h : 0 ≤ c) (Q : idealMvPowerSeries K dep) : Q ∈ idealDep p c Q := by
  have h0 : D p K (0 : ProjectiveVarietiesCondition dep) Q ∈ idealDep p c Q := supportedMembership_3 (by rw [depEqZero_3]; exact h) Q
  rwa [depEqOne] at h0

omit [Fintype ι] [DecidableEq ι] in
theorem valueNonneg_32 (a : ProjectiveVarietiesCondition dep) : 0 ≤ asIdealEqP p 1 a := degreeNonneg (fun _ => zero_le_one) a

theorem addIdentity_582 {I J L : ProjectiveVarietiesCondition dep} (h : mapDomainEqDegree p L = mapDomainEqDegree p I + mapDomainEqDegree p J) : asIdealEqP p 1 L = asIdealEqP p 1 I + asIdealEqP p 1 J := by
  rw [depIdentity, depIdentity, depIdentity, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h, Pi.add_apply, Nat.cast_add]
  ring

theorem idealDepMembership_3 (I J : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) : D p K I (D p K J Q) ∈ idealDep p (asIdealEqP p 1 J + asIdealEqP p 1 I) Q := by
  rw [← Module.End.mul_apply, mulEqDepIdentity, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun L hL => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (supportedMembership_3 (by rw [addIdentity_582 hL, add_comm]) Q)

theorem idealDepMembership {c : ℝ} {Q R : idealMvPowerSeries K dep} (h : R ∈ idealDep p c Q) (I : ProjectiveVarietiesCondition dep) :
    D p K I R ∈ idealDep p (c + asIdealEqP p 1 I) Q := by
  induction h using Submodule.span_induction generalizing I with
  | mem x hx =>
    obtain ⟨J, hJImpl, rfl⟩ := hx
    exact idealDepBound (by linarith) Q (idealDepMembership_3 I J Q)
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ (hx I) (hy I)
  | smul A x _ hx =>
    rw [smul_eq_mul, mulEqHasAntidiagonal]
    refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (idealDepBound ?_ Q (hx q.2))
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, mLeAdd]
    linarith [valueNonneg_32 (p := p) q.1]

theorem powMemIdealDep (I : ProjectiveVarietiesCondition dep) (k : ℕ) (Q : idealMvPowerSeries K dep) : (D p K I ^ k) Q ∈ idealDep p (k * asIdealEqP p 1 I) Q := by
  induction k with
  | zero => simpa using qMemIdealDep le_rfl Q
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul]
    exact idealDepMembership ih I

theorem powMemDep_7 (I : ProjectiveVarietiesCondition dep) (k : ℕ) {Q : idealMvPowerSeries K dep} {γ : ℝ} (h : Q ∈ submoduleDep_2 p dep K 1 γ) :
    (D p K I ^ k) Q ∈ submoduleDep_2 p dep K 1 (γ - k * asIdealEqP p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact depMembership_10 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem valueNonneg_67 {Q : idealMvPowerSeries K dep} {γ : ℝ} (hQ : Q ≠ 0) (h : Q ∈ submoduleDep_2 p dep K 1 γ) : 0 ≤ γ := by
  obtain ⟨a, ha⟩ := support_nonempty.2 hQ
  rw [← depIffSupport_2.1 h a ha]
  exact valueNonneg_32 a

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomialMemDep_3 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) (c : K) : monomial a c ∈ submoduleDep_2 p dep K ω (asIdealEqP p ω a) := by
  classical
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  rfl

section submoduleIdentity
open Classical in
variable (p dep K) in
def comp (δ : ℝ) : idealMvPowerSeries K dep →ₗ[K] idealMvPowerSeries K dep :=
  weightedHomogeneousComponent (fun v : elimInr dep => (1 : ι → ℝ) v.1.1 * natDegreeBound p v) δ

omit [Fintype ι] [DecidableEq ι] in
theorem isWeightedHomogeneousElimInr {Q : idealMvPowerSeries K dep} {γ : ℝ} (h : Q ∈ submoduleDep_2 p dep K 1 γ) :
    IsWeightedHomogeneous (fun v : elimInr dep => (1 : ι → ℝ) v.1.1 * natDegreeBound p v) Q γ :=
  fun a ha => depIffSupport_2.1 h a (mem_support_iff.2 ha)

omit [Fintype ι] [DecidableEq ι] in
theorem depEqQ_2 {Q : idealMvPowerSeries K dep} {γ : ℝ} (h : Q ∈ submoduleDep_2 p dep K 1 γ) : comp p dep K γ Q = Q :=
  (isWeightedHomogeneousElimInr h).weightedHomogeneousComponent_same

omit [Fintype ι] [DecidableEq ι] in
theorem depEqZero_12 {Q : idealMvPowerSeries K dep} {γ δ : ℝ} (h : Q ∈ submoduleDep_2 p dep K 1 γ) (hδ : δ ≠ γ) : comp p dep K δ Q = 0 :=
  (isWeightedHomogeneousElimInr h).weightedHomogeneousComponent_ne δ hδ

theorem depMemSubmodule {c γ δ : ℝ} {Q R : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep_2 p dep K 1 γ) (h : R ∈ idealDep p c Q) (B : idealMvPowerSeries K dep) :
    comp p dep K δ (R * B) ∈
      Submodule.span K {x | ∃ I : ProjectiveVarietiesCondition dep, asIdealEqP p 1 I ≤ c ∧ ∃ A ∈ submoduleDep p dep K 1 δ, x = D p K I Q * A} := by
  induction h using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    induction B using MvPolynomial.induction_on' with
    | add B B' hB hB' => rw [mul_add, map_add]; exact Submodule.add_mem _ hB hB'
    | monomial a b =>
      by_cases h0 : D p K I Q = 0
      · rw [h0, zero_mul, map_zero]; exact Submodule.zero_mem _
      have hD := depMembership_10 I hQ
      have hx := mulMemDep_3 hD (monomialMemDep_3 1 a b)
      by_cases hδ : δ = γ - asIdealEqP p 1 I + asIdealEqP p 1 a
      · rw [← hδ] at hx
        rw [depEqQ_2 hx]
        refine Submodule.subset_span ⟨I, hI, _, depIffSupport.2 fun a' ha' => ?_, rfl⟩
        linarith [depIffSupport_2.1 (monomialMemDep_3 (p := p) 1 a b) a' ha', valueNonneg_67 h0 hD]
      · rw [depEqZero_12 hx hδ]; exact Submodule.zero_mem _
  | zero => rw [zero_mul, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul, map_add]; exact Submodule.add_mem _ (hx B) (hy B)
  | smul A x _ hx =>
    rw [smul_eq_mul, mul_comm A, mul_assoc]
    exact hx _
end submoduleIdentity

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.FinsuppWeightTheory
