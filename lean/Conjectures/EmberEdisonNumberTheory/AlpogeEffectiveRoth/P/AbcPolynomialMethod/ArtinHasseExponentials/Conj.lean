module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.SubalgebraMvPolynomial

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.VarPderivCTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : elimInr dep}

theorem finsuppIdentity_35 (x : elimInr dep) (Q R : idealMvPowerSeries K dep) :
    D p K (Finsupp.single x 1) (Q * R) = Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  rw [finsuppEqElimInr x (Q * R), finsuppEqElimInr x Q, finsuppEqElimInr x R, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring

omit [Fintype ι] in
theorem finsuppMembership_2 (hy : y.1.2 + 1 = dep y.1.1) (x u : elimInr dep) :
    D p K (Finsupp.single x 1) (X u) ∈ subalgebraMvPolynomial K y := by
  refine supported_mono ?_ (finsuppIdentity_18 x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega

theorem finsuppMembership_4 (hy : y.1.2 + 1 = dep y.1.1) (x : elimInr dep) {a : idealMvPowerSeries K dep} (ha : a ∈ subalgebraMvPolynomial K y) :
    D p K (Finsupp.single x 1) a ∈ subalgebraMvPolynomial K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact finsuppMembership_2 hy x u
  | algebraMap c =>
    rw [finsuppEqElimInr]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [finsuppIdentity_35]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem finsuppEqPderiv (hy : y.1.2 + 1 = dep y.1.1) (Q : idealMvPowerSeries K dep) : D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [finsuppEqElimInr, Finset.sum_eq_single y, (finsuppIdentity_18 y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(finsuppIdentity_18 y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp

variable (K y) in
def conj (E : Module.End K (idealMvPowerSeries K dep)) : Polynomial (subalgebraMvPolynomial K y) →+ Polynomial (subalgebraMvPolynomial K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem conjIdentity_3 (E : Module.End K (idealMvPowerSeries K dep)) (f : Polynomial (subalgebraMvPolynomial K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem conjEqPow (E : Module.End K (idealMvPowerSeries K dep)) (i : ℕ) (Q : idealMvPowerSeries K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, conjIdentity_3, qIdentity_3, pow_succ', Module.End.mul_apply]

theorem conjFinsupp (hy : y.1.2 + 1 = dep y.1.1) (x : elimInr dep) : ConstVarSaturationData (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by
    rw [conjIdentity_3, conjIdentity_3, conjIdentity_3, map_mul, finsuppIdentity_35, map_add, map_mul, map_mul, fIdentity_8, fIdentity_8]
  const a := ⟨⟨_, finsuppMembership_4 hy x a.2⟩, by rw [conjIdentity_3, polynomialEqA]; exact polynomialIdentity_34 ⟨_, finsuppMembership_4 hy x a.2⟩⟩
  var := ⟨⟨_, finsuppMembership_2 hy x y⟩, by rw [conjIdentity_3, polynomialIdentity_31]; exact polynomialIdentity_34 ⟨_, finsuppMembership_2 hy x y⟩⟩

theorem powMemSubmoduleDep_4 {ω : ι → ℝ} {γ : ℝ} {Q : idealMvPowerSeries K dep} (h : Q ∈ submoduleDep_2 p dep K ω γ) (I : ProjectiveVarietiesCondition dep) (i : ℕ) :
    (D p K I ^ i) Q ∈ submoduleDep_2 p dep K ω (γ - i * asIdealEqP p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact depMembership_10 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem oneIdentity_80 (hy : y.1.2 + 1 = dep y.1.1) : natDegreeBound p y = 1 := by
  rw [natDegreeBound, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]

theorem mulIdentity_569 {ω : ι → ℝ} {I J : ProjectiveVarietiesCondition dep} {k : ℕ} (h : mapDomainEqDegree p J = k • mapDomainEqDegree p I) :
    asIdealEqP p ω J = k * asIdealEqP p ω I := by
  rw [depIdentity, depIdentity, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem powMemIdeal_4 (I : ProjectiveVarietiesCondition dep) (i : ℕ) {c : ℝ} (h : i * asIdealEqP p 1 I ≤ c) (Q : idealMvPowerSeries K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : ProjectiveVarietiesCondition dep, asIdealEqP p 1 J ≤ c ∧ x = D p K J Q} := by
  have hE := powMemSubmodule_3 (p := p) (K := K) I i
  generalize D p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, hJImpl, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (mulIdentity_569 hJImpl).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE hEImpl => exact add_mem hE hEImpl
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE

theorem sIdentity_4 [CharP K p] {y : elimInr dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : elimInr dep, natDegreeBound p x * p = 1 ∧ ∀ Q : idealMvPowerSeries K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [finsuppIdentity_21 l j 1 hj]
    exact finsuppEqPderiv hy Q

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.VarPderivCTheory
