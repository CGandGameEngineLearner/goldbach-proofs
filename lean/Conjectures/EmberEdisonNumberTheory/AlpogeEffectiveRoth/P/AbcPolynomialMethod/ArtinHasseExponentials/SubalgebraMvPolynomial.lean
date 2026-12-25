module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.SaturationNatDegreeSmulLe

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.VarPderivCTheory
open MvPolynomial

section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]

variable (K) in
abbrev subalgebraMvPolynomial (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}

omit [DecidableEq σ] in
theorem mvPolynomialMembership_33 {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ subalgebraMvPolynomial K y :=
  Algebra.subset_adjoin ⟨u, h, rfl⟩

variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (subalgebraMvPolynomial K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, mvPolynomialMembership_33 h⟩

variable (K) in
def ε (y : σ) : Polynomial (subalgebraMvPolynomial K y) →ₐ[subalgebraMvPolynomial K y] MvPolynomial σ K := Polynomial.aeval (X y)

variable {y : σ}

theorem polynomialIdentity_63 : θ K y (X y) = Polynomial.X := by simp [θ]

theorem polynomialIdentity_86 {u : σ} (h : u ≠ y) : θ K y (X u) = Polynomial.C ⟨X u, mvPolynomialMembership_33 h⟩ := by simp [θ, h]

theorem polynomialIdentity_34 (a : subalgebraMvPolynomial K y) : θ K y a = Polynomial.C a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, hu, rfl⟩ := ha; exact polynomialIdentity_86 hu
  | algebraMap c => rw [AlgHom.commutes]; rfl
  | add a b ha hb iha ihb => rw [map_add, iha, ihb, ← map_add]; rfl
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb, ← map_mul]; rfl

omit [DecidableEq σ] in
theorem polynomialIdentity_31 : ε K y Polynomial.X = X y := Polynomial.aeval_X _

omit [DecidableEq σ] in
theorem polynomialEqA (a : subalgebraMvPolynomial K y) : ε K y (Polynomial.C a) = a := Polynomial.aeval_C _ _

theorem qIdentity_3 (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact (congrArg (ε K y) (polynomialIdentity_34 (algebraMap K (subalgebraMvPolynomial K y) c))).trans (polynomialEqA _)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, map_mul, hP]
    by_cases h : u = y
    · rw [h, polynomialIdentity_63, polynomialIdentity_31]
    · rw [polynomialIdentity_86 h, polynomialEqA]

theorem fIdentity_8 (f : Polynomial (subalgebraMvPolynomial K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, polynomialEqA, polynomialIdentity_31, polynomialIdentity_34, polynomialIdentity_63]

theorem pderivEqPolynomial_4 (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have : θ K y (C c) = Polynomial.C (algebraMap K (subalgebraMvPolynomial K y) c) := polynomialIdentity_34 (algebraMap K (subalgebraMvPolynomial K y) c)
    rw [pderiv_C, map_zero, this, Polynomial.derivative_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P u hP =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hP, Polynomial.derivative_mul]
    by_cases h : u = y
    · rw [h, polynomialIdentity_63, pderiv_X_self, map_one, Polynomial.derivative_X]
    · rw [polynomialIdentity_86 h, pderiv_X_of_ne h, map_zero, Polynomial.derivative_C]

theorem monomialMembership_2 (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ subalgebraMvPolynomial K y := by
  rw [monomial_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ c) (prod_mem fun u hu => pow_mem (mvPolynomialMembership_33 ?_) _)
  rw [Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

theorem monomialEqPolynomial_2 (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) = Polynomial.monomial (a y) ⟨monomial (a.erase y) c, monomialMembership_2 a c⟩ := by
  have : monomial a c = monomial (a.erase y) c * X y ^ a y := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
  rw [this, map_mul, map_pow, polynomialIdentity_63, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  exact polynomialIdentity_34 ⟨_, monomialMembership_2 a c⟩
end theta

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}

omit [Fact p.Prime] [DecidableEq ι] in
theorem finsuppEqMul (v : elimInr dep) (k : ℕ) : asIdealEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natDegreeBound p v) := by
  rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem monomialMemDep_3 {a : ProjectiveVarietiesCondition dep} {γ : ℝ} (h : asIdealEqP p ω a = γ) (c : K) : monomial a c ∈ submoduleDep_2 p dep K ω γ := by
  classical
  refine depIffSupport_2.2 fun b hb => ?_
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

omit [DecidableEq ι] in
theorem prodMemSubmoduleDep_5 {κ : Type} (s : Finset κ) {f : κ → idealMvPowerSeries K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ submoduleDep_2 p dep K ω (g i)) : ∏ i ∈ s, f i ∈ submoduleDep_2 p dep K ω (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact monomialMemDep_3 (a := 0) (map_zero _) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemDep_3 (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq ι] in
theorem detMemSubmoduleDep {n : ℕ} {M : Matrix (Fin n) (Fin n) (idealMvPowerSeries K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ submoduleDep_2 p dep K ω (r i - c k)) : M.det ∈ submoduleDep_2 p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs : ∑ i, (r i - c i) = ∑ i, (r (s i) - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp s r]
  rw [hs, Units.smul_def]
  exact zsmul_mem (prodMemSubmoduleDep_5 _ fun i _ => h (s i) i) _

theorem coeffMemSubmoduleDep_3 {y : elimInr dep} {Q : idealMvPowerSeries K dep} {γ : ℝ} (h : Q ∈ submoduleDep_2 p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω (γ - k * (ω y.1.1 * natDegreeBound p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [monomialEqPolynomial_2, Polynomial.coeff_monomial_apply]
  split_ifs with hk
  · refine monomialMemDep_3 ?_ _
    rw [← depIffSupport_2.1 h a ha, ← hk, ← finsuppEqMul, eq_sub_iff_add_eq, ← mLeAdd, Finsupp.erase_add_single]
  · exact zero_mem _
end degree

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.VarPderivCTheory
