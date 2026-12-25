module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace MvPolynomialMatrixCarrier
open BinaryForms MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem pEqRange (m : ProjectiveVarietiesCondition n) : ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : ProjectiveVarietiesCondition n := ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def eeInProof (m : ProjectiveVarietiesCondition n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem arithmeticEq_2 (m : ProjectiveVarietiesCondition n) (i : Fin 3) : eeInProof m i = m.1 i := rfl

theorem injectiveInProof_21 : Function.Injective (eeInProof : ProjectiveVarietiesCondition n → _) := fun _ _ h =>
  Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

theorem degreeEqN_4 (m : ProjectiveVarietiesCondition n) : (eeInProof m).degree = n := by
  rw [Finsupp.degree_eq_sum]; exact pEqRange m

theorem addEqN (σ : Equiv.Perm (Fin 3)) (m : ProjectiveVarietiesCondition n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  have := pEqRange m
  rwa [← Equiv.sum_comp σ, Fin.sum_univ_three] at this

theorem fEqCoeff_2 {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : ProjectiveVarietiesCondition n, monomial (eeInProof m) (f.coeff (eeInProof m)) := by
  ext a
  rw [coeff_sum]
  by_cases ha : a.degree = n
  · let m : ProjectiveVarietiesCondition n := mk a (by rw [← ha, Finsupp.degree_eq_sum])
    have hm : eeInProof m = a := Finsupp.ext fun _ => rfl
    rw [Finset.sum_eq_single m (fun m' _ h => ?_) (by simp), hm, coeff_monomial, ite_eq_left rfl]
    rw [coeff_monomial, ite_eq_right fun e => h (injectiveInProof_21 (e.trans hm.symm))]
  · rw [hf.coeff_eq_zero ha]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    rw [coeff_monomial, ite_eq_right fun e => ha (by rw [← e, degreeEqN_4])]

def natDegreeNeEval (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def scalarColumnImage (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K := ∏ r, natDegreeNeEval g r ^ a r

theorem scalarColumnImageIdentity_8 (g : Matrix (Fin 3) (Fin 3) K) (m m' : ProjectiveVarietiesCondition n) :
    matrixInProof_210 g n m m' = (scalarColumnImage g m'.1).coeff (eeInProof m) := rfl

theorem isHomogeneousInProof_6 (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : (natDegreeNeEval g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X K i).C_mul _

theorem scalarColumnImageIsHomogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : ProjectiveVarietiesCondition n) : (scalarColumnImage g m.1).IsHomogeneous n := by
  have := IsHomogeneous.prod Finset.univ (fun r => natDegreeNeEval g r ^ m.1 r) m.1 fun r _ => by
    simpa using (isHomogeneousInProof_6 g r).pow (m.1 r)
  rwa [pEqRange] at this

theorem sumEqSingleEq_2 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) : natDegreeNeEval g r = X i := by
  rw [natDegreeNeEval, Finset.sum_eq_single i (fun k _ hk => by simp [h, hk]) (by simp)]
  simp [h]

theorem mvPolynomialEqMonomial_3 (m : ProjectiveVarietiesCondition n) : (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (eeInProof m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem matrixEqOne_22 : matrixInProof_210 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : ∀ r, natDegreeNeEval (1 : Matrix (Fin 3) (Fin 3) K) r = X r := fun r =>
    sumEqSingleEq_2 (funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm])
  simp [scalarColumnImageIdentity_8, scalarColumnImage, this, mvPolynomialEqMonomial_3, coeff_monomial, Matrix.one_apply, injectiveInProof_21.eq_iff, eq_comm]

theorem aevalIdentity_103 (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : aeval (natDegreeNeEval γ) (natDegreeNeEval g r) = natDegreeNeEval (g * γ) r := by
  simp only [natDegreeNeEval, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    algebraMap_eq, mul_assoc]
  exact Finset.sum_comm

theorem mulIdentity_107 (g γ : Matrix (Fin 3) (Fin 3) K) : matrixInProof_210 (g * γ) n = matrixInProof_210 γ n * matrixInProof_210 g n := by
  ext m m'
  have e : scalarColumnImage (g * γ) m'.1 = aeval (natDegreeNeEval γ) (scalarColumnImage g m'.1) := by simp only [scalarColumnImage, map_prod, map_pow, aevalIdentity_103]
  rw [scalarColumnImageIdentity_8, e, fEqCoeff_2 (scalarColumnImageIsHomogeneous g m'), map_sum, coeff_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul, Finsupp.prod_fintype _ _ (by simp), mul_comm]
  rfl

def up (i : Fin 3) (m : ProjectiveVarietiesCondition n) : ProjectiveVarietiesCondition (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, pEqRange])

theorem algebraMapIdentity_54 (i : Fin 3) (m : ProjectiveVarietiesCondition n) (k : Fin 3) : (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem injectiveInProof_8 (i : Fin 3) : Function.Injective (up i : ProjectiveVarietiesCondition n → _) := fun _ _ h =>
  Subtype.ext (add_right_cancel (congrArg Subtype.val h))

theorem neZeroLeLog {i : Fin 3} {m : ProjectiveVarietiesCondition (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hs := pEqRange m
  rw [Fin.sum_univ_three] at hs
  refine ⟨mk (fun k => m.1 k - if k = i then 1 else 0) ?_, Subtype.ext (funext fun k => ?_)⟩
  · rw [Fin.sum_univ_three]
    fin_cases i <;> simp at h ⊢ <;> omega
  · rw [algebraMapIdentity_54]
    by_cases hk : k = i
    · subst hk
      simp only [mk, ite_true]
      omega
    · simp [mk, hk]

theorem addIdentity_621 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) (m m' : ProjectiveVarietiesCondition n) :
    matrixInProof_210 g (n + 1) (up i m) (up r m') = matrixInProof_210 g n m m' := by
  have e₁ : scalarColumnImage g (up r m').1 = X i * scalarColumnImage g m'.1 := by
    simp only [scalarColumnImage, algebraMapIdentity_54, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, sumEqSingleEq_2 h, mul_comm]
  have e₂ : eeInProof (up i m) = Finsupp.single i 1 + eeInProof m := Finsupp.ext fun k => by
    simp [algebraMapIdentity_54, Finsupp.single_apply, eq_comm, add_comm]
  rw [scalarColumnImageIdentity_8, scalarColumnImageIdentity_8, e₁, e₂, coeff_X_mul]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem arithmeticActionIdentity_64 {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) {y : ProjectiveVarietiesCondition (n + 1) → W}
    (hy : ∀ m, m.1 r = 0 → y m = 0) : arithmeticAction W (matrixInProof_210 g (n + 1)) y ∘ up i = arithmeticAction W (matrixInProof_210 g n) (y ∘ up r) := by
  funext m
  rw [Function.comp_apply, arithmeticActionEqSum, arithmeticActionEqSum]
  refine (Fintype.sum_of_injective (up r) (injectiveInProof_8 r) _ _ (fun m' hm' => ?_) fun m' => ?_).symm
  · rw [hy m' (by_contra fun h => hm' (neZeroLeLog h)), smul_zero]
  · rw [addIdentity_621 h]; rfl

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : ProjectiveVarietiesCondition n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
    have := r.2
    simp
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem sliceEqR : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem sliceEqSub_2 : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem sliceEqSub : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem mIdentity_21 (σ : Equiv.Perm (Fin 3)) {m m' : ProjectiveVarietiesCondition n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have := addEqN σ m
  have := addEqN σ m'
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨k, rfl⟩ := σ.surjective i
  fin_cases k
  exacts [h₀, by simp only [Fin.mk_one]; omega, h₂]

theorem injectiveSlice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) : Function.Injective (slice σ hd) :=
  fun r r' h => Fin.ext (by rw [← sliceEqR σ hd r, h, sliceEqR])

theorem isFiniteMeasureEqStep (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : ProjectiveVarietiesCondition n} (h : m.1 (σ 2) = n - d) :
    ∃ r, slice σ hd r = m := by
  have := addEqN σ m
  exact ⟨⟨m.1 (σ 0), by omega⟩, mIdentity_21 σ (sliceEqR ..) (by rw [sliceEqSub, h])⟩

open Polynomial in
def aevalNeZero (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

theorem coeffIdentity_33 (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) (m : ProjectiveVarietiesCondition n) :
    ((aevalNeZero K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (eeInProof m) := by
  have e : ∀ (a : ProjectiveVarietiesCondition n) (c : K), aevalNeZero K τ (monomial (eeInProof a) c) =
      Polynomial.monomial (a.1 (τ 2)) (Polynomial.monomial (a.1 (τ 0)) c) := fun a c => by
    rw [aevalNeZero, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← Equiv.prod_comp τ, Fin.prod_univ_three]
    simp [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
  conv_lhs => rw [fEqCoeff_2 hf]
  simp only [map_sum, e, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_eq_single m (fun a _ h => ?_) (by simp)]
  · simp
  · split_ifs with h₂
    · rw [Polynomial.coeff_monomial_apply, ite_eq_right fun h₀ => h (mIdentity_21 τ h₀ h₂)]
    · rfl

def SubmatrixCondition (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3)) (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem SubmatrixCondition.scalarColumnImageEqPolynomial (hg : SubmatrixCondition g σ τ h) (a : Fin 3 → ℕ) : aevalNeZero K τ (scalarColumnImage g a) =
    Polynomial.monomial (a (σ 2)) (rowPolynomial h 0 ^ a (σ 0) * rowPolynomial h 1 ^ a (σ 1)) := by
  have e : ∀ r, aevalNeZero K τ (natDegreeNeEval g (σ r)) = ![Polynomial.C (rowPolynomial h 0), Polynomial.C (rowPolynomial h 1), Polynomial.X] r := by
    intro r
    have hr : ∀ i, g (σ r) (τ i) = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1] r i := fun i =>
      congrFun (congrFun hg r) i
    rw [natDegreeNeEval, ← Equiv.sum_comp τ, Fin.sum_univ_three, hr, hr, hr]
    fin_cases r <;> simp [aevalNeZero, rowPolynomial]
  rw [scalarColumnImage, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp [e, ← Polynomial.C_mul_X_pow_eq_monomial]

theorem SubmatrixCondition.arithmeticActionIdentity_45 (hg : SubmatrixCondition g σ τ h) {d : ℕ} (hd : d ≤ n) (y : ProjectiveVarietiesCondition n → W) :
    arithmeticAction W (matrixInProof_210 g n) y ∘ slice τ hd = arithmeticAction W (symPowMatrix h (d + 1)) (y ∘ slice σ hd) := by
  funext r
  have e : ∀ m', matrixInProof_210 g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (rowPolynomial h 0 ^ m'.1 (σ 0) * rowPolynomial h 1 ^ m'.1 (σ 1)).coeff r else 0 := fun m' => by
    rw [scalarColumnImageIdentity_8, ← coeffIdentity_33 τ (scalarColumnImageIsHomogeneous g m'), hg.scalarColumnImageEqPolynomial, sliceEqR, sliceEqSub,
      Polynomial.coeff_monomial_apply]
    split_ifs <;> rfl
  rw [Function.comp_apply, arithmeticActionEqSum, arithmeticActionEqSum]
  refine (Fintype.sum_of_injective (slice σ hd) (injectiveSlice σ hd) _ _ (fun m' hm' => ?_) fun r' => ?_).symm
  · rw [e, ite_eq_right fun h => hm' (isFiniteMeasureEqStep σ hd h), zero_smul]
  · rw [e, ite_eq_left (sliceEqSub ..), sliceEqR, sliceEqSub_2]
    rfl

end MvPolynomialMatrixCarrier
end ArithmeticProofFramework.ResidueGeometry
