module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.Submodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.RatFuncWittVector

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.XNeZeroWeightTheory
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

def matrixInProof_227 (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

def fieldIdentity (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

theorem matrixEqOne_39 (A : Type) [CommRing A] (v : Fin 3) : matrixInProof_227 A v * fieldIdentity A v = 1 := by
  fin_cases v
  · simp [matrixInProof_227, fieldIdentity]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matrixInProof_227, fieldIdentity]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matrixInProof_227, fieldIdentity]

theorem arithmeticActionEqSub {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    WittVectorDegrees.arithmeticActionImpl (matrixInProof_227 (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [matrixInProof_227, WittVectorDegrees.arithmeticActionImpl, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]

theorem sigEqArithmeticAction {S : Type} [CommRing S] [Algebra K S] (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* S) (v : Fin 3) (e : ℕ) :
    Pt.map φ (sigInProof p K m v e) = WittVectorDegrees.arithmeticActionImpl (matrixInProof_227 (WittVector p K) v)
      ![Pt.map φ (aevalIdentity p _ K) 1 ^ e * Pt.map φ (aevalIdentity p _ K) 2, Pt.map φ (aevalIdentity p _ K) 0] := by
  rw [arithmeticActionEqSub]
  funext i
  fin_cases v <;> fin_cases i <;> simp [sigInProof, sig, Pt.map]

variable (K m) in
def totalDegreeEqAeval_2 : idealMvPowerSeries K (depInProof 3 (m + 1)) →ₐ[K] (idealMvPowerSeries K (depInProof 3 (m + 1)))[X] :=
  aeval fun v => if v = succPos m then Polynomial.X else Polynomial.C (X v)

theorem evalEqQ (Q : idealMvPowerSeries K (depInProof 3 (m + 1))) : (totalDegreeEqAeval_2 K m Q).eval (X (succPos m)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [totalDegreeEqAeval_2]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, totalDegreeEqAeval_2, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

theorem mLeSuccPos_2 {Q : idealMvPowerSeries K (depInProof 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ totalDegreeEqAeval_2 K m Q)
    {a : ProjectiveVarietiesCondition (depInProof 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (succPos m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (succPos m) ^ M * R.eval (X (succPos m)) := by
    rw [← evalEqQ Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (succPos m) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m) in
abbrev IdealIndRenameBindData : Type := FractionRing (idealMvPowerSeries K (depInProof 3 (m + 1)))

variable (K m) in
def polynomialMapAlgHom : idealMvPowerSeries K (depInProof 3 (m + 1)) →ₐ[K] (IdealIndRenameBindData K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (idealMvPowerSeries K (depInProof 3 (m + 1))) (IdealIndRenameBindData K m))).comp (totalDegreeEqAeval_2 K m)

theorem algebraMapIdentity_224 (Q : idealMvPowerSeries K (depInProof 3 (m + 1))) : polynomialMapAlgHom K m Q = (totalDegreeEqAeval_2 K m Q).map (algebraMap _ (IdealIndRenameBindData K m)) := rfl

theorem mLeSuccPos {Q : idealMvPowerSeries K (depInProof 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ polynomialMapAlgHom K m Q)
    {a : ProjectiveVarietiesCondition (depInProof 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (succPos m) := by
  refine mLeSuccPos_2 ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (IdealIndRenameBindData K m)) (IsFractionRing.injective _ _) (Polynomial.monic_X_pow M),
    Polynomial.map_pow, Polynomial.map_X]
  exact h

theorem aevalIdentityEqSuccPos_3 {S : Type} [CommRing S] (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* S) (l : Fin 3) :
    (Pt.map φ (aevalIdentity p (depInProof 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [Pt.map, WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]

theorem succPosEqPolynomial : polynomialMapAlgHom K m (X (succPos m)) = Polynomial.X := by
  rw [algebraMapIdentity_224, totalDegreeEqAeval_2, aeval_X, ite_eq_left rfl, Polynomial.map_X]

theorem evalNeZero_16 {v : elimInr (depInProof 3 (m + 1))} (hvImpl : v ≠ succPos m) : (polynomialMapAlgHom K m (X v)).eval 0 ≠ 0 := by
  rw [algebraMapIdentity_224, totalDegreeEqAeval_2, aeval_X, ite_eq_right hvImpl, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

theorem addLeSuccPos [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (hP : WittVectorDegrees.elimInProof_2 (matrixInProof_227 (WittVector p K)) m μ₁ μ₂ T (rename (fun v : elimInr (depInProof 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) {a : ProjectiveVarietiesCondition (depInProof 3 (m + 1))}
    (ha : a ∈ (ev K _ (sigInProof p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (succPos m) := by
  have : Infinite (IdealIndRenameBindData K m) := Infinite.of_injective _ (algebraMap K (IdealIndRenameBindData K m)).injective
  refine mLeSuccPos ?_ ha
  have hNeInProof : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : elimInr (depInProof 3 (m + 1))) ≠ succPos m :=
    fun l hl h => hl (congrArg (fun w : elimInr (depInProof 3 (m + 1)) => w.1.1) h)
  rw [subfieldIdentity, sigEqArithmeticAction]
  refine polynomialDvdArithmeticAction hP v (matrixEqOne_39 _ v) he ?_ ?_ ?_ I
  · rw [aevalIdentityEqSuccPos_3]; exact succPosEqPolynomial
  · rw [aevalIdentityEqSuccPos_3]; exact evalNeZero_16 (hNeInProof 2 (by decide))
  · rw [aevalIdentityEqSuccPos_3]; exact evalNeZero_16 (hNeInProof 0 (by decide))

theorem sumIdentity_14 {d : ℕ} (I : ProjectiveVarietiesCondition (depInProof d (m + 1))) : asIdealEqP p 1 I = (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, wt, natDegreeBound, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

theorem finsuppIdentity_14 {d : ℕ} (i : Fin d) (a : ProjectiveVarietiesCondition (depInProof d (m + 1))) :
    asIdealEqP p (valuationLtOne_2 {i}) a =
      (Finsupp.weight (WittVectorDegrees.wittVector_8 p i) (a.mapDomain fun v : elimInr (depInProof d (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [asIdealEqP, natDegreeBound, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v.1.1 = i
  · simp only [valuationLtOne_2, WittVectorDegrees.wittVector_8, h, Finset.mem_singleton, ite_true, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, pow_succ]
    field_simp
  · simp [valuationLtOne_2, WittVectorDegrees.wittVector_8, h]

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.XNeZeroWeightTheory
