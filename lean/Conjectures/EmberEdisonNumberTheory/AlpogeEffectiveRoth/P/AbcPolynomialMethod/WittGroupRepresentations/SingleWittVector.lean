module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittGroupRepresentations.AevalEqPolynomial

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.EndSpecialLinearGroupRangeRatFunc
open MvPolynomial WittVectorDegrees.ToIMulGeomSumTheory

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def tendstoGtAtTop_3 (v : elimInr dep) : idealMvPowerSeries A dep →ₐ[A] Polynomial A := aeval fun u => if u = v then Polynomial.X else 0

theorem coeffIdentity_69 (v : elimInr dep) (T : idealMvPowerSeries A dep) (s : ℕ) : (tendstoGtAtTop_3 v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [tendstoGtAtTop_3, aeval_C, coeff_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    simp [eq_comm]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, coeff_mul_X', tendstoGtAtTop_3, aeval_X, ← tendstoGtAtTop_3]
    by_cases hu : u = v
    · subst hu
      cases s with
      | zero => simp
      | succ s => simp [hP, Finsupp.single_add]
    · simp [hu]

def singleWittVector_2 (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : Pt p ι S := Pi.single l (wittVector_6 p i τ)

theorem coeffIdentity_123 {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (singleWittVector_2 p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  unfold singleWittVector_2
  by_cases h : l' = l
  · subst h
    simp [wittVectorIdentity_18]
  · simp [h]

theorem powIdentity_407 {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • singleWittVector_2 p l i τ = singleWittVector_2 p l (i + 1) (τ ^ p) := by
  funext l'
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  ext j
  cases j with
  | zero => simp [WittVector.mul_charP_coeff_zero, coeffIdentity_123]
  | succ j =>
    rw [WittVector.mul_charP_coeff_succ, coeffIdentity_123, coeffIdentity_123]
    simp [(Fact.out : p.Prime).ne_zero]

theorem depEqPolynomial (v : elimInr dep) (m : ℕ) (T : idealMvPowerSeries A dep) :
    ev A dep (singleWittVector_2 p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T = Polynomial.expand A m (tendstoGtAtTop_3 v T) := by
  have : ev A dep (singleWittVector_2 p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) =
      (Polynomial.expand A m).comp (tendstoGtAtTop_3 v) := by
    refine algHom_ext fun u => ?_
    have hu : (u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) ↔ u = v := by
      rw [← Prod.ext_iff]
      exact Subtype.ext_iff.symm
    rw [depEqCoeff, coeffIdentity_123, AlgHom.comp_apply, tendstoGtAtTop_3, aeval_X]
    simp only [hu]
    split_ifs <;> simp
  rw [this, AlgHom.comp_apply]

omit [DecidableEq ι] in
theorem depIdentity_68 {S : Type} [CommRing S] [Algebra A S] {T : idealMvPowerSeries A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : Pt p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : Pt p ι S) (k : ℕ) :
    ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, depEqAlgebraMap_2, h0, map_one, pow_zero]
  | succ k ih => rw [succ_nsmul, h, ih, pow_succ]

theorem depEqCoeff_2 [CharP A p] {T : idealMvPowerSeries A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : Pt p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (v : elimInr dep) (s : ℕ) :
    (ev A dep (singleWittVector_2 p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  have h1 := depEqPolynomial (p := p) v 1 T
  rw [pow_one, Polynomial.expand_one] at h1
  rw [← powIdentity_407, depIdentity_68 h0 h, h1, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, coeffIdentity_69, frobenius_def]

theorem depEqAlgebraMap_3 {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : idealMvPowerSeries A dep) :
    ev A dep (singleWittVector_2 p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  have : ev A dep (singleWittVector_2 p l (dep l) τ) = ev A dep (0 : Pt p ι S) := by
    refine algHom_ext fun u => ?_
    rw [depEqCoeff, depEqCoeff, coeffIdentity_123, ite_eq_right]
    · simp
    · rintro ⟨rfl, h⟩
      exact u.2.ne h
  rw [this, depEqAlgebraMap_2]

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.EndSpecialLinearGroupRangeRatFunc
