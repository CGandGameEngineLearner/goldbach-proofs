module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.Conj

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

variable (p) in
def idealDep (c : ℝ) (Q : idealMvPowerSeries K dep) : Ideal (idealMvPowerSeries K dep) := Ideal.span {x | ∃ I : ProjectiveVarietiesCondition dep, asIdealEqP p 1 I ≤ c ∧ x = D p K I Q}

theorem depDistinct [CharP K p] [Infinite K] {y : elimInr dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : idealMvPowerSeries K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDep_2 p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ submoduleDep_2 p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ idealDep p 1 Q ∧
      Q₁ ∈ supported K {u : elimInr dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := VarPderivCTheory.sIdentity_4 (p := p) (K := K) hy hy0
  set E := D p K (Finsupp.single x 1) with hE
  set f := VarPderivCTheory.θ K y Q with hf
  have rEqZero : f ≠ 0 := fun h => hQ (by rw [← VarPderivCTheory.qIdentity_3 (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * natDegreeBound p y = 1 := by rw [VarPderivCTheory.oneIdentity_80 hy, Pi.one_apply, one_mul]
  have hdx : asIdealEqP p 1 (Finsupp.single x 1) = natDegreeBound p x := by
    rw [VarPderivCTheory.finsuppEqMul, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : idealMvPowerSeries K dep) ≠ 0 := fun h =>
      rEqZero (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := depIffSupport_2.1 (VarPderivCTheory.coeffMemSubmoduleDep_3 hγ f.natDegree) a ha
    have h2 := degreeNonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have hdpImpl : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (VarPderivCTheory.subalgebraMvPolynomial K y) p := charP_of_injective_algebraMap (algebraMap K (VarPderivCTheory.subalgebraMvPolynomial K y)).injective p
  have htriImpl : VarPderivCTheory.ConstVarSaturationData (VarPderivCTheory.conj K y E) := VarPderivCTheory.conjFinsupp hy x
  have oneLeExpExp (g : Polynomial (VarPderivCTheory.subalgebraMvPolynomial K y)) : (VarPderivCTheory.conj K y E)^[p] g = Polynomial.derivative g := by
    rw [← VarPderivCTheory.fIdentity_8 g, VarPderivCTheory.conjEqPow, hxp, VarPderivCTheory.pderivEqPolynomial_4]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((VarPderivCTheory.conj K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : VarPderivCTheory.subalgebraMvPolynomial K y), ∑ i : Fin (f.natDegree + 1), (γ - i * natDegreeBound p x - i), ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => htriImpl.matrixNeZero_4 oneLeExpExp rEqZero hdpImpl (Subtype.ext h)
  · have hdetImpl : ((M.det : VarPderivCTheory.subalgebraMvPolynomial K y) : idealMvPowerSeries K dep) = ((VarPderivCTheory.subalgebraMvPolynomial K y).val.mapMatrix M).det :=
      AlgHom.map_det (VarPderivCTheory.subalgebraMvPolynomial K y).val M
    rw [hdetImpl]
    refine VarPderivCTheory.detMemSubmoduleDep (c := fun k => (k : ℝ)) fun i k => ?_
    have := VarPderivCTheory.coeffMemSubmoduleDep_3 (y := y) (VarPderivCTheory.powMemSubmoduleDep_4 hγ (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← VarPderivCTheory.conjEqPow] at this
  · have hValueNonneg_24 : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * natDegreeBound p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (valuePos_16 (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := VarPderivCTheory.matrixEqSum_11 fun i : Fin (f.natDegree + 1) => htriImpl.natDegreeBound_6 f i
    rw [← VarPderivCTheory.polynomialEqA, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, VarPderivCTheory.conjEqPow, VarPderivCTheory.qIdentity_3]
    refine Ideal.mul_mem_left _ _ (VarPderivCTheory.powMemIdeal_4 _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans hdpImpl.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (valuePos_16 x).le

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
