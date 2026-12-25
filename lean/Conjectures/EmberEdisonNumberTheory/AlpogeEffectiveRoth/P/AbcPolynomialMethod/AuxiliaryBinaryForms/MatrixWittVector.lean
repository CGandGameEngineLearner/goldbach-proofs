import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.WittVectorMemMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.XNeZeroWeightTheory

namespace Arithmetic.ChartVanishingPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem addIdentity_689 {P : idealMvPowerSeries K (depInProof 2 (m + 1))} {N : ℕ}
    (hPN : P ∈ submoduleDep_2 p _ K 1 N) {a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))} (ha : a ∈ P.support) :
    (N : ℝ) = asIdealEqP p (valuationLtOne_2 {0}) a + asIdealEqP p (valuationLtOne_2 {1}) a := by
  rw [← depIffSupport_2.1 hPN a ha]
  simp [depIdentity, valuationLtOne_2, Fin.sum_univ_two]

private theorem matrixEqP_2 (P : idealMvPowerSeries K (depInProof 2 (m + 1))) :
    arithmeticActionAevalIdentity p K m (matrixInProof_227 (WittVector p K) 0) P = P := by
  rw [arithmeticActionAevalIdentity, show matrixInProof_227 (WittVector p K) 0 = 1 from rfl, WittVectorDegrees.arithmeticActionEqEval, depEqQ]

private theorem matrixEqRename_3 (P : idealMvPowerSeries K (depInProof 2 (m + 1))) :
    arithmeticActionAevalIdentity p K m (matrixInProof_227 (WittVector p K) 1) P =
      rename (SigDepTheory.elimInrDep_2 (dep := depInProof 2 (m + 1)) Fin.rev fun _ => rfl) P := by
  have huni : aevalIdentity p (depInProof 2 (m + 1)) K =
      ![aevalIdentity p (depInProof 2 (m + 1)) K 0, aevalIdentity p (depInProof 2 (m + 1)) K 1] := by
    funext l; fin_cases l <;> rfl
  have hact : WittVectorDegrees.arithmeticActionImpl (matrixInProof_227 (WittVector p K) 1) (aevalIdentity p (depInProof 2 (m + 1)) K) =
      fun k => aevalIdentity p (depInProof 2 (m + 1)) K (Fin.rev k) := by
    rw [huni, arithmeticActionEqSub]
    funext k; fin_cases k <;> rfl
  rw [arithmeticActionAevalIdentity, hact, SigDepTheory.aevalIdentityEqRename]

private theorem injectiveDepLe_2 {P : idealMvPowerSeries K (depInProof 2 (m + 1))} {γ : ℝ}
    (hP : arithmeticActionAevalIdentity p K m (matrixInProof_227 (WittVector p K) 1) P ∈ submoduleDep_3 p _ K (valuationLtOne_2 {0}) γ)
    {a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))} (ha : a ∈ P.support) : γ ≤ asIdealEqP p (valuationLtOne_2 {1}) a := by
  have hinj :
      Function.Injective (SigDepTheory.elimInrDep_2 (dep := depInProof 2 (m + 1)) Fin.rev fun _ => rfl) := by
    intro v w hvw
    have h1 := congrArg (fun x : elimInr (depInProof 2 (m + 1)) => x.1) hvw
    simp only [SigDepTheory.elimInrDep_2, Prod.mk.injEq] at h1
    exact Subtype.ext (Prod.ext (Fin.rev_injective h1.1) h1.2)
  rw [matrixEqRename_3] at hP
  have hmem := depIffSupport_3.1 hP _
    (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
  rw [SigDepTheory.finsuppIdentity_5] at hmem
  have hω : (fun k => valuationLtOne_2 {(0 : Fin 2)} (Fin.rev k)) = valuationLtOne_2 {1} := by
    funext k; fin_cases k <;> simp [valuationLtOne_2]
  rwa [hω] at hmem

private theorem arithmeticActionIdentity_102 (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e : ℕ)
    (Q : idealMvPowerSeries K (depInProof 2 (m + 1))) :
    ev K _ (supportMatrix p K m e) (arithmeticActionAevalIdentity p K m B' Q) = ev K _ (WittVectorDegrees.arithmeticActionImpl B' (supportMatrix p K m e)) Q := by
  rw [arithmeticActionAevalIdentity, subfieldIdentity (ev K _ (supportMatrix p K m e))]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) Q
  rw [Pt.map, WittVectorDegrees.wittVectorEqArithmeticAction]
  exact WittVectorDegrees.wittVectorIdentity_7 B' (fun i => wittVectorIdentity_2 (supportMatrix p K m e) i) l

private theorem sigEqArithmeticAction_2 (v : Fin 3) (e : ℕ) :
    sigInProof p K m v e = WittVectorDegrees.arithmeticActionImpl (matrixInProof_227 (WittVector p K) v) (supportMatrix p K m e) := by
  have hidImpl : ∀ {ι : Type} (z : Pt p ι (idealMvPowerSeries K (depInProof 3 (m + 1)))), Pt.map (RingHom.id _) z = z :=
    fun z => by funext l; simp [Pt.map, WittVector.map_id]
  have h := sigEqArithmeticAction (p := p) (K := K) (m := m) (RingHom.id _) v e
  rwa [hidImpl, hidImpl] at h

private theorem gLeAdd {σ : Type} {R : MvPolynomial σ K} {u : σ} {g k : ℕ}
    (hdvd : X u ^ g ∣ X u ^ k * R) {b : σ →₀ ℕ} (hb : b ∈ R.support) : g ≤ k + b u := by
  obtain ⟨S, hS⟩ := hdvd
  have hc : (X u ^ k * R).coeff (Finsupp.single u k + b) = R.coeff b := by
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left,
      one_mul]
  rw [hS, X_pow_eq_monomial, coeff_monomial_mul'] at hc
  split_ifs at hc with hle
  · simpa using Finsupp.single_le_iff.1 hle
  · exact absurd hc.symm (mem_support_iff.1 hb)

theorem matrixWittVector_7 : LogConditionCondition_8 := by
  intro hex hloc hderImpl p _ K _ _ m D i N T hT hm hi hAddLeFoldl
  obtain ⟨P, hP0, hPN, hPv⟩ :=
    hex p K m 3 D i N T (matrixInProof_227 (WittVector p K)) (by norm_num) hT hm hi hAddLeFoldl
  refine ⟨P, hP0, hPN, Fin.forall_fin_two.2 ⟨depIffSupport.2 fun a ha => ?_, depIffSupport.2 fun a ha => ?_⟩,
    fun v e hpe => ?_⟩
  · linarith [addIdentity_689 hPN ha, injectiveDepLe_2 (hPv 1).1 ha]
  · linarith [addIdentity_689 hPN ha,
      depIffSupport_3.1 (hPv 0).1 a (by rwa [matrixEqP_2])]
  ·
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.2 fun h => hpe (h ▸ dvd_zero p)
    have supportMatrix_5 := hloc p K m e _ _ hpe ((hPv v).2 e he)
    rw [arithmeticActionIdentity_102] at supportMatrix_5
    refine submoduleIffSig.2 fun I b hb => ?_
    have hd := hderImpl p K m (fieldIdentity (WittVector p K) v) (matrixInProof_227 (WittVector p K) v) e _ P I
      (matrixEqOne_39 _ v) supportMatrix_5
    rw [sigEqArithmeticAction_2] at hb
    have hle := (Nat.cast_le (α := ℝ)).2 (gLeAdd hd hb)
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    have hdegImpl : asIdealEqP p 1 I = ((mapDomainEqDegree p I 0 : ℝ) + mapDomainEqDegree p I 1) / (p : ℝ) ^ m := by
      rw [sumIdentity_14, ← addIdentity_237, Nat.cast_add]
    rw [Set.mem_ofPred_eq]
    show ((e : ℝ) - 1) * D - (e + m + 1) * asIdealEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq, sub_mul, hdegImpl, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast [Nat.cast_sub he] at hle
    nlinarith

end Arithmetic.ChartVanishingPolynomial
