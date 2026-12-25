import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ExplicitBoundsCondition

noncomputable section

namespace ExplicitBounds.DepSmallCondition
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

variable {T : Arithmetic.FinDecDepRulesData} {s : UltrafilterTendstoAtTopRepData} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem _root_.ArithmeticProofFramework.PrimePowerModules.submoduleInProof_6.ForAllDataInProof.linearMapGt {v : Option T.V} {x : submoduleInProof_6 (DepCarrier T)}
    (hx : x.ForAllDataInProof (fun a => DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.depCarrier T v a)) :
    x.ForAllDataInProof (DepCarrier.NatAbsMinCondition T m) :=
  hx.mono fun _ h => h.1

theorem NumberFieldOrderReductionCondition.mulLeSlope (L : NumberFieldOrderReductionCondition T s m dp w ε) (v : Option T.V)
    (x : submoduleInProof_6 (DepCarrier T))
    (hx : x.ForAllDataInProof (fun a => DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.depCarrier T v a))
    (hw : subalgebraMvPolynomial_2 x ≤ w) :
    -((3 * (subalgebraMvPolynomial_2 x : ℝ) - 2) * ε) ≤ L.slope v (x.eval L.value) := by
  induction x with
  | atom a =>
    have := L.hSlopeBound v a hx.1 hx.2
    simp only [subalgebraMvPolynomial_2, submoduleInProof_6.eval, Nat.cast_one]
    linarith
  | sup x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y ≤ w := hw
    have := L.maxLeAdd v (x ⊓ y) ⟨hx.linearMapGt, hy.linearMapGt⟩ hw'
    have := L.submoduleDepCarrier_2 v x y
    have := L.hCarrierNonneg x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [subalgebraMvPolynomial_2, submoduleInProof_6.eval, submoduleInProof_6.evalIdentity_20] at *
    push_cast
    linarith
  | inf x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y ≤ w := hw
    have := L.maxLeAdd v (x ⊔ y) ⟨hx.linearMapGt, hy.linearMapGt⟩ hw'
    have := L.submoduleDepCarrier_2 v x y
    have := L.hCarrierNonneg x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [subalgebraMvPolynomial_2, submoduleInProof_6.eval, submoduleInProof_6.evalIdentity_23] at *
    push_cast
    linarith

theorem NumberFieldOrderReductionCondition.evalLeMul_3 (L : NumberFieldOrderReductionCondition T s m dp w ε) (hε : 0 ≤ ε) (v : Option T.V)
    (x x' : submoduleInProof_6 (DepCarrier T))
    (hx : x.ForAllDataInProof (fun a => DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.depCarrier T v a))
    (hx' : x'.ForAllDataInProof (fun a => DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.depCarrier T v a))
    (hw : subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ w) :
    L.carrierInProof_8 (x.eval L.value) (x'.eval L.value) ≤ 3 * w * ε := by
  have hsup := L.maxLeAdd v (x ⊔ x') ⟨hx.linearMapGt, hx'.linearMapGt⟩ hw
  have hinf := L.maxLeAdd v (x ⊓ x') ⟨hx.linearMapGt, hx'.linearMapGt⟩ hw
  have := L.submoduleDepCarrier_2 v x x'
  have := L.mulLeSlope v x hx (by omega)
  have := L.mulLeSlope v x' hx' (by omega)
  have : ((subalgebraMvPolynomial_2 x : ℝ) + subalgebraMvPolynomial_2 x') * ε ≤ w * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  simp only [submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20] at hsup hinf
  nlinarith

end ExplicitBounds.DepSmallCondition
