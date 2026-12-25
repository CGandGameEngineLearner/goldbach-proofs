module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.Matrix
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubringGenEvalCanDataPair
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ExistsAtTop
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.ElimInrSubmodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open WittCellGeometry

private theorem mulVecLinInProof_3 {α β : Type} {q : β → Prop} {f : α → β} {x : submoduleInProof_6 α} (h : x.ForAllDataInProof fun a => q (f a)) :
    (x.map f).ForAllDataInProof q := submoduleInProof_6.ForAllDataInProof.accCard (q := fun a => q (f a)) (q' := q) (g := fun a => .atom (f a)) (fun _ ha => ha) h

private theorem mulPosIffOfPosLeft {V V' : Type} (f : V → V') {a : IhCases V} (h : a.SubringLamCondition) : (a.map f).SubringLamCondition := by
  cases a <;> exact h

private theorem largeImpl {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {σ : ℝ}
  {E : matrixInProof_2 n → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)} (d : CardSubMembershipCondition ζ (σ ^ 2) (fIff (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) (elimInrSubmodule E)) {P : IdealIndRenameBindData}

private theorem equivFinIdentity (ok : P.SubringLamCondition (fIff (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) (σ ^ 2)) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.aMemIntermediateField P D), Nonempty (PrimeDepDepData p (dep := PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.existsAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopInProof_4 d.aMemIntermediateField ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.factorialBound)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) m.a.rep (fun I β => m.aevalEqRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩

variable (ok : P.SubringLamCondition (fIff (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) (σ ^ 2)) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.aMemIntermediateField P D}
  (h : PrimeDepDepData p (dep := PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) m.a.T D P.N)
abbrev WittCellGeometry.mulPosIffOfPosLeft_2 : SubringGenEvalCanData (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) := ⟨p, W.M, σ ^ 2, d.aMemIntermediateField, P, ok, D, m, hCutEqMin, h⟩

private theorem evalEqZero (hn : 0 < n) {s : UltrafilterTendstoAtTopRepData} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
    (a : IhCases (Pt (ZMod (p ^ n)))) (ha : a.SubringLamCondition) :
    (mulPosIffOfPosLeft_2 d ok hCutEqMin h).Pair ((s.S n a).eval (prodGt_2 ζ E σ)) (submoduleSubfield_11 p (ResidueGeometry.PrimeFieldClosure p) n P.N a) := by
  cases a with
  | t z T θ => exact .inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, memFilterMemUniv hn ha.1, depIdentity_7 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    obtain ⟨β, rfl⟩ := subLeRexp hn l
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨β, hl⟩, valAlgebraMap d hA hN hΔ ω γ, rfl⟩
end Prime

theorem sumMemMap : SubmoduleForAllDataCondition_2 matrixInProof_219 primeSubmodule_2 := by
  intro n V 𝒲 η hn hok hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := forAllDataGtPair (WittCoordinatePolynomials.depInProof_17 n)
  set k : ℝ := (𝒲.map fun q => ((subalgebraMvPolynomial_2 q.1 : ℝ) + subalgebraMvPolynomial_2 q.2)).sum with hk
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((subalgebraMvPolynomial_2 q.1 : ℝ) + subalgebraMvPolynomial_2 q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hAddLeB : ∀ q ∈ 𝒲, ((subalgebraMvPolynomial_2 q.1 : ℝ) + subalgebraMvPolynomial_2 q.2) ≤ k := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ k := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (WittCoordinatePolynomials.elimInr (WittCoordinatePolynomials.depInProof_17 n)) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1))) with hε
  have εpos : 0 < ε := by positivity
  have comapAlgebraMap_12 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hMulEqBy_88 : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hvImpl, par⟩ := volumeIdentity (fIff (WittCoordinatePolynomials.depInProof_17 n)) εpos comapAlgebraMap_12
  obtain ⟨σ₁, hPowIdentity_12⟩ := largeImpl (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex valuationIdentity_2 hσ hp val primesInProof_25
  obtain ⟨P, InrGtCondition, EmptyCarrier, subringInProof_36, hEmptyCarrierSubring, ok, integralIdentity⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hPowIdentity_12 σ ((le_max_right _ _).trans hσ)
  have hMulIdentity_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringInProof_36, hMulIdentity_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  obtain ⟨fromBlocksIdentity⟩ := ValuationSubringMvPolynomial.blocks ex (fIff (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) (elimInrSubmodule E) (fIffLtN hn) (elimInrFIffGt valuationIdentity_2)
  let d : CardSubMembershipCondition ζ (σ ^ 2) (fIff (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) (elimInrSubmodule E) := ⟨ex, fIffLtN hn, elimInrFIffGt valuationIdentity_2, fromBlocksIdentity⟩
  obtain ⟨D, m, ⟨h⟩⟩ := equivFinIdentity d ok hCutEqMin hp2
  let S := mulPosIffOfPosLeft_2 d ok hCutEqMin h
  have analyticAtInProof : primesInProof_25 = S.X.analyticAtInProof S.P := congrArg₂ RealValuedLattice.rel (depInProof_25 d InrGtCondition) (depInProof_24 d InrGtCondition EmptyCarrier hMulIdentity_53)
  have pair := evalEqZero d ok hCutEqMin h hn (s := ⟨A, ε, hA, εpos⟩) InrGtCondition EmptyCarrier hMulIdentity_53
  refine ⟨?_, fun q hq => ?_⟩
  · have isOpenMemTarget := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (coeffCondition (PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) P.N) := hvImpl.le.trans integralIdentity
    rw [analyticAtInProof]
    change -(10 * b * P.ε * (P.r * volume.real (coeffCondition _ P.N))) ≤ S.X.analyticAtInProof S.P - P.r * volume.real (coeffCondition _ P.N) at isOpenMemTarget
    nlinarith
  · have key := H S (hEmptyCarrierSubring.le.trans (min_le_left _ _)) _ (fun a => (UltrafilterTendstoAtTopRepData.S ⟨A, ε, hA, εpos⟩ n a).eval (prodGt_2 ζ E σ))
      (submoduleSubfield_11 p (ResidueGeometry.PrimeFieldClosure p) n P.N) (q.1.map (IhCases.map y)) (q.2.map (IhCases.map y))
      (mulVecLinInProof_3 ((hok q hq).1.mono fun a ha => pair _ (mulPosIffOfPosLeft y ha)))
      (mulVecLinInProof_3 ((hok q hq).2.mono fun a ha => pair _ (mulPosIffOfPosLeft y ha)))
    have hPosIdentity_4 : UltrafilterTendstoAtTopRepData.N ⟨A, ε, hA, εpos⟩ * σ = P.N := EmptyCarrier.symm
    simp only [val, submoduleInProof_6.evalIdentity_8]
    rw [hPosIdentity_4, analyticAtInProof]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    rw [atomSupEq, atomSupEq]
    change C * _ * P.ε ≤ η
    rw [hEmptyCarrierSubring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAddLeB q hq) hC) εpos.le).trans hMulEqBy_88

end ArithmeticProofFramework.PrimePowerModules
