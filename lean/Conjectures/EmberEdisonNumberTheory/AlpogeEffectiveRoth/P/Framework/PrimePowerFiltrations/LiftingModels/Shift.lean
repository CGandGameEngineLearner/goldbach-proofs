module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.Isomorphic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

theorem IsUniformLocal.zModGt_9 {n : ℕ} {L L' : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables L L')) :
    IsUniformLocal fun ω (a : Fin 2 × Fin n) => (digitAt p a.2 ∘ ![L, L'] a.1) ω := by
  have bij : Function.Bijective fun (x : Fin 2 → ZMod (p ^ n)) (a : Fin 2 × Fin n) => digitAt p a.2 (x a.1) :=
    (Equiv.curry _ _ _).symm.bijective.comp (bijectiveGtZMod n).comp_left
  exact h.finTwoArrowEquivFinCasesGt.comp (uniqueApplySymmApply (Equiv.ofBijective _ bij))
theorem ConjMetricSpaceTheory.addIdentity_107 {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : MixedSampleSpace → R) :
    natDegreeNeEval a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [natDegreeNeEval]

namespace LiftingModel
open IsDenseAtTopTheory ConjMetricSpaceTheory
variable [W.IsDense] {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
  {ϱ realInProof_38 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltrationRule W (j + 1)}
include h hG
private theorem Lift.finsuppEqAdd (hq : O.Lift ϱ γ q) (hq' : O.Lift realInProof_38 γ' q') (g : stableGLModPow p j) :
    AtTopMatrixCondition G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (realInProof_38 : ℝ)) (q (evenForm (column g 0)) ⊞₂ q' (evenForm (column g 1))) ∧
    O.embed (q (evenForm (column g 0)) ⊞₂ q' (evenForm (column g 1))) =
      O.embed (ϱ • G.up (j + 1) (evenForm (column g 0)) ⊞₂ realInProof_38 • G.up (j + 1) (evenForm (column g 1))) ⊞₂
        (O.Z.F γ (reduceModP (column g 0)) ⊞₂ O.Z.F γ' (reduceModP (column g 1))) := by
  have mem : ∀ (c : ℝ≥0) i, c • G.up (j + 1) (evenForm (column g i)) ∈ subInProof_15 G g := fun c i => ((finsuppGeSubmoduleZMod h hG g i).smul h hG c).zModIff
  refine ⟨(hq.finsuppSingle_2 h hG g 0).box h hG (hq'.finsuppSingle_2 h hG g 1), ?_⟩
  rw [O.huMatrixEq_2 h hG (hq.finsuppSingle_2 h hG g 0).zModIff (hq'.finsuppSingle_2 h hG g 1).zModIff, hq.submoduleZModEqZMod h hG (zModNeZero g 0),
    hq'.submoduleZModEqZMod h hG (zModNeZero g 1), O.huMatrixEq_2 h hG (mem ϱ 0) (mem realInProof_38 1), O.huMatrixEq, O.huMatrixEq,
    O.finrankIdentityIdentity_7 h hG (O.subgroupZModEvalIff h hG g hq.isBoundedWeight (zModNeZero g 0)) (O.subgroupZModEvalIff h hG g hq'.isBoundedWeight (zModNeZero g 1))]
private theorem Lift.mvPolynomialDvdAeval (hq : O.Lift ϱ γ q) (hq' : O.Lift realInProof_38 γ' q') (hLamBound_3 : ϱ ≤ realInProof_38) (m : ℕ)
    (outPrime : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1)) {L L'} (hL : IsUniformLocal (pairVariables L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have h₀ := submoduleZModFinrankIdentity_4 (1 : stableGLModPow p j)
  obtain ⟨σ, rfl, rfl⟩ := h₀.residualByPowEqDecayLog hL
  rw [← hq.isCenteredEquivariant.eqv σ _ h₀.computableGt, ← hq'.isCenteredEquivariant.eqv σ _ h₀.snd, ← isometrySmulLipschitzWithEq]
  refine (congrArg (· ⊞₂ _) (hq.isCenteredEquivariant.eqv σ _ (h₀.addGt (m • ·)).computableGt).symm).trans
    ((isometrySmulLipschitzWithEq _ _ _).symm.trans (congrArg (σ • ·) ?_))
  have grpOver : reduceModP (basisVec 0 + (m : ZMod (p ^ (j + 1))) • basisVec 1 : VectorModPow p j) =
      Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1 := by
    rw [zModIdentity_4, zModIdentity_11, zModEqFinsupp, zModEqFinsupp, zModIdentity_8, map_natCast]
  obtain ⟨g, g₀, g₁⟩ := finrankIdentityIdentity_5 (a := basisVec 0 + (m : ZMod (p ^ (j + 1))) • basisVec 1) (b := (basisVec 1 : VectorModPow p j))
    (by rw [grpOver, zModEqFinsupp]; exact linearIndependentZMod_6 _)
  have hSubmoduleZModIdentity_21 : evenForm (column g 0) = fun ω => evenForm (column 1 0) ω + m • evenForm (column 1 1) ω := by
    simp only [g₀, evenForm, formEqSym, mulEqMvPolynomial, nsmul_eq_mul]
    rfl
  have hSubmoduleZModIdentity_23 : evenForm (column g 1) = evenForm (column 1 1) := congrArg evenForm g₁
  have flat : ∀ {x : PrimePowerFiltrationRule W (j + 1)}, Eqv x → Le x x →
      ϱ • x (evenForm (column g 0)) ⊞₂ realInProof_38 • x (evenForm (column g 1)) = ϱ • x (evenForm (column 1 0)) ⊞₂ realInProof_38 • x (evenForm (column 1 1)) := fun hx le => by
    rw [hSubmoduleZModIdentity_21, hSubmoduleZModIdentity_23]
    exact (le.smulLeS hLamBound_3).valuationLeSize (hx.smul ϱ) (hx.smul realInProof_38) m h₀
  obtain ⟨finsuppSingle_2, grImpl⟩ := hq.finsuppEqAdd h hG hq' g
  obtain ⟨hHq_12, hHq_11⟩ := hq.finsuppEqAdd h hG hq' 1
  have up := hG.matrixGtIndicatorBase h j.le_succ
  rw [flat up.1.eqv up.2.1, g₀, g₁, grpOver, zModEqFinsupp, outPrime, ← zModEqFinsupp (j := j), ← zModEqFinsupp (j := j), ← g₀] at grImpl
  rw [← hSubmoduleZModIdentity_21]
  rw [g₁] at finsuppSingle_2
  exact O.uIdentity_3 h hG (finsuppSingle_2.congr h hG (by rw [finsuppEqSubmoduleZMod, finsuppEqSubmoduleZMod, flat eqvSubmodule submoduleInProof_68])).zModIff hHq_12.zModIff
    (grImpl.trans hHq_11.symm)
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift realInProof_38 γ' q') (hLamBound_3 : ϱ ≤ realInProof_38)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun _ _ hE => by
  simpa using hq.mvPolynomialDvdAeval h hG hq' hLamBound_3 1 (by simpa using O.Z.finsuppIdentity_11 hq.isBoundedWeight hq'.isBoundedWeight hγ) hE
theorem liftGtAdd (O : LiftingModel D η l G) (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.liftInProof_2 h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (hLamBound_3 : ϱ ≤ realInProof_38) {L L'} (hL : IsUniformLocal (pairVariables L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ realInProof_38 • G.up (j + 1) L' = q L ⊞₂ realInProof_38 • G.up (j + 1) L' := by
  simpa using hq.mvPolynomialDvdAeval h hG (O.liftGtAdd h hG realInProof_38) hLamBound_3 p (by simp) hL
private theorem Lift.addIdentity_849 (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : IsUniformLocal (pairVariables E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (hs : digitAt p 0 (g 0 1) = 0) :
    q (natDegreeNeEval (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (natDegreeNeEval (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  have hy := O.liftGtAdd h hG ϱ
  have le : Le (fun E => ϱ • G.up (j + 1) E) q := hy.mono h hG hq le_rfl fun _ _ => zero_le
  have smul : ∀ (c : ZMod (p ^ (j + 1))) a, natDegreeNeEval (c • a) ![E₁, E₂] = fun ω => c * natDegreeNeEval a ![E₁, E₂] ω := fun c a => by
    simp [addIdentity_107, mul_add, mul_assoc]
  have add : ∀ a b, natDegreeNeEval (a + b) ![E₁, E₂] = fun ω => natDegreeNeEval a ![E₁, E₂] ω + natDegreeNeEval b ![E₁, E₂] ω := fun a b => by
    funext ω
    simp only [addIdentity_107, Pi.add_apply]
    ring
  refine (zModIsUnit {0} (fun g => IsUniformLocal (pairVariables (natDegreeNeEval (g 0) ![E₁, E₂]) (natDegreeNeEval (g 1) ![E₁, E₂])) ∧
    q (natDegreeNeEval (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (natDegreeNeEval (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂)
    ?_ ?_ ?_ ?_ g hg (by simpa [Fin.forall_fin_two] using hs)).2
  · simpa [addIdentity_107] using hE
  · simp only [Fin.forall_fin_two, Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one,
      Matrix.updateRow_ne one_ne_zero, smul]
    refine fun g => ⟨fun β ⟨u, e⟩ => ⟨u.mvPolynomialDvdAeval fun _ => β.mulLeft, ?_⟩,
      fun β ⟨u, e⟩ => ⟨(u.swap.mvPolynomialDvdAeval fun _ => β.mulLeft).swap, ?_⟩⟩
    · rw [hq.mvPolynomialIdentity h hG β u.computableGt, e]
    · rw [← e]
      exact congrArg _ (hy.mvPolynomialIdentity h hG β u.snd)
  · rintro g l l' ne mem ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ : l = 1 ∧ l' = 0 := by revert l l'; decide
    rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add]
    refine ⟨(u.swap.addGt id).swap, ?_⟩
    rw [← e, boxMidIdentityEq, boxMidIdentityEq (q _)]
    exact le _ _ u.swap
  · rintro g l l' ne ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : l = 0 ∧ l' = 1 ∨ l = 1 ∧ l' = 0 := by revert l l'; decide
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne one_ne_zero, add, smul]
      exact ⟨u.addGt (p * ·), (hq.shift h hG le_rfl u).trans e⟩
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add, smul]
      refine ⟨(u.swap.addGt (p * ·)).swap, ?_⟩
      rw [← e, boxMidIdentityEq, boxMidIdentityEq (q _)]
      simpa using le.valuationLeSize hy.isCenteredEquivariant.eqv hq.isCenteredEquivariant.eqv p u.swap
theorem Lift.onePointInfty_4 (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : IsUniformLocal (pairVariables E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => digitAt p 0 (g 0 0) = 0
      | (s : ZMod p) => digitAt p 0 (g 0 1) = s * digitAt p 0 (g 0 0)) :
    q (natDegreeNeEval (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (natDegreeNeEval (g 1) ![E₁, E₂]) =
      lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  suffices key : ∃ g' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))), IsUnit g'.det ∧ digitAt p 0 (g' 0 1) = 0 ∧
      ∀ i, natDegreeNeEval (g i) ![E₁, E₂] = natDegreeNeEval (g' i) ![onePointZMod E₁ E₂ s, onePointZMod_2 E₁ E₂ s] by
    obtain ⟨g', unit, line, e⟩ := key
    rw [e, e]
    exact hq.addIdentity_849 h hG (zModInfty hE s).1 g' ((Matrix.isUnit_iff_isUnit_det _).2 unit) line
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at hg
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨Matrix.of fun i => ![g i 1, g i 0], ?_, hs, fun i => ?_⟩
    · convert hg.neg using 1
      simp [Matrix.det_fin_two]
    · simp [addIdentity_107, onePointZMod, onePointZMod_2, add_comm]
  | coe s =>
    refine ⟨Matrix.of fun i => ![g i 0, g i 1 - s.val * g i 0], ?_, ?_, fun i => ?_⟩
    · convert hg using 1
      simp [Matrix.det_fin_two]
      ring
    · change digitAt p 0 (g 0 1 - (s.val : ZMod (p ^ (j + 1))) * g 0 0) = 0
      simp only [zModIdentity_8] at hs ⊢
      rw [map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, hs, sub_self]
    · funext ω
      simp [addIdentity_107, onePointZMod, onePointZMod_2]
      ring
set_option linter.unusedSectionVars false in
theorem Lift.spanGtIndicatorIdentity (hq : O.Lift ϱ γ q) (hq' : O.Lift realInProof_38 γ' q') {L L'} (hL : IsUniformLocal (pairVariables L L')) :
    IntegrableDoubleFactorialCondition (q L) ∧ IntegrableDoubleFactorialCondition (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.seven_le; omega
  refine ⟨(IsAsymptotic.zMod_3 hL.computableGt hp (exactsConst hq.isBoundedWeight) (hq.isAsymptotic_digitFiltration L hL.computableGt)).2, ?_⟩
  have one : ∀ α, natDegreeNeEval ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] = ![L, L'] α := by
    simp [Fin.forall_fin_two, addIdentity_107]
  have digit : ∀ α i, submoduleZMod_14 i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      digitAt p i ∘ ![L, L'] α := by
    simp [Fin.forall_fin_two, submoduleZMod_14, natDegreeNeEval, zModIdentity_8, funext_iff]
  set c : Fin 2 → ℕ → ℝ → ℝ≥0 := ![liftDigitWeight η l j ϱ γ, liftDigitWeight η l j realInProof_38 γ']
  have coneAckMembershipNe : ∀ α i, IsBoundedWeight p (c α i) := Fin.forall_fin_two.2 ⟨exactsConst hq.isBoundedWeight, exactsConst hq'.isBoundedWeight⟩
  have isOpenMemTarget := chartImpl (D := D) hL.finTwoArrowEquivFinCasesGt 1 isUnit_one c coneAckMembershipNe ![q L, q' L']
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.isCenteredEquivariant.eqv.aevalEqU hL.computableGt, hq'.isCenteredEquivariant.eqv.aevalEqU hL.snd⟩)
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.isAsymptotic_digitFiltration L hL.computableGt, hq'.isAsymptotic_digitFiltration L' hL.snd⟩) hp
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat hL.zModGt_9
  have tail := D.spanGtIndicatorIdentity hp hL.zModGt_9 (fun a => c a.1 a.2) fun a => coneAckMembershipNe a.1 a.2
  rw [flat.spanIdentity_15 fun a => mem _ a (coneAckMembershipNe _ _)] at tail
  rw [spanIdentity_34 zero_ne_one (u := ![q L, q' L']) (by decide) (by simp)] at isOpenMemTarget
  simp only [digit, fun α => flat.spanIdentity_38 (w := fun i => D.weightedFiltration (c α i) (digitAt p i ∘ ![L, L'] α))
    fun i hi => mem _ (α, ⟨i, hi⟩) (coneAckMembershipNe α i)] at isOpenMemTarget
  obtain ⟨law, norm, -⟩ := isOpenMemTarget.castGtNeSec
  change IntegrableDoubleFactorialCondition (![q L, q' L'] 0 ⊞₂ ![q L, q' L'] 1)
  rw [IntegrableDoubleFactorialCondition, law, norm]
  exact tail
end LiftingModel

end ArithmeticProofFramework.ResidueGeometry
