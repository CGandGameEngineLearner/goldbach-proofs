module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.SeqBasic
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LabDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime]

section WeightedProjectiveModel
theorem linearIndependentZMod_7 {d d' : FpSpace p} {φ : FpDual p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := LinearIndependent.pair_iff.2 fun s t e => by
  have ht : t = 0 := by simpa [h, h'] using congrArg φ e
  exact ⟨by simpa [ht, hd] using e, ht⟩
theorem finsuppLapply_2 (a : ℕ) : IsNonzeroFinitelySupported p (Finsupp.lapply a) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single a 1),
    (eventually_ne_atTop a).mono fun n hn => by simp [e, hn.symm]⟩

variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
  {d d' : FpSpace p} {φ φ' : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hφ' : IsNonzeroFinitelySupported p φ')
include hγ hγ' hφ hφ'
theorem zMod_8 (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.SuccCondition k)
    (hk' : B.SuccCondition k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by simp [e])
  have o₁ := B.topInProof hγ hφ h₁
  have o₂ := B.topInProof hγ' hφ' h₂
  have p₁ : ∀ k, B.SuccCondition k → RadialMetricAction.IdealIndRenameBindData (B.F γ d) (B.H γ φ) k := fun k hk =>
    (o₁.sEqStep k).1 ((hk.coneAckMembershipNe hγ).2.2 d φ hφ h₁)
  have p₂ : ∀ k, B.SuccCondition k → RadialMetricAction.IdealIndRenameBindData (B.F γ' d') (B.H γ' φ') k := fun k hk =>
    (o₂.sEqStep k).1 ((hk.coneAckMembershipNe hγ').2.2 d' φ' hφ' h₂)
  have p₃ : RadialMetricAction.IdealIndRenameBindData (B.F γ' d') (B.H γ' φ') (B.F γ d) := by
    rw [RadialMetricAction.IdealIndRenameBindData, B.matrixEqZero_7 hγ hγ' (linearIndependentZMod_7 hd h₃ h₂), B.matrixEqZero_13 hγ hγ' hφ' hd h₃, add_zero]
  rw [← RadialMetricAction.IdealIndRenameBindData.elimInProof o₂ (RadialMetricAction.IdealIndRenameBindData.box o₂ (p₂ k hk) p₃) (p₂ k' hk'), boxMidIdentityEq _ k',
    ← RadialMetricAction.IdealIndRenameBindData.elimInProof o₁ (p₁ k' hk') (p₁ k hk), boxMidIdentityEq k' k,
    RadialMetricAction.IdealIndRenameBindData.elimInProof o₂ (p₂ _ (B.succCondition.cone.box _ hk _ hk')) p₃]
theorem integralLeMatrix (hδ : IsBoundedWeight p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0) (h₃ : φ' d = 0)
    (h₄ : φ' d' = 1) : ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ conePairing (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have hd' : d' ≠ 0 := fun e => by simp [e] at h₄
  have hs : d + d' ≠ 0 := fun e => by simpa [h₁, h₂] using congrArg φ e
  have li := linearIndependentZMod_7 hd h₃ (h₄.trans_ne one_ne_zero)
  have carrierInProof_22 := linearIndependentZMod_7 (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : IsNonzeroFinitelySupported p (φ' - φ) := ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d',
    (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩
  obtain ⟨𝒦, flat, mem, -⟩ := B.flatIdentity ![d', d + d'] ![φ' - φ, φ] (Fin.forall_fin_two.2 ⟨hψ, hφ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  have hCone := hγ.intermediateFieldGt hδ.1
  have hCone_16 := hγ'.intermediateFieldGt hδ.1
  have split : B.F γ d' ⊞₂ B.F γ' (d + d') =
      (B.F δ d ⊞₂ B.F δ d') ⊞₂ (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d')) := by
    rw [← B.addIdentity_9 hδ li, boxMidIdentityEq _ (B.F δ d')]
    conv_lhs => rw [← add_tsub_cancel_of_le le, ← add_tsub_cancel_of_le le', B.addIdentity_13 hδ hCone hd', B.addIdentity_13 hδ hCone_16 hs]
    exact elimBoxEq_2 flat (mem _ 0 hδ).1 (mem _ 0 hCone).1 (mem _ 1 hδ).1 (mem _ 1 hCone_16).1
  have i₁ := matrixBound (B.F δ d) (B.F δ d ⊞₂ B.F δ d') (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d'))
  have i₂ := matrixBound (B.F δ d) (B.F δ d) (B.F δ d')
  have i₃ := matrixBound (B.F δ d) (B.F (γ - δ) d') (B.F (γ' - δ) (d + d'))
  rw [B.matrixEqIntegral hδ hδ hd, B.matrixEqZero_7 hδ hδ li] at i₂
  rw [B.matrixEqZero_7 hδ hCone li, B.matrixEqZero_7 hδ hCone_16 carrierInProof_22] at i₃
  rw [split]
  linarith
end WeightedProjectiveModel

variable {W : ResidueGaussianGeometry p} {j : ℕ}
theorem zModEqFinsupp (m : ℕ) : reduceModP (basisVec m : VectorModPow p j) = Finsupp.single m 1 := by
  rw [reduceModP, Finsupp.mapRange_single, zModEqOne_6]
theorem zModIdentity_4 (a b : VectorModPow p j) : reduceModP (a + b) = reduceModP a + reduceModP b := Finsupp.mapRange_add zModIdentity_5 a b
theorem zModNeZero_2 (m : ℕ) : reduceModP (basisVec m : VectorModPow p j) ≠ 0 := by simp [zModEqFinsupp]
theorem submoduleZModGt_5 : SubmoduleSubmoduleIndepCondition fun m => evenForm (basisVec m : VectorModPow p j) := fun _ _ _ i => submoduleZModGt 1 i
theorem finrankIdentityIdentity_13 {m : ℕ} (hm : m ≠ 0) : ∃ g : stableGLModPow p j, column g 0 = basisVec 0 + basisVec m ∧ column g m = basisVec m := by
  obtain ⟨g, hg⟩ := derivationIdentity (p := p) (n := j) ![basisVec m, basisVec 0 + basisVec m] (by
    convert linearIndependentZMod_7 (p := p) (d := Finsupp.single m (1 : ZMod p))
      (d' := Finsupp.single 0 (1 : ZMod p) + Finsupp.single m (1 : ZMod p)) (φ := Finsupp.lapply 0)
      (by simp) (by simp [hm.symm]) (by simp [hm.symm]) using 1
    funext i
    fin_cases i <;> simp [zModIdentity_4, zModEqFinsupp]) ⟨![m, 0], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hm, hm.symm]⟩
  exact ⟨g, hg 1, hg 0⟩
theorem finsuppEqSubmoduleZMod (g : stableGLModPow p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • entropyFiltration W (evenForm (column g a)) ⊞₂ t • entropyFiltration W (evenForm (column g b)) := by
  have level : ∀ (n n' : W.M.F) (c : ℝ≥0), subMembership n n' c = c • n := fun n n' c => by
    simp [subMembership, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg)]
  have supp : (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)).support = {a, b} := by
    ext i
    by_cases h : i = a <;> by_cases h' : i = b <;> simp_all [Finsupp.single_apply, eq_comm]
  rw [AddSubmonoidIsFormCondition, supp, spanIdentity_14 hab, (submoduleZModFinrankIdentity_2 g a).top, (submoduleZModFinrankIdentity_2 g b).top]
  simp [hab, hab.symm, level]

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j} {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l)
  (hG : IsGoodRule D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : PrimePowerFiltrationRule W (j + 1)} (hx : O.Lift ϱ β x) {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem zModGt_34 (c : ℝ≥0) : Eqv fun E : MixedSampleSpace → ZMod (p ^ (j + 1)) => c • entropyFiltration W E := fun g E hE => by
  rw [smul_comm, locIdentity g hE.1]
include h hG
theorem finsuppGeSubmoduleZMod_2 (g : stableGLModPow p j) (i : ℕ) (c : ℝ≥0) : AtTopMatrixCondition G g (Finsupp.single i c) (c • entropyFiltration W (evenForm (column g i))) :=
  finsuppSingle_4 h hG g i (zModGt_34 c) (submoduleInProof_68.smul c) fun L hL => by
    rw [matrixIdentity_4, (hG.matrixGtIndicatorBase h j.le_succ).2.2.2.2.1 L hL]
include hx hm
theorem finsuppSingle_13 (hc : c ≠ 0) (le : c ≤ ϱ) :
    AtTopMatrixCondition G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ)) (submoduleEqv c x (evenForm (basisVec 0)) (evenForm (basisVec m))) := by
  obtain ⟨g, g₀, g₁⟩ := finrankIdentityIdentity_13 (p := p) (j := j) hm
  have hLamBound_3 : ϱ ≠ 0 := (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
  have := AtTopMatrixCondition.box h hG (hx.finsuppSingle_2 h hG g m) (finsuppGeSubmoduleZMod_2 h hG g 0 c)
  rw [g₀, g₁, evenForm, evenForm, formEqSym] at this
  refine AtTopMatrixCondition.congr h hG this ?_
  rw [finsuppEqSubmoduleZMod g hm hLamBound_3 hc, finsuppEqSubmoduleZMod 1 hm hLamBound_3 hc, g₀, g₁, evenForm, evenForm, formEqSym, boxMidIdentityEq, boxMidIdentityEq (ϱ • _)]
  exact Le.existsAddOfLeAddIdentityGt (zModGt_34 c) (submoduleInProof_68.smul c) le _ _ (submoduleZModGt_5.evalEqZero hm.symm)

theorem submoduleZModEqFinsupp (le : c ≤ ϱ) : O.embed (submoduleEqv c x (evenForm (basisVec 0)) (evenForm (basisVec m))) =
    ((ϱ • O.G' (basisVec m) ⊞₂ c • O.G' (basisVec 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.embed (c • offWindowHighDigits D η l j (evenForm (basisVec 0 + basisVec m))) := by
  obtain ⟨g, g₀, g₁⟩ := finrankIdentityIdentity_13 (p := p) (j := j) hm
  have pair := submoduleZModGt_5 (p := p) (j := j).evalEqZero hm.symm
  have relEqOfReal_3 : IsUniformLocal (ResidueGeometry.pairVariables (evenForm (basisVec m : VectorModPow p j)) (evenForm (basisVec 0 + basisVec m : VectorModPow p j))) := by
    rw [evenForm, evenForm, formEqSym]
    exact addGt_12 pair
  have hS := submoduleHASubmodule relEqOfReal_3
  have grpOver : reduceModP (basisVec 0 + basisVec m : VectorModPow p j) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [zModIdentity_4, zModEqFinsupp, zModEqFinsupp]
  have hZModNeGrpOver : reduceModP (basisVec 0 + basisVec m : VectorModPow p j) ≠ 0 := fun e => by simpa [grpOver, hm.symm] using DFunLike.congr_fun e 0
  have natDegreeEqQ := (O.liftInProof_5 h hG).smul h hG c
  have hPowLeG := fun c => (O.liftInProof_2 h hG).smul h hG c
  simp only [mul_one] at natDegreeEqQ hPowLeG
  have split : submoduleEqv c x (evenForm (basisVec 0)) (evenForm (basisVec m)) = (x (evenForm (basisVec m)) ⊞₂ c • lowDigitExtension G (evenForm (basisVec 0 + basisVec m))) ⊞₂
      c • offWindowHighDigits D η l j (evenForm (basisVec 0 + basisVec m)) := by
    rw [← (distIdentity_3 (indepInProof_6 relEqOfReal_3) (hx.isCenteredEquivariant.isCentered _ (submoduleSubmoduleHA relEqOfReal_3)) (hx.isCenteredEquivariant.eqv.aevalEqU (submoduleSubmoduleHA relEqOfReal_3))
      (natDegreeEqQ.isCenteredEquivariant.eqv.aevalEqU hS) ((submoduleMatrixIsClosed _).1.smul c _ ((hG.subalgebraMatrixMatrix h).eqv.aevalEqU hS))).2, ← boxIdentity, hG.indIndepEq h hS,
      evenForm, evenForm, evenForm, formEqSym]
    rfl
  have u₁ := hx.finsuppSingle_2 h hG g m
  have lamSubmodule := natDegreeEqQ.finsuppSingle_2 h hG g 0
  have u₃ := finsuppGeSubmoduleZMod_2 h hG g 0 c
  have v₁ := (hPowLeG ϱ).finsuppSingle_2 h hG g m
  have v₂ := (hPowLeG c).finsuppSingle_2 h hG g 0
  have w₁ := (hPowLeG ϱ).finsuppSingle_2 h hG 1 m
  have w₂ := (hPowLeG c).finsuppSingle_2 h hG 1 0
  have C0 := (submoduleZModEqMatrix h hG g 0).2
  rw [g₀] at lamSubmodule u₃ v₂ C0
  rw [g₁] at u₁ v₁
  have add : ∀ᶠ d in atTop, conePairing (coordBoxSum G d) ((x (evenForm (basisVec m)) ⊞₂ c • lowDigitExtension G (evenForm (basisVec 0 + basisVec m))) ⊞₂
      c • offWindowHighDigits D η l j (evenForm (basisVec 0 + basisVec m))) = conePairing (coordBoxSum G d) (x (evenForm (basisVec m)) ⊞₂ c • lowDigitExtension G (evenForm (basisVec 0 + basisVec m))) +
        conePairing (coordBoxSum G d) (c • offWindowHighDigits D η l j (evenForm (basisVec 0 + basisVec m))) := by
    filter_upwards [AtTopMatrixCondition.box h hG u₁ lamSubmodule, AtTopMatrixCondition.box h hG u₁ u₃, C0] with d e₁ e₂ e₃
    have e₃ := (e₃ ⊥ bot_le).1
    rw [onePointEqRangeRenaming h hG] at e₃
    rw [← split, e₁.2, matrixIdentity_2, e₃, mul_zero, add_zero, ← e₂.2, evenForm, evenForm, evenForm, formEqSym]
    rfl
  have hSubmoduleSubfieldIdentity_8 : ϱ • O.G' (basisVec m) ⊞₂ c • O.G' (basisVec 0 + basisVec m) = ϱ • O.G' (basisVec m) ⊞₂ c • O.G' (basisVec 0) := by
    have e := (hPowLeG c).mono h hG (hPowLeG ϱ) le (fun _ _ => by simp) _ _ pair
    rw [← formEqSym, boxMidIdentityEq, boxMidIdentityEq (c • _)] at e
    simp only [← O.T.huMatrixEq]
    rw [← (distIdentity_9 h hG O.T (subset_closure ⟨_, v₁⟩) (subset_closure ⟨_, v₂⟩)).2.1, e]
    exact (distIdentity_9 h hG O.T (subset_closure ⟨_, w₁⟩) (subset_closure ⟨_, w₂⟩)).2.1
  have comapBoundZeroLeOneLe : ∀ (c : ℝ≥0) (a : VectorModPow p j), reduceModP a ≠ 0 → O.Z.SuccCondition (c • O.G' a) := fun c a ha =>
    O.Z.succCondition.cone.smul c _ (O.succCondition_2 h hG ha)
  have const : c • (1 : ℝ → ℝ≥0) = fun _ => c := funext fun _ => mul_one c
  rw [split, LiftingModel.embed, (O.T.distIdentity_27 add).2, (distIdentity_9 h hG O.T (subset_closure ⟨_, u₁⟩) (subset_closure ⟨_, lamSubmodule⟩)).2.1,
    ← LiftingModel.embed, ← LiftingModel.embed, hx.submoduleZModEqZMod h hG (zModNeZero_2 m), natDegreeEqQ.submoduleZModEqZMod h hG hZModNeGrpOver, grpOver, zModEqFinsupp, const,
    zMod_8 O.Z hx.isBoundedWeight (IsBoundedWeight.const c) (finsuppLapply_2 m) (finsuppLapply_2 0) (by simp) (by simp [hm.symm])
      (by simp [hm.symm]) (comapBoundZeroLeOneLe _ _ (zModNeZero_2 m)) (comapBoundZeroLeOneLe _ _ hZModNeGrpOver), hSubmoduleSubfieldIdentity_8]

omit hx hm in
theorem powEqMul_14 (m : ℕ) : radius (O.G' (basisVec m)) ^ 2 = j * windowMass η := by
  rw [LiftingModel.G', LiftingModel.embed, FiniteMassSubmoduleSystem.LaxHom.mapFiltration, (L2Filtration.matrixIdentity_18 _ _ _ _ 0).2]
  exact hG.powEqFinrank h ((submoduleZMod_15 (zModNeZero_2 m)).comp (polynomialIdentityZMod j.le_succ))

theorem finitePlaceLeInfinitePlace (le : c ≤ ϱ) : c * c * (j * windowMass η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
    conePairing (O.embed (submoduleEqv c x (evenForm (basisVec 0)) (evenForm (basisVec m))))
      (c • O.G' (basisVec 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ : IsBoundedWeight p ((fun _ => c) ⊓ β) := (IsBoundedWeight.const c).min hx.isBoundedWeight.1
  have pair := submoduleZModGt_5 (p := p) (j := j).evalEqZero hm.symm
  have relEqOfReal_3 : IsUniformLocal (ResidueGeometry.pairVariables (evenForm (basisVec 0 : VectorModPow p j)) (evenForm (basisVec 0 + basisVec m : VectorModPow p j))) := by
    rw [evenForm, evenForm, formEqSym]
    exact addGt_2 pair
  have realInProof_41 := (O.liftInProof_2 h hG).isCenteredEquivariant
  have isCartanSubalgebraEqC : IsFixedByStabilizer (evenForm (basisVec 0 + basisVec m : VectorModPow p j)) (c • offWindowHighDigits D η l j (evenForm (basisVec 0 + basisVec m))) :=
    (submoduleMatrixIsClosed _).1.smul c _ ((hG.subalgebraMatrixMatrix h).eqv.aevalEqU (submoduleHASubmodule relEqOfReal_3))
  have k₀ := O.succCondition_2 h hG (zModNeZero_2 0)
  have k₁ := O.succCondition_2 h hG (zModNeZero_2 m)
  have cone := O.Z.succCondition.cone
  have ne : ∀ m, (Finsupp.single m 1 : FpSpace p) ≠ 0 := fun m => by simp
  have ne' : (Finsupp.single 0 1 + Finsupp.single m 1 : FpSpace p) ≠ 0 := fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0
  have a₁ : 0 ≤ conePairing (O.G' (basisVec 0)) (O.G' (basisVec m)) :=
    (matrixEqZero_3 (indepInProof_6 pair) (realInProof_41.isCentered _ (submoduleSubmoduleHA pair)) (realInProof_41.eqv.aevalEqU (submoduleSubmoduleHA pair))
      (realInProof_41.eqv.aevalEqU (submoduleHASubmodule pair))).ge.trans (L2Filtration.matrixIdentity_18 _ _ _ _ _).1
  have a₂ : 0 ≤ conePairing (O.G' (basisVec 0)) (O.embed (c • offWindowHighDigits D η l j (evenForm (basisVec 0 + basisVec m)))) :=
    (matrixEqZero_3 (indepInProof_6 relEqOfReal_3) (realInProof_41.isCentered _ (submoduleSubmoduleHA relEqOfReal_3)) (realInProof_41.eqv.aevalEqU (submoduleSubmoduleHA relEqOfReal_3)) isCartanSubalgebraEqC).ge.trans
      (L2Filtration.matrixIdentity_18 _ _ _ _ _).1
  have a₃ := matrixBound (O.G' (basisVec 0)) (ϱ • O.G' (basisVec m)) (c • O.G' (basisVec 0))
  have a₄ := matrixBound (O.G' (basisVec 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [matrixIdentity_2, matrixIdentity_2, matrixEqPow, powEqMul_14 h hG] at a₃
  rw [(k₀.coneAckMembershipNe hx.isBoundedWeight).1 _ (ne m), (k₀.coneAckMembershipNe (IsBoundedWeight.const c)).1 _ ne'] at a₄
  have b₁ := (WeightedProjectiveModel.SuccCondition.coneAckMembershipNe (cone.box _ (cone.smul ϱ _ k₁) _ (cone.smul c _ k₀)) hδ).1 _ (ne 0)
  have b₂ := integralLeMatrix O.Z hx.isBoundedWeight (IsBoundedWeight.const c) (finsuppLapply_2 0) (finsuppLapply_2 m) hδ inf_le_right inf_le_left
    (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp) (by simp [hm.symm]) (by simp [hm]) (by simp)
  have b₃ := O.aIdentity h hG hδ (isCartanSubalgebraEqC.mono (Z' := submoduleSize (coordIndices _ evenEmbedding _)) fun _ _ e =>
    dependsOnRangeImage evenEmbedding (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩) (ne 0)
  have three : ∀ z k b w : O.T.N.F, conePairing z k + conePairing z b + conePairing z w ≤ conePairing z ((k ⊞₂ b) ⊞₂ w) := fun z k b w =>
    (add_le_add (matrixBound z k b) le_rfl).trans (matrixBound z _ w)
  rw [submoduleZModEqFinsupp h hG hx hm le]
  refine le_trans ?_ (matrixBound _ _ _)
  rw [matrixIdentity_2, matrixIdentity _ (O.G' _), matrixIdentity _ (O.Z.F _ _)]
  refine add_le_add ?_ (le_trans ?_ (three _ _ _ _))
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (three _ _ _ _)) c.2
    linarith [mul_nonneg ϱ.coe_nonneg a₁]
  · rw [matrixIdentity] at b₁
    linarith

end ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
