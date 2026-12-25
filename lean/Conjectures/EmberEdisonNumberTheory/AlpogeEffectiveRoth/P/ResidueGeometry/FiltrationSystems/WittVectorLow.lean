module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.WittVectorIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.MeasurePrimeLeMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FlatPar

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

structure SubringLamCondition (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  pf : IsWindowRangeWeight p γ
  le : ∀ μ, γ μ ≤ lam
  pos : 0 < weightInner p γ γ

namespace PrimePowerFiltrationSystem
variable (S : PrimePowerFiltrationSystem D) (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)

def spanRange_6 (m d : ℕ) : W.M.F :=
  boxSum (Finset.range d) (fun l => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) ⊞₂
    lam • negCoordinateFiltration W (coordIndices (p ^ (m + 1)) ι d)

open Classical in
def wittVectorLow (N : subringInProof_5 p m) : W.M.F :=
  if N.FG then S.wittVector_4 γ ι N else
    if h : ∃ d, ∀ l, d ≤ l → basisVec l ∈ N then S.wittVector_4 γ ι (N ⊓ low p m h.choose) ⊞₂ S.spanRange_6 γ lam ι m h.choose else 0

variable {γ lam ι} {N C : subringInProof_5 p m} {d : ℕ}
theorem lamEqWittVector (h : N.FG) : S.wittVectorLow γ lam ι N = S.wittVector_4 γ ι N := ite_eq_left h

variable [W.IsDense] (ok : SubringLamCondition p γ lam)
include ok

open SupportSingleSubsetIsDenseTheory IioEqRangeMapValEmbeddingUnivTheory

omit ok in
private theorem spanGtLam (hγ : IsWindowRangeWeight p γ) (m d : ℕ) :
    IsPolarToInvariants (boxSum (Finset.range d) fun l => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) ∧
      IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) (boxSum (Finset.range d) fun l => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) :=
  matrixConditionSpan_2 (fun l => coneLam S hγ (submoduleZModSubmoduleSubfield l) lam) d

private theorem lamLeMatrix_2 (m d : ℕ) : L2Filtration.IsOpposite (S.wittVector_4 γ ι (low p m d)) (S.spanRange_6 γ lam ι m d) ∧
    IsPolarToInvariants (S.spanRange_6 γ lam ι m d) ∧ RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι d) (S.spanRange_6 γ lam ι m d) ∧
    ∀ u, RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι d) u → lam * conePairing u (entropyFiltration W (submoduleSize (coordIndices (p ^ (m + 1)) ι d))) ≤
      conePairing u (S.wittVector_4 γ ι (low p m d)) +
        conePairing u (boxSum (Finset.range d) fun l => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) →
      L2Filtration.PairingsCancelOnSteps (S.wittVector_4 γ ι (low p m d)) (S.spanRange_6 γ lam ι m d) u := by
  obtain ⟨cN, cF⟩ := S.spanGtLam (lam := lam) (ι := ι) ok.pf m d
  have := pointSubmoduleMatrixCondition (B := .cardLeMul (coordIndices (p ^ (m + 1)) ι d)) ⟨cN, subringIff_3.2 (cF.renamingZIdentity (dependsOnSubmoduleSize _))⟩
    (subringIff_3.2 (rangeImageWittVector S ok.pf le_rfl)) (wittVectorEqLam S ok.pf ok.le d)
  simpa only [spanRange_6, oneSmulSubringEq, subringIff_3, topEqSubmoduleSize_2] using this

theorem wittVectorLow_2 (m d : ℕ) : L2Filtration.IsOpposite (S.wittVector_4 γ ι (low p m d)) (S.spanRange_6 γ lam ι m d) ∧ IsPolarToInvariants (S.spanRange_6 γ lam ι m d) ∧
    RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι d) (S.spanRange_6 γ lam ι m d) :=
  (S.lamLeMatrix_2 ok m d).imp_right fun h => h.imp_right And.left

theorem wittVectorLow_3 (h : N ≤ low p m d) :
    L2Filtration.PairingsCancelOnSteps (S.wittVector_4 γ ι (low p m d)) (S.spanRange_6 γ lam ι m d) (S.wittVector_4 γ ι N) := by
  refine (S.lamLeMatrix_2 ok m d).2.2.2 _ (rangeImageWittVector S ok.pf h) ?_
  rw [matrixIdentity, S.matrixEqBot_3 ok.pf h, S.matrixEqBot_2 ok.pf ok.pf h, ← mul_assoc, ← measurePrimeEqLam ok.pf ok.le, add_mul]
  exact add_le_add_right (measurePrimeLeMatrix S ok.pf h) _

private theorem wittVectorIdentity_58 (h : basisVec d ∈ C) : S.wittVector_4 γ ι (C ⊓ low p m (d + 1)) ⊞₂ S.spanRange_6 γ lam ι m (d + 1) =
    S.wittVector_4 γ ι (C ⊓ low p m d) ⊞₂ S.spanRange_6 γ lam ι m d := by
  have hRangeIdentity_9 := lamInProof_25 S ok.pf ok.le (submoduleZModSubmoduleSubfield (ι := ι) (m := m) d)
  have f₁ := submoduleMatrixSubmoduleSize (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m d ≤ _)
  have f₂ := (S.spanGtLam (lam := lam) (ι := ι) ok.pf m d).2
  have hBoxIdentity := rangeImageWittVector (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m (d + 1) ≤ _)
  have hLamIdentity_9 := (S.spanGtLam (lam := lam) (ι := ι) ok.pf m (d + 1)).2.renamingZIdentity (dependsOnSubmoduleSize _)
  have flat : FixCondition (insert d (Finset.range d)) fun l => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) :=
    flatMem (Z := fun l => isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) (submoduleSubfieldGt _) fun l _ => coneLam S ok.pf (submoduleZModSubmoduleSubfield l) lam
  have hBoxIdentity_2 := (((submoduleMatrixIsClosed _).1.box _ f₁ _ f₂).renamingZIdentity (dependsOnSubmoduleSize _)).mono
    ((rangeImageIdentity _ d).ge.trans' Finset.subset_union_left)
  have hSmulIdentity_17 := ((isClosedInProof _).1.smul lam _ ((submoduleMatrix_3 (W := W) ⟨_, dependsOnSubmoduleSize _⟩).renamingZIdentity (dependsOnSubmoduleSize _))).mono
    ((rangeImageIdentity (ι := ι) (p ^ (m + 1)) d).ge.trans' Finset.subset_union_right)
  rw [spanRange_6, spanRange_6, elimStepConditionEq hBoxIdentity hLamIdentity_9, elimStepConditionEq (f₁.renamingZIdentity (dependsOnSubmoduleSize _)) (f₂.renamingZIdentity (dependsOnSubmoduleSize _)),
    lowEqSpan h, wittVectorEqSubmoduleSubfield S ok.pf inf_le_right, Finset.range_add_one, flat.insertUpdate Finset.notMem_range_self,
    (distIdentity_2 (indepSubmoduleSubfield d) hRangeIdentity_9.topInProof_2 hRangeIdentity_9.matrixCondition_13 hRangeIdentity_9.box hRangeIdentity_9.fix hRangeIdentity_9.fix' f₁ f₂).2.2,
    S.lamIdentity_10 ok.pf ok.le (submoduleZModSubmoduleSubfield d), submoduleSubfieldEqSubmoduleSize, boxMidIdentityEq (lam • entropyFiltration W _), ← elimStepConditionEq hBoxIdentity_2 hSmulIdentity_17, ← boxIdentity,
    rangeImageIdentity, ← unionIdentity (disjointRangeImage _ d)]

private theorem wittVectorIdentity_122 (h : ∀ l, d ≤ l → basisVec l ∈ C) {d' : ℕ} (hd : d ≤ d') :
    S.wittVector_4 γ ι (C ⊓ low p m d') ⊞₂ S.spanRange_6 γ lam ι m d' = S.wittVector_4 γ ι (C ⊓ low p m d) ⊞₂ S.spanRange_6 γ lam ι m d := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ d' hd ih => rw [S.wittVectorIdentity_58 ok (h d' hd), ih]

theorem lamEqWittVector_2 (h : ∀ l, d ≤ l → basisVec l ∈ C) :
    S.wittVectorLow γ lam ι C = S.wittVector_4 γ ι (C ⊓ low p m d) ⊞₂ S.spanRange_6 γ lam ι m d := by
  have ex : ∃ d, ∀ l, d ≤ l → basisVec l ∈ C := ⟨d, h⟩
  rw [wittVectorLow, ite_eq_right (AtTopCondition_4.notLowIffMem (eventually_atTop.2 ex)), dite_eq_left ex,
    ← S.wittVectorIdentity_122 ok ex.choose_spec (le_max_left _ d), S.wittVectorIdentity_122 ok h (le_max_right _ d)]

theorem lamRangeImage (h : ModulesCondition N) :
    IsPolarToInvariants (S.wittVectorLow γ lam ι N) ∧ ∃ d, RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι d) (S.wittVectorLow γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := lowIff.1 h
    rw [S.lamEqWittVector h]
    exact ⟨(S.matrixConditionEqBot ok.pf h).1, d, rangeImageWittVector S ok.pf hd⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    obtain ⟨topInProof, topInProof_2, on⟩ := S.wittVectorLow_2 (ι := ι) ok m d
    rw [S.lamEqWittVector_2 ok hd]
    refine ⟨?_, d, (isClosedInProof _).1.box _ (rangeImageWittVector S ok.pf inf_le_right) _ on⟩
    simpa using (matrixCondition_5 topInProof ⟨(S.matrixConditionEqBot ok.pf (lowInProof d)).1, _, rangeImageWittVector S ok.pf le_rfl⟩ ⟨topInProof_2, _, on⟩
      (S.matrixConditionEqBot ok.pf (leLowIff (lowInProof d) inf_le_right)).1 (S.wittVectorLow_3 ok inf_le_right) 1).2

private theorem spanRangeEqZero (m d : ℕ) : S.spanRange_6 γ lam ι m d ⊞₂ S.wittVector_4 γ ι (low p m d) = 0 := (S.wittVectorLow_2 ok m d).1.symm

private theorem spanRangeLam_2 (h : N ≤ low p m d) :
    RadialMetricAction.IdealIndRenameBindData (S.spanRange_6 γ lam ι m d) (S.wittVector_4 γ ι (low p m d)) (S.wittVector_4 γ ι N) :=
  ((S.wittVectorLow_2 ok m d).1.iffStepAddComm.1 (S.wittVectorLow_3 ok h)).symm

private theorem matrixEqBot_7 (h : N ≤ low p m d) : conePairing (S.wittVector_4 γ ι N) (S.spanRange_6 γ lam ι m d) = -(weightInner p γ γ * logbToAddSubgroup N ⊥) := by
  rw [← S.matrixEqBot_2 ok.pf ok.pf h]
  exact eq_neg_of_add_eq_zero_left (S.spanRangeLam_2 ok h)

omit ok [W.IsDense] in
private theorem cMembership_6 (hN : N.FG) (hC : AtTopCondition_4 C) : ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → basisVec l ∈ C := by
  obtain ⟨d, hd⟩ := lowIff.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (lowBound_3 (le_max_left _ _)), fun l hl => hd' l (le_of_max_le_right hl)⟩

omit ok [Fact p.Prime] [W.IsDense] in
private theorem existsEventuallyAtTopAnd {C' : subringInProof_5 p m} (hC : AtTopCondition_4 C) (hC' : AtTopCondition_4 C') :
    ∃ d, (∀ l, d ≤ l → basisVec l ∈ C) ∧ ∀ l, d ≤ l → basisVec l ∈ C' :=
  (eventually_atTop.1 (hC.and hC')).imp fun _ hd => ⟨fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩

private theorem lamIdentity_40 (hN : N.FG) (hC : AtTopCondition_4 C) :
    S.wittVectorLow γ lam ι N ⊞₂ S.wittVectorLow γ lam ι C = S.wittVectorLow γ lam ι (N ⊔ C) ⊞₂ S.wittVectorLow γ lam ι (N ⊓ C) := by
  obtain ⟨d, hd, signIdentity⟩ := cMembership_6 hN hC
  have inf : N ⊓ (C ⊓ low p m d) = N ⊓ C := by rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans hd)]
  have sup : N ⊔ C ⊓ low p m d ≤ low p m d := sup_le hd inf_le_right
  rw [S.lamEqWittVector hN, S.lamEqWittVector (leLowIff hN inf_le_left), S.lamEqWittVector_2 ok signIdentity,
    S.lamEqWittVector_2 ok fun l hl => Submodule.mem_sup_right (signIdentity l hl), sup_inf_assoc_of_le _ hd,
    ← RadialMetricAction.IdealIndRenameBindData.elimInProof (S.spanRangeEqZero ok m d) (S.spanRangeLam_2 ok hd) (S.spanRangeLam_2 ok inf_le_right),
    S.wittVectorIdentity_15 ok.pf hN (leLowIff (lowInProof d) inf_le_right), inf, boxMidIdentityEq (S.wittVector_4 γ ι (N ⊔ _)),
    RadialMetricAction.IdealIndRenameBindData.elimInProof (S.spanRangeEqZero ok m d) (S.spanRangeLam_2 ok (inf_le_left.trans hd)) (S.spanRangeLam_2 ok sup), boxMidIdentityEq]

private theorem lamIdentity_57 {C' : subringInProof_5 p m} (hC : AtTopCondition_4 C) (hC' : AtTopCondition_4 C') :
    S.wittVectorLow γ lam ι C ⊞₂ S.wittVectorLow γ lam ι C' = S.wittVectorLow γ lam ι (C ⊔ C') ⊞₂ S.wittVectorLow γ lam ι (C ⊓ C') := by
  obtain ⟨d, signIdentity, hMvPolynomialEqLeTrans⟩ := existsEventuallyAtTopAnd hC hC'
  have topInProof := S.spanRangeEqZero (ι := ι) ok m d
  have two : ∀ {A A' : subringInProof_5 p m}, A ≤ low p m d → A' ≤ low p m d →
      (S.wittVector_4 γ ι A ⊞₂ S.spanRange_6 γ lam ι m d) ⊞₂ (S.wittVector_4 γ ι A' ⊞₂ S.spanRange_6 γ lam ι m d) =
        (S.wittVector_4 γ ι A ⊞₂ S.wittVector_4 γ ι A') ⊞₂ (S.spanRange_6 γ lam ι m d ⊞₂ S.spanRange_6 γ lam ι m d) := fun hA hA' =>
    (UnionSdiffOfSubsetDisjointSdiffTheory.elimHxEq topInProof topInProof (S.spanRangeLam_2 ok hA) (S.spanRangeLam_2 ok hA') (S.spanRangeLam_2 ok hA) (S.spanRangeLam_2 ok hA')
      (matrixIdentitySmul topInProof)).symm
  rw [S.lamEqWittVector_2 ok signIdentity, S.lamEqWittVector_2 ok hMvPolynomialEqLeTrans, S.lamEqWittVector_2 ok fun l hl => Submodule.mem_sup_left (signIdentity l hl),
    S.lamEqWittVector_2 ok fun l hl => Submodule.mem_inf.2 ⟨signIdentity l hl, hMvPolynomialEqLeTrans l hl⟩, two inf_le_right inf_le_right,
    two inf_le_right inf_le_right, lowIdentity_10 signIdentity hMvPolynomialEqLeTrans, inf_inf_distrib_right,
    S.wittVectorIdentity_15 ok.pf (leLowIff (lowInProof d) inf_le_right) (leLowIff (lowInProof d) inf_le_right)]

private theorem matrixEqMul_10 (hN : N.FG) (hC : AtTopCondition_4 C) :
    conePairing (S.wittVectorLow γ lam ι N) (S.wittVectorLow γ lam ι C) = -(weightInner p γ γ * logbToAddSubgroup N C) := by
  obtain ⟨d, hd, signIdentity⟩ := cMembership_6 hN hC
  rw [S.lamEqWittVector hN, S.lamEqWittVector_2 ok signIdentity,
    RadialMetricAction.IdealIndRenameBindData.matrixBound (S.spanRangeEqZero ok m d) (S.spanRangeLam_2 ok inf_le_right) (S.spanRangeLam_2 ok hd), S.matrixEqBot_7 ok hd,
    S.matrixEqMeasurePrime_2 ok.pf hN (leLowIff (lowInProof d) inf_le_right), botIdentity_24 hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans hd)]
  ring

private theorem matrixEqTop {C' : subringInProof_5 p m} (hC : AtTopCondition_4 C) (hC' : AtTopCondition_4 C') :
    conePairing (S.wittVectorLow γ lam ι C) (S.wittVectorLow γ lam ι C') = weightInner p γ γ * logbToAddSubgroup ⊤ (C ⊔ C') := by
  obtain ⟨d, signIdentity, hMvPolynomialEqLeTrans⟩ := existsEventuallyAtTopAnd hC hC'
  have topInProof := S.spanRangeEqZero (ι := ι) ok m d
  have fg : ∀ A : subringInProof_5 p m, (A ⊓ low p m d).FG := fun _ => leLowIff (lowInProof d) inf_le_right
  have par : ∀ A : subringInProof_5 p m, RadialMetricAction.IdealIndRenameBindData (S.spanRange_6 γ lam ι m d) (S.wittVector_4 γ ι (low p m d)) (S.wittVector_4 γ ι (A ⊓ low p m d)) :=
    fun _ => S.spanRangeLam_2 ok inf_le_right
  have self : conePairing (S.spanRange_6 γ lam ι m d) (S.spanRange_6 γ lam ι m d) = weightInner p γ γ * logbToAddSubgroup (low p m d) ⊥ := by
    rw [eq_neg_of_add_eq_zero_left (matrixIdentitySmul topInProof), matrixIdentity, S.matrixEqBot_7 ok le_rfl, neg_neg]
  rw [S.lamEqWittVector_2 ok signIdentity, S.lamEqWittVector_2 ok hMvPolynomialEqLeTrans, RadialMetricAction.IdealIndRenameBindData.matrixBound topInProof (par C') ((par C).box topInProof (matrixIdentitySmul topInProof)),
    matrixIdentity, matrixIdentity (_ ⊞₂ _), RadialMetricAction.IdealIndRenameBindData.matrixBound topInProof (par C) (par C'), RadialMetricAction.IdealIndRenameBindData.matrixBound topInProof (par C) (matrixIdentitySmul topInProof),
    self, matrixIdentity (S.spanRange_6 γ lam ι m d), S.matrixEqBot_7 ok inf_le_right, S.matrixEqBot_7 ok inf_le_right,
    S.matrixEqMeasurePrime_2 ok.pf (fg C') (fg C), topEqLow fun l hl => Submodule.mem_sup_left (signIdentity l hl), lowIdentity_10 signIdentity hMvPolynomialEqLeTrans,
    inf_comm (C' ⊓ _), eq_sub_of_add_eq (botIdentity_10 (fg C) (fg C'))]
  ring

theorem lamInProof_23 : SubfieldSubringMassModulesData m (weightInner p γ γ) (S.wittVectorLow γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.lamEqWittVector Submodule.fg_bot).trans (S.wittVectorEqZero ok.pf)
  top := by
    rw [S.lamEqWittVector_2 ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq]
    exact (S.wittVectorLow_2 ok m 0).1
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.lamEqWittVector hN, S.lamEqWittVector hN', S.lamEqWittVector (hN.sup hN'), S.lamEqWittVector (leLowIff hN inf_le_left), S.wittVectorIdentity_15 ok.pf hN hN']
    · exact S.lamIdentity_40 ok hN hN'
    · rw [boxMidIdentityEq, sup_comm, inf_comm, S.lamIdentity_40 ok hN' hN]
    · exact S.lamIdentity_57 ok hN hN'
  hMatrixEqBot N N' hN hN' := by rw [S.lamEqWittVector hN, S.lamEqWittVector hN', S.matrixEqMeasurePrime_2 ok.pf hN hN']
  matrixEqMul_10 N C hN hC := S.matrixEqMul_10 ok hN hC
  matrixEqTop C C' hC hC' := S.matrixEqTop ok hC hC'

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
