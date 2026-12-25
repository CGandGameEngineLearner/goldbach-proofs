module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.WordDiag
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.ClosedMemMonoGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.WordFromCols
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real)

theorem tendstoGt_14 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.IsStepGenerated (S J)) :
    R.C.IsPure (R.U (intermediateFieldGt S h)) ∧ Tendsto (fun J => FiniteMassSubmoduleSystem.rank (S J)) σ.𝒰 (𝓝 (R.C.localRank (R.U (intermediateFieldGt S h)))) :=
  ⟨closedMem_2 R h, mulIdentityZeroLeOneGt R h ▸ tendstoGt_9 S⟩
theorem monoInfLeRightLe {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) (h' : ∀ J, A.IsStepGenerated (S' J))
    (e : Tendsto (fun J => RealValuedLattice.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) : R.U (intermediateFieldGt S h) ≤ R.U (intermediateFieldGt S' h') :=
  (closedMemMonoGt R h h' e).ge.trans (R.mono (selOfForallLe _ _ fun _ => inf_le_right))
theorem lIdentity_3 {l : SubMatrixWordWordData A σ} (h : l.WordCondition) (l' : SubMatrixWordWordData A σ) :
    ∃ l'' : SubMatrixWordWordData A σ, l''.WordCondition ∧ R.U l'' = R.U l ⊔ R.U l' :=
  ⟨xGtFromCols l l', h.mono (lBound_4 l l'), supLeMonoEq R l l'⟩
theorem valuationSubringEqS {l l' : SubMatrixWordWordData A σ} (h : l.WordCondition) (h' : l'.WordCondition) :
    ∃ l'' : SubMatrixWordWordData A σ, l''.WordCondition ∧ R.U l'' = R.U l ⊓ R.U l' :=
  ⟨cellLeExp l l', h.cellLeExp h', leInfMonoEq R h h'⟩
theorem WordCondition.mvPolynomialPolynomial_2 {l : SubMatrixWordWordData A σ} (h : l.WordCondition) (ϑ : ℝ) : (mvPolynomialPolynomial_2 ϑ l).WordCondition := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, (lBoundSubNonnegLe o (by linarith)).trans ((addBound_27 (-φ) ϑ o).2.trans (monotoneInProof_6 ϑ hφ))⟩
theorem WordCondition.valuationStrictBound {l : SubMatrixWordWordData A σ} (h : l.WordCondition) (g : ℕ → renamingGroup MixedAlphabetIndex) : (valuationStrictBound g l).WordCondition := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, oIdentity (A := A) (σ := σ) g ▸ monoActLe g hφ⟩

def pointsImpl : Set R.C.X := {x | ∃ l : SubMatrixWordWordData A σ, l.WordCondition ∧ x.pt.1 = R.U l}
private theorem intermediateFieldAlgebraicNumbers : R.C.DerivationIntermediateFieldCondition {n | ∃ l : SubMatrixWordWordData A σ, l.WordCondition ∧ n = R.U l} where
  mem := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).1
  bdd := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).2.1
  sup := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', -, rfl⟩; exact (lIdentity_3 R h l').imp fun _ e => ⟨e.1, e.2.symm⟩
  inf := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', h', rfl⟩; exact (valuationSubringEqS R h h').imp fun _ e => ⟨e.1, e.2.symm⟩
  finrankEqSubmodule := by rintro _ ⟨l, h, rfl⟩ ϑ; exact ⟨_, h.mvPolynomialPolynomial_2 (-ϑ), (neg_neg ϑ ▸ R.hEqInProof_6 (-ϑ) l :).symm⟩
  ne := ⟨_, o, negZeroLBound, rfl⟩
theorem closurePoints : IsClosedConvexNonempty (closure (pointsImpl R)) := (intermediateFieldAlgebraicNumbers R).closureMembership_2
theorem xMemClosure {x : R.C.X} (hx : x ∈ closure (pointsImpl R)) (h0 : R.C.toLatticeSystem.logIndex x.pt.1 = 0) :
    x ∈ closure {x' ∈ pointsImpl R | R.C.toLatticeSystem.logIndex x'.pt.1 = 0} :=
  (intermediateFieldAlgebraicNumbers R).xMemClosure hx h0

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (𝔘 : CompleteRankLattice.UltrafilterSubmoduleSystemProduct σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem oneIdentity_196 : totalRank 𝔏 = 1 := by
  rw [totalRank, ← 𝔘.idealInclusionEqTop]
  exact tendsto_nhds_unique (𝔘.tendstoGtAtTop_8 ⊤) (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem subEqS (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.IsStepGenerated (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' word isOpenMemTarget using fun J : ℕ => A.dense Unit (S₀ J) (1 / ((J : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨S', word, (RealValuedLattice.aEqB_5 (tendsto_nhds_unique (𝔘.tendstoGtStep_2 S₀ S') ?_)).symm⟩
  exact squeeze_zero (fun _ => RealValuedLattice.valueNonneg_8 _ _) (fun J => (isOpenMemTarget J).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left σ.le)
theorem subIdentity_26 : ∃ grpOver : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.IsPure (grpOver S)) ∧ (∀ S, R.C.localRank (grpOver S) = val S) ∧
    ∀ S (h : ∀ J, A.IsStepGenerated (S J)), grpOver (𝔘.cls S) = R.U (intermediateFieldGt S h) := by
  choose rep word cls using subEqS 𝔘
  refine ⟨⟨fun S => R.U (intermediateFieldGt (rep S) (word S)), fun S S' le => ?_⟩, fun S => (tendstoGt_14 R _ _).1, fun S => ?_,
    fun S h => le_antisymm ?_ ?_⟩
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (by rwa [cls, cls]))
  · exact (tendsto_nhds_unique (tendstoGt_14 R _ (word S)).2 (𝔘.tendstoGtAtTop_8 (rep S))).trans (congrArg val (cls S))
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (cls _).le)
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (cls _).ge)
def placeInProof_13 : GeometryPlace 𝔏 := GeometryPlace.placeInProof_4 R.C (oneIdentity_196 𝔘) (subIdentity_26 R 𝔘).choose (subIdentity_26 R 𝔘).choose_spec.1
  (subIdentity_26 R 𝔘).choose_spec.2.1
private theorem placeIdentity_7 (β : ℝ) (S : 𝔏) : ∃ l, R.C.scale (-β) ((placeInProof_13 R 𝔘).realize S) = R.U l := by
  obtain ⟨S, h, rfl⟩ := subEqS 𝔘 S
  exact ⟨mvPolynomialPolynomial_2 β (intermediateFieldGt S h), (congrArg (R.C.scale (-β)) ((subIdentity_26 R 𝔘).choose_spec.2.2 S h)).trans (R.hEqInProof_6 β _).symm⟩
private theorem placeMemClosure_2 {y : L2Filtration 𝔏} (hy : (Set.range y.step).Finite) {r : ℝ} (hr : y.LowStepFtopData r) :
    (placeInProof_13 R 𝔘).realizeFiltration y ∈ closure (pointsImpl R) := by
  have lub := (placeInProof_13 R 𝔘).isLUB_realizeFiltration y hy
  have low : R.U (mvPolynomialPolynomial_2 (-r) o) ≤ ((placeInProof_13 R 𝔘).realizeFiltration y).pt.1 := by
    refine le_of_eq_of_le ?_ (lub.1 ⟨-r, rfl⟩)
    simp only [hr.low _ le_rfl, GeometryPlace.subIdentity_2]
    exact (R.hEqInProof_6 (-r) o).trans (congrArg _ R.unitInProof)
  refine (intermediateFieldAlgebraicNumbers R).xMemAlgebraicIndependent (φ := r) (lub.2 ?_) ⟨_, ⟨_, negZeroLBound.mvPolynomialPolynomial_2 _, rfl⟩, low⟩ fun b hb => lub.2 ?_
  · rintro _ ⟨β, rfl⟩
    rcases le_or_gt β r with h | h
    · have pure := (placeInProof_13 R 𝔘).pure (y.step β)
      exact ((ClosedSubmoduleSystem.monotoneInProof _ pure.1 ClosedSubmoduleSystem.lubMem).2 (pure.2.1.trans_eq (ClosedSubmoduleSystem.nIdentity _))).trans
        (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (neg_le_neg h) ClosedSubmoduleSystem.lubMem)
    · simp only [hr.high _ h, GeometryPlace.subEqBot, ClosedSubmoduleSystem.subEqBot_4]
      exact bot_le
  · rintro _ ⟨β, rfl⟩
    obtain ⟨l, e⟩ := placeIdentity_7 R 𝔘 β (y.step β)
    obtain ⟨l', h', e'⟩ := lIdentity_3 R (negZeroLBound.mvPolynomialPolynomial_2 (-r)) l
    exact (e.le.trans (le_sup_right.trans e'.ge)).trans
      (hb _ ⟨l', h', rfl⟩ (e'.le.trans (sup_le low (e.ge.trans (lub.1 ⟨β, rfl⟩)))))
theorem placeMemClosure (y : L2Filtration 𝔏) : (placeInProof_13 R 𝔘).realizeFiltration y ∈ closure (pointsImpl R) := by
  have dense : y ∈ closure {y : L2Filtration 𝔏 | (placeInProof_13 R 𝔘).realizeFiltration y ∈ closure (pointsImpl R)} :=
    Metric.mem_closure_iff.2 fun ε hε =>
      let ⟨y', _, fin, hr, isOpenMemTarget⟩ := y.rangeStrictBound hε
      ⟨y', placeMemClosure_2 R 𝔘 fin hr, isOpenMemTarget⟩
  exact (isClosed_closure.preimage (placeInProof_13 R 𝔘).continuous_realizeFiltration).closure_subset dense
def surjectiveIffValuation : GeometryPlace 𝔏 :=
  { placeInProof_13 R 𝔘 with
    B := closure (pointsImpl R), closedConvex := closurePoints R, realizeFiltration_mem := placeMemClosure R 𝔘 }
theorem grpOverIdentity_16 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.IsStepGenerated (S J)) : (surjectiveIffValuation R 𝔘).realize (𝔘.cls S) = R.U (intermediateFieldGt S h) :=
  (subIdentity_26 R 𝔘).choose_spec.2.2 S h

private theorem clsEqTop (g : ℕ → renamingGroup MixedAlphabetIndex) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧ (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  have logLeNatAbs : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S : A.M.Sub Unit) = val S :=
    fun J => A.rank_act (g J) Unit
  obtain ⟨γ₀, cls, -⟩ := 𝔘.injectiveEqIsPushout 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [logLeNatAbs, logLeNatAbs, one_mul]⟩)
  refine ⟨γ₀, cls, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [cls, 𝔘.hClsEqTendstoGt, logLeNatAbs]
  · rw [← 𝔘.idealInclusionEqTop, cls]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).appEqTop)
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    rw [← InfHomClass.map_inf, cls, cls, cls, ← InfHomClass.map_inf]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).appIdentity _ _)

theorem clsIdentity_4 (a : R.C.Action (ℕ → renamingGroup MixedAlphabetIndex)) (ha : ∀ g l, a.app g (R.U l) = R.U (valuationStrictBound g l)) (g : ℕ → renamingGroup MixedAlphabetIndex) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : L2Filtration 𝔏 → L2Filtration 𝔏), (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (surjectiveIffValuation R 𝔘).isUnitIffEval (γ y) = a.shiftBoundSubtype g ((surjectiveIffValuation R 𝔘).isUnitIffEval y) ∧
        (surjectiveIffValuation R 𝔘).b (γ y) (a.shiftBoundSubtype g n) = (surjectiveIffValuation R 𝔘).b y n := by
  obtain ⟨γ₀, cls, hvImpl, ht, hi⟩ := clsEqTop 𝔘 g
  have iso : Isometry (L2Filtration.mapRankPreserving γ₀ hvImpl ht) := .of_dist_eq (L2Filtration.distIdentity_30 γ₀ hvImpl ht hi)
  have grpOver : ∀ S, (surjectiveIffValuation R 𝔘).realize (γ₀ S) = a.app g ((surjectiveIffValuation R 𝔘).realize S) := fun S => by
    obtain ⟨S, h, rfl⟩ := subEqS 𝔘 S
    rw [cls, grpOverIdentity_16 R 𝔘 S h, grpOverIdentity_16 R 𝔘 _ fun J => actApp _ (h J), ha, actIdentity_7]
  refine ⟨γ₀, L2Filtration.mapRankPreserving γ₀ hvImpl ht, cls, fun _ _ => rfl, iso, (surjectiveIffValuation R 𝔘).continuousPlaceEq _ (a.isometryInProof_3 g) _
    iso.continuous (L2Filtration.lipschitzWithMkOneEq γ₀ hvImpl ht) (fun y => ?_) fun y hy => ?_⟩
  · rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.measurableSndEq]
    rfl
  · have lub := (surjectiveIffValuation R 𝔘).isLUB_realizeFiltration (L2Filtration.mapRankPreserving γ₀ hvImpl ht y)
      ((hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩))
    simp only [L2Filtration.stepIdentity_2, grpOver] at lub
    refine L2Point.ext (Subtype.ext (a.appIdentity_16 g (fun β => R.C.scale_mem_C _ _ ((surjectiveIffValuation R 𝔘).pure _).1)
      (R.C.L_le_C _ ((surjectiveIffValuation R 𝔘).realizeFiltration y).pt.2) (R.C.L_le_C _ ((surjectiveIffValuation R 𝔘).realizeFiltration _).pt.2) ((surjectiveIffValuation R 𝔘).isLUB_realizeFiltration y hy) ?_))
    simp only [a.scale g _ _ ((surjectiveIffValuation R 𝔘).pure _).1]
    exact lub
theorem closureMembership (a : R.C.Action (ℕ → renamingGroup MixedAlphabetIndex)) (ha : ∀ g l, a.app g (R.U l) = R.U (valuationStrictBound g l)) (g : ℕ → renamingGroup MixedAlphabetIndex)
    {x : R.C.X} (hx : x ∈ closure (pointsImpl R)) : a.shiftBoundSubtype g x ∈ closure (pointsImpl R) :=
  map_mem_closure (a.isometryInProof_3 g).continuous hx fun _ ⟨l, h, e⟩ =>
    ⟨valuationStrictBound g l, h.valuationStrictBound g, (congrArg (a.app g) e).trans (ha g l)⟩

end SubMatrixWordWordData
end ArithmeticProofFramework
