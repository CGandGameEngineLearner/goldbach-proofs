module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.SubOrderIso
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.AppBot
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open SubmoduleSystem SubmoduleSystem.Sub

namespace ToOrderEmbeddingOfMapLEIffTheory
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : ClosedSubmoduleSystem) (ι : Type) [Fintype ι] : T.Sub ι := T.scale 1 (T.o.pow ι)

theorem lowMembership : low T ι ∈ T.C ι := T.scale_mem_C 1 _ ClosedSubmoduleSystem.hSSIdentityMem
theorem lowBound : low T ι ≤ T.o.pow ι := T.scale_le 1 zero_le_one _ ClosedSubmoduleSystem.hSSIdentityMem
theorem submoduleSystemSubMem : T.o ∈ T.C Unit := nIdentity T.o ▸ ClosedSubmoduleSystem.hSSIdentityMem
theorem lowIdentity_13 : low T ι = (T.scale 1 T.o).pow ι := ClosedSubmoduleSystem.univIdentitySupIdentityEq 1 submoduleSystemSubMem
theorem lowBound_5 (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := by
  rw [lowIdentity_13, lowIdentity_13]
  exact arithmeticActionSumMemLe t _
theorem lowIdentity_3 : low T (ι ⊕ κ) = (low T ι).directSum (low T κ) := by
  rw [lowIdentity_13, lowIdentity_13, lowIdentity_13, directSumSubmodulesIdentity_2]
theorem relDistinct_7 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (ClosedSubmoduleSystem.hSTendstoMem 1 (T.pow_mem ι))).2 (T.relBound_3 ho _)
theorem monoIdentityLe (t : Matrix κ ι ℤ) {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (monoIdentity t ho).trans (arithmeticActionSumMemLe t _)
theorem directSumSubmodulesBound_2 {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.directSum B ≤ T.o.pow (ι ⊕ κ) := (directSumSubmodulesBound ho ho').trans (directSumSubmodulesIdentity_2 _).ge
theorem hSMem {S : T.Sub ι} (hS : S ∈ T.C ι) : T.subInProof 1 S ∈ T.C ι := (T.C ι).sup_mem hS lowMembership
theorem matrixGt_10 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.subInProof 1 S ≤ T.o.pow ι := sup_le ho lowBound
theorem sIdentity_30 {S : T.Sub ι} (h : low T ι ≤ S) : T.subInProof 1 S = S := sup_eq_left.2 h

structure Lift (T : ClosedSubmoduleSystem) (R : Type) [CommRing R] where
  M : FiniteMassSubmoduleSystem.{0} R
  above : ∀ {ι : Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range : ∀ {ι} [Fintype ι] (S : T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  logLeNatAbs : ∀ {ι} [Fintype ι] (X : M.Sub ι), FiniteMassSubmoduleSystem.rank X = T.localRank (above X)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub ι),
    above (X.map (intMatrixCast R t)) = (above X).map t ⊔ low T κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
    above (X.comap (intMatrixCast R t)) = (above X).comap t ⊓ T.o.pow ι

namespace Lift
variable {R : Type} [CommRing R] (l : Lift T R)

theorem zModIff (X : l.M.Sub ι) : l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
theorem lowBound (X : l.M.Sub ι) : low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
theorem aboveBound (X : l.M.Sub ι) : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem subEqCastSucc : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, hX⟩ := (l.range (T.o.pow ι)).2 ⟨ClosedSubmoduleSystem.hSSIdentityMem, ToOrderEmbeddingOfMapLEIffTheory.lowBound, le_rfl⟩
  exact le_antisymm (l.aboveBound ⊤) (hX ▸ l.above.monotone le_top)
theorem aboveEqLow : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, hX⟩ := (l.range (low T ι)).2 ⟨lowMembership, le_rfl, ToOrderEmbeddingOfMapLEIffTheory.lowBound⟩
  exact le_antisymm (hX ▸ l.above.monotone bot_le) (l.lowBound ⊥)
theorem aboveIdentity (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, hZImpl⟩ := (l.range (l.above X ⊔ l.above Y)).2
    ⟨(T.C ι).sup_mem (l.zModIff X) (l.zModIff Y), le_sup_of_le_left (l.lowBound X), sup_le (l.aboveBound X) (l.aboveBound Y)⟩
  refine le_antisymm (hZImpl ▸ l.above.monotone (sup_le ?_ ?_))
    (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  exacts [l.above.le_iff_le.1 (hZImpl ▸ le_sup_left), l.above.le_iff_le.1 (hZImpl ▸ le_sup_right)]
theorem aboveIdentity_2 (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, hZImpl⟩ := (l.range (l.above X ⊓ l.above Y)).2
    ⟨(T.C ι).inf_mem (l.zModIff X) (l.zModIff Y), le_inf (l.lowBound X) (l.lowBound Y), inf_le_of_left_le (l.aboveBound X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right))
    (hZImpl ▸ l.above.monotone (le_inf ?_ ?_))
  exacts [l.above.le_iff_le.1 (hZImpl ▸ inf_le_left), l.above.le_iff_le.1 (hZImpl ▸ inf_le_right)]
theorem aboveIdentity_3 (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.directSum Y : l.M.Sub (ι ⊕ κ)) = (l.above X).directSum (l.above Y) := by
  have cast : ∀ {α β : Type} (f : α → β), selImpl R f = intMatrixCast R (selImpl ℤ f) := fun f =>
    (mulVecLinInProof_2 (Int.castRingHom R) f).symm
  rw [directSumSubmodulesEqComap, aboveIdentity_2, cast, cast, l.comap, l.comap, ← inf_inf_distrib_right, ← directSumSubmodulesEqComap,
    inf_eq_left.2 (directSumSubmodulesBound_2 (l.aboveBound X) (l.aboveBound Y))]
theorem eNNRealLeMetric : l.M.mass = 1 := by
  rw [FiniteMassSubmoduleSystem.mass, l.logLeNatAbs, subEqCastSucc, ClosedSubmoduleSystem.cardIdentity_5.2, Fintype.card_unit, Nat.cast_one]

def isTranscendenceBasisInProof (l : Lift T ℤ) {N : FiniteMassSubmoduleSystem.{0} R} (B : FiniteMassSubmoduleSystem.AppSubMatrixDistribSMulData l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := (B.app _).symm.surjective.exists.symm.trans (l.range S)
  logLeNatAbs X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    simpa [B.hSubGt] using l.logLeNatAbs A
  map t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.map (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).map t ⊔ _
    rw [← B.kroneckerMapApplyOneApplyEq, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.map t A
  comap t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.comap (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).comap t ⊓ _
    rw [← B.hAppIdentity, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.comap t A
end Lift

theorem powBoundZeroLeOneLe : T.scale 1 T.o ≤ T.o := T.scale_le 1 zero_le_one _ submoduleSystemSubMem
theorem relDistinct_3 : T.rel T.o (T.scale 1 T.o) ≠ ∞ := by
  simpa only [low, nIdentity] using relDistinct_7 (le_refl (T.o.pow Unit))

abbrev submoduleMembership_2 (T : ClosedSubmoduleSystem) : FiniteMassSubmoduleSystem.{0} ℤ := T.toCompleteMeasuredSubmoduleSystem.sNeMass T.o (T.scale 1 T.o) powBoundZeroLeOneLe relDistinct_3

def valuationIdentity_6 : (submoduleMembership_2 T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (MapRelIffMapInfTheory.up ι).symm (CompleteMeasuredSubmoduleSystem.lift X)) fun _ _ =>
    (MapRelIffMapInfTheory.up ι).symm.le_iff_le.trans CompleteMeasuredSubmoduleSystem.liftIff

theorem valuationIdentityEqLift (X : (submoduleMembership_2 T).Sub ι) : MapRelIffMapInfTheory.up ι (valuationIdentity_6 X) = CompleteMeasuredSubmoduleSystem.lift X := (MapRelIffMapInfTheory.up ι).apply_symm_apply _
theorem valuationIdentityIdentity_35 (X Y : (submoduleMembership_2 T).Sub ι) : valuationIdentity_6 (X ⊓ Y) = valuationIdentity_6 X ⊓ valuationIdentity_6 Y :=
  (congrArg (MapRelIffMapInfTheory.up ι).symm (CompleteMeasuredSubmoduleSystem.infinitePlaceEqFinrank X Y)).trans ((MapRelIffMapInfTheory.up ι).symm.map_inf _ _)
theorem valuationIdentityIdentity_38 (X Y : (submoduleMembership_2 T).Sub ι) : valuationIdentity_6 (X ⊔ Y) = valuationIdentity_6 X ⊔ valuationIdentity_6 Y :=
  (congrArg (MapRelIffMapInfTheory.up ι).symm (CompleteMeasuredSubmoduleSystem.liftIdentity_3 X Y)).trans ((MapRelIffMapInfTheory.up ι).symm.map_sup _ _)
theorem valuationIdentityEqLow : valuationIdentity_6 (⊥ : (submoduleMembership_2 T).Sub ι) = low T ι :=
  (MapRelIffMapInfTheory.up ι).symm_apply_eq.2 <| CompleteMeasuredSubmoduleSystem.liftEqSucc.trans <| by rw [lowIdentity_13, MapRelIffMapInfTheory.powLeAdd_3]
theorem valuationIdentityIdentity_40 : valuationIdentity_6 (⊤ : (submoduleMembership_2 T).Sub ι) = T.o.pow ι :=
  (MapRelIffMapInfTheory.up ι).symm_apply_eq.2 <| CompleteMeasuredSubmoduleSystem.liftEqCastSucc.trans <| by rw [MapRelIffMapInfTheory.powLeAdd_3]
theorem valuationIdentityIdentity_33 (t : Matrix κ ι ℤ) (X : (submoduleMembership_2 T).Sub ι) :
    valuationIdentity_6 (X.map t : (submoduleMembership_2 T).Sub κ) = (valuationIdentity_6 X).map t ⊔ low T κ :=
  (MapRelIffMapInfTheory.up κ).symm_apply_eq.2 <| (CompleteMeasuredSubmoduleSystem.liftIdentity t X).trans <| by
    rw [OrderIso.map_sup, MapRelIffMapInfTheory.mapMatrixIdentity_4, lowIdentity_13, MapRelIffMapInfTheory.powLeAdd_3, valuationIdentityEqLift]
theorem valuationIdentityIdentity_42 (t : Matrix κ ι ℤ) (X : (submoduleMembership_2 T).Sub κ) :
    valuationIdentity_6 (X.comap t : (submoduleMembership_2 T).Sub ι) = (valuationIdentity_6 X).comap t ⊓ T.o.pow ι :=
  (MapRelIffMapInfTheory.up ι).symm_apply_eq.2 <| (CompleteMeasuredSubmoduleSystem.liftIdentity_6 t X).trans <| by
    rw [OrderIso.map_inf, MapRelIffMapInfTheory.comapSubmoduleIdentity_17, MapRelIffMapInfTheory.powLeAdd_3, valuationIdentityEqLift]
theorem relEqSubmoduleMembership (X Y : (submoduleMembership_2 T).Sub ι) : T.rel (valuationIdentity_6 X) (valuationIdentity_6 Y) = (submoduleMembership_2 T).rel X Y := by
  rw [← MapRelIffMapInfTheory.relIdentity_16 T.toMeasuredSubmoduleSystem, valuationIdentityEqLift, valuationIdentityEqLift]
  rfl
theorem spaceNeZero {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (submoduleMembership_2 T).Sub ι, valuationIdentity_6 X = S :=
  ⟨CompleteMeasuredSubmoduleSystem.finrankBound powBoundZeroLeOneLe relDistinct_3 (MapRelIffMapInfTheory.up ι S), (MapRelIffMapInfTheory.up ι).symm_apply_eq.2 <| (MapRelIffMapInfTheory.orderIsoMapSupEq powBoundZeroLeOneLe S).trans <|
    by rw [inf_eq_left.2 ho, ← lowIdentity_13, sup_eq_left.2 h]⟩

private theorem yMemS_2 {S S' : T.Sub ι} (e : S = S') (h : S' ∈ T.C ι) : S ∈ T.C ι := e ▸ h

theorem submoduleMembershipValuation : SubBotInfAppData (M := (submoduleMembership_2 T).toSubmoduleSystem) fun ι _ => {X | valuationIdentity_6 X ∈ T.C ι} where
  bot _ _ := yMemS_2 valuationIdentityEqLow lowMembership
  inf {ι} _ X Y hX hY := yMemS_2 (valuationIdentityIdentity_35 X Y) ((T.C ι).inf_mem hX hY)
  sup {ι} _ X Y hX hY := yMemS_2 (valuationIdentityIdentity_38 X Y) ((T.C ι).sup_mem hX hY)
  map {_ κ} _ _ t X hX := yMemS_2 (valuationIdentityIdentity_33 t X) ((T.C κ).sup_mem (T.map_mem_C t _ hX) lowMembership)
  comap t X hX :=
    yMemS_2 ((valuationIdentityIdentity_42 t X).trans (inf_comm _ _)) (T.inf_comap_mem_C t _ ClosedSubmoduleSystem.hSSIdentityMem _ hX)

theorem submoduleMembershipSub (ι : Type) [Fintype ι] :
    RealValuedLattice.isAlgClosedIsLocalRing (L := (submoduleMembership_2 T).Sub ι) {X | valuationIdentity_6 X ∈ T.C ι} ⊆ {X | valuationIdentity_6 X ∈ T.C ι} := by
  intro X hX
  choose Y hY d using fun n : ℕ => hX (1 / (n + 1)) Nat.one_div_pos_of_nat
  refine T.L_le_C ι (T.closed (fun n => valuationIdentity_6 (Y n)) _ (fun n => ?_) ?_)
  · have h := T.sup_scale_mem_L 1 _ (hY n)
    rwa [sup_eq_left.2 (valuationIdentityEqLow.ge.trans (valuationIdentity_6.monotone bot_le))] at h
  · have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => RealValuedLattice.valueNonneg_8 X (Y n)) (fun n => (d n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    refine lim.congr fun n => ?_
    rw [relEqSubmoduleMembership, relEqSubmoduleMembership, FiniteMassSubmoduleSystem.relEqENNReal_2, FiniteMassSubmoduleSystem.relEqENNReal_2, RealValuedLattice.supCommInfCommEq, RealValuedLattice.relIdentity_2,
      ENNReal.ofReal_add (RealValuedLattice.relNonneg ..) (RealValuedLattice.relNonneg ..)]

theorem exists_liftImpl (T : ClosedSubmoduleSystem) : Nonempty (Lift T ℤ) := by
  refine ⟨FiniteMassSubmoduleSystem.subringLinearMap _ (FiniteMassSubmoduleSystem.subRel submoduleMembershipValuation submoduleMembershipSub), fun {ι} _ => OrderEmbedding.ofMapLEIff
    (fun X => valuationIdentity_6 (submoduleMembershipValuation.mvPolynomialIdentity_12.app ι X)) fun _ _ => valuationIdentity_6.le_iff_le, fun {ι} _ S => ⟨?_, fun ⟨hS, h, ho⟩ => ?_⟩,
    fun X => ?_, fun t X => valuationIdentityIdentity_33 t (submoduleMembershipValuation.mvPolynomialIdentity_12.app _ X), fun t X => valuationIdentityIdentity_42 t (submoduleMembershipValuation.mvPolynomialIdentity_12.app _ X)⟩
  · rintro ⟨X, rfl⟩
    exact ⟨submoduleMembershipValuation.rangeIdentity_16.le ⟨X, rfl⟩, valuationIdentityEqLow.ge.trans (valuationIdentity_6.monotone bot_le),
      (valuationIdentity_6.monotone le_top).trans valuationIdentityIdentity_40.le⟩
  · obtain ⟨X, rfl⟩ := spaceNeZero h ho
    obtain ⟨Y, rfl⟩ := submoduleMembershipValuation.rangeIdentity_16.ge (show X ∈ {X | valuationIdentity_6 X ∈ T.C ι} from hS)
    exact ⟨Y, rfl⟩
  · rw [ClosedSubmoduleSystem.localRank, ← low, ← valuationIdentityEqLow]
    exact congrArg ENNReal.toReal (relEqSubmoduleMembership _ _).symm

theorem Lift.aboveEqMatrix (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = q • (1 : Matrix Unit Unit ℤ) := by ext; simp
  rw [e, ← l.subEqCastSucc]
  exact l.map _ ⊤

theorem liftInProof_11 (h : T.SubmoduleSystemSubCondition_2) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := exists_liftImpl T
  obtain ⟨N, ⟨B⟩⟩ := FiniteMassSubmoduleSystem.existsNonZeroDivisorsNeZero l.M fun q hq => by
    have gEqInl : Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit) = ⊤ := l.above.injective <| by
      rw [l.aboveEqMatrix, h _ ClosedSubmoduleSystem.hSSIdentityMem q hq, l.subEqCastSucc, sup_eq_left.2 lowBound]
    have e := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit)
    rw [gEqInl, top_inf_eq, left_eq_add] at e
    exact (FiniteMassSubmoduleSystem.aEqB_4 bot_le (e.trans FiniteMassSubmoduleSystem.rank_bot.symm).le).symm
  exact ⟨l.isTranscendenceBasisInProof B⟩

theorem liftZMod (P : ℕ) [hP : Fact P.Prime] (h : T.SubmoduleSystemSubCondition P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := exists_liftImpl T
  obtain ⟨N, ⟨B⟩⟩ := FiniteMassSubmoduleSystem.existsZMod_2 l.M P <| l.above.injective <| by
    rw [l.aboveEqMatrix, h _ ClosedSubmoduleSystem.hSSIdentityMem P (Int.natCast_ne_zero.2 hP.out.ne_zero), padicValInt_self, Nat.cast_one,
      l.aboveEqLow, sup_idem]
  exact ⟨l.isTranscendenceBasisInProof B⟩
end ToOrderEmbeddingOfMapLEIffTheory

end ArithmeticProofFramework
