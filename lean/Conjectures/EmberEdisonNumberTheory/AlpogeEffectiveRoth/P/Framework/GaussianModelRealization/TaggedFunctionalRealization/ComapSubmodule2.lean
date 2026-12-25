module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.AntitoneLim
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Shift2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.DepCondition
open SubmoduleSystem SubmoduleSystem.Sub
universe u
variable {R : Type} [CommRing R] {N : LatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N) in
def algebraMapIdentity (q : ℕ) : N.toSubmoduleSystem.Sub Unit := N.subInProof_45 q Unit

theorem antitoneInProof_5 : Antitone (algebraMapIdentity N) := fun _ _ h => antitoneGt (Nat.cast_le.2 h)

@[simp] theorem depConditionEq (q : ℕ) : (algebraMapIdentity N q).pow ι = N.subInProof_45 q ι := leAntisymmUnivIdentityEq q

def LimTendstoAtTopAntiData (B : N.toSubmoduleSystem.Sub ι) : Prop := Tendsto (fun q : ℕ => N.rel (N.subInProof_45 q ι) B) atTop (𝓝 0)

theorem tailsTendstoNatCastAtTopAtTop (h : N.lamInProof) {B : N.toSubmoduleSystem.Sub ι} (hB : B ∈ N.L ι) : LimTendstoAtTopAntiData B :=
  MeasuredSubmoduleSystem.CondSuccCondition.tendstoOfTendstoOfTendstoOfLeOfLe ((h.tails B hB).comp tendsto_natCast_atTop_atTop) (.of_forall fun _ => le_add_self)

theorem LimTendstoAtTopAntiData.comapSubmodule {B : N.toSubmoduleSystem.Sub κ} (hB : LimTendstoAtTopAntiData B) (t : Matrix κ ι R) : LimTendstoAtTopAntiData (B.comap t) :=
  MeasuredSubmoduleSystem.CondSuccCondition.tendstoOfTendstoOfTendstoOfLeOfLe hB (.of_forall fun q => by
    rw [← N.relIdentity_6]
    exact N.relBound_3 (shiftIdentitySupEqRightLe t q) B)

theorem LimTendstoAtTopAntiData.isOpenMemTarget {B : N.toSubmoduleSystem.Sub ι} (hB : LimTendstoAtTopAntiData B) : N.CondSuccCondition atTop (fun q : ℕ => B ⊔ N.subInProof_45 q ι) fun _ => B :=
  (MeasuredSubmoduleSystem.CondSuccCondition.lamInProof_2 (.of_forall fun _ => le_rfl)).degBoundInProof hB

variable (r : InlCondition N.toMeasuredSubmoduleSystem (algebraMapIdentity N)) {A B : N.toSubmoduleSystem.Sub ι} {C : N.toSubmoduleSystem.Sub κ}

def supIdentity (A : N.toSubmoduleSystem.Sub ι) : r.N.toSubmoduleSystem.Sub ι := r.lim fun _ => A

theorem supIdentityEqBot : supIdentity r (⊥ : N.toSubmoduleSystem.Sub ι) = ⊥ := r.bot ι

theorem supIdentityIdentity_9 (A B : N.toSubmoduleSystem.Sub ι) : supIdentity r (A ⊔ B) = supIdentity r A ⊔ supIdentity r B := r.sup antitone_const antitone_const

theorem supIdentityIdentity_24 (t : Matrix κ ι R) (A : N.toSubmoduleSystem.Sub ι) : supIdentity r (A.map t) = (supIdentity r A).map t := r.map t antitone_const

theorem supIdentityBound (h : A ≤ B) : supIdentity r A ≤ supIdentity r B := r.mono antitone_const antitone_const fun _ => h

theorem supIdentityIdentity_6 (U : N.toSubmoduleSystem.Sub Unit) : supIdentity r (U.pow ι) = (supIdentity r U).pow ι := by
  rw [univIdentity_12, univIdentity_12, Finset.apply_sup_eq_sup_comp (supIdentity r) (supIdentityIdentity_9 r) (supIdentityEqBot r)]
  exact Finset.sup_congr rfl fun j _ => supIdentityIdentity_24 r _ U

theorem supIdentityIdentity_15 (A : N.toSubmoduleSystem.Sub ι) (C : N.toSubmoduleSystem.Sub κ) : supIdentity r (A.directSum C) = (supIdentity r A).directSum (supIdentity r C) := by
  classical
  rw [directSumSubmodulesEqMatrix, directSumSubmodulesEqMatrix, supIdentityIdentity_9, supIdentityIdentity_24, supIdentityIdentity_24]

theorem antitoneAntitoneConstGt (A : N.toSubmoduleSystem.Sub ι) : SubAntiAntitoneTowData (algebraMapIdentity N) fun q => A ⊔ (algebraMapIdentity N q).pow ι :=
  supLeSupSpanBoundGt antitoneInProof_5 antitone_const

theorem supIdentityEqLim (A : N.toSubmoduleSystem.Sub ι) : supIdentity r A = r.lim fun q => A ⊔ (algebraMapIdentity N q).pow ι :=
  (r.limIdentity_3 antitoneInProof_5 antitone_const).symm

theorem relIdentity_55 (A : N.toSubmoduleSystem.Sub ι) (hB : LimTendstoAtTopAntiData B) : r.N.rel (supIdentity r A) (supIdentity r B) = N.rel A B := by
  rw [supIdentity, supIdentity, r.rel antitone_const antitone_const, lengthInProof]
  simp only [iInf_const, depConditionEq]
  refine le_antisymm (iSup_le fun q => N.relBound A le_sup_left) ?_
  have lim := Tendsto.const_add (⨆ q : ℕ, N.rel A (B ⊔ N.subInProof_45 q ι)) hB.isOpenMemTarget
  rw [add_zero] at lim
  exact ge_of_tendsto' lim fun q => (N.relBound_2 A (B ⊔ N.subInProof_45 q ι) B).trans
    (add_le_add (le_iSup (fun q : ℕ => N.rel A (B ⊔ N.subInProof_45 q ι)) q) le_rfl)

theorem supIdentityIff_2 (hB : LimTendstoAtTopAntiData B) : supIdentity r A ≤ supIdentity r B ↔ A ≤ B :=
  ⟨fun h => N.strict ((relIdentity_55 r A hB).symm.trans (r.N.rel_eq_zero_of_le h)), supIdentityBound r⟩

theorem supIdentityIdentity_28 (hA : LimTendstoAtTopAntiData A) (hB : LimTendstoAtTopAntiData B) : supIdentity r (A ⊓ B) = supIdentity r A ⊓ supIdentity r B := by
  refine le_antisymm (le_inf (supIdentityBound r inf_le_left) (supIdentityBound r inf_le_right)) ?_
  rw [supIdentityEqLim r A, supIdentityEqLim r B, ← r.inf (antitoneAntitoneConstGt A) (antitoneAntitoneConstGt B)]
  refine r.limBound ((antitoneAntitoneConstGt A).degreeOfLeN (antitoneAntitoneConstGt B)).anti antitone_const fun q => ?_
  simp only [depConditionEq]
  exact (hA.isOpenMemTarget.degreeOfLeN hB.isOpenMemTarget).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_sup_left)

theorem supIdentityIdentity_26 (t : Matrix κ ι R) (hC : LimTendstoAtTopAntiData C) : supIdentity r (C.comap t) = (supIdentity r C).comap t := by
  refine le_antisymm (comapSubmoduleIff.1 ((supIdentityIdentity_24 r t _).ge.trans (supIdentityBound r (comapSubmoduleLeB t C)))) ?_
  rw [supIdentityEqLim r C, ← r.comap t (antitoneAntitoneConstGt C)]
  refine r.limBound ((antitoneAntitoneConstGt C).comapSubmodule t).anti antitone_const fun q => ?_
  simp only [depConditionEq]
  exact MeasuredSubmoduleSystem.CondSuccCondition.tendstoOfTendstoOfTendstoOfLeOfLe hC.isOpenMemTarget
    (.of_forall fun _ => (N.relBound _ le_sup_left).trans (N.relBound_8 t _ _))

variable (h : N.lamInProof)
include h

theorem supIdentityIdentity_21 (t : Matrix κ ι R) (hA : A ∈ N.L ι) (hC : C ∈ N.L κ) :
    supIdentity r (A ⊓ C.comap t) = supIdentity r A ⊓ (supIdentity r C).comap t := by
  rw [supIdentityIdentity_28 r (tailsTendstoNatCastAtTopAtTop h hA) ((tailsTendstoNatCastAtTopAtTop h hC).comapSubmodule t), supIdentityIdentity_26 r t (tailsTendstoNatCastAtTopAtTop h hC)]

omit h in
theorem supClosedSupIdentity : SupClosed (supIdentity r '' (N.L ι : Set (N.toSubmoduleSystem.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).supClosed hA hB, supIdentityIdentity_9 r A B⟩

theorem infClosedSupIdentity : InfClosed (supIdentity r '' (N.L ι : Set (N.toSubmoduleSystem.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).infClosed hA hB, supIdentityIdentity_28 r (tailsTendstoNatCastAtTopAtTop h hA) (tailsTendstoNatCastAtTopAtTop h hB)⟩

def sublatticeSub_3 (ι : Type) [Fintype ι] : Sublattice (r.N.toSubmoduleSystem.Sub ι) :=
  ⟨supIdentity r '' (N.L ι : Set (N.toSubmoduleSystem.Sub ι)), supClosedSupIdentity r, infClosedSupIdentity r h⟩

theorem supIdentityMembership (hA : A ∈ N.L ι) : supIdentity r A ∈ sublatticeSub_3 r h ι := ⟨A, hA, rfl⟩

theorem surjectiveGtSublatticeSub : Function.Surjective fun A : N.L ι => (⟨_, supIdentityMembership r h A.2⟩ : sublatticeSub_3 r h ι) := by
  rintro ⟨_, A, hA, rfl⟩
  exact ⟨⟨A, hA⟩, rfl⟩

def sublatticeSub_6 (ι : Type) [Fintype ι] : N.L ι ≃o sublatticeSub_3 r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun A : N.L ι => (⟨_, supIdentityMembership r h A.2⟩ : sublatticeSub_3 r h ι))
    fun _ B => supIdentityIff_2 r (tailsTendstoNatCastAtTopAtTop h B.2)) (surjectiveGtSublatticeSub r h)

@[simp] theorem sublatticeSubEqSupIdentity_2 (A : N.L ι) : (sublatticeSub_6 r h ι A).1 = supIdentity r A.1 := rfl

def sublatticeSub_4 (s : ℝ) (ι : Type) [Fintype ι] : sublatticeSub_3 r h ι ≃o sublatticeSub_3 r h ι :=
  ((sublatticeSub_6 r h ι).symm.trans (N.shift s ι)).trans (sublatticeSub_6 r h ι)

theorem sublatticeSubIdentity (s : ℝ) (A : N.L ι) : sublatticeSub_4 r h s ι (sublatticeSub_6 r h ι A) = sublatticeSub_6 r h ι (N.shift s ι A) := by
  simp only [sublatticeSub_4, OrderIso.trans_apply, OrderIso.symm_apply_apply]

theorem sublatticeSubEqSupIdentity (s : ℝ) {S : sublatticeSub_3 r h ι} (A : N.L ι) (e : S.1 = supIdentity r A.1) :
    (sublatticeSub_4 r h s ι S).1 = supIdentity r (N.shift s ι A).1 := by
  rw [show S = sublatticeSub_6 r h ι A from Subtype.ext e, sublatticeSubIdentity, sublatticeSubEqSupIdentity_2]

theorem tMemSublatticeSub (S : ℕ → r.N.toSubmoduleSystem.Sub ι) (T : r.N.toSubmoduleSystem.Sub ι) (hS : ∀ n, S n ∈ sublatticeSub_3 r h ι)
    (lim : Tendsto (fun n => r.N.rel (S n) T + r.N.rel T (S n)) atTop (𝓝 0)) : T ∈ sublatticeSub_3 r h ι := by
  choose a ha e using hS
  have fwd : r.N.CondSuccCondition atTop S fun _ => T := .tendstoOfTendstoOfTendstoOfLeOfLe lim (.of_forall fun _ => le_self_add)
  have traceEqSum : r.N.CondSuccCondition atTop (fun _ => T) S := .tendstoOfTendstoOfTendstoOfLeOfLe lim (.of_forall fun _ => le_add_self)
  obtain ⟨b, hb⟩ := existsLimSig (fun n => (⟨a n, ha n⟩ : N.L ι)) fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [← relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h (ha n)), ← relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h (ha m)), e, e, ← ENNReal.add_halves ε]
    refine lt_of_le_of_lt ?_ (ENNReal.add_lt_add (hk m hm) (hk n hn))
    refine (add_le_add (r.N.relBound_2 _ T _) (r.N.relBound_2 _ T _)).trans_eq ?_
    ac_rfl
  have transferBind : r.N.CondSuccCondition atTop S fun _ => supIdentity r b.1 := .tendstoOfTendstoOfTendstoOfLeOfLe hb (.of_forall fun n => by
    rw [← e, relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h b.2)]
    exact le_self_add)
  have hAtTopEqOfForall : r.N.CondSuccCondition atTop (fun _ => supIdentity r b.1) S := .tendstoOfTendstoOfTendstoOfLeOfLe hb (.of_forall fun n => by
    rw [← e, relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h (ha n))]
    exact le_add_self)
  exact ⟨b.1, b.2, le_antisymm (r.N.eRealLeDeg (hAtTopEqOfForall.trans fwd)) (r.N.eRealLeDeg (traceEqSum.trans transferBind))⟩

def norm : LatticeSystem.{u} R where
  toCompleteMeasuredSubmoduleSystem := r.N
  o := supIdentity r N.o
  L ι _ := sublatticeSub_3 r h ι
  pow_mem ι _ := ⟨_, N.pow_mem ι, supIdentityIdentity_6 r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← supIdentityIdentity_6, relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h hA), relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h (N.pow_mem ι))]
    exact N.fin A hA
  inf_comap_mem t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.inf_comap_mem t A hA B hB, supIdentityIdentity_21 r h t hA hB⟩
  map_sup_mem t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.map_sup_mem t A hA B hB, by rw [supIdentityIdentity_9, supIdentityIdentity_24]⟩
  map_mem' t s htsImpl := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s htsImpl).1 A hA, supIdentityIdentity_24 r t A⟩,
      ⟨_, (N.map_mem' t s htsImpl).2 A hA, supIdentityIdentity_26 r s (tailsTendstoNatCastAtTopAtTop h hA)⟩]
  directSum_mem := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.directSum_mem A hA B hB, supIdentityIdentity_15 r A B⟩
  closed := tMemSublatticeSub r h
  shift s ι _ := sublatticeSub_4 r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (sublatticeSub_6 r h ι).surjective S
    rw [sublatticeSubIdentity, sublatticeSubIdentity, sublatticeSubIdentity, N.shift_add]
  rel_shift_shift s ι _ S T := by
    obtain ⟨A, rfl⟩ := (sublatticeSub_6 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatticeSub_6 r h ι).surjective T
    simp only [sublatticeSubIdentity, sublatticeSubEqSupIdentity_2]
    rw [relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h B.2), relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h (N.shift s ι B).2), N.rel_shift_shift]
  pow_le_shift_and_rel_eq s ι _ hs := by
    rw [sublatticeSubEqSupIdentity r h s ⟨_, N.pow_mem ι⟩ (supIdentityIdentity_6 r N.o).symm, ← supIdentityIdentity_6, relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h (N.pow_mem ι))]
    exact ⟨supIdentityBound r (N.pow_le_shift_and_rel_eq s ι hs).1, (N.pow_le_shift_and_rel_eq s ι hs).2⟩
  shift_map_sup s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (sublatticeSub_6 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatticeSub_6 r h κ).surjective T
    rw [sublatticeSubEqSupIdentity r h s ⟨_, N.map_sup_mem t A.1 A.2 B.1 B.2⟩ (by rw [supIdentityIdentity_9, supIdentityIdentity_24]; rfl), N.shift_map_sup,
      supIdentityIdentity_9, supIdentityIdentity_24, sublatticeSubIdentity, sublatticeSubIdentity, sublatticeSubEqSupIdentity_2, sublatticeSubEqSupIdentity_2]
  shift_inf_comap s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (sublatticeSub_6 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatticeSub_6 r h κ).surjective T
    rw [sublatticeSubEqSupIdentity r h s ⟨_, N.inf_comap_mem t A.1 A.2 B.1 B.2⟩ (supIdentityIdentity_21 r h t A.2 B.2).symm, N.shift_inf_comap,
      supIdentityIdentity_21 r h t (N.shift s ι A).2 (N.shift s κ B).2, sublatticeSubIdentity, sublatticeSubIdentity, sublatticeSubEqSupIdentity_2, sublatticeSubEqSupIdentity_2]
  shift_map_and_comap s ι κ _ _ _ t t' httImpl S := by
    obtain ⟨A, rfl⟩ := (sublatticeSub_6 r h ι).surjective S
    rw [sublatticeSubEqSupIdentity r h s ⟨_, (N.map_mem' t t' httImpl).1 A.1 A.2⟩ (supIdentityIdentity_24 r t A.1).symm,
      sublatticeSubEqSupIdentity r h s ⟨_, (N.map_mem' t t' httImpl).2 A.1 A.2⟩ (supIdentityIdentity_26 r t' (tailsTendstoNatCastAtTopAtTop h A.2)).symm,
      (N.shift_map_and_comap s t t' httImpl A).1, (N.shift_map_and_comap s t t' httImpl A).2, supIdentityIdentity_24,
      supIdentityIdentity_26 r t' (tailsTendstoNatCastAtTopAtTop h (N.shift s ι A).2), sublatticeSubIdentity, sublatticeSubEqSupIdentity_2]
    exact ⟨rfl, rfl⟩
  shift_directSum s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (sublatticeSub_6 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatticeSub_6 r h κ).surjective T
    rw [sublatticeSubEqSupIdentity r h s ⟨_, N.directSum_mem A.1 A.2 B.1 B.2⟩ (supIdentityIdentity_15 r A.1 B.1).symm, N.shift_directSum, supIdentityIdentity_15,
      sublatticeSubIdentity, sublatticeSubIdentity, sublatticeSubEqSupIdentity_2, sublatticeSubEqSupIdentity_2]

def topEqAlg : N.subsemiringDep (norm r h) where
  e ι _ := sublatticeSub_6 r h ι
  rel _ _ A B := relIdentity_55 r A.1 (tailsTendstoNatCastAtTopAtTop h B.2)
  o _ _ := Subtype.ext (supIdentityIdentity_6 r N.o)
  shift s _ _ A := (sublatticeSubIdentity r h s A).symm
  map t A _ _ := supIdentityIdentity_24 r t A.1
  comapSubmodule_2 t A B := supIdentityIdentity_21 r h t A.2 B.2
  directSumSubmodules A B := supIdentityIdentity_15 r A.1 B.1

end ArithmeticProofFramework.DepCondition
