module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ComapSubmodule2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.DepCondition
open SubmoduleSystem SubmoduleSystem.Sub
variable {N : LatticeSystem.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N ι) in
structure AntiAntitoneAntitoneConstData where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, shiftInProof N q ι ≤ a q

namespace AntiAntitoneAntitoneConstData
variable (A B : AntiAntitoneAntitoneConstData N ι) (C : AntiAntitoneAntitoneConstData N κ)

theorem antiTransLeGt : SubAntiAntitoneTowData (algebraMapIdentity N) fun q => (A.a q).1 := ⟨A.anti, fun q => (depConditionEq q).trans_le (A.ge q)⟩

def antiSupLeSup (a : ℕ → N.L ι) (h : Antitone a) : AntiAntitoneAntitoneConstData N ι where
  a q := a q ⊔ shiftInProof N q ι
  anti _ _ hq := sup_le_sup (h hq) (antitoneGt (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def numberFieldEqOne : AntiAntitoneAntitoneConstData N ι := ⟨fun q => shiftInProof N q ι, fun _ _ hq => antitoneGt (Nat.cast_le.2 hq), fun _ => le_rfl⟩

def supLeSupRightAnti (D : N.L ι) : AntiAntitoneAntitoneConstData N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

def memAnti {s : ℕ → N.toSubmoduleSystem.Sub ι} (hs : SubAntiAntitoneTowData (algebraMapIdentity N) s) (mem : ∀ q, s q ∈ N.L ι) : AntiAntitoneAntitoneConstData N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((depConditionEq q).ge.trans (hs.ge q))⟩

theorem supLeSupAntiGt (t : Matrix κ ι ℤ) : SubAntiAntitoneTowData (algebraMapIdentity N) fun q => (A.a q).1.map t ⊔ (C.a q).1 :=
  ⟨fun _ _ hq => sup_le_sup (monoIdentity t (A.antiTransLeGt.anti hq)) (C.antiTransLeGt.anti hq),
    fun q => (C.antiTransLeGt.ge q).trans le_sup_right⟩

def memAntiMatrix (t : Matrix κ ι ℤ) : AntiAntitoneAntitoneConstData N κ :=
  memAnti (A.supLeSupAntiGt C t) fun q => N.map_sup_mem t _ (A.a q).2 _ (C.a q).2

def elimFromRows (t : Matrix κ ι ℤ) : AntiAntitoneAntitoneConstData N ι :=
  memAnti (A.antiTransLeGt.degreeOfLeN (C.antiTransLeGt.comapSubmodule t)) fun q => N.inf_comap_mem t _ (A.a q).2 _ (C.a q).2

variable (r : InlCondition N.toMeasuredSubmoduleSystem (algebraMapIdentity N))

def mvPolynomialIffHyperfilter : r.N.toSubmoduleSystem.Sub ι := r.lim fun q => (A.a q).1

theorem limIdentity_13 (a : ℕ → N.L ι) (h : Antitone a) : (antiSupLeSup a h).mvPolynomialIffHyperfilter r = r.lim fun q => (a q).1 := by
  rw [← r.limIdentity_3 antitoneInProof_5 (A := fun q => (a q).1) h]
  simp only [depConditionEq]
  rfl

theorem botIdentity_35 : (numberFieldEqOne : AntiAntitoneAntitoneConstData N ι).mvPolynomialIffHyperfilter r = ⊥ := by
  rw [← r.bot, ← r.limIdentity_3 antitoneInProof_5 antitone_const]
  simp only [depConditionEq, bot_sup_eq]
  rfl

theorem supIdentityIdentity_16 (D : N.L ι) : (A.supLeSupRightAnti D).mvPolynomialIffHyperfilter r = A.mvPolynomialIffHyperfilter r ⊔ supIdentity r D.1 := r.sup A.antiTransLeGt.anti antitone_const

theorem antiSupEq (t : Matrix κ ι ℤ) : (A.memAntiMatrix C t).mvPolynomialIffHyperfilter r = (A.mvPolynomialIffHyperfilter r).map t ⊔ C.mvPolynomialIffHyperfilter r := by
  rw [mvPolynomialIffHyperfilter, mvPolynomialIffHyperfilter, mvPolynomialIffHyperfilter, ← r.map t A.antiTransLeGt.anti]
  exact r.sup (fun _ _ hq => monoIdentity t (A.antiTransLeGt.anti hq)) C.antiTransLeGt.anti

theorem comapSubmoduleIdentity_82 (t : Matrix κ ι ℤ) : (A.elimFromRows C t).mvPolynomialIffHyperfilter r = A.mvPolynomialIffHyperfilter r ⊓ (C.mvPolynomialIffHyperfilter r).comap t := by
  rw [mvPolynomialIffHyperfilter, mvPolynomialIffHyperfilter, mvPolynomialIffHyperfilter, ← r.comap t C.antiTransLeGt]
  exact r.inf A.antiTransLeGt (C.antiTransLeGt.comapSubmodule t)

theorem antitoneGtShift (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := fun _ _ hq => (N.shift s ι).monotone (A.anti hq)

def subInProof_167 (s : ℝ) : r.N.toSubmoduleSystem.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem limBoundAntiLe (s : ℝ) (h : A.mvPolynomialIffHyperfilter r ≤ B.mvPolynomialIffHyperfilter r) : A.subInProof_167 r s ≤ B.subInProof_167 r s := by
  refine r.limBound (A.antitoneGtShift s) (B.antitoneGtShift s) fun q => ?_
  refine MeasuredSubmoduleSystem.CondSuccCondition.tendstoOfTendstoOfTendstoOfLeOfLe (r.tendstoGtRel_5 A.antiTransLeGt.anti B.antiTransLeGt.anti h q) (.of_forall fun q' => ?_)
  rw [B.antiTransLeGt.limIdentity_3, ← N.rel_shift_shift s]
  exact N.relBound _ le_sup_left

theorem primeLeIcc (D : N.L ι) : ∃ b ∈ N.L ι, supIdentity r b = A.mvPolynomialIffHyperfilter r ⊔ supIdentity r D.1 := by
  obtain ⟨b, hb, le, lim⟩ := valuationSubringEqS (fun q => ((A.supLeSupRightAnti D).a q).2) (A.supLeSupRightAnti D).antiTransLeGt.anti D fun _ => le_sup_right
  refine ⟨b, hb, ?_⟩
  rw [← supIdentityIdentity_16]
  exact le_antisymm (r.mono antitone_const (A.supLeSupRightAnti D).antiTransLeGt.anti le)
    (r.limBound (A.supLeSupRightAnti D).antiTransLeGt.anti antitone_const fun q =>
      MeasuredSubmoduleSystem.CondSuccCondition.tendstoOfTendstoOfTendstoOfLeOfLe lim (.of_forall fun _ => N.relBound _ le_sup_left))

theorem relIdentity_79 : r.N.rel (A.mvPolynomialIffHyperfilter r) (B.mvPolynomialIffHyperfilter r) = ⨆ φ : ℕ, r.N.rel (A.mvPolynomialIffHyperfilter r) (B.mvPolynomialIffHyperfilter r ⊔ supIdentity r (N.subInProof_45 φ ι)) := by
  refine le_antisymm ?_ (iSup_le fun φ => r.N.relBound _ le_sup_left)
  rw [mvPolynomialIffHyperfilter, mvPolynomialIffHyperfilter, r.rel A.antiTransLeGt.anti B.antiTransLeGt.anti]
  refine iSup_mono fun q => ?_
  rw [supIdentity, ← r.sup B.antiTransLeGt.anti antitone_const,
    r.rel A.antiTransLeGt.anti fun _ _ h => sup_le_sup_right (B.antiTransLeGt.anti h) _]
  refine le_iSup_of_le q (iInf_mono fun q' => N.relBound _ ?_)
  simp only [depConditionEq, sup_assoc, sup_idem, le_refl]
end AntiAntitoneAntitoneConstData

variable (r : InlCondition N.toMeasuredSubmoduleSystem (algebraMapIdentity N))

theorem supClosedGt : SupClosed (Set.range fun A : AntiAntitoneAntitoneConstData N ι => A.mvPolynomialIffHyperfilter r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.memAntiMatrix B 1, by simp only [AntiAntitoneAntitoneConstData.antiSupEq, Sub.matrixEqS]⟩

theorem infClosedGt : InfClosed (Set.range fun A : AntiAntitoneAntitoneConstData N ι => A.mvPolynomialIffHyperfilter r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.elimFromRows B 1, by simp only [AntiAntitoneAntitoneConstData.comapSubmoduleIdentity_82, comapIffValuation_4]⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toSubmoduleSystem.Sub ι) :=
  ⟨Set.range fun A : AntiAntitoneAntitoneConstData N ι => A.mvPolynomialIffHyperfilter r, supClosedGt r, infClosedGt r⟩

theorem imCMembership (t : Matrix κ ι ℤ) {S : r.N.toSubmoduleSystem.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.memAntiMatrix .numberFieldEqOne t, by simp only [AntiAntitoneAntitoneConstData.antiSupEq, AntiAntitoneAntitoneConstData.botIdentity_35, sup_bot_eq]⟩

open Classical in
def finrankEqSubmodule (t : ℝ) (S : r.N.toSubmoduleSystem.Sub ι) : r.N.toSubmoduleSystem.Sub ι :=
  if h : ∃ A : AntiAntitoneAntitoneConstData N ι, A.mvPolynomialIffHyperfilter r = S then h.choose.subInProof_167 r (-t) else S

theorem diteEqLeftLeAntisymmEq (t : ℝ) (A : AntiAntitoneAntitoneConstData N ι) : finrankEqSubmodule r t (A.mvPolynomialIffHyperfilter r) = A.subInProof_167 r (-t) := by
  have h : ∃ B : AntiAntitoneAntitoneConstData N ι, B.mvPolynomialIffHyperfilter r = A.mvPolynomialIffHyperfilter r := ⟨A, rfl⟩
  rw [finrankEqSubmodule, dite_eq_left h]
  exact le_antisymm (AntiAntitoneAntitoneConstData.limBoundAntiLe r _ h.choose_spec.le) (AntiAntitoneAntitoneConstData.limBoundAntiLe r _ h.choose_spec.ge)

theorem supIdentityIdentity_19 (t : ℝ) (A : N.L ι) : finrankEqSubmodule r t (supIdentity r A.1) = supIdentity r (N.shift (-t) ι A).1 := by
  let B : AntiAntitoneAntitoneConstData N ι := .antiSupLeSup (fun _ => A) antitone_const
  rw [show supIdentity r A.1 = B.mvPolynomialIffHyperfilter r from (AntiAntitoneAntitoneConstData.limIdentity_13 r _ _).symm, diteEqLeftLeAntisymmEq]
  have e : ∀ q : ℕ, (N.shift (-t) ι (B.a q)).1 = (N.shift (-t) ι A).1 ⊔ N.subInProof_45 (q - -t) ι :=
    fun q => shiftIdentity_10 _ _ A
  refine le_antisymm (r.limBound_2 (B.antitoneGtShift _) antitone_const fun q => ⟨q + ⌈-t⌉₊, ?_⟩)
    (r.mono antitone_const (B.antitoneGtShift _) fun q => le_sup_left.trans (e q).ge)
  rw [e, depConditionEq]
  refine sup_le_sup_left (antitoneGt ?_) _
  push_cast
  linarith [Nat.le_ceil (-t)]

theorem appIdentity_8 (φ : ℝ) : finrankEqSubmodule r φ ((supIdentity r N.o).pow ι) = supIdentity r (N.subInProof_45 φ ι) := by
  rw [← supIdentityIdentity_6]
  exact supIdentityIdentity_19 r φ ⟨_, N.pow_mem ι⟩

theorem supIdentityIdentity (t φ : ℝ) (A : AntiAntitoneAntitoneConstData N ι) :
    finrankEqSubmodule r t (A.mvPolynomialIffHyperfilter r) ⊔ supIdentity r (N.subInProof_45 φ ι) = finrankEqSubmodule r t (A.mvPolynomialIffHyperfilter r ⊔ supIdentity r (N.subInProof_45 (φ - t) ι)) := by
  rw [← shiftIdentity_11 (φ - t), ← AntiAntitoneAntitoneConstData.supIdentityIdentity_16, diteEqLeftLeAntisymmEq, diteEqLeftLeAntisymmEq, AntiAntitoneAntitoneConstData.subInProof_167, AntiAntitoneAntitoneConstData.subInProof_167, supIdentity,
    ← r.sup (A := fun q => (N.shift (-t) ι (A.a q)).1) (A.antitoneGtShift _) antitone_const]
  refine congrArg _ (funext fun q => ?_)
  rw [show (A.supLeSupRightAnti (shiftInProof N (φ - t) ι)).a q = A.a q ⊔ shiftInProof N (φ - t) ι from rfl, shiftIdentity_10,
    show φ - t - -t = φ by ring]

variable (h : N.lamInProof)
include h

theorem valuedLeMultiplicative (S : ℕ → r.N.toSubmoduleSystem.Sub ι) (hS : ∀ n, S n ∈ sublatticeSub_3 r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ supIdentity r (N.subInProof_45 n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ supIdentity r (N.subInProof_45 n ι) = S n := by
  choose a ha e using hS
  have stepIdentity_8 : ∀ n, a n = a (n + 1) ⊔ N.subInProof_45 n ι := fun n => by
    have e' : supIdentity r (a n) = supIdentity r (a (n + 1) ⊔ N.subInProof_45 n ι) := by rw [supIdentityIdentity_9, e, e, ← step]
    exact le_antisymm
      ((supIdentityIff_2 r (tailsTendstoNatCastAtTopAtTop h ((N.L ι).supClosed (ha _) (shiftMem _)))).1 e'.le)
      ((supIdentityIff_2 r (tailsTendstoNatCastAtTopAtTop h (ha n))).1 e'.ge)
  have tow : SubAntiAntitoneTowData (algebraMapIdentity N) a := ⟨antitone_nat_of_succ_le fun q => le_sup_left.trans (stepIdentity_8 q).ge,
    fun q => (depConditionEq q).le.trans (le_sup_right.trans (stepIdentity_8 q).ge)⟩
  let A : AntiAntitoneAntitoneConstData N ι := .memAnti tow ha
  refine ⟨_, ⟨A, rfl⟩, fun n => ?_⟩
  rw [← shiftIdentity_11, ← AntiAntitoneAntitoneConstData.supIdentityIdentity_16, ← e]
  refine r.limIdentity_9 (A.supLeSupRightAnti _).antiTransLeGt.anti antitone_const n fun q hq => ?_
  change a q ⊔ N.subInProof_45 n ι = a n
  induction q, hq using Nat.le_induction with
  | base => exact sup_eq_left.2 ((depConditionEq n).ge.trans (tow.ge n))
  | succ q hq ih => rw [← ih, stepIdentity_8 q, sup_assoc, sup_eq_right.2 (antitoneGt (Nat.cast_le.2 hq))]

def nontrivialTensorProduct : ClosedSubmoduleSystem where
  toLatticeSystem := norm r h
  C ι _ := imC r ι
  L_le_C ι _ := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨.antiSupLeSup (fun _ => ⟨A, hA⟩) antitone_const, AntiAntitoneAntitoneConstData.limIdentity_13 r _ _⟩
  bot_mem' ι _ := ⟨.numberFieldEqOne, AntiAntitoneAntitoneConstData.botIdentity_35 r⟩
  map_mem_C t _ := imCMembership r t
  inf_comap_mem_C t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.elimFromRows B t, A.comapSubmoduleIdentity_82 B r t⟩
  directSum_mem_C S hS T hT := by
    classical
    rw [directSumSubmodulesEqMatrix]
    exact (imC r _).supClosed (imCMembership r _ hS) (imCMembership r _ hT)
  scale t _ _ := finrankEqSubmodule r t
  scale_mem_C t ι _ := by
    rintro _ ⟨A, rfl⟩
    exact ⟨.antiSupLeSup _ (A.antitoneGtShift (-t)), (AntiAntitoneAntitoneConstData.limIdentity_13 r _ _).trans (diteEqLeftLeAntisymmEq r t A).symm⟩
  scale_eq_shift_neg t ι _ S := by
    obtain ⟨A, rfl⟩ := (sublatticeSub_6 r h ι).surjective S
    exact (supIdentityIdentity_19 r t A).trans (sublatticeSubEqSupIdentity r h (-t) A rfl).symm
  scale_le t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    refine (diteEqLeftLeAntisymmEq r t A).trans_le (r.mono (A.antitoneGtShift _) A.antiTransLeGt.anti fun q => ?_)
    have := h.chain t ht ι (N.shift (-t) ι (A.a q))
    rwa [← N.shift_add, add_neg_cancel, shiftEqA] at this
  scale_sup_scale t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    exact (congrArg _ (appIdentity_8 r φ)).trans ((supIdentityIdentity r t φ A).trans (congrArg (fun X => finrankEqSubmodule r t (_ ⊔ X)) (appIdentity_8 r _).symm))
  sup_scale_mem_L φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.primeLeIcc r (shiftInProof N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (appIdentity_8 r φ).symm)⟩
  rel_eq_iSup_rel_sup_scale := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    refine (A.relIdentity_79 B r).trans (iSup_congr fun φ => ?_)
    rw [← appIdentity_8, ← r.N.relIdentity, ← sup_assoc]
    rfl
  limit S hS step := by
    obtain ⟨T, hT, e⟩ := valuedLeMultiplicative r h S hS fun n => (step n).trans (congrArg _ (appIdentity_8 r n))
    exact ⟨T, hT, fun n => (congrArg _ (appIdentity_8 r n)).trans (e n)⟩
  tails := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    refine (h.tails A hA).congr fun φ => ?_
    rw [← relIdentity_55 r A (tailsTendstoNatCastAtTopAtTop h (shiftMem _)), ← relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h hA), ← appIdentity_8, ← appIdentity_8]
    rfl

end ArithmeticProofFramework.DepCondition
