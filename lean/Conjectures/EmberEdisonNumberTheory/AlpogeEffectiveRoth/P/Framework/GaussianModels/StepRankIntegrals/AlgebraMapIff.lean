module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ExistsIsLUB
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.TendstoGtAtTop2

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.SubalgebraIsFractionRingCondition
open ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

def algebraMapIff (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.scale (-a) (T.o.pow ι)) ((fun b => T.scale (-b) (A b)) '' Set.Iic c)

theorem upperBoundsIff {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (algebraMapIff A a c) ↔ T.scale (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.scale (-b) (A b) ≤ U := by
  simp only [algebraMapIff, mem_upperBounds, Set.forall_mem_insert, Set.forall_mem_image, Set.mem_Iic]

theorem upperBoundsMembership (hA : ∀ b, T.IsPure (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.scale (-d) (T.o.pow ι) ∈ upperBounds (algebraMapIff A a c) :=
  upperBoundsIff.2 ⟨subAddCancelSubNonnegLe (neg_le_neg ha) hSSIdentityMem, fun b hb =>
    ((monotoneInProof _ (hA b).1 hSSIdentityMem).2 (hA b).2.1).trans (subAddCancelSubNonnegLe (neg_le_neg (hb.trans hc)) hSSIdentityMem)⟩

theorem existsIsLUB_4 (hA : ∀ b, T.IsPure (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (algebraMapIff A a c) N := by
  refine existsIsLUB ?_ (Set.mem_insert _ _) (hSTendstoMem _ (T.pow_mem ι))
    (upperBoundsMembership hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [toRealAddMem _, T.scale_mem_C _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem monotoneInProof_32 (hN : ∀ c, IsLUB (algebraMapIff A a c) (N c)) : Monotone N := fun _ y h =>
  (hN _).mono (hN y) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem eNNRealLeRel_5 (hA : ∀ b, T.IsPure (A b)) (hN : ∀ c, IsLUB (algebraMapIff A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.localRank (A y)) ≤ T.rel (N y) (N x) := by
  rw [← relEqENNReal_6 (hA y) (sub_nonneg.2 h), ← relIdentity_17 (hA y) (sub_nonneg.2 h),
    ← relEqENNReal (-y) (hA y).1 (toRealAddMem _), addIdentity_61, show -y + (y - x) = -x by ring]
  exact (T.relBound_3 ((upperBoundsIff.1 (hN y).1).2 y le_rfl) _).trans
    (T.relBound _ ((hN x).2 (upperBoundsMembership hA hx le_rfl)))

theorem relLeENNReal_8 (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (algebraMapIff A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.localRank (A x)) := by
  obtain ⟨h₁, h₂⟩ := upperBoundsIff.1 (hN x).1
  have le : N y ≤ N x ⊔ T.scale (-y) (A x) := by
    refine (hN y).2 (upperBoundsIff.2 ⟨le_sup_of_le_left h₁, fun b hb => ?_⟩)
    rcases le_total b x with hbx | hbx
    · exact le_sup_of_le_left (h₂ b hbx)
    · exact le_sup_of_le_right
        (((monotoneInProof _ (hA b).1 (hA x).1).2 (anti hbx)).trans (subAddCancelSubNonnegLe (neg_le_neg hb) (hA x).1))
  rw [← relEqENNReal_6 (hA x) (sub_nonneg.2 h), ← relEqENNReal (-y) (hA x).1 (T.scale_mem_C _ _ (hA x).1),
    ← singleEqMul _ _ (hA x).1, show -y + (y - x) = -x by ring]
  exact (T.relBound_3 le _).trans ((T.relIdentity_7 _ _).trans_le (T.relBound _ (h₂ x le_rfl)))

theorem antitoneGt_7 (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A) : Antitone fun b => T.localRank (A b) :=
  fun x _ h => eNNRealToRealMonoLe (hA x).2.1 (anti h) zero_le_one

theorem integralIdentityEqCard_2 (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (algebraMapIff A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toLatticeSystem.logIndex (N c) = a * Fintype.card ι + ∫ b in a..c, T.localRank (A b) := by
  have start : N a = T.scale (-a) (T.o.pow ι) :=
    le_antisymm ((hN a).2 (upperBoundsMembership hA le_rfl le_rfl)) ((hN a).1 (Set.mem_insert _ _))
  have main := subEqIntegral (V := fun c => T.toLatticeSystem.logIndex (N c)) (antitoneGt_7 hA anti) hc
    fun x y hx h => by
      have h₁ := eNNRealLeRel_5 hA hN hx h
      have h₂ := relLeENNReal_8 hA anti hN h
      rw [relEqENNReal_12 (hL y) (hL x) (monotoneInProof_32 hN h)] at h₁ h₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (integralIdentityBound (hL y) (hL x) (monotoneInProof_32 hN h)))).1 h₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 h₂⟩
  rw [start, integralIdentityIdentity_6 _ (T.pow_mem ι), LatticeSystem.integralIdentityEqZero] at main
  linarith
end Window

theorem stepEqIoc {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in a..0, (if b < 0 then m else 0) = ∫ _ in a..0, m :=
    intervalIntegral.integral_congr_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun b hb hb' => by
      rw [Set.uIoc_of_le ha] at hb'
      exact ite_eq_left (lt_of_le_of_ne hb'.2 hb))
  have h₂ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ _ in (0 : ℝ)..c, (0 : ℝ) :=
    intervalIntegral.integral_congr fun b hb => by
      rw [Set.uIcc_of_le hc] at hb
      exact ite_eq_right hb.1.not_gt
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) anti.intervalIntegrable anti.intervalIntegrable,
    h₁, h₂]
  simp

theorem isLUBEqIoi (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.scale (-a) (T.o.pow ι)) (Set.range fun b => T.scale (-b) (A b))) M ∧
      T.toLatticeSystem.logIndex M = ∫ b in Set.Ioi a, (T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using existsIsLUB_4 hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun x y h => by
    by_cases hy : y < 0
    · simp [hy, h.trans_lt hy]
    · simp only [hy, ite_false]
      positivity
  have lim := intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop
  obtain ⟨M, hM, lub, integralIdentity⟩ := isLUBEqV (a := fun j : ℕ => N j) (fun j => hL j)
    ((monotoneInProof_32 hN).comp Nat.mono_cast) (lim.congr fun j => by
      rw [integralIdentityEqCard_2 hA anti hL hN (ha.trans j.cast_nonneg), intervalIntegral.integral_sub
        (antitoneGt_7 hA anti).intervalIntegrable step.intervalIntegrable, stepEqIoc ha j.cast_nonneg step]
      ring)
  refine ⟨M, hM, ⟨?_, fun U hU => lub.2 (Set.forall_mem_range.2 fun j => (hN j).2
    (upperBounds_mono_set (Set.insert_subset_insert (Set.image_subset_range _ _)) hU))⟩, integralIdentity⟩
  rintro _ (rfl | ⟨b, rfl⟩)
  · exact ((hN (0 : ℕ)).1 (Set.mem_insert _ _)).trans (lub.1 ⟨0, rfl⟩)
  · exact ((upperBoundsIff.1 (hN ⌈b⌉₊).1).2 b (Nat.le_ceil b)).trans (lub.1 ⟨_, rfl⟩)

theorem rangeEqCard (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.SubSubConditionCondition (Set.range fun b => T.scale (-b) (A b)) n ∧
      T.toLatticeSystem.logIndex n = ∫ b, (T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hL hM integralIdentity using fun k : ℕ => isLUBEqIoi hA anti int (neg_nonpos.2 k.cast_nonneg)
  simp only [neg_neg] at hM
  have up : ∀ k b, T.scale (-b) (A b) ≤ M k := fun k b => (hM k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  have sFiniteInProof : Antitone M := fun k k' h => (hM k').2 <| by
    rintro _ (rfl | ⟨b, rfl⟩)
    exacts [(subAddCancelSubNonnegLe (Nat.cast_le.2 h) hSSIdentityMem).trans ((hM k).1 (Set.mem_insert _ _)), up k b]
  have lim := (aecover_Ioi (μ := volume) (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).integral_tendsto_of_countably_generated int
  obtain ⟨n, hn, ballContinuousAt, hScale_7⟩ := isGLBEqV hL sFiniteInProof (lim.congr fun k => (integralIdentity k).symm)
  refine ⟨n, hn, ⟨T.L_le_C ι hn, Set.forall_mem_range.2 fun b => ballContinuousAt.2 (Set.forall_mem_range.2 fun k => up k b),
    fun B hB le => sBound (T.L_le_C ι hn) hB fun k => (ballContinuousAt.1 ⟨k, rfl⟩).trans ((hM k).2 ?_)⟩, hScale_7⟩
  rintro _ (rfl | hb)
  exacts [le_sup_right, le_sup_of_le_left (le _ hb)]

end ArithmeticProofFramework.SubalgebraIsFractionRingCondition
