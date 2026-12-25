module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.BinaryForms.CeilAddLeCeilSubIntCastTheory
open RadialMetricAction L2Filtration
variable {L : Type*} [CompleteRankLattice L] {z z' : L2Filtration L}

def StepCondition_6 (z : L2Filtration L) : Prop := ∀ a, z.step a = z.step (⌈a⌉ : ℤ)

theorem StepCondition_6.existsComputableEffectiveCase (h : StepCondition_6 z) {R : ℕ} (low : z.step (-R) = ⊤) (high : z.step (R + 1) = ⊥) :
    LowStepFtopData z R where
  low a ha := top_unique (low.ge.trans (z.anti ha))
  high a ha := by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans high.le)

theorem StepCondition_6.stepIdentity_61 (h : StepCondition_6 z) (h' : StepCondition_6 z') (c : ℝ) :
    ⨆ a, z.step a ⊓ z'.step (c - a) = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  refine le_antisymm (iSup_le fun a => le_iSup_of_le ⌈a⌉ (inf_le_inf (h a).le ?_))
    (iSup_le fun a => le_iSup_of_le (a : ℝ) (inf_le_inf_left _ ?_))
  · have : ⌈c⌉ - ⌈a⌉ ≤ ⌈c - a⌉ := by
      have := Int.ceil_add_le (c - a) a
      rw [sub_add_cancel] at this
      linarith
    rw [h' (c - a)]
    exact z'.anti (Int.cast_le.2 this)
  · rw [h' (c - a), Int.ceil_sub_intCast]

theorem StepCondition_6.stepEqIcc (h : StepCondition_6 z) (h' : StepCondition_6 z') (c : ℝ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  rw [L2Filtration.stepEqIcc]
  simp only [h.stepIdentity_61 h']
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a => inf_le_inf_left _ (z'.anti ?_))
  · obtain ⟨c', low, high⟩ := exists_between (show (⌈c⌉ : ℝ) - 1 < c by linarith [Int.ceil_lt_add_one c])
    have statement_eq_proof_type : ⌈c'⌉ = ⌈c⌉ := Int.ceil_eq_iff.2 ⟨low, high.le.trans (Int.le_ceil c)⟩
    exact iInf₂_le_of_le c' high (by rw [statement_eq_proof_type])
  · exact Int.cast_le.2 (sub_le_sub_right (Int.ceil_mono (le_of_lt hc')) a)

theorem StepCondition_6.box (h : StepCondition_6 z) (h' : StepCondition_6 z') : StepCondition_6 (z ⊞₂ z') := fun c => by
  rw [h.stepEqIcc h', h.stepEqIcc h', Int.ceil_intCast]

theorem sumConst {R R' : ℝ} (h : LowStepFtopData z R) (h' : LowStepFtopData z' R') : LowStepFtopData (z ⊞₂ z') (R + R') where
  low c hc := by
    have := stepBoundInProof_3 z z' (-R) (c + R)
    rwa [h.low _ le_rfl, h'.low _ (by linarith), inf_idem, top_le_iff, show -R + (c + R) = c by ring] at this
  high c hc := by
    obtain ⟨c', low, high⟩ := exists_between hc
    rw [L2Filtration.stepEqIcc]
    refine bot_unique (iInf₂_le_of_le c' high (iSup_le fun a => ?_))
    rcases le_or_gt a R with ha | ha
    · rw [h'.high _ (by linarith), inf_bot_eq]
    · rw [h.high _ ha, bot_inf_eq]

private theorem posCastPosEq (a : ℝ) {n : ℕ} (hn : 0 < n) : ⌈(⌈a⌉ : ℝ) / n⌉ = ⌈a / n⌉ := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ pos, div_le_iff₀ pos]
  exact_mod_cast Int.ceil_le (z := k * n)

theorem StepCondition_6.aevalIff : StepCondition_6 (0 : L2Filtration L) := fun a => by
  simp only [stepEqBot, Int.cast_nonpos, Int.ceil_nonpos]

theorem StepCondition_6.smul (h : StepCondition_6 z) (n : ℕ) : StepCondition_6 ((n : ℝ≥0) • z) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, RadialMetricAction.valueEqZero_3]
    exact StepCondition_6.aevalIff
  · intro a
    have ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [stepBoundInProof ne, stepBoundInProof ne, h, h (_ / _), NNReal.coe_natCast, posCastPosEq a hn]

theorem StepCondition_6.natAbsInProof (h : StepCondition_6 z) (q : ℤ) : StepCondition_6 (z.shift q) := fun a => by
  rw [natAbsEqStep, natAbsEqStep, h, Int.ceil_sub_intCast, Int.cast_sub]

private theorem integralEqRange {g : ℝ → ℝ} (hg : ∀ a, g a = g (⌈a⌉ : ℤ))
    (int : ∀ a b, IntervalIntegrable g volume a b) (m : ℤ) (n : ℕ) :
    ∫ a in (m - n : ℝ)..m, g a = ∑ i ∈ Finset.range n, g (m - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le : (m - (n + 1 : ℕ) : ℝ) ≤ m - n := by push_cast; linarith
    have cell : EqOn g (fun _ => g (m - n)) (Ioc (m - (n + 1 : ℕ) : ℝ) (m - n)) := fun a ha => by
      have : ⌈a⌉ = m - n := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      rw [hg a, this, Int.cast_sub, Int.cast_natCast]
    rw [Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals (int _ (m - n)) (int _ _),
      add_comm, intervalIntegral.integral_of_le le, setIntegral_congr_fun measurableSet_Ioc cell,
      ← intervalIntegral.integral_of_le le]
    simp

theorem StepCondition_6.matrixEqRange_8 (h : StepCondition_6 z) {R : ℕ} (hR : LowStepFtopData z R) (y : L2Filtration L) :
    conePairing z y = -R * y.firstMoment + ∑ i ∈ Finset.range (2 * R), conePairing (ofLatticeElement (z.step (R - i))) y := by
  have := integralEqRange (g := fun a => conePairing (ofLatticeElement (z.step a)) y) (fun a => by rw [← h a])
    (intervalIntegrableGtMatrix z y) R (2 * R)
  rw [matrixIdentity_60 R.cast_nonneg (hR.low _ le_rfl) hR.high, ← Int.cast_natCast R, ← this]
  congr 2
  push_cast
  ring

theorem StepCondition_6.matrixEqRange_2 (h : StepCondition_6 z) {R : ℕ} (hR : LowStepFtopData z R) (S : L) :
    conePairing (ofLatticeElement S) z + R * val S = ∑ i ∈ Finset.range (2 * R), val (S ⊓ z.step (R - i)) := by
  simp only [matrixIdentity (ofLatticeElement S), h.matrixEqRange_8 hR, matrixIdentityEq, matrixIdentity_29, inf_comm S]
  ring

theorem StepCondition_6.addEqRange (h : StepCondition_6 z) {R : ℕ} (hR : LowStepFtopData z R) :
    z.firstMoment + R * totalRank L = ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
  simpa only [topIdentity_3, top_inf_eq, totalRank] using h.matrixEqRange_2 hR ⊤

private theorem rangeIdentity_130 (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have col : ∑ i ∈ Finset.range n, f (min i n) = ∑ i ∈ Finset.range n, f i :=
      Finset.sum_congr rfl fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have row : ∑ i ∈ Finset.range n, f (min n i) = ∑ i ∈ Finset.range n, f i := by simpa only [min_comm] using col
    have shift : ∑ i ∈ Finset.range n, (2 * ((n + 1 : ℕ) - i : ℝ) - 1) * f i =
        ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i + 2 * ∑ i ∈ Finset.range n, f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih, col, row, shift, min_self]
    push_cast
    ring

theorem StepCondition_6.powEqFinrank (h : StepCondition_6 z) {R : ℕ} (hR : LowStepFtopData z R) :
    radius z ^ 2 = R ^ 2 * totalRank L + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) := by
  have meet : ∀ i k : ℕ, z.step (R - i) ⊓ z.step (R - k) = z.step (R - (min i k : ℕ)) := fun i k => by
    rcases le_total i k with hik | hik
    · rw [min_eq_left hik, inf_eq_left.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
    · rw [min_eq_right hik, inf_eq_right.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
  have cardBound_2 : ∀ i : ℕ, conePairing (ofLatticeElement (z.step (R - i))) z =
      ∑ k ∈ Finset.range (2 * R), val (z.step (R - (min i k : ℕ))) - R * val (z.step (R - i)) := fun i => by
    simp only [← meet, ← h.matrixEqRange_2 hR, add_sub_cancel_right]
  have split : ∑ i ∈ Finset.range (2 * R), (2 * ((2 * R : ℕ) - i : ℝ) - 1) * val (z.step (R - i)) =
      ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) +
        2 * R * ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← matrixEqPow, h.matrixEqRange_8 hR]
  simp only [cardBound_2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [rangeIdentity_130 fun i => val (z.step (R - i)), split, ← h.addEqRange hR]
  ring

end ArithmeticProofFramework.BinaryForms.CeilAddLeCeilSubIntCastTheory
