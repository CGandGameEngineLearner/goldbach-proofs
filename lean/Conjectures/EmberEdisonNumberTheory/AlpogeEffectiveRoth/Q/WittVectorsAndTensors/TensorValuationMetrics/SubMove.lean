module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.SubIsClosedIInter
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset Filter
set_option linter.unusedSectionVars false

lemma aNonpos {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra hc
  have hr : 1 < x / y := (one_lt_div hy).2 (not_le.1 hc)
  have := ((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))
  rw [mul_zero] at this
  refine absurd (ge_of_tendsto' (b := 1) this fun n => ?_) (by norm_num)
  have hx : 0 < x := hy.trans (not_le.1 hc)
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  rw [mul_div_assoc', one_le_div (by positivity), pow_succ, mul_right_comm, div_pow]
  gcongr
  rw [div_le_iff₀ (by positivity)]; exact h n

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ : DerivationConstLinOrdCases K V → ℝ}

noncomputable def aevalIdentity (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  adjoinEqTop (x u = x v ∧ x u = x w)

noncomputable def g (φ : DerivationConstLinOrdCases K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (matrixInProof_26 (aevalIdentity K Bool u v w))) / Real.log 2
noncomputable def d (φ : DerivationConstLinOrdCases K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma submoduleAddSubmonoid.matrixBound_137 (h : submoduleAddSubmonoid φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (matrixInProof_26 (aevalIdentity K X u v w)) ≤ φ (matrixInProof_26 (aevalIdentity K Y u v w)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.finrankBound (MeasureSubgroupEquivCondition.sub' (fun _ => e) fun x => by simp [aevalIdentity])

lemma submoduleAddSubmonoid.matrixIdentity_852 (h : submoduleAddSubmonoid φ) (n u v w) :
    φ (matrixInProof_26 (aevalIdentity K (Fin n → X) u v w)) = φ (matrixInProof_26 (aevalIdentity K X u v w)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp [aevalIdentity, finrankEqSubmodule, prodIdentity, funext_iff, forall_and]

lemma submoduleAddSubmonoid.oneLeMatrix_3 (h : submoduleAddSubmonoid φ) [Nonempty X] (u v w) : 1 ≤ φ (matrixInProof_26 (aevalIdentity K X u v w)) :=
  h.logBound_2 _ (fun _ => Classical.arbitrary X) (by simp [aevalIdentity])

lemma submoduleAddSubmonoid.valueNonneg_17 (h : submoduleAddSubmonoid φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.oneLeMatrix_3 u v w)) (Real.log_nonneg one_le_two)
lemma submoduleAddSubmonoid.valueNonneg_14 (h : submoduleAddSubmonoid φ) (u v) : 0 ≤ d φ u v := h.valueNonneg_17 ..

lemma submoduleAddSubmonoid.matrixEqPow_5 (h : submoduleAddSubmonoid φ) (u v w) : φ (matrixInProof_26 (aevalIdentity K Bool u v w)) = 2 ^ g φ u v w := by
  rw [g, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.oneLeMatrix_3 u v w))]

lemma submoduleAddSubmonoid.aevalIdentityInl_6 (h : submoduleAddSubmonoid φ) [Nonempty X] (u v w) :
    φ (matrixInProof_26 (aevalIdentity K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.valueNonneg_17 u v w
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ g φ u v w) ^ n = (a ^ n) ^ g φ u v w := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (aNonpos (C := 2 ^ g φ u v w) 0 (by positivity) fun n => ?_)
    (aNonpos (C := 2 ^ g φ u v w) 0 (one_pos.trans_le (h.oneLeMatrix_3 u v w)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.matrixIdentity_852, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.matrixBound_137 (Y := Fin (k + 1) → Bool) (by simpa using h2) u v w).trans ?_
    rw [h.matrixIdentity_852, h.matrixEqPow_5, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.matrixBound_137 (X := Fin k → Bool) (by simpa using h1) u v w) (by positivity))
    rw [h.matrixIdentity_852, h.matrixEqPow_5, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma submoduleAddSubmonoid.matrixLePow_21 (h : submoduleAddSubmonoid φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (matrixInProof_26 (aevalIdentity K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Subsingleton.elim (aevalIdentity K X u v w) 0, h.zero]; positivity
  · rw [h.aevalIdentityInl_6, Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow (by positivity) hr (h.valueNonneg_17 ..)

lemma submoduleAddSubmonoid.powLeMatrix_11 (h : submoduleAddSubmonoid φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (matrixInProof_26 (aevalIdentity K X u v w)) := by
  have : Nonempty X := Fintype.card_pos_iff.1 (by
    have : (0:ℝ) < Fintype.card X := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast this)
  rw [h.aevalIdentityInl_6, Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow (by positivity) hr (h.valueNonneg_17 ..)

lemma indAllInProof {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma MeasureSubgroupEquivCondition.move (u v : V) (G : X → (V → Y) → K) : MeasureSubgroupEquivCondition (comapIdentity_2 u G) (kroneckerMapEqTrace (aevalIdentity K X u v v) (comapIdentity_2 v G)) := by
  classical
  by_cases huv : u = v
  · subst huv
    exact MeasureSubgroupEquivCondition.sub' (fun _ s => (s.1, s)) fun x => by simp [kroneckerMapEqTrace, aevalIdentity]
  · refine MeasureSubgroupEquivCondition.trans (T := comapIdentity_2 v fun (t : X) (z : V → X × Y) =>
      adjoinEqTop ((z u).1 = t) * G t fun w => (z w).2) ?_ ?_
    · exact MeasureSubgroupEquivCondition.comapIdentity_14 v (fun _ _ => (1:K)) fun z => by simp [comapIdentity_2]
    · exact MeasureSubgroupEquivCondition.sub' (fun w s => (if w = v then s.1 else s.2.1, s.1, s.2.2)) fun x => by
        simp [kroneckerMapEqTrace, aevalIdentity, comapIdentity_2, huv]

lemma submoduleAddSubmonoid.move (h : submoduleAddSubmonoid φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (matrixInProof_26 (comapIdentity_2 u G)) ≤ 2 ^ (r * d φ u v) * φ (matrixInProof_26 (comapIdentity_2 v G)) := by
  refine (h.finrankBound (MeasureSubgroupEquivCondition.move u v G)).trans ?_
  rw [h.mul']
  exact mul_le_mul_of_nonneg_right (h.matrixLePow_21 hr ..) (h.valueNonneg_3 _)

lemma orCommEq (u v) : d φ u v = d φ v u := by
  unfold d g; congr 4; ext x; simp only [aevalIdentity]; congr 1; grind

lemma submoduleAddSubmonoid.valueEqZero_35 (h : submoduleAddSubmonoid φ) (u) : d φ u u = 0 := by
  refine le_antisymm (indAllInProof ?_) (h.valueNonneg_14 ..)
  rw [d, ← h.matrixEqPow_5, Real.rpow_zero]
  convert h.logHeightLeFinrank_4 u fun _ : Bool => (1:K) using 3; ext; simp [aevalIdentity]

lemma submoduleAddSubmonoid.oneBound_66 (h : submoduleAddSubmonoid φ) (u v) : d φ u v ≤ 1 := by
  refine indAllInProof ?_
  rw [d, ← h.matrixEqPow_5, Real.rpow_one]
  refine (h.infinitePlaceLeLogHeight (fun (b : Bool) x => (if x u = b then 1 else 0) * if x v = b then 1 else 0)
    (fun x => ?_) (b := 1) fun b => ?_).trans (by simp)
  · simp only [aevalIdentity]; cases x u <;> cases x v <;> simp
  · refine le_trans ?_ (h.logHeightLeFinrank_4 v fun s => if s = b then 1 else 0)
    exact h.finrankBound (MeasureSubgroupEquivCondition.detLog u (fun s => if s = b then 1 else 0) (fun _ s => s) fun x => rfl)

lemma submoduleAddSubmonoid.triImpl (h : submoduleAddSubmonoid φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  refine indAllInProof ?_
  have := h.move (X := Bool) (r := 1) (by simp) u v fun s (z : V → Bool) => adjoinEqTop (s = z w)
  rw [Real.rpow_add two_pos, d, d, d, ← h.matrixEqPow_5 u w, ← h.matrixEqPow_5 v w]
  refine (h.finrankBound (MeasureSubgroupEquivCondition.sub' (fun _ s => (s, s)) fun x => by simp [aevalIdentity, comapIdentity_2])).trans
    (this.trans ?_)
  rw [one_mul, d]
  gcongr
  by_cases hvImpl : v = w
  · subst hvImpl
    exact (h.logHeightLeFinrank_4 v fun s : Bool × Bool => adjoinEqTop (s.1 = s.2)).trans (h.oneLeMatrix_3 ..)
  · exact h.finrankBound (MeasureSubgroupEquivCondition.sub' (fun t s => if t = w then s.2 else s.1) fun x => by
      simp [aevalIdentity, comapIdentity_2, hvImpl])

lemma submoduleAddSubmonoid.uNeFinrank (h : submoduleAddSubmonoid φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (matrixInProof_26 fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) := by
  refine (h.finrankBound (MeasureSubgroupEquivCondition.sumGt_2 p a fun i z => b (z q) i)).trans 
    ((h.move hr p q fun i z => b (z q) i).trans ?_)
  exact mul_le_of_le_one_right (by positivity) (h.logHeightLeFinrank_4 q fun s : X × Y => b s.2 s.1)

end MulUnusedSectionVarsTheory
