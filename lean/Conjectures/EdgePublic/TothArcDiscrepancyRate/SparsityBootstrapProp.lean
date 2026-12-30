import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapBase

open Finset Matrix
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
  (ZPt linfDist boxZ linfDist_self linfDist_comm linfDist_triangle mem_boxZ_iff card_boxZ)
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
  (eVecT torusDist torusDist_self torusDist_comm torusDist_triangle)
open Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
open Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy

/-! ## Section 1: Exposure Probability Helpers and Physical/Localized Propagation -/

theorem sum_expProb_mul (d l N : ℕ) (p q : ℝ) (T : Finset (X d l)) (F : Exposure d l N → ℝ) :
    ∑ ex : Exposure d l N, expProb d l N p q T ex * F ex =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg * F (extractExposure d l N T cfg.1 cfg.2) := by
  unfold expProb
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro cfg _
  trans ∑ ex : Exposure d l N,
      if ex = extractExposure d l N T cfg.1 cfg.2 then
        jointWeight d l N p q cfg * F (extractExposure d l N T cfg.1 cfg.2)
      else 0
  · apply Finset.sum_congr rfl
    intro ex _
    by_cases h : extractExposure d l N T cfg.1 cfg.2 = ex
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp

theorem expProb_nonneg (d l N : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (T : Finset (X d l)) (ex : Exposure d l N) :
    0 ≤ expProb d l N p q T ex := by
  unfold expProb
  exact Finset.sum_nonneg fun cfg _ => by
    split_ifs
    · exact jointWeight_nonneg d l N hp0 hp1 hq0 hq1 cfg
    · exact le_rfl

theorem sum_expProb_eq_one (d l N : ℕ) (p q : ℝ) (T : Finset (X d l)) :
    ∑ ex : Exposure d l N, expProb d l N p q T ex = 1 := by
  have h := sum_expProb_mul d l N p q T (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h, sum_jointWeight_eq_one]

theorem expProb_eq_zero_of_not_valid (d l N : ℕ) (p q : ℝ) (T : Finset (X d l))
    {ex : Exposure d l N} (hnot : ¬ isValidExposure d l N T ex) :
    expProb d l N p q T ex = 0 := by
  unfold expProb
  apply Finset.sum_eq_zero; intro cfg _
  rw [ite_eq_right_iff]; intro heq
  exact absurd (heq ▸ extractExposure_valid d l N T cfg.1 cfg.2) hnot

/-- Extend a function on `H0 ex` by `0` outside `expHoles ex 0`. -/
noncomputable def extH0 {d l N : ℕ} (ex : Exposure d l N) (w : H0 ex → ℝ) (z : X d l) : ℝ :=
  if hz : z ∈ expHoles ex 0 then w ⟨z, hz⟩ else 0

/-- Single chronological physical-time step operator on `X d l → ℝ`. -/
noncomputable def physStep {d l N : ℕ} (ex : Exposure d l N) (p : ℝ)
    (m : Fin (M_steps d l N)) (v : X d l → ℝ) : X d l → ℝ :=
  match ex.revealed m with
  | none => swapStepOp (stepEdges d l N m).1 (stepEdges d l N m).2 p v
  | some true => fun z => v (Equiv.swap (stepEdges d l N m).1 (stepEdges d l N m).2 z)
  | some false => v

/-- Indicator mask onto the `L^inf` torus ball `B_inf(x, A)`. -/
def ballMask (d l A : ℕ) (x : X d l) (v : X d l → ℝ) (z : X d l) : ℝ :=
  if torusDist d (l + 3) x z ≤ A then v z else 0

/-- Unlocalized physical-time propagation along a list of chronological steps. -/
noncomputable def applyPhysSteps {d l N : ℕ} (ex : Exposure d l N) (p : ℝ) :
    List (Fin (M_steps d l N)) → (X d l → ℝ) → (X d l → ℝ)
  | [], v => v
  | m :: rest, v => applyPhysSteps ex p rest (physStep ex p m v)

/-- Killed localized physical-time propagation inside `B_inf(x, A)` along a list of steps. -/
noncomputable def applyLocSteps {d l N : ℕ} (ex : Exposure d l N) (p : ℝ) (A : ℕ) (x : X d l) :
    List (Fin (M_steps d l N)) → (X d l → ℝ) → (X d l → ℝ)
  | [], v => ballMask d l A x v
  | m :: rest, v =>
      applyLocSteps ex p A x rest (ballMask d l A x (physStep ex p m (ballMask d l A x v)))

/-- Cumulative L2 dissipation `2 p (1 - p) (v u - v w)^2` over unrevealed steps in a list. -/
noncomputable def stepL2Diss {d l N : ℕ} (ex : Exposure d l N) (p : ℝ) :
    List (Fin (M_steps d l N)) → (X d l → ℝ) → ℝ
  | [], _ => 0
  | m :: rest, v =>
      (if ex.revealed m = none then
        2 * p * (1 - p) * (v (stepEdges d l N m).1 - v (stepEdges d l N m).2) ^ 2
      else 0) + stepL2Diss ex p rest (physStep ex p m v)

/-- Indicator vector `1_x` on `X d l`. -/
def deltaVec {d l : ℕ} (x : X d l) (z : X d l) : ℝ := if z = x then 1 else 0

lemma ballMask_idem (d l A : ℕ) (x : X d l) (v : X d l → ℝ) :
    ballMask d l A x (ballMask d l A x v) = ballMask d l A x v := by
  funext z; unfold ballMask; split_ifs <;> rfl

lemma ballMask_selfAdj (d l A : ℕ) (x : X d l) (u v : X d l → ℝ) :
    ∑ z : X d l, ballMask d l A x u z * v z = ∑ z : X d l, u z * ballMask d l A x v z := by
  apply Finset.sum_congr rfl; intro z _; unfold ballMask; split_ifs <;> ring

lemma ballMask_nonneg {d l A : ℕ} {x : X d l} {v : X d l → ℝ} (hv : ∀ z, 0 ≤ v z) (z : X d l) :
    0 ≤ ballMask d l A x v z := by
  unfold ballMask; split_ifs; exact hv z; exact le_rfl

lemma ballMask_le {d l A : ℕ} {x : X d l} {v : X d l → ℝ} (hv : ∀ z, 0 ≤ v z) (z : X d l) :
    ballMask d l A x v z ≤ v z := by
  unfold ballMask; split_ifs; exact le_rfl; exact hv z

lemma ballMask_mono {d l A : ℕ} {x : X d l} {u v : X d l → ℝ}
    (huv : ∀ z, u z ≤ v z) (z : X d l) :
    ballMask d l A x u z ≤ ballMask d l A x v z := by
  unfold ballMask; split_ifs; exact huv z; exact le_rfl

lemma ballMask_l2_le (d l A : ℕ) (x : X d l) (v : X d l → ℝ) :
    ∑ z : X d l, (ballMask d l A x v z) ^ 2 ≤ ∑ z : X d l, (v z) ^ 2 :=
  Finset.sum_le_sum fun z _ => by unfold ballMask; split_ifs; exact le_rfl; rw [zero_pow two_ne_zero]; exact sq_nonneg (v z)

lemma physStep_selfAdj {d l N : ℕ} (ex : Exposure d l N) (p : ℝ) (m : Fin (M_steps d l N))
    (u v : X d l → ℝ) :
    ∑ z : X d l, physStep ex p m u z * v z = ∑ z : X d l, u z * physStep ex p m v z := by
  unfold physStep
  cases ex.revealed m with
  | none =>
    dsimp only
    set a := (stepEdges d l N m).1
    set b := (stepEdges d l N m).2
    have hab : a ≠ b := stepEdges_ne d l N m
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)]
    conv_rhs => rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)]
    have hrest : ∑ z ∈ (univ.erase a).erase b, swapStepOp a b p u z * v z =
        ∑ z ∈ (univ.erase a).erase b, u z * swapStepOp a b p v z :=
      Finset.sum_congr rfl fun z hz => by
        simp [swapStepOp, ne_of_mem_erase (mem_of_mem_erase hz), ne_of_mem_erase hz]
    rw [hrest]
    simp only [swapStepOp, ↓reduceIte, hab.symm]; ring
  | some b =>
    cases b
    · rfl
    · let sw := Equiv.swap (stepEdges d l N m).1 (stepEdges d l N m).2
      have hsw := Fintype.sum_equiv sw (fun z => u (sw z) * v z) (fun z => u z * v (sw z))
        (fun z => by simp [sw])
      exact hsw

lemma physStep_mono {d l N : ℕ} (ex : Exposure d l N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : Fin (M_steps d l N)) {u v : X d l → ℝ} (huv : ∀ z, u z ≤ v z) (z : X d l) :
    physStep ex p m u z ≤ physStep ex p m v z := by
  unfold physStep
  cases ex.revealed m with
  | none =>
    dsimp only; unfold swapStepOp
    split_ifs <;> [nlinarith [huv (stepEdges d l N m).1, huv (stepEdges d l N m).2];
      nlinarith [huv (stepEdges d l N m).1, huv (stepEdges d l N m).2]; exact huv z]
  | some b => cases b <;> [exact huv z; exact huv _]

lemma physStep_nonneg {d l N : ℕ} (ex : Exposure d l N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : Fin (M_steps d l N)) {v : X d l → ℝ} (hv : ∀ z, 0 ≤ v z) (z : X d l) :
    0 ≤ physStep ex p m v z := by
  have h0 : physStep ex p m (fun _ => 0) z = 0 := by
    unfold physStep; cases ex.revealed m with
    | none => simp [swapStepOp]
    | some b => cases b <;> rfl
  rw [← h0]; exact physStep_mono ex hp0 hp1 m hv z

lemma physStep_le_const {d l N : ℕ} (ex : Exposure d l N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : Fin (M_steps d l N)) {c : ℝ} {v : X d l → ℝ} (hv : ∀ z, v z ≤ c) (z : X d l) :
    physStep ex p m v z ≤ c := by
  have hc : physStep ex p m (fun _ => c) z = c := by
    unfold physStep; cases ex.revealed m with
    | none => dsimp only; unfold swapStepOp; split_ifs <;> ring
    | some b => cases b <;> rfl
  rw [← hc]; exact physStep_mono ex hp0 hp1 m hv z

lemma physStep_sum {d l N : ℕ} (ex : Exposure d l N) (p : ℝ) (m : Fin (M_steps d l N))
    (v : X d l → ℝ) :
    ∑ z : X d l, physStep ex p m v z = ∑ z : X d l, v z := by
  have h1 : ∀ w : X d l → ℝ, ∑ z : X d l, w z = ∑ z : X d l, w z * (1 : ℝ) := fun _ => by simp
  rw [h1, physStep_selfAdj]
  apply Finset.sum_congr rfl; intro z _
  have hc : physStep ex p m (fun _ => (1 : ℝ)) z = 1 := by
    unfold physStep; cases ex.revealed m with
    | none => dsimp only; unfold swapStepOp; split_ifs <;> ring
    | some b => cases b <;> rfl
  rw [hc, mul_one]

lemma physStep_l2_diff {d l N : ℕ} (ex : Exposure d l N) (p : ℝ) (m : Fin (M_steps d l N))
    (v : X d l → ℝ) :
    (∑ z : X d l, (v z) ^ 2) - (∑ z : X d l, (physStep ex p m v z) ^ 2) =
      if ex.revealed m = none then
        2 * p * (1 - p) * (v (stepEdges d l N m).1 - v (stepEdges d l N m).2) ^ 2
      else 0 := by
  unfold physStep
  cases h : ex.revealed m with
  | none =>
    simp only [↓reduceIte]
    exact l2_dissipation_swapStep (stepEdges_ne d l N m) p v
  | some b =>
    simp only [reduceCtorEq, ↓reduceIte]
    cases b
    · simp
    · rw [l2_norm_perm_invariant (Equiv.swap (stepEdges d l N m).1 (stepEdges d l N m).2) v, sub_self]

lemma physStep_l2_le {d l N : ℕ} (ex : Exposure d l N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : Fin (M_steps d l N)) (v : X d l → ℝ) :
    ∑ z : X d l, (physStep ex p m v z) ^ 2 ≤ ∑ z : X d l, (v z) ^ 2 := by
  have hd := physStep_l2_diff ex p m v
  have hnn : 0 ≤ if ex.revealed m = none then
      2 * p * (1 - p) * (v (stepEdges d l N m).1 - v (stepEdges d l N m).2) ^ 2 else 0 := by
    split_ifs
    · have : 0 ≤ 1 - p := by linarith
      positivity
    · exact le_rfl
  linarith

lemma applyPhysSteps_append {d l N : ℕ} (ex : Exposure d l N) (p : ℝ)
    (L₁ L₂ : List (Fin (M_steps d l N))) (v : X d l → ℝ) :
    applyPhysSteps ex p (L₁ ++ L₂) v = applyPhysSteps ex p L₂ (applyPhysSteps ex p L₁ v) := by
  induction L₁ generalizing v with
  | nil => rfl
  | cons m rest ih => exact ih _

lemma applyLocSteps_ballMask {d l N : ℕ} (ex : Exposure d l N) (p : ℝ) (A : ℕ) (x : X d l)
    (L : List (Fin (M_steps d l N))) (v : X d l → ℝ) :
    applyLocSteps ex p A x L (ballMask d l A x v) = applyLocSteps ex p A x L v := by
  cases L with
  | nil => exact ballMask_idem d l A x v
  | cons m rest => simp only [applyLocSteps, ballMask_idem]

lemma applyLocSteps_append {d l N : ℕ} (ex : Exposure d l N) (p : ℝ) (A : ℕ) (x : X d l)
    (L₁ L₂ : List (Fin (M_steps d l N))) (v : X d l → ℝ) :
    applyLocSteps ex p A x (L₁ ++ L₂) v = applyLocSteps ex p A x L₂ (applyLocSteps ex p A x L₁ v) := by
  induction L₁ generalizing v with
  | nil => exact (applyLocSteps_ballMask ex p A x L₂ v).symm
  | cons m rest ih => exact ih _

lemma applyPhysSteps_dual {d l N : ℕ} (ex : Exposure d l N) (p : ℝ)
    (L : List (Fin (M_steps d l N))) (u v : X d l → ℝ) :
    ∑ z : X d l, applyPhysSteps ex p L u z * v z =
      ∑ z : X d l, u z * applyPhysSteps ex p L.reverse v z := by
  induction L generalizing u v with
  | nil => rfl
  | cons m rest ih =>
    simp only [applyPhysSteps, List.reverse_cons, applyPhysSteps_append]
    rw [ih (physStep ex p m u) v, physStep_selfAdj]

lemma applyLocSteps_dual {d l N : ℕ} (ex : Exposure d l N) (p : ℝ) (A : ℕ) (x : X d l)
    (L : List (Fin (M_steps d l N))) (u v : X d l → ℝ) :
    ∑ z : X d l, applyLocSteps ex p A x L u z * v z =
      ∑ z : X d l, u z * applyLocSteps ex p A x L.reverse v z := by
  induction L generalizing u v with
  | nil => exact ballMask_selfAdj d l A x u v
  | cons m rest ih =>
    simp only [applyLocSteps, List.reverse_cons, applyLocSteps_append]
    rw [ih _ v, ballMask_selfAdj, physStep_selfAdj, ballMask_selfAdj]
    congr 1; funext z; rw [ballMask_idem]

lemma applyPhysSteps_mono {d l N : ℕ} (ex : Exposure d l N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (L : List (Fin (M_steps d l N))) {u v : X d l → ℝ} (huv : ∀ z, u z ≤ v z) (z : X d l) :
    applyPhysSteps ex p L u z ≤ applyPhysSteps ex p L v z := by
  induction L generalizing u v with
  | nil => exact huv z
  | cons m rest ih => exact ih (physStep_mono ex hp0 hp1 m huv)

lemma applyPhysSteps_nonneg {d l N : ℕ} (ex : Exposure d l N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (L : List (Fin (M_steps d l N))) {v : X d l → ℝ} (hv : ∀ z, 0 ≤ v z) (z : X d l) :
    0 ≤ applyPhysSteps ex p L v z := by
  induction L generalizing v with
  | nil => exact hv z
  | cons m rest ih => exact ih (physStep_nonneg ex hp0 hp1 m hv)

lemma applyPhysSteps_le_const {d l N : ℕ} (ex : Exposure d l N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (L : List (Fin (M_steps d l N))) {c : ℝ} {v : X d l → ℝ} (hv : ∀ z, v z ≤ c) (z : X d l) :
    applyPhysSteps ex p L v z ≤ c := by
  induction L generalizing v with
  | nil => exact hv z
  | cons m rest ih => exact ih (physStep_le_const ex hp0 hp1 m hv)

lemma applyPhysSteps_sum {d l N : ℕ} (ex : Exposure d l N) (p : ℝ)
    (L : List (Fin (M_steps d l N))) (v : X d l → ℝ) :
    ∑ z : X d l, applyPhysSteps ex p L v z = ∑ z : X d l, v z := by
  induction L generalizing v with
  | nil => rfl
  | cons m rest ih => rw [applyPhysSteps, ih, physStep_sum]

lemma applyLocSteps_nonneg {d l N : ℕ} (ex : Exposure d l N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : ℕ) (x : X d l) (L : List (Fin (M_steps d l N))) {v : X d l → ℝ} (hv : ∀ z, 0 ≤ v z)
    (z : X d l) : 0 ≤ applyLocSteps ex p A x L v z := by
  induction L generalizing v with
  | nil => exact ballMask_nonneg hv z
  | cons m rest ih =>
    exact ih (ballMask_nonneg (physStep_nonneg ex hp0 hp1 m (ballMask_nonneg hv)))

lemma applyLocSteps_le_const {d l N : ℕ} (ex : Exposure d l N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : ℕ) (x : X d l) (L : List (Fin (M_steps d l N))) {c : ℝ} (hc : 0 ≤ c)
    {v : X d l → ℝ} (hv : ∀ z, v z ≤ c) (z : X d l) :
    applyLocSteps ex p A x L v z ≤ c := by
  induction L generalizing v with
  | nil => exact (ballMask_mono hv z).trans (by unfold ballMask; split_ifs <;> linarith)
  | cons m rest ih =>
    refine ih (fun w => (ballMask_mono (physStep_le_const ex hp0 hp1 m
      (fun u => (ballMask_mono hv u).trans (by unfold ballMask; split_ifs <;> linarith))) w).trans
      (by unfold ballMask; split_ifs <;> linarith))

lemma applyLocSteps_le_applyPhysSteps {d l N : ℕ} (ex : Exposure d l N) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (A : ℕ) (x : X d l) (L : List (Fin (M_steps d l N)))
    {v : X d l → ℝ} (hv : ∀ z, 0 ≤ v z) (z : X d l) :
    applyLocSteps ex p A x L v z ≤ applyPhysSteps ex p L v z := by
  induction L generalizing v with
  | nil => exact ballMask_le hv z
  | cons m rest ih =>
    have h1 : ∀ w, ballMask d l A x (physStep ex p m (ballMask d l A x v)) w ≤ physStep ex p m v w :=
      fun w => (ballMask_le (physStep_nonneg ex hp0 hp1 m (ballMask_nonneg hv)) w).trans
        (physStep_mono ex hp0 hp1 m (ballMask_le hv) w)
    have hnn : ∀ w, 0 ≤ ballMask d l A x (physStep ex p m (ballMask d l A x v)) w :=
      ballMask_nonneg (physStep_nonneg ex hp0 hp1 m (ballMask_nonneg hv))
    exact (ih hnn).trans (applyPhysSteps_mono ex hp0 hp1 rest h1 z)

lemma applyLocSteps_supp_ball {d l N : ℕ} (ex : Exposure d l N) (p : ℝ) (A : ℕ) (x : X d l)
    (L : List (Fin (M_steps d l N))) (v : X d l → ℝ) {z : X d l}
    (hz : A < torusDist d (l + 3) x z) :
    applyLocSteps ex p A x L v z = 0 := by
  induction L generalizing v with
  | nil => simp [applyLocSteps, ballMask, show ¬ torusDist d (l + 3) x z ≤ A by omega]
  | cons m rest ih => exact ih _

lemma applyLocSteps_sum_le {d l N : ℕ} (ex : Exposure d l N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : ℕ) (x : X d l) (L : List (Fin (M_steps d l N))) {v : X d l → ℝ} (hv : ∀ z, 0 ≤ v z) :
    ∑ z : X d l, applyLocSteps ex p A x L v z ≤ ∑ z : X d l, v z := by
  calc ∑ z : X d l, applyLocSteps ex p A x L v z
      ≤ ∑ z : X d l, applyPhysSteps ex p L v z :=
        Finset.sum_le_sum fun z _ => applyLocSteps_le_applyPhysSteps ex hp0 hp1 A x L hv z
    _ = ∑ z : X d l, v z := applyPhysSteps_sum ex p L v

lemma applyLocSteps_l2_le {d l N : ℕ} (ex : Exposure d l N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : ℕ) (x : X d l) (L : List (Fin (M_steps d l N))) (v : X d l → ℝ) :
    ∑ z : X d l, (applyLocSteps ex p A x L v z) ^ 2 ≤ ∑ z : X d l, (v z) ^ 2 := by
  induction L generalizing v with
  | nil => exact ballMask_l2_le d l A x v
  | cons m rest ih =>
    exact (ih _).trans ((ballMask_l2_le d l A x _).trans
      ((physStep_l2_le ex hp0 hp1 m _).trans (ballMask_l2_le d l A x v)))

lemma applyPhysSteps_l2_le {d l N : ℕ} (ex : Exposure d l N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (L : List (Fin (M_steps d l N))) (v : X d l → ℝ) :
    ∑ z : X d l, (applyPhysSteps ex p L v z) ^ 2 ≤ ∑ z : X d l, (v z) ^ 2 := by
  induction L generalizing v with
  | nil => exact le_rfl
  | cons m rest ih => exact (ih _).trans (physStep_l2_le ex hp0 hp1 m v)

lemma stepL2Diss_eq {d l N : ℕ} (ex : Exposure d l N) (p : ℝ)
    (L : List (Fin (M_steps d l N))) (v : X d l → ℝ) :
    stepL2Diss ex p L v = (∑ z : X d l, (v z) ^ 2) - (∑ z : X d l, (applyPhysSteps ex p L v z) ^ 2) := by
  induction L generalizing v with
  | nil => simp [stepL2Diss, applyPhysSteps]
  | cons m rest ih =>
    simp only [stepL2Diss, applyPhysSteps]
    rw [ih (physStep ex p m v), ← physStep_l2_diff ex p m v]
    ring

lemma stepL2Diss_append {d l N : ℕ} (ex : Exposure d l N) (p : ℝ)
    (L₁ L₂ : List (Fin (M_steps d l N))) (v : X d l → ℝ) :
    stepL2Diss ex p (L₁ ++ L₂) v =
      stepL2Diss ex p L₁ v + stepL2Diss ex p L₂ (applyPhysSteps ex p L₁ v) := by
  rw [stepL2Diss_eq, stepL2Diss_eq, stepL2Diss_eq, applyPhysSteps_append]; ring

lemma stepL2Diss_nonneg {d l N : ℕ} (ex : Exposure d l N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (L : List (Fin (M_steps d l N))) (v : X d l → ℝ) : 0 ≤ stepL2Diss ex p L v := by
  rw [stepL2Diss_eq]; linarith [applyPhysSteps_l2_le ex hp0 hp1 L v]

lemma physStep_preserves_holes {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (m : Fin (M_steps d l N))
    (v : X d l → ℝ) (hsupp : ∀ z, z ∈ expBlocked ex m.val → v z = 0) :
    ∀ z, z ∈ expBlocked ex (m.val + 1) → physStep ex p m v z = 0 := by
  intro z hz
  have hBm1 : expBlocked ex (m.val + 1) = (expBlocked ex m.val).image (forcedStep ex m) := by
    ext w
    simp only [expBlocked, cumForced, m.isLt, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply,
      mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨cumForced ex m.val a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  rw [hBm1, mem_image] at hz
  rcases hz with ⟨w, hw, rfl⟩
  unfold physStep forcedStep
  cases hr : ex.revealed m with
  | none =>
    have hboth := (hval.2.2 m).mp hr
    have hne1 : w ≠ (stepEdges d l N m).1 := fun h => hboth.1 (h ▸ hw)
    have hne2 : w ≠ (stepEdges d l N m).2 := fun h => hboth.2 (h ▸ hw)
    simp only [Equiv.Perm.coe_one, id_eq, swapStepOp, hne1, hne2, ↓reduceIte]
    exact hsupp w hw
  | some b =>
    cases b
    · simp only [Equiv.Perm.coe_one, id_eq]; exact hsupp w hw
    · simp only [Equiv.swap_apply_self]; exact hsupp w hw

lemma physStep_preserves_holes_bwd {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (m : Fin (M_steps d l N))
    (v : X d l → ℝ) (hsupp : ∀ z, z ∈ expBlocked ex (m.val + 1) → v z = 0) :
    ∀ z, z ∈ expBlocked ex m.val → physStep ex p m v z = 0 := by
  intro z hz
  have hBm1 : forcedStep ex m z ∈ expBlocked ex (m.val + 1) := by
    rcases mem_image.mp hz with ⟨a, ha, rfl⟩
    refine mem_image.mpr ⟨a, ha, ?_⟩
    simp [cumForced, m.isLt]
  unfold physStep
  cases hr : ex.revealed m with
  | none =>
    have hboth := (hval.2.2 m).mp hr
    have hne1 : z ≠ (stepEdges d l N m).1 := fun h => hboth.1 (h ▸ hz)
    have hne2 : z ≠ (stepEdges d l N m).2 := fun h => hboth.2 (h ▸ hz)
    simp only [swapStepOp, hne1, hne2, ↓reduceIte]
    simp only [forcedStep, hr, Equiv.Perm.coe_one, id_eq] at hBm1
    exact hsupp z hBm1
  | some b =>
    cases b
    · simp only [forcedStep, hr, Equiv.Perm.coe_one, id_eq] at hBm1
      exact hsupp z hBm1
    · simp only [forcedStep, hr] at hBm1
      exact hsupp _ hBm1

/-- Forward sub-list of chronological steps `[m₀, m₁)`. -/
def stepRange (d l N : ℕ) (m₀ m₁ : ℕ) : List (Fin (M_steps d l N)) :=
  ((List.finRange (M_steps d l N)).take m₁).drop m₀

lemma stepRange_nil (d l N : ℕ) (m : ℕ) : stepRange d l N m m = [] := by
  unfold stepRange
  rw [List.drop_eq_nil_iff, List.length_take, List.length_finRange]
  exact Nat.min_le_left _ _

lemma stepRange_full (d l N : ℕ) : stepRange d l N 0 (M_steps d l N) = List.finRange (M_steps d l N) := by
  unfold stepRange; simp

lemma stepRange_append (d l N : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    stepRange d l N a c = stepRange d l N a b ++ stepRange d l N b c := by
  unfold stepRange
  have h1 : (List.finRange (M_steps d l N)).take b =
      ((List.finRange (M_steps d l N)).take c).take b := by
    rw [List.take_take, Nat.min_eq_left hbc]
  rw [h1]
  have hsplit := List.take_append_drop (b - a) (((List.finRange (M_steps d l N)).take c).drop a)
  rw [List.take_drop, List.drop_drop, Nat.add_sub_cancel' hab] at hsplit
  exact hsplit.symm

lemma stepRange_succ (d l N : ℕ) {m : ℕ} (hm : m < M_steps d l N) :
    stepRange d l N m (m + 1) = [⟨m, hm⟩] := by
  unfold stepRange
  apply List.ext_getElem
  · simp [Nat.min_eq_left hm]
  · intro i hi1 hi2
    have hi0 : i = 0 := by simp at hi2; exact hi2
    subst hi0
    simp [List.getElem_drop, List.getElem_take, List.getElem_finRange]

lemma stepRange_nodup (d l N : ℕ) (a b : ℕ) : (stepRange d l N a b).Nodup :=
  ((List.nodup_finRange _).take).drop

lemma applyPhysSteps_stepRange_holes {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) {m₀ m₁ : ℕ} (h01 : m₀ ≤ m₁)
    (h1M : m₁ ≤ M_steps d l N) (v : X d l → ℝ)
    (hsupp : ∀ z, z ∈ expBlocked ex m₀ → v z = 0) :
    ∀ z, z ∈ expBlocked ex m₁ → applyPhysSteps ex p (stepRange d l N m₀ m₁) v z = 0 := by
  induction m₁, h01 using Nat.le_induction with
  | base => rw [stepRange_nil]; exact hsupp
  | succ k h0k ih =>
    rw [stepRange_append d l N h0k (Nat.le_succ k), stepRange_succ d l N h1M,
      applyPhysSteps_append, applyPhysSteps, applyPhysSteps]
    exact physStep_preserves_holes ex hval p ⟨k, h1M⟩ _ (ih (Nat.le_of_succ_le h1M))

lemma applyPhysSteps_stepRange_rev_holes {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) {m₀ m₁ : ℕ} (h01 : m₀ ≤ m₁)
    (h1M : m₁ ≤ M_steps d l N) (v : X d l → ℝ)
    (hsupp : ∀ z, z ∈ expBlocked ex m₁ → v z = 0) :
    ∀ z, z ∈ expBlocked ex m₀ → applyPhysSteps ex p (stepRange d l N m₀ m₁).reverse v z = 0 := by
  induction m₁, h01 using Nat.le_induction generalizing v with
  | base => rw [stepRange_nil, List.reverse_nil]; exact hsupp
  | succ k h0k ih =>
    rw [stepRange_append d l N h0k (Nat.le_succ k), stepRange_succ d l N h1M,
      List.reverse_append, List.reverse_singleton, applyPhysSteps_append, applyPhysSteps,
      applyPhysSteps]
    exact ih (Nat.le_of_succ_le h1M) _ (physStep_preserves_holes_bwd ex hval p ⟨k, h1M⟩ v hsupp)

lemma applyLocSteps_stepRange_holes {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : ℕ) (x : X d l) {m₀ m₁ : ℕ} (h01 : m₀ ≤ m₁) (h1M : m₁ ≤ M_steps d l N)
    {v : X d l → ℝ} (hv : ∀ z, 0 ≤ v z) (hsupp : ∀ z, z ∈ expBlocked ex m₀ → v z = 0) :
    ∀ z, z ∈ expBlocked ex m₁ → applyLocSteps ex p A x (stepRange d l N m₀ m₁) v z = 0 := by
  intro z hz
  have h1 := applyLocSteps_nonneg ex hp0 hp1 A x (stepRange d l N m₀ m₁) hv z
  have h2 := applyLocSteps_le_applyPhysSteps ex hp0 hp1 A x (stepRange d l N m₀ m₁) hv z
  rw [applyPhysSteps_stepRange_holes ex hval p h01 h1M v hsupp z hz] at h2
  linarith

lemma applyLocSteps_stepRange_rev_holes {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : ℕ) (x : X d l) {m₀ m₁ : ℕ} (h01 : m₀ ≤ m₁) (h1M : m₁ ≤ M_steps d l N)
    {v : X d l → ℝ} (hv : ∀ z, 0 ≤ v z) (hsupp : ∀ z, z ∈ expBlocked ex m₁ → v z = 0) :
    ∀ z, z ∈ expBlocked ex m₀ → applyLocSteps ex p A x (stepRange d l N m₀ m₁).reverse v z = 0 := by
  intro z hz
  have h1 := applyLocSteps_nonneg ex hp0 hp1 A x (stepRange d l N m₀ m₁).reverse hv z
  have h2 := applyLocSteps_le_applyPhysSteps ex hp0 hp1 A x (stepRange d l N m₀ m₁).reverse hv z
  rw [applyPhysSteps_stepRange_rev_holes ex hval p h01 h1M v hsupp z hz] at h2
  linarith

/-- Forward physical propagation over `[0, M)` matches `(expKernel ex hval p)ᵀ *ᵥ w`. -/
theorem applyPhysSteps_full_fwd_eq {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (w : H0 ex → ℝ) :
    applyPhysSteps ex p (List.finRange (M_steps d l N)) (extH0 ex w) =
      extH0 ex ((expKernel ex hval p)ᵀ *ᵥ w) := by
  let M := M_steps d l N
  let cnt (k : ℕ) : ℕ :=
    ((List.finRange (K_hh ex)).filter (fun r => decide (((hhSteps ex)[r.val]'r.isLt).val < k))).length
  have hcnt_le : ∀ k, cnt k ≤ K_hh ex := fun k => by
    have := List.length_filter_le (fun r : Fin (K_hh ex) => decide (((hhSteps ex)[r.val]'r.isLt).val < k))
      (List.finRange (K_hh ex))
    simpa [List.length_finRange] using this
  have hpull : ∀ (k : ℕ) (hk : k ≤ M) (x₀ : H0 ex),
      applyPhysSteps ex p (stepRange d l N 0 k) (extH0 ex w) (cumForced ex k x₀.1) =
        trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) w (cnt k) (hcnt_le k) x₀ := by
    intro k
    induction k with
    | zero =>
      intro _ x₀
      have hcnt0 : cnt 0 = 0 := by simp [cnt]
      rw [stepRange_nil, applyPhysSteps]
      simp [cumForced, extH0, x₀.2, hcnt0, trajStep]
    | succ k ih =>
      intro hk x₀
      rw [stepRange_append d l N (Nat.zero_le k) (Nat.le_succ k), stepRange_succ d l N hk,
        applyPhysSteps_append, applyPhysSteps, applyPhysSteps]
      set v_k := applyPhysSteps ex p (stepRange d l N 0 k) (extH0 ex w)
      cases hr : ex.revealed ⟨k, hk⟩ with
      | some b =>
        have hcnt_eq : cnt (k + 1) = cnt k := by
          unfold cnt; congr 2; funext r
          by_cases h1 : ((hhSteps ex)[r.val]'r.isLt).val < k
          · simp [h1, show ((hhSteps ex)[r.val]'r.isLt).val < k + 1 by omega]
          · have hne : ((hhSteps ex)[r.val]'r.isLt).val ≠ k := by
              intro heq
              have hfeq : (hhSteps ex)[r.val]'r.isLt = ⟨k, hk⟩ := Fin.ext heq
              have hnone : ex.revealed ((hhSteps ex)[r.val]'r.isLt) = none := by
                have hmem := List.getElem_mem r.isLt
                simp only [hhSteps, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
                exact hmem
              rw [hfeq, hr] at hnone; cases hnone
            simp [h1, show ¬ ((hhSteps ex)[r.val]'r.isLt).val < k + 1 by omega]
        have hk' : k < M_steps d l N := hk
        have hcf : cumForced ex (k + 1) x₀.1 = forcedStep ex ⟨k, hk⟩ (cumForced ex k x₀.1) := by
          simp [cumForced, hk']
        have hstep : physStep ex p ⟨k, hk⟩ v_k (forcedStep ex ⟨k, hk⟩ (cumForced ex k x₀.1)) =
            v_k (cumForced ex k x₀.1) := by
          unfold physStep forcedStep; rw [hr]; cases b <;> simp
        rw [hcf, hstep, ih (Nat.le_of_succ_le hk) x₀]
        have htr : ∀ (a b : ℕ) (ha : a ≤ K_hh ex) (hb : b ≤ K_hh ex), a = b →
            trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) w a ha x₀ =
            trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) w b hb x₀ := by
          intro a b ha hb h; subst h; rfl
        exact htr (cnt k) (cnt (k + 1)) (hcnt_le k) (hcnt_le (k + 1)) hcnt_eq.symm
      | none =>
        have hmem_k : (⟨k, hk⟩ : Fin M) ∈ hhSteps ex := by
          simp [hhSteps, hr]
        let r₀ : Fin (K_hh ex) := ⟨(hhSteps ex).idxOf ⟨k, hk⟩, List.idxOf_lt_length_iff.mpr hmem_k⟩
        have hr₀_eq : (hhSteps ex)[r₀.val]'r₀.isLt = ⟨k, hk⟩ := List.getElem_idxOf _
        have hsorted : (hhSteps ex).Pairwise (fun a b : Fin M => a.val < b.val) :=
          (List.pairwise_lt_finRange M).filter _
        have hlt_iff : ∀ r : Fin (K_hh ex), ((hhSteps ex)[r.val]'r.isLt).val < k ↔ r.val < r₀.val := by
          intro r
          constructor
          · intro hlt
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq | hgt
            · have : r = r₀ := Fin.ext heq.symm
              rw [this, hr₀_eq] at hlt; exact lt_irrefl k hlt
            · have h2 := (List.pairwise_iff_getElem.mp hsorted) r₀.val r.val r₀.isLt r.isLt hgt
              simp only [hr₀_eq] at h2; omega
          · intro hlt
            have h2 := (List.pairwise_iff_getElem.mp hsorted) r.val r₀.val r.isLt r₀.isLt hlt
            simp only [hr₀_eq] at h2; exact h2
        have hle_iff : ∀ r : Fin (K_hh ex), ((hhSteps ex)[r.val]'r.isLt).val < k + 1 ↔ r.val < r₀.val + 1 := by
          intro r
          constructor
          · intro hlt
            by_contra hge; push Not at hge
            have hgt : r₀.val < r.val := by omega
            have h2 := (List.pairwise_iff_getElem.mp hsorted) r₀.val r.val r₀.isLt r.isLt hgt
            simp only [hr₀_eq] at h2; omega
          · intro hlt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h1
            · have := (hlt_iff r).mpr h1; omega
            · have : r = r₀ := Fin.ext h1
              rw [this, hr₀_eq]; exact Nat.lt_succ_self k
        have hfilt_len : ∀ (n m : ℕ), m ≤ n →
            ((List.finRange n).filter (fun r : Fin n => decide (r.val < m))).length = m := by
          intro n m hmn
          have h1 : (List.finRange n).filter (fun r : Fin n => decide (r.val < m)) =
              (List.finRange n).take m := by
            conv_lhs => rw [← List.take_append_drop m (List.finRange n), List.filter_append]
            have ha : ((List.finRange n).take m).filter (fun r : Fin n => decide (r.val < m)) =
                (List.finRange n).take m := by
              rw [List.filter_eq_self]; intro r hr
              rw [List.mem_iff_getElem] at hr; rcases hr with ⟨i, hi, rfl⟩
              simp only [List.length_take, List.length_finRange, Nat.min_eq_left hmn] at hi; simp [hi]
            have hb : ((List.finRange n).drop m).filter (fun r : Fin n => decide (r.val < m)) = [] := by
              rw [List.filter_eq_nil_iff]; intro r hr
              rw [List.mem_iff_getElem] at hr; rcases hr with ⟨i, hi, rfl⟩; simp
            rw [ha, hb, List.append_nil]
          rw [h1, List.length_take, List.length_finRange, Nat.min_eq_left hmn]
        have hcnt_k : cnt k = r₀.val := by
          unfold cnt
          have hf : (List.finRange (K_hh ex)).filter
              (fun r => decide (((hhSteps ex)[r.val]'r.isLt).val < k)) =
              (List.finRange (K_hh ex)).filter (fun r => decide (r.val < r₀.val)) := by
            congr 1; funext r; exact decide_eq_decide.mpr (hlt_iff r)
          rw [hf]; exact hfilt_len (K_hh ex) r₀.val r₀.isLt.le
        have hcnt_k1 : cnt (k + 1) = r₀.val + 1 := by
          unfold cnt
          have hf : (List.finRange (K_hh ex)).filter
              (fun r => decide (((hhSteps ex)[r.val]'r.isLt).val < k + 1)) =
              (List.finRange (K_hh ex)).filter (fun r => decide (r.val < r₀.val + 1)) := by
            congr 1; funext r; exact decide_eq_decide.mpr (hle_iff r)
          rw [hf]; exact hfilt_len (K_hh ex) (r₀.val + 1) r₀.isLt
        have hk' : k < M_steps d l N := hk
        have hcf : cumForced ex (k + 1) x₀.1 = cumForced ex k x₀.1 := by
          simp [cumForced, hk', forcedStep, hr]
        have he1 : (stepEdges d l N ⟨k, hk⟩).1 = cumForced ex k (hhEdge ex hval r₀).1.1 := by
          simp [hhEdge, hr₀_eq]
        have he2 : (stepEdges d l N ⟨k, hk⟩).2 = cumForced ex k (hhEdge ex hval r₀).2.1 := by
          simp [hhEdge, hr₀_eq]
        have htraj_step : trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) w (cnt (k + 1))
              (hcnt_le (k + 1)) x₀ =
            swapStepOp (hhEdge ex hval r₀).1 (hhEdge ex hval r₀).2 p
              (trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) w (cnt k) (hcnt_le k)) x₀ := by
          have hr_eq : (⟨r₀.val, r₀.isLt⟩ : Fin (K_hh ex)) = r₀ := rfl
          have h1 : ∀ (a b : ℕ) (ha : a ≤ K_hh ex) (hb : b ≤ K_hh ex), a = b →
              trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) w a ha =
              trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) w b hb := by
            intro a b ha hb h; subst h; rfl
          rw [h1 (cnt (k + 1)) (r₀.val + 1) (hcnt_le (k + 1)) r₀.isLt hcnt_k1]
          simp only [trajStep, Equiv.Perm.coe_one, id_eq, hr_eq]
          rw [h1 r₀.val (cnt k) r₀.isLt.le (hcnt_le k) hcnt_k.symm]
        rw [hcf, htraj_step]
        unfold physStep; rw [hr]; dsimp only; unfold swapStepOp
        have hinj : ∀ a b : H0 ex, cumForced ex k a.1 = cumForced ex k b.1 ↔ a = b := fun a b =>
          ⟨fun h => Subtype.ext ((cumForced ex k).injective h), fun h => by rw [h]⟩
        rw [he1, he2]; simp only [hinj]
        rw [ih (Nat.le_of_succ_le hk) (hhEdge ex hval r₀).1,
          ih (Nat.le_of_succ_le hk) (hhEdge ex hval r₀).2, ih (Nat.le_of_succ_le hk) x₀]
  have hcntM : cnt M = K_hh ex := by
    unfold cnt
    have hfilt : (List.finRange (K_hh ex)).filter
        (fun r => decide (((hhSteps ex)[r.val]'r.isLt).val < M)) = List.finRange (K_hh ex) := by
      rw [List.filter_eq_self]; intro r _; exact decide_eq_true ((hhSteps ex)[r.val]'r.isLt).isLt
    rw [hfilt, List.length_finRange]
  funext z
  by_cases hz : z ∈ expHoles ex 0
  · simp only [extH0, hz, ↓reduceDIte]
    rw [expKernel_transpose_mulVec_eq_trajStep]
    let yH : H0 ex := ⟨z, hz⟩
    have hcf : cumForced ex M ((gFinal ex hval)⁻¹ yH).1 = z := by
      have h1 : (gFinal ex hval ((gFinal ex hval)⁻¹ yH)).1 = yH.1 :=
        congrArg Subtype.val (Equiv.apply_symm_apply (gFinal ex hval) yH)
      exact h1
    have h := hpull M le_rfl ((gFinal ex hval)⁻¹ yH)
    rw [stepRange_full, hcf] at h
    rw [h]
    have h1 : ∀ (a b : ℕ) (ha : a ≤ K_hh ex) (hb : b ≤ K_hh ex), a = b →
        trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) w a ha =
        trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) w b hb := by
      intro a b ha hb heq; subst heq; rfl
    exact congrFun (h1 (cnt M) (K_hh ex) (hcnt_le M) le_rfl hcntM) _
  · simp only [extH0, hz, ↓reduceDIte]
    have hzB : z ∈ expBlocked ex M := by
      rw [hval.2.1]; rw [mem_expHoles_iff, expBlocked_zero, not_not] at hz; exact hz
    rw [← stepRange_full]
    exact applyPhysSteps_stepRange_holes ex hval p (Nat.zero_le M) le_rfl (extH0 ex w)
      (fun a ha => by
        have hnot : a ∉ expHoles ex 0 := by rw [mem_expHoles_iff, not_not]; exact ha
        simp [extH0, hnot]) z hzB

/-- Backward physical propagation over `(M, 0]` matches `expKernel ex hval p *ᵥ w`. -/
theorem applyPhysSteps_full_bwd_eq {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (w : H0 ex → ℝ) :
    applyPhysSteps ex p (List.finRange (M_steps d l N)).reverse (extH0 ex w) =
      extH0 ex (expKernel ex hval p *ᵥ w) := by
  funext z
  by_cases hz : z ∈ expHoles ex 0
  · simp only [extH0, hz, ↓reduceDIte]
    let zH : H0 ex := ⟨z, hz⟩
    let u : H0 ex → ℝ := fun y => if y = zH then 1 else 0
    have hdu := applyPhysSteps_dual ex p (List.finRange (M_steps d l N)) (extH0 ex u) (extH0 ex w)
    rw [applyPhysSteps_full_fwd_eq ex hval p u] at hdu
    have hlhs : ∑ a : X d l, extH0 ex u a *
          applyPhysSteps ex p (List.finRange (M_steps d l N)).reverse (extH0 ex w) a =
        applyPhysSteps ex p (List.finRange (M_steps d l N)).reverse (extH0 ex w) z := by
      rw [Finset.sum_eq_single z]
      · simp [extH0, hz, u, zH]
      · intro a _ haz
        by_cases ha : a ∈ expHoles ex 0
        · have hne : (⟨a, ha⟩ : H0 ex) ≠ zH := fun h => haz (congrArg Subtype.val h)
          simp [extH0, ha, u, hne]
        · simp [extH0, ha]
      · intro h; exact absurd (mem_univ z) h
    have hrhs : ∑ a : X d l, extH0 ex ((expKernel ex hval p)ᵀ *ᵥ u) a * extH0 ex w a =
        (expKernel ex hval p *ᵥ w) zH := by
      have h1 : ∑ a : X d l, extH0 ex ((expKernel ex hval p)ᵀ *ᵥ u) a * extH0 ex w a =
          ∑ y : H0 ex, ((expKernel ex hval p)ᵀ *ᵥ u) y * w y := by
        rw [← Finset.sum_subset (filter_subset (fun a : X d l => a ∈ expHoles ex 0) univ)]
        · symm
          refine Finset.sum_bij (fun (y : H0 ex) _ => y.1)
            (fun y _ => mem_filter.mpr ⟨mem_univ _, y.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun a ha => ⟨⟨a, (mem_filter.mp ha).2⟩, mem_univ _, rfl⟩)
            (fun y _ => by simp [extH0, y.2])
        · intro a _ hnot
          have ha : a ∉ expHoles ex 0 := fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
          simp [extH0, ha]
      rw [h1]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single zH]
      · apply Finset.sum_congr rfl; intro y _; simp [u]
      · intro y _ hy; apply Finset.sum_eq_zero; intro r _; simp [u, hy]
      · intro h; exact absurd (mem_univ zH) h
    linarith
  · simp only [extH0, hz, ↓reduceDIte]
    have hzB : z ∈ expBlocked ex 0 := by rw [mem_expHoles_iff, not_not] at hz; exact hz
    rw [← stepRange_full]
    exact applyPhysSteps_stepRange_rev_holes ex hval p (Nat.zero_le _) le_rfl (extH0 ex w)
      (fun a ha => by
        rw [hval.2.1] at ha
        have hnot : a ∉ expHoles ex 0 := by rw [mem_expHoles_iff, expBlocked_zero, not_not]; exact ha
        simp [extH0, hnot]) z hzB

/-! ## Section 2: Coupled Random-Walk Representation and Exit Mass Bound -/

/-- Deterministic combined step permutation from revealed bits of `ex` and fresh hole-hole bits `ω'`. -/
noncomputable def combStep {d l N : ℕ} (ex : Exposure d l N) (ω' : SwitchCfg d l N)
    (m : Fin (M_steps d l N)) : Equiv.Perm (X d l) :=
  match ex.revealed m with
  | some true => Equiv.swap (stepEdges d l N m).1 (stepEdges d l N m).2
  | some false => 1
  | none => if flatCfg d l N ω' m then Equiv.swap (stepEdges d l N m).1 (stepEdges d l N m).2 else 1

/-- Follow a deterministic trajectory along `L : List (Fin M)` under `combStep ex ω'`, returning
`some z` if it stays inside `B_inf(x, A)` at every step (including start and end), else `none`. -/
noncomputable def walkKilled {d l N : ℕ} (ex : Exposure d l N) (ω' : SwitchCfg d l N)
    (A : ℕ) (x : X d l) : List (Fin (M_steps d l N)) → X d l → Option (X d l)
  | [], y => if torusDist d (l + 3) x y ≤ A then some y else none
  | m :: rest, y =>
      if torusDist d (l + 3) x y ≤ A then
        walkKilled ex ω' A x rest (combStep ex ω' m y)
      else none

/-- Exact coupled random-walk representation of `applyLocSteps` for any `Nodup` step list. -/
theorem applyLocSteps_delta_eq_expect_walk {d l N : ℕ} (ex : Exposure d l N) (p : ℝ)
    (A : ℕ) (x : X d l) (L : List (Fin (M_steps d l N))) (hnd : L.Nodup) (y z : X d l) :
    applyLocSteps ex p A x L (deltaVec y) z =
      ∑ ω' : SwitchCfg d l N, bernWeight d l N p ω' *
        if walkKilled ex ω' A x L y = some z then 1 else 0 := by
  -- Prove the general linearity statement for any `v : X d l → ℝ`:
  -- `∑ z, applyLocSteps L v z * w z = E_{ω'} [∑ y, v y * match walkKilled L y with | some z => w z | none => 0]`
  -- Even simpler: direct induction on `L` for `∑ z, applyLocSteps L v z * g z`!
  have hgen : ∀ (L : List (Fin (M_steps d l N))), L.Nodup → ∀ (v g : X d l → ℝ),
      ∑ z : X d l, applyLocSteps ex p A x L v z * g z =
        ∑ ω' : SwitchCfg d l N, bernWeight d l N p ω' *
          ∑ u : X d l, v u * match walkKilled ex ω' A x L u with | some w => g w | none => 0 := by
    intro L
    induction L with
    | nil =>
      intro _ v g
      simp only [applyLocSteps, ballMask, walkKilled]
      rw [← Finset.sum_mul, sum_bernWeight_eq_one, one_mul]
      apply Finset.sum_congr rfl; intro u _; split_ifs <;> simp
    | cons m rest ih =>
      intro hnd v g
      rw [List.nodup_cons] at hnd
      simp only [applyLocSteps]
      rw [ih hnd.2]
      -- Pull out bit `m` from `ω'` via `flatCfg`!
      let F : (Fin (M_steps d l N) → Bool) → X d l → ℝ := fun bits u =>
        match walkKilled ex ((flatCfg d l N).symm bits) A x rest u with | some w => g w | none => 0
      have hF_indep : ∀ (bits : Fin (M_steps d l N) → Bool) (b : Bool) (u : X d l),
          F (Function.update bits m b) u = F bits u := by
        intro bits b u
        have hwk : ∀ (L' : List (Fin (M_steps d l N))), m ∉ L' → ∀ u',
            walkKilled ex ((flatCfg d l N).symm (Function.update bits m b)) A x L' u' =
            walkKilled ex ((flatCfg d l N).symm bits) A x L' u' := by
          intro L'
          induction L' with
          | nil => intro _ _; rfl
          | cons m' rs ih' =>
            intro hnot u'
            have hne : m' ≠ m := fun h => hnot (h ▸ List.mem_cons_self)
            have hnot' : m ∉ rs := fun h => hnot (List.mem_cons_of_mem m' h)
            simp only [walkKilled]
            split_ifs
            · have hcs : combStep ex ((flatCfg d l N).symm (Function.update bits m b)) m' u' =
                  combStep ex ((flatCfg d l N).symm bits) m' u' := by
                unfold combStep
                cases ex.revealed m' with
                | some b' => cases b' <;> rfl
                | none => simp [Equiv.apply_symm_apply, Function.update_of_ne hne]
              rw [hcs, ih' hnot']
            · rfl
        simp only [F, hwk rest hnd.1 u]
      have hrew_lhs : (∑ ω' : SwitchCfg d l N, bernWeight d l N p ω' *
            ∑ u : X d l, ballMask d l A x (physStep ex p m (ballMask d l A x v)) u *
              match walkKilled ex ω' A x rest u with | some w => g w | none => 0) =
          ∑ bits : Fin (M_steps d l N) → Bool, bernProdWeight (fun _ => p) bits *
            ∑ u : X d l, ballMask d l A x (physStep ex p m (ballMask d l A x v)) u * F bits u := by
        rw [← Equiv.sum_comp (flatCfg d l N).symm]
        apply Finset.sum_congr rfl; intro bits _
        rw [bernWeight_eq_bernProdWeight, Equiv.apply_symm_apply]
      have hrew_rhs : (∑ ω' : SwitchCfg d l N, bernWeight d l N p ω' *
            ∑ u : X d l, v u * match walkKilled ex ω' A x (m :: rest) u with | some w => g w | none => 0) =
          ∑ bits : Fin (M_steps d l N) → Bool, bernProdWeight (fun _ => p) bits *
            ∑ u : X d l, v u *
              if torusDist d (l + 3) x u ≤ A then
                F bits (combStep ex ((flatCfg d l N).symm bits) m u)
              else 0 := by
        rw [← Equiv.sum_comp (flatCfg d l N).symm]
        apply Finset.sum_congr rfl; intro bits _
        rw [bernWeight_eq_bernProdWeight, Equiv.apply_symm_apply]
        congr 1; apply Finset.sum_congr rfl; intro u _
        simp only [walkKilled, F]; split_ifs <;> rfl
      rw [hrew_lhs, hrew_rhs]
      -- Simplify LHS inner sum by self-adjointness of `ballMask` and `physStep`!
      have hinner_lhs : ∀ bits : Fin (M_steps d l N) → Bool,
          ∑ u : X d l, ballMask d l A x (physStep ex p m (ballMask d l A x v)) u * F bits u =
            ∑ u : X d l, v u *
              if torusDist d (l + 3) x u ≤ A then
                physStep ex p m (F bits) u
              else 0 := by
        intro bits
        rw [ballMask_selfAdj, physStep_selfAdj, ballMask_selfAdj]
        apply Finset.sum_congr rfl; intro u _
        have hF_mask : ballMask d l A x (F bits) = F bits := by
          funext w
          have h0 : A < torusDist d (l + 3) x w → F bits w = 0 := by
            intro hgt; dsimp only [F]
            cases rest with
            | nil => simp [walkKilled, show ¬ torusDist d (l + 3) x w ≤ A by omega]
            | cons _ _ => simp [walkKilled, show ¬ torusDist d (l + 3) x w ≤ A by omega]
          unfold ballMask; split_ifs with hle; rfl; exact (h0 (by omega)).symm
        rw [hF_mask]; unfold ballMask; split_ifs <;> ring
      simp_rw [hinner_lhs]
      -- Now match bit `m` on RHS!
      cases hr : ex.revealed m with
      | some b =>
        apply Finset.sum_congr rfl; intro bits _
        congr 1; apply Finset.sum_congr rfl; intro u _
        split_ifs
        · unfold physStep combStep; rw [hr]; cases b <;> rfl
        · rfl
      | none =>
        -- Split the sum over `bits` by pairing `bits` with `Function.update bits m (!bits m)`!
        let splitEquiv : (Fin (M_steps d l N) → Bool) ≃ Bool × ({k : Fin (M_steps d l N) // k ≠ m} → Bool) :=
          { toFun := fun bits => (bits m, fun k => bits k.1)
            invFun := fun p k => if hk : k = m then p.1 else p.2 ⟨k, hk⟩
            left_inv := fun bits => by funext k; by_cases hk : k = m <;> simp [hk]
            right_inv := fun ⟨b, f⟩ => by
              apply Prod.ext
              · simp
              · funext ⟨k, hk⟩; simp [hk] }
        rw [← Equiv.sum_comp splitEquiv.symm, ← Equiv.sum_comp splitEquiv.symm,
          Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro restBits _
        have hwt : ∀ b : Bool,
            bernProdWeight (fun _ => p) (splitEquiv.symm (b, restBits)) =
              (if b then p else 1 - p) *
                ∏ k ∈ univ.erase m, if splitEquiv.symm (false, restBits) k then p else 1 - p := by
          intro b; unfold bernProdWeight
          rw [← Finset.mul_prod_erase univ _ (mem_univ m)]
          congr 1
          · simp [splitEquiv]
          · apply Finset.prod_congr rfl; intro k hk
            simp [splitEquiv, ne_of_mem_erase hk]
        have hFeq : F (splitEquiv.symm (true, restBits)) =
            F (splitEquiv.symm (false, restBits)) := by
          funext u
          have hupd : splitEquiv.symm (true, restBits) =
              Function.update (splitEquiv.symm (false, restBits)) m true := by
            funext k; by_cases hk : k = m <;> simp [splitEquiv, hk]
          rw [hupd, hF_indep]
        simp only [Fintype.sum_bool, hwt, hFeq, ↓reduceIte, Bool.false_eq_true]
        set W := ∏ k ∈ univ.erase m, if splitEquiv.symm (false, restBits) k then p else 1 - p
        set F0 := F (splitEquiv.symm (false, restBits))
        have hcomb_t : ∀ u, combStep ex ((flatCfg d l N).symm (splitEquiv.symm (true, restBits))) m u =
            Equiv.swap (stepEdges d l N m).1 (stepEdges d l N m).2 u := fun u => by
          unfold combStep; rw [hr]; simp [Equiv.apply_symm_apply, splitEquiv]
        have hcomb_f : ∀ u, combStep ex ((flatCfg d l N).symm (splitEquiv.symm (false, restBits))) m u = u :=
          fun u => by unfold combStep; rw [hr]; simp [Equiv.apply_symm_apply, splitEquiv]
        simp_rw [hcomb_t, hcomb_f]
        have hphys : ∀ u : X d l, physStep ex p m F0 u =
            (1 - p) * F0 u + p * F0 (Equiv.swap (stepEdges d l N m).1 (stepEdges d l N m).2 u) := by
          intro u; unfold physStep; rw [hr]; unfold swapStepOp
          set a := (stepEdges d l N m).1; set b := (stepEdges d l N m).2
          by_cases hua : u = a
          · subst hua; simp [Equiv.swap_apply_left]
          · by_cases hub : u = b
            · subst hub; simp [hua, Equiv.swap_apply_right]
            · simp [hua, hub, Equiv.swap_apply_of_ne_of_ne hua hub]; ring
        simp_rw [hphys]
        have hcomb_sum : ∀ f₁ f₂ : X d l → ℝ,
            p * W * ∑ u, f₁ u + (1 - p) * W * ∑ u, f₂ u =
              W * ∑ u, (p * f₁ u + (1 - p) * f₂ u) := fun f₁ f₂ => by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u _; ring
        rw [hcomb_sum, hcomb_sum]
        congr 1; apply Finset.sum_congr rfl; intro u _
        split_ifs <;> ring
  have h := hgen L hnd (deltaVec y) (deltaVec z)
  have hlhs : ∑ w : X d l, applyLocSteps ex p A x L (deltaVec y) w * deltaVec z w =
      applyLocSteps ex p A x L (deltaVec y) z := by
    rw [Finset.sum_eq_single z]
    · simp [deltaVec]
    · intro w _ hwz; simp [deltaVec, hwz]
    · intro hz; exact absurd (mem_univ z) hz
  rw [hlhs] at h; rw [h]
  apply Finset.sum_congr rfl; intro ω' _
  congr 1
  rw [Finset.sum_eq_single y]
  · simp only [deltaVec, ↓reduceIte, one_mul]
    cases walkKilled ex ω' A x L y with
    | none => simp
    | some w => by_cases hwz : w = z <;> simp [hwz]
  · intro u _ huy; simp [deltaVec, huy]
  · intro hy; exact absurd (mem_univ y) hy

/-- Total killed mass `1 - ∑ z, applyLocSteps L δ_x z` equals probability that `walkKilled` returns `none`. -/
lemma exit_mass_eq_walkKilled_none {d l N : ℕ} (ex : Exposure d l N) (p : ℝ)
    (A : ℕ) (x : X d l) (L : List (Fin (M_steps d l N))) (hnd : L.Nodup) :
    1 - ∑ z : X d l, applyLocSteps ex p A x L (deltaVec x) z =
      ∑ ω' : SwitchCfg d l N, bernWeight d l N p ω' *
        if walkKilled ex ω' A x L x = none then 1 else 0 := by
  simp_rw [applyLocSteps_delta_eq_expect_walk ex p A x L hnd x]
  rw [Finset.sum_comm]
  calc (1 : ℝ) - ∑ ω' : SwitchCfg d l N, ∑ z : X d l, bernWeight d l N p ω' *
          (if walkKilled ex ω' A x L x = some z then 1 else 0)
      = (∑ ω' : SwitchCfg d l N, bernWeight d l N p ω' * 1) -
          ∑ ω' : SwitchCfg d l N, ∑ z : X d l, bernWeight d l N p ω' *
            (if walkKilled ex ω' A x L x = some z then 1 else 0) := by
        simp [sum_bernWeight_eq_one]
    _ = ∑ ω' : SwitchCfg d l N, bernWeight d l N p ω' *
          (1 - ∑ z : X d l, if walkKilled ex ω' A x L x = some z then 1 else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro ω' _
        rw [← Finset.mul_sum, ← mul_sub]
    _ = _ := by
        apply Finset.sum_congr rfl; intro ω' _
        congr 1
        cases hw : walkKilled ex ω' A x L x with
        | none => simp
        | some w =>
          simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
          rw [Finset.sum_eq_single w]
          · simp
          · intro z _ hzw; simp [Ne.symm hzw]
          · intro hw'; exact absurd (mem_univ w) hw'

/-- Extracting an active jump sequence of length `≥ A` whenever `walkKilled L y = none`
for `torusDist x y = 0`. -/
private lemma walkKilled_none_exists_jumps {d l N : ℕ} (ex : Exposure d l N) (ω' : SwitchCfg d l N)
    (A : ℕ) (x : X d l) :
    ∀ (L : List (Fin (M_steps d l N))) (y : X d l),
      walkKilled ex ω' A x L y = none →
      ∃ (k : ℕ) (idx : Fin k → Fin L.length) (v : Fin (k + 1) → X d l),
        A < torusDist d (l + 3) x y + k ∧
        StrictMono idx ∧ v 0 = y ∧
        ∀ r : Fin k,
          let m := L[(idx r).val]'(idx r).isLt
          v r.succ = combStep ex ω' m (v r.castSucc) ∧ v r.succ ≠ v r.castSucc := by
  intro L
  induction L with
  | nil =>
    intro y hnone
    by_cases hle : torusDist d (l + 3) x y ≤ A
    · simp [walkKilled, hle] at hnone
    · exact ⟨0, Fin.elim0, fun _ => y, by omega, fun a => Fin.elim0 a, rfl, fun r => Fin.elim0 r⟩
  | cons m rest ih =>
    intro y hnone
    by_cases hle : torusDist d (l + 3) x y ≤ A
    · simp only [walkKilled, hle, ↓reduceIte] at hnone
      set y' := combStep ex ω' m y
      obtain ⟨k, idx, v, hdist, hsm, hv0, hstep⟩ := ih y' hnone
      by_cases hmv : y' = y
      · refine ⟨k, fun r => ⟨(idx r).val + 1, Nat.succ_lt_succ (idx r).isLt⟩, v, by rw [← hmv]; exact hdist,
          fun a b hab => by show (idx a).val + 1 < (idx b).val + 1; exact Nat.succ_lt_succ (hsm hab),
          by rw [hv0, hmv], fun r => by simpa using hstep r⟩
      · have htri : torusDist d (l + 3) x y' ≤ torusDist d (l + 3) x y + 1 := by
          have : NeZero (l + 3) := neZero_add_three l
          have h1 : torusDist d (l + 3) y y' ≤ 1 := by
            have hedge_dist : torusDist d (l + 3) (stepEdges d l N m).1 (stepEdges d l N m).2 ≤ 1 := by
              unfold stepEdges edgePair torusDist
              rw [Finset.sup_le_iff]; intro i _
              set e := edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2
              by_cases hi : i = e.2
              · subst hi; simp only [↓reduceIte, sub_add_cancel_left]
                rw [LatticeNashFlows.zmodDist_neg]
                simpa using LatticeNashFlows.zmodDist_natCast_le (l + 3) 1
              · simp [hi, LatticeNashFlows.zmodDist_zero]
            have hsw : y' = Equiv.swap (stepEdges d l N m).1 (stepEdges d l N m).2 y := by
              have hmv' : combStep ex ω' m y ≠ y := hmv
              dsimp only [y']; unfold combStep at hmv' ⊢
              cases hr : ex.revealed m with
              | some b =>
                rw [hr] at hmv'
                cases b with
                | false => exact absurd rfl hmv'
                | true => rfl
              | none =>
                rw [hr] at hmv'
                by_cases hbit : flatCfg d l N ω' m = true
                · simp [hbit]
                · simp [hbit] at hmv'
            rw [hsw]
            by_cases h1 : y = (stepEdges d l N m).1
            · rw [h1, Equiv.swap_apply_left]; exact hedge_dist
            · by_cases h2 : y = (stepEdges d l N m).2
              · rw [h2, Equiv.swap_apply_right, torusDist_comm]; exact hedge_dist
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, torusDist_self]; exact Nat.zero_le 1
          have ht := torusDist_triangle d (l + 3) x y y'; omega
        let idx' : Fin (k + 1) → Fin (m :: rest).length :=
          Fin.cons ⟨0, Nat.succ_pos _⟩ (fun r => ⟨(idx r).val + 1, Nat.succ_lt_succ (idx r).isLt⟩)
        let v' : Fin (k + 2) → X d l := Fin.cons y v
        refine ⟨k + 1, idx', v', by omega, ?_, rfl, ?_⟩
        · intro a
          refine Fin.cases ?_ ?_ a
          · intro b
            refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun b' _ => by
              show 0 < (idx b').val + 1; omega) b
          · intro a' b
            refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) (fun b' h => by
              show (idx a').val + 1 < (idx b').val + 1
              exact Nat.succ_lt_succ (hsm (Fin.succ_lt_succ_iff.mp h))) b
        · intro r
          refine Fin.cases ?_ ?_ r
          · simp only [idx', v', Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ,
              List.getElem_cons_zero, hv0]; exact ⟨rfl, hmv⟩
          · intro r'
            have hcs : r'.succ.castSucc = r'.castSucc.succ := rfl
            simp only [idx', v', hcs, Fin.cons_succ, List.getElem_cons_succ]
            exact hstep r'
    · exact ⟨0, Fin.elim0, fun _ => y, by omega, fun a => Fin.elim0 a, rfl, fun r => Fin.elim0 r⟩

/-- Degree bound `Δ = 4 * d` for the doubled edge-incidence relation on `X d l`. -/
private def doubleAdj (d l : ℕ) (u : X d l) (e : Bool × Fin (K_edge d l)) (w : X d l) : Prop :=
  (u = (edgePair d l (edgeEnum d l e.2)).1 ∧ w = (edgePair d l (edgeEnum d l e.2)).2) ∨
  (u = (edgePair d l (edgeEnum d l e.2)).2 ∧ w = (edgePair d l (edgeEnum d l e.2)).1)

private noncomputable instance (d l : ℕ) (u : X d l) (e : Bool × Fin (K_edge d l)) (w : X d l) :
    Decidable (doubleAdj d l u e w) := by
  unfold doubleAdj; infer_instance

private lemma card_doubleAdj_le (d l : ℕ) (u : X d l) :
    (univ.filter (fun q : (Bool × Fin (K_edge d l)) × X d l => doubleAdj d l u q.1 q.2)).card ≤
      4 * d := by
  let f : Bool × Bool × Fin d → (Bool × Fin (K_edge d l)) × X d l := fun ⟨b, sgn, dir⟩ =>
    if sgn then
      ((b, (edgeEnum d l).symm (u, dir)), u + eVecT d (l + 3) dir)
    else
      ((b, (edgeEnum d l).symm (u - eVecT d (l + 3) dir, dir)), u - eVecT d (l + 3) dir)
  have hsub : univ.filter (fun q : (Bool × Fin (K_edge d l)) × X d l => doubleAdj d l u q.1 q.2) ⊆
      univ.image f := by
    intro ⟨⟨b, j⟩, w⟩ hq
    have hadj := (mem_filter.mp hq).2
    rw [mem_image]
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · set ed := edgeEnum d l j
      have hed1 : ed.1 = u := h1.symm
      have heq : ed = (u, ed.2) := Prod.ext hed1 rfl
      refine ⟨(b, true, ed.2), mem_univ _, ?_⟩
      simp only [f, ↓reduceIte]
      refine Prod.ext (Prod.ext rfl ?_) ?_
      · rw [← heq]; exact Equiv.symm_apply_apply (edgeEnum d l) j
      · rw [h2]; funext i; simp [edgePair, eVecT, hed1]
    · set ed := edgeEnum d l j
      have hed2 : ed.1 + eVecT d (l + 3) ed.2 = u := by
        rw [h1]; funext i; simp [edgePair, eVecT]
      have hed1 : ed.1 = u - eVecT d (l + 3) ed.2 := eq_sub_of_add_eq hed2
      have heq : ed = (u - eVecT d (l + 3) ed.2, ed.2) := Prod.ext hed1 rfl
      refine ⟨(b, false, ed.2), mem_univ _, ?_⟩
      simp only [f, Bool.false_eq_true, ↓reduceIte]
      refine Prod.ext (Prod.ext rfl ?_) ?_
      · rw [← heq]; exact Equiv.symm_apply_apply (edgeEnum d l) j
      · rw [h2]; exact hed1.symm
  calc (univ.filter (fun q : (Bool × Fin (K_edge d l)) × X d l => doubleAdj d l u q.1 q.2)).card
      ≤ (univ.image f).card := Finset.card_le_card hsub
    _ ≤ (univ : Finset (Bool × Bool × Fin d)).card := Finset.card_image_le
    _ = 4 * d := by simp [Fintype.card_prod]; ring

/-- General expected exit-mass bound over `(ω, ξ) ∼ jointWeight d l N (β / N) q`
for BOTH forward (`L = List.finRange M`) and backward (`L = (List.finRange M).reverse`)! -/
theorem localized_exit_mass_le (d l N A : ℕ) {β q : ℝ} (hd : 1 ≤ d)
    (hβ : 0 ≤ β) (hN_A : A ≤ N) (hN_pos : 1 ≤ N) (hp1 : β / (N : ℝ) ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hAβ : 16 * Real.exp 1 * (d : ℝ) * β ≤ (A : ℝ))
    (T : Finset (X d l)) (x : X d l) (isBwd : Bool) :
    let L := if isBwd then (List.finRange (M_steps d l N)).reverse else List.finRange (M_steps d l N)
    ∑ ex : Exposure d l N, expProb d l N (β / (N : ℝ)) q T ex *
        (1 - ∑ z : X d l, applyLocSteps ex (β / (N : ℝ)) A x L (deltaVec x) z) ≤
      (1 / 2 : ℝ) ^ A := by
  intro L
  set p := β / (N : ℝ)
  have hp0 : 0 ≤ p := div_nonneg hβ (Nat.cast_nonneg N)
  have hL_nd : L.Nodup := by
    dsimp only [L]; split_ifs
    · exact List.nodup_reverse.mpr (List.nodup_finRange _)
    · exact List.nodup_finRange _
  rw [sum_expProb_mul]
  simp_rw [exit_mass_eq_walkKilled_none _ p A x L hL_nd]
  -- Sum out `ξ`? Wait: `extractExposure` depends on `ξ`, so keep `jointWeight` and bound pointwise in `(ω, ω')`!
  -- Specifically, for fixed `(ω, ω')`, if `∃ ξ, walkKilled (extractExposure T ω ξ) ω' A x L x = none`,
  -- then the combined config `τ(ω, ω')` contains a monotone A-step walk from `x`!
  let sliceOf : Fin (M_steps d l N) → Fin N := fun m =>
    if isBwd then ((revProdEquiv N (K_edge d l)).symm m).1
    else (((revProdEquiv N (K_edge d l)).symm m).1).rev
  let edgeOf : Fin (M_steps d l N) → Fin (K_edge d l) := fun m =>
    ((revProdEquiv N (K_edge d l)).symm m).2
  let pairEquiv : (SwitchCfg d l N × SwitchCfg d l N) ≃ (Fin N → (Bool × Fin (K_edge d l)) → Bool) :=
    { toFun := fun ⟨ω, ω'⟩ s e =>
        let s' := if isBwd then s else s.rev
        if e.1 then ω' s' e.2 else ω s' e.2
      invFun := fun τ =>
        (fun s j => τ (if isBwd then s else s.rev) (false, j),
         fun s j => τ (if isBwd then s else s.rev) (true, j))
      left_inv := fun ⟨ω, ω'⟩ => by
        apply Prod.ext <;> funext s j <;> cases isBwd <;> simp
      right_inv := fun τ => by
        funext s ⟨b, j⟩; cases isBwd <;> cases b <;> simp }
  let walkEvt : (Fin N → (Bool × Fin (K_edge d l)) → Bool) → Prop := fun τ =>
    ∃ (v : Fin (A + 1) → X d l) (s : Fin A → Fin N) (e : Fin A → Bool × Fin (K_edge d l)),
      v 0 = x ∧ Monotone s ∧ Function.Injective (fun r : Fin A => (s r, e r)) ∧
      ∀ r : Fin A, doubleAdj d l (v r.castSucc) (e r) (v r.succ) ∧ τ (s r) (e r) = true
  have hdom : ∀ (ω ω' : SwitchCfg d l N) (ξ : SoftCfg d l),
      walkKilled (extractExposure d l N T ω ξ) ω' A x L x = none →
      walkEvt (pairEquiv (ω, ω')) := by
    intro ω ω' ξ hnone
    obtain ⟨k, idx, v, hdist, hsm, hv0, hstep⟩ :=
      walkKilled_none_exists_jumps (extractExposure d l N T ω ξ) ω' A x L x hnone
    rw [torusDist_self, zero_add] at hdist
    have hAk : A ≤ k := by omega
    let fA : Fin A → Fin k := fun r => ⟨r.val, lt_of_lt_of_le r.isLt hAk⟩
    let vA : Fin (A + 1) → X d l := fun i => v ⟨i.val, by omega⟩
    let mA : Fin A → Fin (M_steps d l N) := fun r => L[(idx (fA r)).val]'(idx (fA r)).isLt
    let sA : Fin A → Fin N := fun r => sliceOf (mA r)
    let bA : Fin A → Bool := fun r => decide ((extractExposure d l N T ω ξ).revealed (mA r) = none)
    let eA : Fin A → Bool × Fin (K_edge d l) := fun r => (bA r, edgeOf (mA r))
    have hmA_ord : ∀ a b : Fin A, a < b →
        if isBwd then (mA b).val < (mA a).val else (mA a).val < (mA b).val := by
      intro a b hab
      have hidx : (idx (fA a)).val < (idx (fA b)).val := hsm (show fA a < fA b from hab)
      dsimp only [mA]
      cases hb : isBwd
      · simp only [L, hb, Bool.false_eq_true, ↓reduceIte, List.getElem_finRange]
        exact hidx
      · simp only [L, hb, ↓reduceIte, List.getElem_reverse, List.length_finRange,
          List.getElem_finRange, Fin.val_cast]
        have h1 := (idx (fA a)).isLt; have h2 := (idx (fA b)).isLt
        simp only [L, hb, ↓reduceIte, List.length_reverse, List.length_finRange] at h1 h2
        omega
    have hmono : Monotone sA := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hord := hmA_ord a b hlt
        have hq : ∀ m : Fin (M_steps d l N),
            ((((revProdEquiv N (K_edge d l)).symm m).1).rev).val = m.val / K_edge d l := fun m => by
          simp [revProdEquiv, finProdFinEquiv]
        dsimp only [sA, sliceOf]
        cases hb : isBwd
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hord ⊢
          change ((((revProdEquiv N (K_edge d l)).symm (mA a)).1).rev).val ≤
            ((((revProdEquiv N (K_edge d l)).symm (mA b)).1).rev).val
          rw [hq, hq]; exact Nat.div_le_div_right (le_of_lt hord)
        · simp only [hb, ↓reduceIte] at hord ⊢
          have hdiv : (mA b).val / K_edge d l ≤ (mA a).val / K_edge d l := Nat.div_le_div_right (le_of_lt hord)
          rw [← hq, ← hq] at hdiv
          simp only [Fin.val_rev] at hdiv
          have h1 := ((revProdEquiv N (K_edge d l)).symm (mA a)).1.isLt
          have h2 := ((revProdEquiv N (K_edge d l)).symm (mA b)).1.isLt
          show (((revProdEquiv N (K_edge d l)).symm (mA a)).1).val ≤
            (((revProdEquiv N (K_edge d l)).symm (mA b)).1).val
          omega
    have hinj : Function.Injective (fun r : Fin A => (sA r, eA r)) := by
      intro r₁ r₂ heq
      have hs : sA r₁ = sA r₂ := congrArg Prod.fst heq
      have he : edgeOf (mA r₁) = edgeOf (mA r₂) := congrArg (fun z => z.2.2) heq
      have hs1 : ((revProdEquiv N (K_edge d l)).symm (mA r₁)).1 =
          ((revProdEquiv N (K_edge d l)).symm (mA r₂)).1 := by
        dsimp only [sA, sliceOf] at hs; cases isBwd <;> simpa using hs
      have hm_eq : mA r₁ = mA r₂ := (revProdEquiv N (K_edge d l)).symm.injective (Prod.ext hs1 he)
      have hidx_eq : idx (fA r₁) = idx (fA r₂) :=
        Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp hm_eq)
      have hf_eq : fA r₁ = fA r₂ := hsm.injective hidx_eq
      have hval : (fA r₁).val = (fA r₂).val := congrArg Fin.val hf_eq
      exact Fin.ext hval
    refine ⟨vA, sA, eA, hv0, hmono, hinj, fun r => ?_⟩
    have hst := hstep (fA r)
    have hveq1 : vA r.castSucc = v (fA r).castSucc := rfl
    have hveq2 : vA r.succ = v (fA r).succ := rfl
    rw [hveq1, hveq2]
    have hmv : combStep (extractExposure d l N T ω ξ) ω' (mA r) (v (fA r).castSucc) ≠
        v (fA r).castSucc := hst.1 ▸ hst.2
    have hsw_val : v (fA r).succ = Equiv.swap (stepEdges d l N (mA r)).1 (stepEdges d l N (mA r)).2
        (v (fA r).castSucc) := by
      rw [hst.1]
      change combStep (extractExposure d l N T ω ξ) ω' (mA r) (v (fA r).castSucc) = _
      unfold combStep at hmv ⊢
      cases hrev : (extractExposure d l N T ω ξ).revealed (mA r) with
      | some b =>
        rw [hrev] at hmv
        cases b with
        | false => exact absurd rfl hmv
        | true => rfl
      | none =>
        rw [hrev] at hmv
        by_cases hbit : flatCfg d l N ω' (mA r) = true
        · simp [hbit]
        · simp [hbit] at hmv
    have hadj : doubleAdj d l (v (fA r).castSucc) (eA r) (v (fA r).succ) := by
      unfold doubleAdj
      have hse : stepEdges d l N (mA r) = edgePair d l (edgeEnum d l (eA r).2) := rfl
      rw [← hse]
      by_cases h1 : v (fA r).castSucc = (stepEdges d l N (mA r)).1
      · left; exact ⟨h1, by rw [hsw_val, h1, Equiv.swap_apply_left]⟩
      · by_cases h2 : v (fA r).castSucc = (stepEdges d l N (mA r)).2
        · right; exact ⟨h2, by rw [hsw_val, h2, Equiv.swap_apply_right]⟩
        · exfalso; apply hst.2; rw [hsw_val, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hbit : pairEquiv (ω, ω') (sA r) (eA r) = true := by
      have hs_rev : (if isBwd then sA r else (sA r).rev) =
          ((revProdEquiv N (K_edge d l)).symm (mA r)).1 := by
        dsimp only [sA, sliceOf]; cases isBwd <;> simp
      dsimp only [pairEquiv, Equiv.coe_fn_mk, eA]
      rw [hs_rev]
      change (if bA r then flatCfg d l N ω' (mA r) else flatCfg d l N ω (mA r)) = true
      dsimp only [bA]
      by_cases hrev : (extractExposure d l N T ω ξ).revealed (mA r) = none
      · simp only [hrev, decide_true, ↓reduceIte]
        unfold combStep at hmv; rw [hrev] at hmv
        cases h' : flatCfg d l N ω' (mA r) with
        | true => rfl
        | false => simp [h'] at hmv
      · simp only [hrev, decide_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hrev
        unfold combStep at hmv; rw [hb] at hmv
        cases b with
        | false => exact absurd rfl hmv
        | true =>
          dsimp only [extractExposure] at hb
          split_ifs at hb
          exact Option.some.inj hb
    exact ⟨hadj, hbit⟩
  have hwt_pair : ∀ ω ω' : SwitchCfg d l N,
      bernWeight d l N p ω * bernWeight d l N p ω' =
        ∏ s : Fin N, ∏ e : Bool × Fin (K_edge d l), if pairEquiv (ω, ω') s e then p else 1 - p := by
    intro ω ω'
    let sRev : Fin N ≃ Fin N := if isBwd then Equiv.refl _ else Fin.revPerm
    have hsRev : ∀ s : Fin N, sRev s = if isBwd then s else s.rev := fun s => by
      dsimp only [sRev]; cases isBwd <;> rfl
    have hprod_b : ∀ s : Fin N,
        (∏ e : Bool × Fin (K_edge d l), if pairEquiv (ω, ω') s e then p else 1 - p) =
        (∏ j : Fin (K_edge d l), if ω (sRev s) j then p else 1 - p) *
        (∏ j : Fin (K_edge d l), if ω' (sRev s) j then p else 1 - p) := by
      intro s
      rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
      congr 1 <;> (apply Finset.prod_congr rfl; intro j _; simp [pairEquiv, hsRev])
    simp_rw [hprod_b, Finset.prod_mul_distrib]
    unfold bernWeight
    rw [Equiv.prod_comp sRev (fun s => ∏ j : Fin (K_edge d l), if ω s j then p else 1 - p),
      Equiv.prod_comp sRev (fun s => ∏ j : Fin (K_edge d l), if ω' s j then p else 1 - p)]
  -- Bound LHS by the `ordered_walk_prob_le` sum!
  classical
  have hbound1 : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          ∑ ω' : SwitchCfg d l N, bernWeight d l N p ω' *
            if walkKilled (extractExposure d l N T cfg.1 cfg.2) ω' A x L x = none then 1 else 0) ≤
      ∑ τ ∈ univ.filter walkEvt,
        ∏ s : Fin N, ∏ e : Bool × Fin (K_edge d l), if τ s e then p else 1 - p := by
    rw [Fintype.sum_prod_type]
    calc (∑ ω : SwitchCfg d l N, ∑ ξ : SoftCfg d l,
            jointWeight d l N p q (ω, ξ) *
              ∑ ω' : SwitchCfg d l N, bernWeight d l N p ω' *
                if walkKilled (extractExposure d l N T ω ξ) ω' A x L x = none then 1 else 0)
        ≤ ∑ ω : SwitchCfg d l N, ∑ ξ : SoftCfg d l,
            jointWeight d l N p q (ω, ξ) *
              ∑ ω' : SwitchCfg d l N, bernWeight d l N p ω' *
                if walkEvt (pairEquiv (ω, ω')) then 1 else 0 := by
          apply Finset.sum_le_sum; intro ω _
          apply Finset.sum_le_sum; intro ξ _
          apply mul_le_mul_of_nonneg_left _ (jointWeight_nonneg d l N hp0 hp1 hq0 hq1 (ω, ξ))
          apply Finset.sum_le_sum; intro ω' _
          apply mul_le_mul_of_nonneg_left _ (bernWeight_nonneg d l N p hp0 hp1 ω')
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact absurd (hdom ω ω' ξ h1) h2
          · norm_num
          · exact le_rfl
      _ = ∑ ω : SwitchCfg d l N, ∑ ω' : SwitchCfg d l N,
            bernWeight d l N p ω * bernWeight d l N p ω' *
              if walkEvt (pairEquiv (ω, ω')) then 1 else 0 := by
          apply Finset.sum_congr rfl; intro ω _
          calc (∑ ξ : SoftCfg d l, jointWeight d l N p q (ω, ξ) *
                  ∑ ω' : SwitchCfg d l N, bernWeight d l N p ω' *
                    if walkEvt (pairEquiv (ω, ω')) then 1 else 0)
              = (∑ ξ : SoftCfg d l, bernWeight d l N p ω * softWeight d l q ξ) *
                  ∑ ω' : SwitchCfg d l N, bernWeight d l N p ω' *
                    if walkEvt (pairEquiv (ω, ω')) then 1 else 0 := by
                rw [Finset.sum_mul]; rfl
            _ = bernWeight d l N p ω * ∑ ω' : SwitchCfg d l N, bernWeight d l N p ω' *
                  if walkEvt (pairEquiv (ω, ω')) then 1 else 0 := by
                rw [← Finset.mul_sum, sum_softWeight_eq_one, mul_one]
            _ = _ := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω' _; ring
      _ = ∑ pr : SwitchCfg d l N × SwitchCfg d l N,
            (∏ s : Fin N, ∏ e : Bool × Fin (K_edge d l), if pairEquiv pr s e then p else 1 - p) *
              if walkEvt (pairEquiv pr) then 1 else 0 := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro ω _
          apply Finset.sum_congr rfl; intro ω' _
          rw [hwt_pair ω ω']
      _ = ∑ τ : Fin N → (Bool × Fin (K_edge d l)) → Bool,
            if walkEvt τ then ∏ s : Fin N, ∏ e : Bool × Fin (K_edge d l), if τ s e then p else 1 - p else 0 := by
          rw [Equiv.sum_comp pairEquiv (fun τ =>
            (∏ s : Fin N, ∏ e : Bool × Fin (K_edge d l), if τ s e then p else 1 - p) *
              if walkEvt τ then 1 else 0)]
          apply Finset.sum_congr rfl; intro τ _; split_ifs <;> ring
      _ = _ := (Finset.sum_filter _ _).symm
  have hwalk := TreeSparsity.ordered_walk_prob_le N A (4 * d) hN_pos p hp0 hp1
    (doubleAdj d l) (card_doubleAdj_le d l) x
  have hch := TreeSparsity.choose_add_sub_div_pow_le N A hN_A hN_pos
  have hfact := TreeSparsity.pow_div_factorial_le_half_pow (u := 8 * (d : ℝ) * β) (by positivity) A
    (by linarith)
  have halg : ((4 * d : ℕ) : ℝ) ^ A * (Nat.choose (N + A - 1) A : ℝ) * p ^ A ≤
      (8 * (d : ℝ) * β) ^ A / (A.factorial : ℝ) := by
    have h1 : ((4 * d : ℕ) : ℝ) ^ A * (Nat.choose (N + A - 1) A : ℝ) * p ^ A =
        (4 * (d : ℝ) * β) ^ A * ((Nat.choose (N + A - 1) A : ℝ) / (N : ℝ) ^ A) := by
      dsimp only [p]; rw [Nat.cast_mul, Nat.cast_ofNat, div_pow, mul_pow]; ring
    rw [h1]
    calc (4 * (d : ℝ) * β) ^ A * ((Nat.choose (N + A - 1) A : ℝ) / (N : ℝ) ^ A)
        ≤ (4 * (d : ℝ) * β) ^ A * ((2 : ℝ) ^ A / (A.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hch (by positivity)
      _ = (8 * (d : ℝ) * β) ^ A / (A.factorial : ℝ) := by
          rw [mul_div_assoc', ← mul_pow]; congr 2; ring
  exact (hbound1.trans (by convert hwalk)).trans (halg.trans hfact)


end Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapBase
