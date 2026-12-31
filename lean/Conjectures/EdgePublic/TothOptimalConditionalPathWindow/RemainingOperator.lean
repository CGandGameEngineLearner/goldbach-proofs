import Mathlib
import Conjectures.EdgePublic.TothExteriorMinorsAndNextPinKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DiscreteHeat
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingLayers

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


namespace GoodTraj

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

/-! ## Section 1: Segment Matrix Helpers, Seam Matrix `remSeamMat` & One-Period Kernel `remU` -/

set_option maxHeartbeats 700000 in
lemma remSegMatSeq_add (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) (m k : ℕ) :
    γ.remSegMatSeq β P ω (cycLayer s) (m + k) =
      γ.remSegMatSeq β P ω (cycLayer (cycLayer s m)) k * γ.remSegMatSeq β P ω (cycLayer s) m := by
  induction k with
  | zero => simp [remSegMatSeq]
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [remSegMatSeq, ih, Matrix.mul_assoc]
    congr 2
    apply Fin.ext; simp [cycLayer, Nat.add_assoc]

set_option maxHeartbeats 700000 in
lemma remSegMatSeq_shift_one (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) (k : ℕ) :
    γ.remSegMatSeq β P ω (cycLayer s) (k + 1) =
      γ.remSegMatSeq β P ω (cycLayer (nextLayer s)) k * γ.remLayerMat β P ω s := by
  have h1 := γ.remSegMatSeq_add β P ω s 1 k
  rw [Nat.add_comm 1 k] at h1
  rw [h1]
  have hcyc : cycLayer s 1 = nextLayer s := by rw [← cycLayer_zero s, ← cycLayer_succ, cycLayer_zero]
  rw [hcyc]
  simp [remSegMatSeq, cycLayer_zero]

set_option maxHeartbeats 700000 in
lemma remSegMatSeq_doubly_stoch (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (lay : ℕ → Fin (numLayers d N)) (k : ℕ) :
    (∀ v u, 0 ≤ γ.remSegMatSeq β P ω lay k v u) ∧
    (∀ v, ∑ u : Tor d L, γ.remSegMatSeq β P ω lay k v u = 1) ∧
    (∀ u, ∑ v : Tor d L, γ.remSegMatSeq β P ω lay k v u = 1) := by
  induction k with
  | zero =>
    refine ⟨fun v u => by simp [remSegMatSeq, Matrix.one_apply]; split_ifs <;> norm_num,
      fun v => by simp [remSegMatSeq, Matrix.one_apply],
      fun u => by simp [remSegMatSeq, Matrix.one_apply]⟩
  | succ k ih =>
    obtain ⟨hLnn, hLrow, hLcol⟩ := γ.remLayerMat_doubly_stoch hβ P ω (lay k)
    obtain ⟨hSnn, hSrow, hScol⟩ := ih
    refine ⟨fun v u => Finset.sum_nonneg (fun w _ => mul_nonneg (hLnn v w) (hSnn w u)), ?_, ?_⟩
    · intro v; simp only [remSegMatSeq, Matrix.mul_apply]
      rw [Finset.sum_comm]
      trans (∑ w : Tor d L, γ.remLayerMat β P ω (lay k) v w * ∑ u : Tor d L, γ.remSegMatSeq β P ω lay k w u)
      · apply Finset.sum_congr rfl; intro w _; rw [Finset.mul_sum]
      · simp_rw [hSrow, mul_one]; exact hLrow v
    · intro u; simp only [remSegMatSeq, Matrix.mul_apply]
      rw [Finset.sum_comm]
      trans (∑ w : Tor d L, (∑ v : Tor d L, γ.remLayerMat β P ω (lay k) v w) * γ.remSegMatSeq β P ω lay k w u)
      · apply Finset.sum_congr rfl; intro w _; rw [Finset.sum_mul]
      · simp_rw [hLcol, one_mul]; exact hScol u

set_option maxHeartbeats 700000 in
lemma remLayerMat_normSq_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (v : Tor d L → ℝ) :
    normSqT (γ.remLayerMat β P ω s *ᵥ v) ≤ normSqT v := by
  obtain ⟨hnn, hrow, hcol⟩ := γ.remLayerMat_doubly_stoch hβ P ω s
  unfold normSqT
  have hcs : ∀ a : Tor d L, ((γ.remLayerMat β P ω s *ᵥ v) a) ^ 2 ≤
      ∑ b : Tor d L, γ.remLayerMat β P ω s a b * (v b) ^ 2 := by
    intro a
    have h1 : (∑ b : Tor d L, γ.remLayerMat β P ω s a b * v b) ^ 2 ≤
        (∑ b : Tor d L, γ.remLayerMat β P ω s a b) *
        (∑ b : Tor d L, γ.remLayerMat β P ω s a b * (v b) ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Tor d L))
        (fun b => Real.sqrt (γ.remLayerMat β P ω s a b))
        (fun b => Real.sqrt (γ.remLayerMat β P ω s a b) * v b)
      have hlhs : ∑ b : Tor d L, Real.sqrt (γ.remLayerMat β P ω s a b) *
          (Real.sqrt (γ.remLayerMat β P ω s a b) * v b) =
          ∑ b : Tor d L, γ.remLayerMat β P ω s a b * v b := by
        apply Finset.sum_congr rfl; intro b _
        rw [← mul_assoc, Real.mul_self_sqrt (hnn a b)]
      have hr1 : ∑ b : Tor d L, Real.sqrt (γ.remLayerMat β P ω s a b) ^ 2 =
          ∑ b : Tor d L, γ.remLayerMat β P ω s a b :=
        Finset.sum_congr rfl (fun b _ => Real.sq_sqrt (hnn a b))
      have hr2 : ∑ b : Tor d L, (Real.sqrt (γ.remLayerMat β P ω s a b) * v b) ^ 2 =
          ∑ b : Tor d L, γ.remLayerMat β P ω s a b * (v b) ^ 2 := by
        apply Finset.sum_congr rfl; intro b _; rw [mul_pow, Real.sq_sqrt (hnn a b)]
      rw [hlhs, hr1, hr2] at hsq; exact hsq
    rw [hrow a, one_mul] at h1; exact h1
  calc ∑ a : Tor d L, ((γ.remLayerMat β P ω s *ᵥ v) a) ^ 2
      ≤ ∑ a : Tor d L, ∑ b : Tor d L, γ.remLayerMat β P ω s a b * (v b) ^ 2 :=
        Finset.sum_le_sum (fun a _ => hcs a)
    _ = ∑ b : Tor d L, (∑ a : Tor d L, γ.remLayerMat β P ω s a b) * (v b) ^ 2 := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul]
    _ = ∑ b : Tor d L, (v b) ^ 2 := by simp_rw [hcol, one_mul]

set_option maxHeartbeats 700000 in
lemma remSegMatSeq_normSq_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (lay : ℕ → Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ) :
    normSqT (γ.remSegMatSeq β P ω lay k *ᵥ v) ≤ normSqT v := by
  induction k with
  | zero => simp [remSegMatSeq]
  | succ k ih =>
    simp only [remSegMatSeq, ← Matrix.mulVec_mulVec]
    exact (γ.remLayerMat_normSq_le hβ P ω (lay k) _).trans ih

set_option maxHeartbeats 700000 in
lemma remSegMatSeq_transpose_normSq_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (lay : ℕ → Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ) :
    normSqT ((γ.remSegMatSeq β P ω lay k)ᵀ *ᵥ v) ≤ normSqT v := by
  induction k generalizing v with
  | zero => simp [remSegMatSeq]
  | succ k ih =>
    simp only [remSegMatSeq, Matrix.transpose_mul, γ.remLayerMat_symm, ← Matrix.mulVec_mulVec]
    exact (ih _).trans (γ.remLayerMat_normSq_le hβ P ω (lay k) v)

set_option maxHeartbeats 700000 in
/-- Unified pin set: `killY = true` (Step 1: permanent pin at `(0, y)` plus test set `T₀` at `s_l`)
or `killY = false` (Step 2: soft pins plus test set `T₀` at `s_l`). -/
def remPinP (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (killY : Bool)
    (s_l : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) : Finset (VNet d L N) :=
  (if killY then γ.step1BasePins else softPins d L N) ∪ testPins s_l T₀

set_option maxHeartbeats 700000 in
/-- Exposure tuple `(remBlockedSet σ P ω, exposed_bits)` for the remaining network. -/
def remExposureOf (hL : Even L) (hd : 0 < d) (hN : 0 < N) (σ : Equiv.Perm (Tor d L))
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) :
    Finset (VNet d L N) × Finset (SwIdx d L N hd × Bool) :=
  let B := remBlockedSet hL hd hN σ P ω
  (B, (usedSw B).image (fun i => (i, ω i)))

set_option maxHeartbeats 700000 in
/-- Seam transition matrix from layer `S` (before seam) to layer `0` (after seam):
maps `u` to `v = Equiv.swap x y u` with survival weight `1 - q` if `v ∈ vRem` (and `v ≠ y` when `killY = true`). -/
def remSeamMat (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (killY : Bool) (q : ℝ) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  fun v u => if v ∈ γ.vRem ∧ ¬ (killY = true ∧ v = y) ∧ v = Equiv.swap x y u then 1 - q else 0

set_option maxHeartbeats 700000 in
lemma remSeamMat_true_apply (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (q : ℝ) (v u : Tor d L) :
    γ.remSeamMat true q v u = if v ∈ γ.vRem ∧ v ≠ y ∧ v = u then 1 - q else 0 := by
  unfold remSeamMat
  refine ite_eq_ite_of_iff ?_ (fun _ => rfl) (fun _ => rfl)
  simp only [true_and]
  constructor
  · rintro ⟨hvrem, hvy, hvu⟩
    have hvx : v ≠ x := fun h => (Finset.mem_sdiff.mp hvrem).2 (h ▸ γ.x_mem_occAfter)
    have hu : u = Equiv.swap x y v := by rw [hvu, Equiv.swap_apply_self]
    rw [Equiv.swap_apply_of_ne_of_ne hvx hvy] at hu
    exact ⟨hvrem, hvy, hu.symm⟩
  · rintro ⟨hvrem, hvy, rfl⟩
    have hvx : v ≠ x := fun h => (Finset.mem_sdiff.mp hvrem).2 (h ▸ γ.x_mem_occAfter)
    exact ⟨hvrem, hvy, (Equiv.swap_apply_of_ne_of_ne hvx hvy).symm⟩

set_option maxHeartbeats 700000 in
lemma remSeamMat_false_transpose_mulVec_single_y (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (q : ℝ) (u : Tor d L) :
    ((γ.remSeamMat false q)ᵀ *ᵥ etaT {y}) u = if u = x then 1 - q else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, etaT, Finset.mem_singleton]
  rw [Finset.sum_eq_single y]
  · simp only [ite_true, mul_one, remSeamMat, γ.y_mem_vRem, Bool.false_eq_true, false_and,
      not_false_eq_true, true_and]
    exact ite_eq_ite_of_iff ⟨fun h => by
        have h1 := congrArg (Equiv.swap x y) h
        simpa [Equiv.swap_apply_right, Equiv.swap_apply_self] using h1.symm,
      fun h => by rw [h, Equiv.swap_apply_left]⟩ (fun _ => rfl) (fun _ => rfl)
  · intro v _ hvy; simp [hvy]
  · intro h; exact absurd (Finset.mem_univ y) h

set_option maxHeartbeats 700000 in
lemma remSeamMat_substoch (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (killY : Bool) {q : ℝ} (hq1 : q ≤ 1) :
    (∀ v u, 0 ≤ γ.remSeamMat killY q v u) ∧
    (∀ v, ∑ u : Tor d L, γ.remSeamMat killY q v u ≤ 1 - q) ∧
    (∀ u, ∑ v : Tor d L, γ.remSeamMat killY q v u ≤ 1 - q) := by
  have h1q : 0 ≤ 1 - q := by linarith
  refine ⟨fun v u => by unfold remSeamMat; split_ifs <;> linarith, ?_, ?_⟩
  · intro v
    rw [Finset.sum_eq_single (Equiv.swap x y v)]
    · unfold remSeamMat; split_ifs <;> linarith
    · intro u _ hne; unfold remSeamMat
      have hne' : v ≠ Equiv.swap x y u := fun h => hne (by rw [h, Equiv.swap_apply_self])
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u
    rw [Finset.sum_eq_single (Equiv.swap x y u)]
    · unfold remSeamMat; split_ifs <;> linarith
    · intro v _ hne; unfold remSeamMat; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 700000 in
lemma remSeamMat_normSq_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (killY : Bool) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (v : Tor d L → ℝ) :
    normSqT (γ.remSeamMat killY q *ᵥ v) ≤ normSqT v ∧
    normSqT ((γ.remSeamMat killY q)ᵀ *ᵥ v) ≤ normSqT v := by
  have h1q2 : (1 - q) ^ 2 ≤ 1 := by nlinarith
  constructor
  · unfold normSqT
    have hpt : ∀ a : Tor d L, ((γ.remSeamMat killY q *ᵥ v) a) ^ 2 ≤ (v (Equiv.swap x y a)) ^ 2 := by
      intro a; simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (Equiv.swap x y a)]
      · unfold remSeamMat; split_ifs
        · rw [mul_pow]; nlinarith [sq_nonneg (v (Equiv.swap x y a))]
        · simp [sq_nonneg]
      · intro b _ hne; unfold remSeamMat
        have hne' : a ≠ Equiv.swap x y b := fun h => hne (by rw [h, Equiv.swap_apply_self])
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (Finset.sum_le_sum (fun a _ => hpt a)).trans_eq
      (Equiv.sum_comp (Equiv.swap x y) (fun z => (v z) ^ 2))
  · unfold normSqT
    have hpt : ∀ a : Tor d L, (((γ.remSeamMat killY q)ᵀ *ᵥ v) a) ^ 2 ≤ (v (Equiv.swap x y a)) ^ 2 := by
      intro a; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_eq_single (Equiv.swap x y a)]
      · unfold remSeamMat; split_ifs
        · rw [mul_pow]; nlinarith [sq_nonneg (v (Equiv.swap x y a))]
        · simp [sq_nonneg]
      · intro b _ hne; unfold remSeamMat; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (Finset.sum_le_sum (fun a _ => hpt a)).trans_eq
      (Equiv.sum_comp (Equiv.swap x y) (fun z => (v z) ^ 2))

set_option maxHeartbeats 700000 in
/-- Exact one-period substochastic transition operator `remU` at slice `s_l`. -/
def remU (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (killY : Bool) (β q : ℝ)
    (s_l : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  let P := γ.remPinP killY s_l T₀
  γ.remSegMatSeq β P ω (cycLayer ⟨0, numLayers_pos hd hN⟩) s_l.val *
    γ.remSeamMat killY q *
    γ.remSegMatSeq β P ω (cycLayer s_l) (numLayers d N - s_l.val)

set_option maxHeartbeats 700000 in
lemma remU_substoch (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (killY : Bool)
    {β q : ℝ} (hβ : 0 < β) (hq1 : q ≤ 1)
    (s_l : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) :
    (∀ v u, 0 ≤ γ.remU killY β q s_l T₀ ω v u) ∧
    (∀ v, ∑ u : Tor d L, γ.remU killY β q s_l T₀ ω v u ≤ 1 - q) ∧
    (∀ u, ∑ v : Tor d L, γ.remU killY β q s_l T₀ ω v u ≤ 1 - q) := by
  let P := γ.remPinP killY s_l T₀
  set A := γ.remSegMatSeq β P ω (cycLayer ⟨0, numLayers_pos hd hN⟩) s_l.val
  set M := γ.remSeamMat killY q
  set B := γ.remSegMatSeq β P ω (cycLayer s_l) (numLayers d N - s_l.val)
  obtain ⟨hAnn, hArow, hAcol⟩ := γ.remSegMatSeq_doubly_stoch hβ P ω (cycLayer ⟨0, numLayers_pos hd hN⟩) s_l.val
  obtain ⟨hMnn, hMrow, hMcol⟩ := γ.remSeamMat_substoch killY hq1
  obtain ⟨hBnn, hBrow, hBcol⟩ := γ.remSegMatSeq_doubly_stoch hβ P ω (cycLayer s_l) (numLayers d N - s_l.val)
  have hAM_nn : ∀ v w, 0 ≤ (A * M) v w := fun v w =>
    Finset.sum_nonneg (fun z _ => mul_nonneg (hAnn v z) (hMnn z w))
  have hAM_row : ∀ v, ∑ w : Tor d L, (A * M) v w ≤ 1 - q := fun v => by
    simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
    calc ∑ z : Tor d L, ∑ w : Tor d L, A v z * M z w
        = ∑ z : Tor d L, A v z * ∑ w : Tor d L, M z w :=
          Finset.sum_congr rfl (fun z _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑ z : Tor d L, A v z * (1 - q) :=
          Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hMrow z) (hAnn v z))
      _ = (∑ z : Tor d L, A v z) * (1 - q) := (Finset.sum_mul _ _ _).symm
      _ = 1 - q := by rw [hArow v, one_mul]
  have hAM_col : ∀ w, ∑ v : Tor d L, (A * M) v w ≤ 1 - q := fun w => by
    simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
    calc ∑ z : Tor d L, ∑ v : Tor d L, A v z * M z w
        = ∑ z : Tor d L, (∑ v : Tor d L, A v z) * M z w :=
          Finset.sum_congr rfl (fun z _ => (Finset.sum_mul _ _ _).symm)
      _ = ∑ z : Tor d L, M z w := by apply Finset.sum_congr rfl; intro z _; rw [hAcol z, one_mul]
      _ ≤ 1 - q := hMcol w
  refine ⟨fun v u => Finset.sum_nonneg (fun w _ => mul_nonneg (hAM_nn v w) (hBnn w u)), ?_, ?_⟩
  · intro v; change ∑ u : Tor d L, ((A * M) * B) v u ≤ 1 - q
    simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
    calc ∑ w : Tor d L, ∑ u : Tor d L, (A * M) v w * B w u
        = ∑ w : Tor d L, (A * M) v w * ∑ u : Tor d L, B w u :=
          Finset.sum_congr rfl (fun w _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ w : Tor d L, (A * M) v w := by apply Finset.sum_congr rfl; intro w _; rw [hBrow w, mul_one]
      _ ≤ 1 - q := hAM_row v
  · intro u; change ∑ v : Tor d L, ((A * M) * B) v u ≤ 1 - q
    simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
    calc ∑ w : Tor d L, ∑ v : Tor d L, (A * M) v w * B w u
        = ∑ w : Tor d L, (∑ v : Tor d L, (A * M) v w) * B w u :=
          Finset.sum_congr rfl (fun w _ => (Finset.sum_mul _ _ _).symm)
      _ ≤ ∑ w : Tor d L, (1 - q) * B w u :=
          Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_right (hAM_col w) (hBnn w u))
      _ = (1 - q) * ∑ w : Tor d L, B w u := (Finset.mul_sum _ _ _).symm
      _ = 1 - q := by rw [hBcol u, mul_one]

set_option maxHeartbeats 700000 in
/-- Dirichlet form associated to any operator `U` on `Tor d L`. -/
def remDirichlet (U : Matrix (Tor d L) (Tor d L) ℝ) (v : Tor d L → ℝ) : ℝ :=
  ipT v (v - (1 / 2 : ℝ) • (U *ᵥ v + Uᵀ *ᵥ v))

set_option maxHeartbeats 700000 in
lemma remDirichlet_eq_normSq_sub_ip (U : Matrix (Tor d L) (Tor d L) ℝ) (v : Tor d L → ℝ) :
    remDirichlet U v = normSqT v - ipT v (U *ᵥ v) := by
  have hsym : ipT v (U *ᵥ v) = ipT v (Uᵀ *ᵥ v) := by rw [ipT_comm, ipT_mulVec]
  unfold remDirichlet normSqT ipT
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, sq]
  have h1 : ∑ z : Tor d L, v z * (1 / 2 * (U *ᵥ v) z) = (1 / 2 : ℝ) * ipT v (U *ᵥ v) := by
    unfold ipT; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
  have h2 : ∑ z : Tor d L, v z * (1 / 2 * (Uᵀ *ᵥ v) z) = (1 / 2 : ℝ) * ipT v (Uᵀ *ᵥ v) := by
    unfold ipT; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
  unfold ipT at hsym h1 h2; linarith only [hsym, h1, h2]

set_option maxHeartbeats 700000 in
lemma normSq_sub_U_le_two_remDirichlet (U : Matrix (Tor d L) (Tor d L) ℝ) (g : Tor d L → ℝ) :
    normSqT g - normSqT (U *ᵥ g) ≤ 2 * remDirichlet U g ∧
    normSqT g - normSqT (Uᵀ *ᵥ g) ≤ 2 * remDirichlet U g := by
  have hbase : ∀ w : Tor d L → ℝ, normSqT g - normSqT w ≤ 2 * (normSqT g - ipT g w) := fun w => by
    have hdiff : 2 * (normSqT g - ipT g w) - (normSqT g - normSqT w) = normSqT (g - w) := by
      unfold normSqT ipT; simp only [Pi.sub_apply]
      have hsq : ∑ z : Tor d L, (g z - w z) ^ 2 =
          (∑ z : Tor d L, (g z) ^ 2) - 2 * (∑ z : Tor d L, g z * w z) + ∑ z : Tor d L, (w z) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro z _; ring
      rw [hsq]; ring
    linarith [normSqT_nonneg (g - w)]
  rw [remDirichlet_eq_normSq_sub_ip]
  refine ⟨hbase (U *ᵥ g), ?_⟩
  have hsym : ipT g (U *ᵥ g) = ipT g (Uᵀ *ᵥ g) := by rw [ipT_comm, ipT_mulVec]
  rw [hsym]; exact hbase (Uᵀ *ᵥ g)

set_option maxHeartbeats 700000 in
/-- Unique harmonic potential `f` for `remU`, extracted from `substoch_killed_return_dissipation`. -/
def remKilledF (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (killY : Bool)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s_l : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) : Tor d L → ℝ :=
  (substoch_killed_return_dissipation (γ.remU killY β q s_l T₀ ω) hq0 hq1
    (γ.remU_substoch killY hβ hq1.le s_l T₀ ω).1
    (γ.remU_substoch killY hβ hq1.le s_l T₀ ω).2.1
    (γ.remU_substoch killY hβ hq1.le s_l T₀ ω).2.2 T₀).2.choose

set_option maxHeartbeats 700000 in
lemma remKilledF_spec (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (killY : Bool)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s_l : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) :
    let U := γ.remU killY β q s_l T₀ ω
    let f := γ.remKilledF killY hβ hq0 hq1 s_l T₀ ω
    (∀ v, q * normSqT v ≤ remDirichlet U v) ∧
    (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
    (∀ z ∈ T₀, f z = 1) ∧
    (∀ z ∉ T₀, f z = (Uᵀ *ᵥ f) z) ∧
    ipT (U *ᵥ etaT T₀) f + remDirichlet U (f - etaT T₀) =
      ipT (U *ᵥ etaT T₀) (etaT T₀) +
      ipT (U *ᵥ etaT T₀) (f - etaT T₀) +
      ipT (Uᵀ *ᵥ etaT T₀) (f - etaT T₀) := by
  have h := substoch_killed_return_dissipation (γ.remU killY β q s_l T₀ ω) hq0 hq1
    (γ.remU_substoch killY hβ hq1.le s_l T₀ ω).1
    (γ.remU_substoch killY hβ hq1.le s_l T₀ ω).2.1
    (γ.remU_substoch killY hβ hq1.le s_l T₀ ω).2.2 T₀
  exact ⟨h.1, h.2.choose_spec⟩

set_option maxHeartbeats 700000 in
lemma remKilledF_unique (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (killY : Bool)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s_l : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    {h : Tor d L → ℝ} (hT : ∀ z ∈ T₀, h z = 1)
    (hoff : ∀ z ∉ T₀, h z = ((γ.remU killY β q s_l T₀ ω)ᵀ *ᵥ h) z) :
    h = γ.remKilledF killY hβ hq0 hq1 s_l T₀ ω := by
  set U := γ.remU killY β q s_l T₀ ω
  set f := γ.remKilledF killY hβ hq0 hq1 s_l T₀ ω
  obtain ⟨_, _, hfT, hfoff, _⟩ := γ.remKilledF_spec killY hβ hq0 hq1 s_l T₀ ω
  obtain ⟨hUnn, _, hUcol⟩ := γ.remU_substoch killY hβ hq1.le s_l T₀ ω
  let M : ℝ := (Finset.univ : Finset (Tor d L)).sup' ⟨x, Finset.mem_univ x⟩ (fun z => |h z - f z|)
  have hM_ge : ∀ z, |h z - f z| ≤ M := fun z => Finset.le_sup' (fun z => |h z - f z|) (Finset.mem_univ z)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM_ge x)
  change ∀ z ∈ T₀, f z = 1 at hfT
  change ∀ z ∉ T₀, f z = (Uᵀ *ᵥ f) z at hfoff
  have hM_le : M ≤ (1 - q) * M := by
    apply Finset.sup'_le; intro z _
    by_cases hz : z ∈ T₀
    · rw [hT z hz, hfT z hz, sub_self, abs_zero]; nlinarith
    · rw [hoff z hz, hfoff z hz]
      have hsub : (Uᵀ *ᵥ h) z - (Uᵀ *ᵥ f) z = ∑ u : Tor d L, U u z * (h u - f u) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro u _; ring
      rw [hsub]
      calc |∑ u : Tor d L, U u z * (h u - f u)|
          ≤ ∑ u : Tor d L, |U u z * (h u - f u)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u : Tor d L, U u z * |h u - f u| := by
            apply Finset.sum_congr rfl; intro u _; rw [abs_mul, abs_of_nonneg (hUnn u z)]
        _ ≤ ∑ u : Tor d L, U u z * M :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hM_ge u) (hUnn u z))
        _ = (∑ u : Tor d L, U u z) * M := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 - q) * M := mul_le_mul_of_nonneg_right (hUcol z) hM_nn
  have hM0 : M = 0 := by nlinarith
  funext z; have := hM_ge z; rw [hM0] at this; linarith [abs_eq_zero.mp (le_antisymm this (abs_nonneg _))]

set_option maxHeartbeats 700000 in
lemma remLayerMat_eq_of_exposure (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) {ω₁ ω₂ : SwCfg d L N hd}
    (h1 : γ.isRemCfg ω₁) (h2 : γ.isRemCfg ω₂)
    (hexp : remExposureOf hL hd hN (Equiv.swap x y) P ω₁ = remExposureOf hL hd hN (Equiv.swap x y) P ω₂)
    (s : Fin (numLayers d N)) :
    γ.remLayerMat β P ω₁ s = γ.remLayerMat β P ω₂ s := by
  have hB : remBlockedSet hL hd hN (Equiv.swap x y) P ω₁ = remBlockedSet hL hd hN (Equiv.swap x y) P ω₂ :=
    congrArg Prod.fst hexp
  have hbits : (usedSw (remBlockedSet hL hd hN (Equiv.swap x y) P ω₁)).image (fun i => (i, ω₁ i)) =
      (usedSw (remBlockedSet hL hd hN (Equiv.swap x y) P ω₂)).image (fun i => (i, ω₂ i)) :=
    congrArg Prod.snd hexp
  have hBlay : remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω₁ =
      remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω₂ := by
    ext z; simp [remBlockedAtLayer, hB]
  have hsw_eq : ∀ u : Tor d L,
      u ∈ γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω₁ ∨
      mate (layerM hd s) u ∈ γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω₁ →
      ω₁ (Sum.inl (edgeSwOf hL hd s u)) = ω₂ (Sum.inl (edgeSwOf hL hd s u)) := by
    intro u hu
    have hcase : (u ∈ γ.occAt s ∨ mate (layerM hd s) u ∈ γ.occAt s) ∨
        (u ∈ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω₁ ∨
         mate (layerM hd s) u ∈ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω₁) := by
      rcases hu with ha | hb
      · rcases Finset.mem_union.mp ha with h | h <;> [exact Or.inl (Or.inl h); exact Or.inr (Or.inl h)]
      · rcases Finset.mem_union.mp hb with h | h <;> [exact Or.inl (Or.inr h); exact Or.inr (Or.inr h)]
    rcases hcase with hocc | hblk
    · rcases hocc with h | h
      · rcases Finset.mem_image.mp h with ⟨a, _, rfl⟩
        exact (h1.1 a s).trans (h2.1 a s).symm
      · rcases Finset.mem_image.mp h with ⟨a, _, ha⟩
        have he : edgeSwOf hL hd s u = γ.fixedEdgeOf a s := by
          unfold fixedEdgeOf; rw [ha, edgeSwOf_mate]
        rw [he]; exact (h1.1 a s).trans (h2.1 a s).symm
    · have hj : (Sum.inl (edgeSwOf hL hd s u) : SwIdx d L N hd) ∈
          usedSw (remBlockedSet hL hd hN (Equiv.swap x y) P ω₁) := by
        simp only [usedSw, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hblk with h | h
        · have hmem := (Finset.mem_filter.mp h).2
          rcases vertex_is_port hL hd (Sum.inl (s, u)) with hp | hp
          · exact Or.inl (hp ▸ hmem)
          · exact Or.inr (hp ▸ hmem)
        · have hmem := (Finset.mem_filter.mp h).2
          have hswm : swOfVertex hL hd (Sum.inl (s, mate (layerM hd s) u)) =
              Sum.inl (edgeSwOf hL hd s u) := by simp [swOfVertex, edgeSwOf_mate]
          rcases vertex_is_port hL hd (Sum.inl (s, mate (layerM hd s) u)) with hp | hp
          · exact Or.inl (hswm ▸ hp ▸ hmem)
          · exact Or.inr (hswm ▸ hp ▸ hmem)
      have hmem1 : (Sum.inl (edgeSwOf hL hd s u), ω₁ (Sum.inl (edgeSwOf hL hd s u))) ∈
          (usedSw (remBlockedSet hL hd hN (Equiv.swap x y) P ω₂)).image (fun i => (i, ω₂ i)) :=
        hbits ▸ Finset.mem_image.mpr ⟨_, hj, rfl⟩
      rcases Finset.mem_image.mp hmem1 with ⟨i', _, hi'⟩
      injection hi' with h1' h2'; subst i'; exact h2'.symm
  ext v u
  unfold remLayerMat; simp only [hBlay]
  split_ifs with hcond <;> try rfl
  all_goals
    have hlp : layerPerm hL hd ω₁ s u = layerPerm hL hd ω₂ s u := by
      simp only [layerPerm, Equiv.coe_fn_mk, hsw_eq u (by rw [hBlay]; exact hcond)]
    grind

set_option maxHeartbeats 700000 in
lemma remU_and_killedF_eq_of_exposure (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (killY : Bool)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s_l : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    {ω₁ ω₂ : SwCfg d L N hd} (h1 : γ.isRemCfg ω₁) (h2 : γ.isRemCfg ω₂)
    (hexp : remExposureOf hL hd hN (Equiv.swap x y) (γ.remPinP killY s_l T₀) ω₁ =
      remExposureOf hL hd hN (Equiv.swap x y) (γ.remPinP killY s_l T₀) ω₂) :
    γ.remU killY β q s_l T₀ ω₁ = γ.remU killY β q s_l T₀ ω₂ ∧
    γ.remKilledF killY hβ hq0 hq1 s_l T₀ ω₁ = γ.remKilledF killY hβ hq0 hq1 s_l T₀ ω₂ := by
  have hseg : ∀ (lay : ℕ → Fin (numLayers d N)) (k : ℕ),
      γ.remSegMatSeq β (γ.remPinP killY s_l T₀) ω₁ lay k =
      γ.remSegMatSeq β (γ.remPinP killY s_l T₀) ω₂ lay k := fun lay k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [remSegMatSeq, ih, γ.remLayerMat_eq_of_exposure β _ h1 h2 hexp (lay k)]
  have hU : γ.remU killY β q s_l T₀ ω₁ = γ.remU killY β q s_l T₀ ω₂ := by
    simp only [remU, hseg]
  refine ⟨hU, ?_⟩
  obtain ⟨_, _, hfT, hfoff, _⟩ := γ.remKilledF_spec killY hβ hq0 hq1 s_l T₀ ω₁
  exact γ.remKilledF_unique killY hβ hq0 hq1 s_l T₀ ω₂ hfT (fun z hz => by rw [← hU]; exact hfoff z hz)

end GoodTraj
end
end TothOCW
