import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.HoffmanRounding
import Conjectures.Erdos.P585.CyclesSwitches
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.Sec678Engine
import Conjectures.Erdos.P585.Sec6PathCoverHelpers
import Conjectures.Erdos.P585.Lemma61Chain

open scoped BigOperators
open Finset

namespace Conjectures.Erdos.P585

/-!
# Section 6 Lemma 6.1 Bridge and Nonbacktracking Walk Engine

1. Path-space probabilities, exact time-reversal identity, and factor-3 initial, suffix,
   and separated initial-suffix bridge comparisons.
2. Nonbacktracking alternating-walk expansion in high-girth graphs giving `(3 / D)^l`
   `l`-step kernel bounds for `Q_F` and `Q_F^*`, ball containment, and short closed-walk
   exclusion.
-/

/-! ## Part C: Path Probabilities, Reversal, and Factor-3 Bridge Comparisons -/

section WalkProbBridges

/-- Trajectory probability under transition kernel `K : S → S → ℝ`. -/
def walkProb {S : Type*} (K : S → S → ℝ) (n : ℕ) (ω : Fin (n + 1) → S) : ℝ :=
  ∏ t : Fin n, K (ω t.castSucc) (ω t.succ)

/-- Reverse a length-`n` trajectory `ω : Fin (n + 1) → S`. -/
def revWalk {S : Type*} {n : ℕ} (ω : Fin (n + 1) → S) : Fin (n + 1) → S :=
  fun i => ω i.rev

lemma revWalk_revWalk {S : Type*} {n : ℕ} (ω : Fin (n + 1) → S) : revWalk (revWalk ω) = ω := by
  ext i; simp [revWalk]

lemma revWalk_zero {S : Type*} {n : ℕ} (ω : Fin (n + 1) → S) : revWalk ω 0 = ω (Fin.last n) := by
  simp [revWalk]

lemma revWalk_last {S : Type*} {n : ℕ} (ω : Fin (n + 1) → S) : revWalk ω (Fin.last n) = ω 0 := by
  simp [revWalk]

/-- Extract the length-`k` initial of a length-`n` trajectory (`k ≤ n`). -/
def walkPrefix {S : Type*} {n : ℕ} (k : ℕ) (hk : k ≤ n) (ω : Fin (n + 1) → S) :
    Fin (k + 1) → S :=
  fun i => ω ⟨i.1, by omega⟩

/-- Extract the length-`(n - k)` suffix of a length-`n` trajectory (`k ≤ n`). -/
def walkSuffix {S : Type*} {n : ℕ} (k : ℕ) (hk : k ≤ n) (ω : Fin (n + 1) → S) :
    Fin (n - k + 1) → S :=
  fun i => ω ⟨k + i.1, by omega⟩

/-- Glue a length-`k` initial and length-`(n - k)` suffix into a length-`n` trajectory. -/
def glueWalk {S : Type*} {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (α : Fin (k + 1) → S) (β : Fin (n - k + 1) → S) : Fin (n + 1) → S :=
  fun i => if hi : i.1 ≤ k then α ⟨i.1, by omega⟩ else β ⟨i.1 - k, by omega⟩

lemma walkProb_nonneg {S : Type*} {K : S → S → ℝ} (hK : ∀ u v, 0 ≤ K u v)
    (n : ℕ) (ω : Fin (n + 1) → S) : 0 ≤ walkProb K n ω :=
  Finset.prod_nonneg fun _ _ => hK _ _

/-- `walkProb` satisfies the exact time-reversal identity under `π u * K u v = π v * KRev v u`. -/
theorem walkProb_rev_eq {S : Type*} (K KRev : S → S → ℝ) (π : S → ℝ)
    (hbal : ∀ u v, π u * K u v = π v * KRev v u) :
    ∀ (n : ℕ) (ω : Fin (n + 1) → S),
      π (ω 0) * walkProb K n ω = π (ω (Fin.last n)) * walkProb KRev n (revWalk ω)
  | 0, ω => by simp [walkProb, revWalk]
  | n + 1, ω => by
    let ω' : Fin (n + 1) → S := fun i => ω i.succ
    have hstep : walkProb K (n + 1) ω = K (ω 0) (ω (Fin.succ 0)) * walkProb K n ω' := by
      unfold walkProb
      rw [Fin.prod_univ_succ]
      rfl
    have hrev_step : walkProb KRev (n + 1) (revWalk ω) =
        walkProb KRev n (revWalk ω') * KRev (ω (Fin.succ 0)) (ω 0) := by
      unfold walkProb
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        have h1 : (revWalk ω) t.castSucc.castSucc = (revWalk ω') t.castSucc := by
          simp only [revWalk, ω', Fin.rev, Fin.succ_mk]
          congr 1; ext; simp only [Fin.val_castSucc]; omega
        have h2 : (revWalk ω) t.castSucc.succ = (revWalk ω') t.succ := by
          simp only [revWalk, ω', Fin.rev, Fin.succ_mk]
          congr 1; ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
        rw [h1, h2]
      · have h1 : (revWalk ω) (Fin.last n).castSucc = ω (Fin.succ 0) := by
          simp only [revWalk, Fin.rev]
          congr 1; ext; simp only [Fin.val_castSucc, Fin.val_last, Fin.val_succ, Fin.val_zero]; omega
        have h2 : (revWalk ω) (Fin.last n).succ = ω 0 := by
          simp only [revWalk, Fin.rev]
          congr 1; ext; simp only [Fin.val_succ, Fin.val_last, Fin.val_zero]; omega
        rw [h1, h2]
    have ih := walkProb_rev_eq K KRev π hbal n ω'
    have h0' : ω' 0 = ω (Fin.succ 0) := rfl
    have hlast' : ω' (Fin.last n) = ω (Fin.last (n + 1)) := by simp [ω', Fin.succ_last]
    rw [h0', hlast'] at ih
    rw [hstep, hrev_step]
    calc
      π (ω 0) * (K (ω 0) (ω (Fin.succ 0)) * walkProb K n ω')
          = (π (ω 0) * K (ω 0) (ω (Fin.succ 0))) * walkProb K n ω' := by ring
      _ = (π (ω (Fin.succ 0)) * KRev (ω (Fin.succ 0)) (ω 0)) * walkProb K n ω' := by rw [hbal]
      _ = KRev (ω (Fin.succ 0)) (ω 0) * (π (ω (Fin.succ 0)) * walkProb K n ω') := by ring
      _ = KRev (ω (Fin.succ 0)) (ω 0) * (π (ω (Fin.last (n + 1))) * walkProb KRev n (revWalk ω')) := by rw [ih]
      _ = π (ω (Fin.last (n + 1))) * (walkProb KRev n (revWalk ω') * KRev (ω (Fin.succ 0)) (ω 0)) := by ring

/-- Exact identity connecting path-space sums of `walkProb K n` to `markovPow K n x y`. -/
theorem sum_walkProb_eq_markovPow {S : Type*} [Fintype S] [DecidableEq S]
    (K : S → S → ℝ) :
    ∀ (n : ℕ) (x y : S),
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin (n + 1) → S => ω 0 = x ∧ ω (Fin.last n) = y),
        walkProb K n ω = markovPow K n x y
  | 0, x, y => by
    rw [markovPow.eq_1]
    by_cases hxy : x = y
    · subst hxy
      have hfilt :
          Finset.univ.filter (fun ω : Fin 1 → S => ω 0 = x ∧ ω (Fin.last 0) = x) = {fun _ => x} := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨h0, _⟩ => funext fun i => (Subsingleton.elim i 0) ▸ h0, fun h => h ▸ ⟨rfl, rfl⟩⟩
      rw [hfilt, Finset.sum_singleton]; simp [walkProb]
    · have hfilt :
          Finset.univ.filter (fun ω : Fin 1 → S => ω 0 = x ∧ ω (Fin.last 0) = y) = ∅ := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h0, h1⟩; exact hxy (h0.symm.trans h1)
      rw [hfilt, Finset.sum_empty, ite_eq_right_iff.mpr (fun h => absurd h hxy)]
  | n + 1, x, y => by
    rw [markovPow.eq_2]
    have hpart :
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin (n + 2) → S => ω 0 = x ∧ ω (Fin.last (n + 1)) = y),
          walkProb K (n + 1) ω =
        ∑ z : S,
          ∑ ω ∈ Finset.univ.filter
            (fun ω : Fin (n + 2) → S => ω 0 = x ∧ ω (Fin.succ 0) = z ∧ ω (Fin.last (n + 1)) = y),
            walkProb K (n + 1) ω := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : Fin (n + 2) → S => ω (Fin.succ 0))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hpart]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← sum_walkProb_eq_markovPow K n z y, Finset.mul_sum]
    refine Finset.sum_bij (fun ω _ => fun i : Fin (n + 1) => ω i.succ) ?_ ?_ ?_ ?_
    · intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨_, h1, hlast⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by simpa [Fin.succ_last] using hlast⟩
    · intro ω₁ hω₁ ω₂ hω₂ heq
      have h0₁ := (Finset.mem_filter.mp hω₁).2.1
      have h0₂ := (Finset.mem_filter.mp hω₂).2.1
      ext i
      cases i using Fin.cases with
      | zero => exact h0₁.trans h0₂.symm
      | succ j => exact congrFun heq j
    · intro ω' hω'
      rcases (Finset.mem_filter.mp hω').2 with ⟨h0', hlast'⟩
      let ω : Fin (n + 2) → S := Fin.cons x ω'
      refine ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ω],
        by simpa [ω, Fin.cons_succ] using h0',
        by simpa [ω, ← Fin.succ_last, Fin.cons_succ] using hlast'⟩,
        by ext j; simp [ω]⟩
    · intro ω hω
      have h0 := (Finset.mem_filter.mp hω).2.1
      have h1 := (Finset.mem_filter.mp hω).2.2.1
      unfold walkProb
      rw [Fin.prod_univ_succ, Fin.castSucc_zero, h0, h1]
      rfl

lemma sum_walkProb_start_eq_one {S : Type*} [Fintype S] [DecidableEq S]
    (K : S → S → ℝ) (hrow : ∀ u, ∑ v, K u v = 1) (n : ℕ) (x : S) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin (n + 1) → S => ω 0 = x), walkProb K n ω = 1 := by
  have hpart :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin (n + 1) → S => ω 0 = x), walkProb K n ω =
      ∑ y : S, ∑ ω ∈ Finset.univ.filter (fun ω : Fin (n + 1) → S => ω 0 = x ∧ ω (Fin.last n) = y),
        walkProb K n ω := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : Fin (n + 1) → S => ω (Fin.last n))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hpart]
  simp_rw [sum_walkProb_eq_markovPow]
  exact markovPow_row_sum K hrow n x

/-- Splitting `walkProb` at step `k ≤ n`. -/
lemma walkProb_split {S : Type*} (K : S → S → ℝ) {n k : ℕ} (hk : k ≤ n) (ω : Fin (n + 1) → S) :
    walkProb K n ω = walkProb K k (walkPrefix k hk ω) * walkProb K (n - k) (walkSuffix k hk ω) := by
  unfold walkProb
  have hpart :
      ∏ t : Fin n, K (ω t.castSucc) (ω t.succ) =
        (∏ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < k), K (ω t.castSucc) (ω t.succ)) *
        (∏ t ∈ Finset.univ.filter (fun t : Fin n => ¬ t.1 < k), K (ω t.castSucc) (ω t.succ)) :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin n => t.1 < k) _).symm
  rw [hpart]
  congr 1
  · refine Finset.prod_bij (fun t ht => (⟨t.1, (Finset.mem_filter.mp ht).2⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ _ t₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i _; exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
    · intro _ _; rfl
  · refine Finset.prod_bij (fun t ht => (⟨t.1 - k, by have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (n - k)))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ ht₁ t₂ ht₂ h
      have h1 := (Finset.mem_filter.mp ht₁).2
      have h2 := (Finset.mem_filter.mp ht₂).2
      have hv : t₁.1 - k = t₂.1 - k := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨k + i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
    · intro t ht
      have hge : ¬ t.1 < k := (Finset.mem_filter.mp ht).2
      simp only [walkSuffix]
      congr 2
      · exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
      · exact Fin.ext (by simp only [Fin.val_succ]; omega)

/-- Exact initial marginal formula for fixed-endpoint walks. -/
theorem sum_walkProb_prefix_eq {S : Type*} [Fintype S] [DecidableEq S]
    (K : S → S → ℝ) {n k : ℕ} (hk : k ≤ n) (x y : S)
    (P : (Fin (k + 1) → S) → Prop) [DecidablePred P] :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin (n + 1) → S =>
        ω 0 = x ∧ ω (Fin.last n) = y ∧ P (walkPrefix k hk ω)),
      walkProb K n ω =
    ∑ α ∈ Finset.univ.filter (fun α : Fin (k + 1) → S => α 0 = x ∧ P α),
      walkProb K k α * markovPow K (n - k) (α (Fin.last k)) y := by
  let Ω := Finset.univ.filter (fun ω : Fin (n + 1) → S =>
    ω 0 = x ∧ ω (Fin.last n) = y ∧ P (walkPrefix k hk ω))
  let A := Finset.univ.filter (fun α : Fin (k + 1) → S => α 0 = x ∧ P α)
  have hmaps : ∀ ω ∈ Ω, walkPrefix k hk ω ∈ A := fun ω hω => by
    rcases (Finset.mem_filter.mp hω).2 with ⟨h0, _, hP⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hP⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [← sum_walkProb_eq_markovPow K (n - k) (α (Fin.last k)) y, Finset.mul_sum]
  refine Finset.sum_bij (fun ω _ => walkSuffix k hk ω) ?_ ?_ ?_ ?_
  · intro ω hω
    rcases Finset.mem_filter.mp hω with ⟨hωΩ, hpref⟩
    rcases (Finset.mem_filter.mp hωΩ).2 with ⟨_, hlast, _⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · have : walkSuffix k hk ω 0 = walkPrefix k hk ω (Fin.last k) := by simp [walkSuffix, walkPrefix]
      rw [this, hpref]
    · have : walkSuffix k hk ω (Fin.last (n - k)) = ω (Fin.last n) := by
        simp only [walkSuffix, Fin.last]; congr 1; ext; dsimp; omega
      rw [this, hlast]
  · intro ω₁ hω₁ ω₂ hω₂ hsuf
    have hp₁ := (Finset.mem_filter.mp hω₁).2
    have hp₂ := (Finset.mem_filter.mp hω₂).2
    ext i
    by_cases hi : i.1 ≤ k
    · change walkPrefix k hk ω₁ ⟨i.1, by omega⟩ = walkPrefix k hk ω₂ ⟨i.1, by omega⟩
      rw [hp₁, hp₂]
    · have e1 : ω₁ i = walkSuffix k hk ω₁ ⟨i.1 - k, by omega⟩ := by
        simp only [walkSuffix]; congr 1; ext; dsimp; omega
      have e2 : ω₂ i = walkSuffix k hk ω₂ ⟨i.1 - k, by omega⟩ := by
        simp only [walkSuffix]; congr 1; ext; dsimp; omega
      rw [e1, e2, hsuf]
  · intro β hβ
    rcases (Finset.mem_filter.mp hβ).2 with ⟨hβ0, hβlast⟩
    rcases (Finset.mem_filter.mp hα).2 with ⟨hα0, hαP⟩
    let ω := glueWalk k hk α β
    have hpref : walkPrefix k hk ω = α := by
      ext i; have : i.1 ≤ k := Nat.le_of_lt_succ i.2; simp [walkPrefix, ω, glueWalk, this]
    have hsuf : walkSuffix k hk ω = β := by
      ext i; unfold walkSuffix ω glueWalk; dsimp only
      split_ifs with hi
      · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        subst hi0
        have hidx : (⟨k + (0 : Fin (n - k + 1)).1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
          Fin.ext (by simp)
        rw [hidx, hβ0]
      · congr 1; ext; dsimp; omega
    refine ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, hpref⟩, hsuf⟩
    · have : ω 0 = α 0 := by simp [ω, glueWalk]
      rw [this, hα0]
    · have := congrFun hsuf (Fin.last (n - k))
      simp only [walkSuffix, Fin.val_last] at this
      have hidx : (⟨k + (n - k), by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
      rw [← hidx, this, hβlast]
    · rw [hpref]; exact hαP
  · intro ω hω
    rw [walkProb_split K hk ω, (Finset.mem_filter.mp hω).2]

/-- Factor-3 bridge initial comparison (Section 6, p. 10). -/
theorem bridge_prefix_comparison {S : Type*} [Fintype S] [DecidableEq S]
    (K : S → S → ℝ) (π : S → ℝ) {n k : ℕ} (hk : k ≤ n) (x : S)
    (hK_nn : ∀ u v, 0 ≤ K u v)
    (hmix_hi : ∀ z : S, markovPow K (n - k) z x ≤ (3 / 2 : ℝ) * π x)
    (hmix_lo : (1 / 2 : ℝ) * π x ≤ markovPow K n x x)
    (P : (Fin (k + 1) → S) → Prop) [DecidablePred P] :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin (n + 1) → S =>
        ω 0 = x ∧ ω (Fin.last n) = x ∧ P (walkPrefix k hk ω)),
      walkProb K n ω ≤
    3 * markovPow K n x x *
      ∑ α ∈ Finset.univ.filter (fun α : Fin (k + 1) → S => α 0 = x ∧ P α),
        walkProb K k α := by
  rw [sum_walkProb_prefix_eq K hk x x P]
  have h3 : (3 / 2 : ℝ) * π x ≤ 3 * markovPow K n x x := by linarith
  calc
    ∑ α ∈ Finset.univ.filter (fun α : Fin (k + 1) → S => α 0 = x ∧ P α),
        walkProb K k α * markovPow K (n - k) (α (Fin.last k)) x
        ≤ ∑ α ∈ Finset.univ.filter (fun α : Fin (k + 1) → S => α 0 = x ∧ P α),
            walkProb K k α * (3 * markovPow K n x x) :=
          Finset.sum_le_sum fun α _ =>
            mul_le_mul_of_nonneg_left (le_trans (hmix_hi _) h3) (walkProb_nonneg hK_nn k α)
    _ = 3 * markovPow K n x x *
          ∑ α ∈ Finset.univ.filter (fun α : Fin (k + 1) → S => α 0 = x ∧ P α),
            walkProb K k α := by rw [← Finset.sum_mul, mul_comm]

/-- Factor-3 bridge suffix comparison via time reversal (Section 6, p. 10). -/
theorem bridge_suffix_comparison {S : Type*} [Fintype S] [DecidableEq S]
    (K KRev : S → S → ℝ) (π : S → ℝ) {n k : ℕ} (hk : k ≤ n) (x : S)
    (hKR_nn : ∀ u v, 0 ≤ KRev u v)
    (hpi_pos : 0 < π x)
    (hbal : ∀ u v, π u * K u v = π v * KRev v u)
    (hmix_hi : ∀ z : S, markovPow KRev (n - k) z x ≤ (3 / 2 : ℝ) * π x)
    (hmix_lo : (1 / 2 : ℝ) * π x ≤ markovPow K n x x)
    (P : (Fin (k + 1) → S) → Prop) [DecidablePred P] :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin (n + 1) → S =>
        ω 0 = x ∧ ω (Fin.last n) = x ∧ P (walkPrefix k hk (revWalk ω))),
      walkProb K n ω ≤
    3 * markovPow K n x x *
      ∑ β ∈ Finset.univ.filter (fun β : Fin (k + 1) → S => β 0 = x ∧ P β),
        walkProb KRev k β := by
  have hrev_pow : markovPow KRev n x x = markovPow K n x x := by
    rw [← sum_walkProb_eq_markovPow KRev n x x, ← sum_walkProb_eq_markovPow K n x x]
    refine Finset.sum_bij (fun ω _ => revWalk ω) ?_ ?_ ?_ ?_
    · intro ω hω; rcases (Finset.mem_filter.mp hω).2 with ⟨h0, hl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [revWalk_zero, hl], by rw [revWalk_last, h0]⟩
    · intro ω₁ _ ω₂ _ h; simpa [revWalk_revWalk] using congrArg revWalk h
    · intro ω hω; rcases (Finset.mem_filter.mp hω).2 with ⟨h0, hl⟩
      exact ⟨revWalk ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [revWalk_zero, hl], by rw [revWalk_last, h0]⟩, revWalk_revWalk ω⟩
    · intro ω hω; rcases (Finset.mem_filter.mp hω).2 with ⟨h0, hl⟩
      have heq := walkProb_rev_eq KRev K π (fun u v => (hbal v u).symm) n ω
      rw [h0, hl] at heq; exact mul_left_cancel₀ (ne_of_gt hpi_pos) heq
  have hrew :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin (n + 1) → S =>
          ω 0 = x ∧ ω (Fin.last n) = x ∧ P (walkPrefix k hk (revWalk ω))),
        walkProb K n ω =
      ∑ ω' ∈ Finset.univ.filter (fun ω' : Fin (n + 1) → S =>
          ω' 0 = x ∧ ω' (Fin.last n) = x ∧ P (walkPrefix k hk ω')),
        walkProb KRev n ω' := by
    refine Finset.sum_bij (fun ω _ => revWalk ω) ?_ ?_ ?_ ?_
    · intro ω hω; rcases (Finset.mem_filter.mp hω).2 with ⟨h0, hl, hP⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [revWalk_zero, hl], by rw [revWalk_last, h0], hP⟩
    · intro ω₁ _ ω₂ _ h; simpa [revWalk_revWalk] using congrArg revWalk h
    · intro ω' hω'; rcases (Finset.mem_filter.mp hω').2 with ⟨h0, hl, hP⟩
      exact ⟨revWalk ω', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [revWalk_zero, hl], by rw [revWalk_last, h0], by simpa [revWalk_revWalk] using hP⟩,
        revWalk_revWalk ω'⟩
    · intro ω hω; rcases (Finset.mem_filter.mp hω).2 with ⟨h0, hl, _⟩
      have heq := walkProb_rev_eq K KRev π hbal n ω
      rw [h0, hl] at heq; exact mul_left_cancel₀ (ne_of_gt hpi_pos) heq
  rw [hrew, ← hrev_pow]
  exact bridge_prefix_comparison KRev π hk x hKR_nn hmix_hi (hrev_pow.symm ▸ hmix_lo) P

/-- Factor-3 separated initial-suffix joint bridge comparison (Section 6, p. 10). -/
theorem bridge_prefix_suffix_joint_comparison {S : Type*} [Fintype S] [DecidableEq S]
    (K KRev : S → S → ℝ) (π : S → ℝ) {n k₁ k₂ : ℕ} (hk : k₁ + k₂ ≤ n) (x : S)
    (hK_nn : ∀ u v, 0 ≤ K u v)
    (hKR_nn : ∀ u v, 0 ≤ KRev u v)
    (hbal : ∀ u v, π u * K u v = π v * KRev v u)
    (hmix_mid : ∀ u v : S, markovPow K (n - k₁ - k₂) u v ≤ (3 / 2 : ℝ) * π v)
    (hmix_lo : (1 / 2 : ℝ) * π x ≤ markovPow K n x x)
    (P : (Fin (k₁ + 1) → S) → (Fin (k₂ + 1) → S) → Prop) [∀ α β, Decidable (P α β)] :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin (n + 1) → S =>
        ω 0 = x ∧ ω (Fin.last n) = x ∧
        P (walkPrefix k₁ (by omega) ω) (walkPrefix k₂ (by omega) (revWalk ω))),
      walkProb K n ω ≤
    3 * markovPow K n x x *
      ∑ α ∈ Finset.univ.filter (fun α : Fin (k₁ + 1) → S => α 0 = x),
        ∑ β ∈ Finset.univ.filter (fun β : Fin (k₂ + 1) → S => β 0 = x ∧ P α β),
          walkProb K k₁ α * walkProb KRev k₂ β := by
  have hk₁ : k₁ ≤ n := by omega
  have hk₂ : k₂ ≤ n := by omega
  let Ω := Finset.univ.filter (fun ω : Fin (n + 1) → S =>
    ω 0 = x ∧ ω (Fin.last n) = x ∧
    P (walkPrefix k₁ hk₁ ω) (walkPrefix k₂ hk₂ (revWalk ω)))
  let A := Finset.univ.filter (fun α : Fin (k₁ + 1) → S => α 0 = x)
  let B := Finset.univ.filter (fun β : Fin (k₂ + 1) → S => β 0 = x)
  let AB := (A ×ˢ B).filter (fun p => P p.1 p.2)
  have hmaps : ∀ ω ∈ Ω, (walkPrefix k₁ hk₁ ω, walkPrefix k₂ hk₂ (revWalk ω)) ∈ AB := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨h0, hl, hP⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [walkPrefix, revWalk_zero] using hl⟩⟩, hP⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ p ∈ AB,
      ∑ ω ∈ Ω.filter (fun ω => (walkPrefix k₁ hk₁ ω, walkPrefix k₂ hk₂ (revWalk ω)) = p),
        walkProb K n ω ≤
      3 * markovPow K n x x * (walkProb K k₁ p.1 * walkProb KRev k₂ p.2) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpAB, hpP⟩
    rcases Finset.mem_product.mp hpAB with ⟨hpA, hpB⟩
    have hα0 : p.1 0 = x := (Finset.mem_filter.mp hpA).2
    have hβ0 : p.2 0 = x := (Finset.mem_filter.mp hpB).2
    let u := p.1 (Fin.last k₁)
    let v := p.2 (Fin.last k₂)
    have hsum_mid :
        ∑ ω ∈ Ω.filter (fun ω => (walkPrefix k₁ hk₁ ω, walkPrefix k₂ hk₂ (revWalk ω)) = p),
          walkProb K n ω =
        walkProb K k₁ p.1 * markovPow K (n - k₁ - k₂) u v * walkProb K k₂ (revWalk p.2) := by
      rw [← sum_walkProb_eq_markovPow K (n - k₁ - k₂) u v, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_bij
        (fun ω _ => fun i : Fin (n - k₁ - k₂ + 1) => ω ⟨k₁ + i.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro ω hω
        rcases Finset.mem_filter.mp hω with ⟨_, hpair⟩
        have hαeq : walkPrefix k₁ hk₁ ω = p.1 := congrArg Prod.fst hpair
        have hβeq : walkPrefix k₂ hk₂ (revWalk ω) = p.2 := congrArg Prod.snd hpair
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simpa [walkPrefix, u] using congrFun hαeq (Fin.last k₁)
        · have this := congrFun hβeq (Fin.last k₂)
          simp only [walkPrefix, revWalk, Fin.rev, Fin.val_last] at this
          convert this using 2; ext; dsimp; omega
      · intro ω₁ hω₁ ω₂ hω₂ hmid_eq
        have hα₁ : walkPrefix k₁ hk₁ ω₁ = p.1 := congrArg Prod.fst (Finset.mem_filter.mp hω₁).2
        have hα₂ : walkPrefix k₁ hk₁ ω₂ = p.1 := congrArg Prod.fst (Finset.mem_filter.mp hω₂).2
        have hβ₁ : walkPrefix k₂ hk₂ (revWalk ω₁) = p.2 := congrArg Prod.snd (Finset.mem_filter.mp hω₁).2
        have hβ₂ : walkPrefix k₂ hk₂ (revWalk ω₂) = p.2 := congrArg Prod.snd (Finset.mem_filter.mp hω₂).2
        ext i
        by_cases h1 : i.1 ≤ k₁
        · change walkPrefix k₁ hk₁ ω₁ ⟨i.1, by omega⟩ = walkPrefix k₁ hk₁ ω₂ ⟨i.1, by omega⟩
          rw [hα₁, hα₂]
        · by_cases h2 : i.1 ≤ n - k₂
          · have e1 := congrFun hmid_eq ⟨i.1 - k₁, by omega⟩
            have hidx : (⟨k₁ + (i.1 - k₁), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
            simpa [hidx] using e1
          · have e1 : ω₁ i = walkPrefix k₂ hk₂ (revWalk ω₁) ⟨n - i.1, by omega⟩ := by
              simp only [walkPrefix, revWalk, Fin.rev]; congr 1; ext; dsimp; omega
            have e2 : ω₂ i = walkPrefix k₂ hk₂ (revWalk ω₂) ⟨n - i.1, by omega⟩ := by
              simp only [walkPrefix, revWalk, Fin.rev]; congr 1; ext; dsimp; omega
            rw [e1, e2, hβ₁, hβ₂]
      · intro γ hγ
        rcases (Finset.mem_filter.mp hγ).2 with ⟨hγ0, hγlast⟩
        let ω : Fin (n + 1) → S := fun i =>
          if h1 : i.1 ≤ k₁ then p.1 ⟨i.1, by omega⟩
          else if h2 : i.1 ≤ n - k₂ then γ ⟨i.1 - k₁, by omega⟩
          else p.2 ⟨n - i.1, by omega⟩
        have hpref : walkPrefix k₁ hk₁ ω = p.1 := by
          ext i; have hi : i.1 ≤ k₁ := Nat.le_of_lt_succ i.2; simp [walkPrefix, ω, hi]
        have hsuf : walkPrefix k₂ hk₂ (revWalk ω) = p.2 := by
          ext i; unfold walkPrefix revWalk ω; simp only [Fin.rev]
          split_ifs with h1 h2
          · have hi2 : i = Fin.last k₂ := Fin.ext (by simp only [Fin.val_last]; omega)
            subst hi2
            have hidx1 : (⟨n + 1 - ((Fin.last k₂).1 + 1), by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            have hidx0 : (0 : Fin (n - k₁ - k₂ + 1)) = Fin.last (n - k₁ - k₂) :=
              Fin.ext (by simp only [Fin.val_zero, Fin.val_last]; omega)
            rw [hidx1]
            exact hγ0.symm.trans (by rw [hidx0]; exact hγlast)
          · have hi2 : i = Fin.last k₂ := Fin.ext (by simp only [Fin.val_last]; omega)
            subst hi2
            have hidx : (⟨n + 1 - ((Fin.last k₂).1 + 1) - k₁, by omega⟩ : Fin (n - k₁ - k₂ + 1)) =
                Fin.last (n - k₁ - k₂) := Fin.ext (by simp only [Fin.val_last]; omega)
            rw [hidx]; exact hγlast
          · exact congrArg p.2 (Fin.ext (by dsimp; omega))
        have hmid_out : (fun i : Fin (n - k₁ - k₂ + 1) => ω ⟨k₁ + i.1, by omega⟩) = γ := by
          ext i; unfold ω; dsimp only
          split_ifs with h1 h2
          · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            subst hi0
            have hidx : (⟨k₁ + (0 : Fin (n - k₁ - k₂ + 1)).1, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ :=
              Fin.ext (by simp)
            rw [hidx, hγ0]
          · congr 1; ext; dsimp; omega
          · omega
        refine ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
          Prod.ext hpref hsuf⟩, hmid_out⟩
        · have : ω 0 = p.1 0 := by simp [ω]
          rw [this, hα0]
        · have := congrFun hsuf 0
          simpa [walkPrefix, revWalk_zero, hβ0] using this
        · rw [hpref, hsuf]; exact hpP
      · intro ω hω
        rcases Finset.mem_filter.mp hω with ⟨_, hpair⟩
        have hαeq : walkPrefix k₁ hk₁ ω = p.1 := congrArg Prod.fst hpair
        have hβeq : walkPrefix k₂ hk₂ (revWalk ω) = p.2 := congrArg Prod.snd hpair
        have hsp1 := walkProb_split K hk₁ ω
        have hsp2 := walkProb_split K (show n - k₁ - k₂ ≤ n - k₁ by omega) (walkSuffix k₁ hk₁ ω)
        rw [hsp1, hαeq, hsp2]
        have hmid_eq :
            walkPrefix (n - k₁ - k₂) (by omega) (walkSuffix k₁ hk₁ ω) =
              fun i : Fin (n - k₁ - k₂ + 1) => ω ⟨k₁ + i.1, by omega⟩ := rfl
        have htail_eq :
            walkProb K (n - k₁ - (n - k₁ - k₂))
              (walkSuffix (n - k₁ - k₂) (by omega) (walkSuffix k₁ hk₁ ω)) =
            walkProb K k₂ (revWalk p.2) := by
          unfold walkProb
          refine Finset.prod_bij (fun t _ => (⟨t.1, by omega⟩ : Fin k₂)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro t₁ _ t₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro t _; exact ⟨⟨t.1, by omega⟩, Finset.mem_univ _, rfl⟩
          · intro t _
            have h1 :
                walkSuffix (n - k₁ - k₂) (by omega) (walkSuffix k₁ hk₁ ω) t.castSucc =
                  revWalk p.2 ⟨t.1, by omega⟩ := by
              rw [← hβeq]; simp only [walkSuffix, walkPrefix, revWalk, Fin.rev]
              congr 1; ext; simp only [Fin.val_castSucc]; omega
            have h2 :
                walkSuffix (n - k₁ - k₂) (by omega) (walkSuffix k₁ hk₁ ω) t.succ =
                  revWalk p.2 ⟨t.1 + 1, by omega⟩ := by
              rw [← hβeq]; simp only [walkSuffix, walkPrefix, revWalk, Fin.rev]
              congr 1; ext; simp only [Fin.val_succ]; omega
            rw [h1, h2]; rfl
        rw [hmid_eq, htail_eq]; ring
    rw [hsum_mid]
    have hrev_suf : π v * walkProb K k₂ (revWalk p.2) = π x * walkProb KRev k₂ p.2 := by
      have heq := walkProb_rev_eq K KRev π hbal k₂ (revWalk p.2)
      rw [revWalk_revWalk, revWalk_zero, revWalk_last, hβ0] at heq; exact heq
    have h3 : (3 / 2 : ℝ) * π x ≤ 3 * markovPow K n x x := by linarith
    have hnn1 : 0 ≤ walkProb K k₁ p.1 := walkProb_nonneg hK_nn k₁ p.1
    have hnn2 : 0 ≤ walkProb K k₂ (revWalk p.2) := walkProb_nonneg hK_nn k₂ (revWalk p.2)
    have hnn3 : 0 ≤ walkProb KRev k₂ p.2 := walkProb_nonneg hKR_nn k₂ p.2
    calc
      walkProb K k₁ p.1 * markovPow K (n - k₁ - k₂) u v * walkProb K k₂ (revWalk p.2)
          ≤ walkProb K k₁ p.1 * ((3 / 2 : ℝ) * π v) * walkProb K k₂ (revWalk p.2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmix_mid u v) hnn1) hnn2
      _ = (3 / 2 : ℝ) * walkProb K k₁ p.1 * (π v * walkProb K k₂ (revWalk p.2)) := by ring
      _ = (3 / 2 : ℝ) * walkProb K k₁ p.1 * (π x * walkProb KRev k₂ p.2) := by rw [hrev_suf]
      _ = ((3 / 2 : ℝ) * π x) * (walkProb K k₁ p.1 * walkProb KRev k₂ p.2) := by ring
      _ ≤ (3 * markovPow K n x x) * (walkProb K k₁ p.1 * walkProb KRev k₂ p.2) :=
            mul_le_mul_of_nonneg_right h3 (mul_nonneg hnn1 hnn3)
  calc
    ∑ p ∈ AB,
        ∑ ω ∈ Ω.filter (fun ω => (walkPrefix k₁ hk₁ ω, walkPrefix k₂ hk₂ (revWalk ω)) = p),
          walkProb K n ω
        ≤ ∑ p ∈ AB, 3 * markovPow K n x x * (walkProb K k₁ p.1 * walkProb KRev k₂ p.2) :=
          Finset.sum_le_sum hfiber
    _ = 3 * markovPow K n x x * ∑ p ∈ AB, walkProb K k₁ p.1 * walkProb KRev k₂ p.2 :=
          (Finset.mul_sum _ _ _).symm
    _ = 3 * markovPow K n x x *
          ∑ α ∈ A, ∑ β ∈ Finset.univ.filter (fun β : Fin (k₂ + 1) → S => β 0 = x ∧ P α β),
            walkProb K k₁ α * walkProb KRev k₂ β := by
          congr 1
          have hAB_eq :
              ∑ p ∈ AB, walkProb K k₁ p.1 * walkProb KRev k₂ p.2 =
                ∑ α ∈ A, ∑ β ∈ B, if P α β then walkProb K k₁ α * walkProb KRev k₂ β else 0 := by
            rw [← Finset.sum_product', Finset.sum_filter]
          rw [hAB_eq]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext β; simp [B]

end WalkProbBridges

/-! ## Part D: Nonbacktracking Alternating Walk Expansion and `l`-Step Kernel Bounds -/

section NonbacktrackingAlternating

/-- Expand a length-`l` forward `Q_F`-trajectory `γ` into a length-`2 l` alternating walk in `U`. -/
def expandFwdWalk {U : Type*} {L R : Set U}
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) {l : ℕ}
    (γ : Fin (l + 1) → {x : U // x ∈ L}) : Fin (2 * l + 1) → U :=
  fun i => if _ : i.1 % 2 = 0 then (γ ⟨i.1 / 2, by omega⟩).1 else (φ (γ ⟨i.1 / 2 + 1, by omega⟩)).1

/-- Expand a length-`l` reversed `Q_F^*`-trajectory `γ` into a length-`2 l` alternating walk in `U`. -/
def expandRevWalk {U : Type*} {L R : Set U}
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) {l : ℕ}
    (γ : Fin (l + 1) → {x : U // x ∈ L}) : Fin (2 * l + 1) → U :=
  fun i => if _ : i.1 % 2 = 0 then (γ ⟨i.1 / 2, by omega⟩).1 else (φ (γ ⟨i.1 / 2, by omega⟩)).1

lemma expandFwdWalk_injective {U : Type*} {L R : Set U}
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) {l : ℕ} :
    Function.Injective (expandFwdWalk φ (l := l)) := by
  intro γ₁ γ₂ h; ext t
  have hev := congrFun h ⟨2 * t.1, by omega⟩
  simp only [expandFwdWalk, Nat.mul_mod_right, ↓reduceDIte, Nat.mul_div_right _ (by omega : 0 < 2)] at hev
  exact hev

lemma expandRevWalk_injective {U : Type*} {L R : Set U}
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) {l : ℕ} :
    Function.Injective (expandRevWalk φ (l := l)) := by
  intro γ₁ γ₂ h; ext t
  have hev := congrFun h ⟨2 * t.1, by omega⟩
  simp only [expandRevWalk, Nat.mul_mod_right, ↓reduceDIte, Nat.mul_div_right _ (by omega : 0 < 2)] at hev
  exact hev

lemma expandFwdWalk_mem_nbTrajectories
    {U : Type*} [Fintype U] [DecidableEq U]
    (J : SimpleGraph U) [DecidableRel J.Adj]
    {L R : Set U} (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R})
    (hφ : ∀ i, J.Adj i.1 (φ i).1) {l : ℕ}
    (γ : Fin (l + 1) → {x : U // x ∈ L})
    (hstep : ∀ t : Fin l, γ t.castSucc ≠ γ t.succ ∧ J.Adj (γ t.castSucc).1 (φ (γ t.succ)).1) :
    expandFwdWalk φ γ ∈ nbTrajectories J (2 * l) (γ 0).1 (γ (Fin.last l)).1 := by
  rw [nbTrajectories.eq_1, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
  · change (if _ : (0 : ℕ) % 2 = 0 then (γ ⟨0 / 2, _⟩).1 else _) = (γ 0).1
    simp
  · simp only [expandFwdWalk, Fin.val_last, Nat.mul_mod_right, ↓reduceDIte]
    exact congrArg (fun k => (γ k).1) (Fin.ext (by simp only [Fin.val_last]; omega))
  · intro i
    by_cases hev : i.1 % 2 = 0
    · have hodd : (i.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (i.1 + 1) / 2 = i.1 / 2 := by omega
      simp only [expandFwdWalk, Fin.val_castSucc, Fin.val_succ, hev, hodd, ↓reduceDIte, hdiv]
      exact (hstep ⟨i.1 / 2, by omega⟩).2
    · have hev' : (i.1 + 1) % 2 = 0 := by omega
      have hdiv : (i.1 + 1) / 2 = i.1 / 2 + 1 := by omega
      simp only [expandFwdWalk, Fin.val_castSucc, Fin.val_succ, hev, hev', ↓reduceDIte, hdiv]
      exact (hφ (γ ⟨i.1 / 2 + 1, by omega⟩)).symm
  · intro i
    by_cases hev : i.1 % 2 = 0
    · have hev2 : (i.1 + 2) % 2 = 0 := by omega
      have hdiv : (i.1 + 2) / 2 = i.1 / 2 + 1 := by omega
      simp only [expandFwdWalk, hev, hev2, ↓reduceDIte, hdiv]
      intro heq; exact (hstep ⟨i.1 / 2, by omega⟩).1 (Subtype.ext heq)
    · have hodd2 : (i.1 + 2) % 2 ≠ 0 := by omega
      have hdiv : (i.1 + 2) / 2 = i.1 / 2 + 1 := by omega
      simp only [expandFwdWalk, hev, hodd2, ↓reduceDIte, hdiv]
      intro heq; exact (hstep ⟨i.1 / 2 + 1, by omega⟩).1 (φ.injective (Subtype.ext heq))

lemma expandRevWalk_mem_nbTrajectories
    {U : Type*} [Fintype U] [DecidableEq U]
    (J : SimpleGraph U) [DecidableRel J.Adj]
    {L R : Set U} (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R})
    (hφ : ∀ i, J.Adj i.1 (φ i).1) {l : ℕ}
    (γ : Fin (l + 1) → {x : U // x ∈ L})
    (hstep : ∀ t : Fin l, γ t.castSucc ≠ γ t.succ ∧ J.Adj (γ t.succ).1 (φ (γ t.castSucc)).1) :
    expandRevWalk φ γ ∈ nbTrajectories J (2 * l) (γ 0).1 (γ (Fin.last l)).1 := by
  rw [nbTrajectories.eq_1, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
  · change (if _ : (0 : ℕ) % 2 = 0 then (γ ⟨0 / 2, _⟩).1 else _) = (γ 0).1
    simp
  · simp only [expandRevWalk, Fin.val_last, Nat.mul_mod_right, ↓reduceDIte]
    exact congrArg (fun k => (γ k).1) (Fin.ext (by simp only [Fin.val_last]; omega))
  · intro i
    by_cases hev : i.1 % 2 = 0
    · have hodd : (i.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (i.1 + 1) / 2 = i.1 / 2 := by omega
      simp only [expandRevWalk, Fin.val_castSucc, Fin.val_succ, hev, hodd, ↓reduceDIte, hdiv]
      exact hφ (γ ⟨i.1 / 2, by omega⟩)
    · have hev' : (i.1 + 1) % 2 = 0 := by omega
      have hdiv : (i.1 + 1) / 2 = i.1 / 2 + 1 := by omega
      simp only [expandRevWalk, Fin.val_castSucc, Fin.val_succ, hev, hev', ↓reduceDIte, hdiv]
      exact (hstep ⟨i.1 / 2, by omega⟩).2.symm
  · intro i
    by_cases hev : i.1 % 2 = 0
    · have hev2 : (i.1 + 2) % 2 = 0 := by omega
      have hdiv : (i.1 + 2) / 2 = i.1 / 2 + 1 := by omega
      simp only [expandRevWalk, hev, hev2, ↓reduceDIte, hdiv]
      intro heq; exact (hstep ⟨i.1 / 2, by omega⟩).1 (Subtype.ext heq)
    · have hodd2 : (i.1 + 2) % 2 ≠ 0 := by omega
      have hdiv : (i.1 + 2) / 2 = i.1 / 2 + 1 := by omega
      simp only [expandRevWalk, hev, hodd2, ↓reduceDIte, hdiv]
      intro heq; exact (hstep ⟨i.1 / 2, by omega⟩).1 (φ.injective (Subtype.ext heq))

lemma girthGt_of_le_induce {V : Type} (H : SimpleGraph V) (U : Finset V)
    (J : SimpleGraph U) (hJU : J ≤ Spec.induceFinset H U) {g : ℕ}
    (hg : Spec.girthGt H g) : Spec.girthGt J g := by
  intro u c hc
  let f : J →g H := { toFun := Subtype.val, map_rel' := fun h => hJU h }
  simpa using hg u.1 (c.map f) (hc.map (f := f) Subtype.val_injective)

lemma markovPow_le_of_unique_nb {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (J : SimpleGraph U) [DecidableRel J.Adj]
    (K : S → S → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (hK_nn : ∀ a b, 0 ≤ K a b) (hK_le : ∀ a b, K a b ≤ α)
    {l : ℕ} (hgJ : ∀ (z : U) (c : J.Walk z z), c.IsCycle → 2 * (2 * l) < c.length)
    (x y : S) (ux uy : U)
    (emb : (Fin (l + 1) → S) → Fin (2 * l + 1) → U)
    (hemb_inj : Function.Injective emb)
    (hemb_mem : ∀ γ : Fin (l + 1) → S, γ 0 = x → γ (Fin.last l) = y →
      walkProb K l γ ≠ 0 → emb γ ∈ nbTrajectories J (2 * l) ux uy) :
    markovPow K l x y ≤ α ^ l := by
  rw [← sum_walkProb_eq_markovPow K l x y]
  let posS := (Finset.univ.filter (fun γ : Fin (l + 1) → S =>
    γ 0 = x ∧ γ (Fin.last l) = y)).filter (fun γ => walkProb K l γ ≠ 0)
  have hsum_eq :
      ∑ γ ∈ Finset.univ.filter (fun γ : Fin (l + 1) → S => γ 0 = x ∧ γ (Fin.last l) = y),
        walkProb K l γ = ∑ γ ∈ posS, walkProb K l γ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun γ hγ hnot => ?_
    have := Finset.mem_filter.not.mp hnot; tauto
  rw [hsum_eq]
  have himg : posS.image emb ⊆ nbTrajectories J (2 * l) ux uy := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨γ, hγ, rfl⟩
    rcases Finset.mem_filter.mp hγ with ⟨hγxy, hne0⟩
    rcases (Finset.mem_filter.mp hγxy).2 with ⟨h0, hl'⟩
    exact hemb_mem γ h0 hl' hne0
  have hcard_le : posS.card ≤ 1 := by
    calc
      posS.card = (posS.image emb).card := (Finset.card_image_of_injective posS hemb_inj).symm
      _ ≤ (nbTrajectories J (2 * l) ux uy).card := Finset.card_le_card himg
      _ ≤ 1 := nbTrajectories_card_le_one J hgJ ux uy
  have hterm : ∀ γ ∈ posS, walkProb K l γ ≤ α ^ l := fun γ _ => by
    unfold walkProb
    calc
      ∏ t : Fin l, K (γ t.castSucc) (γ t.succ)
          ≤ ∏ _t : Fin l, α := by
            gcongr with t _
            · intro i _; exact hK_nn _ _
            · exact hK_le _ _
      _ = α ^ l := by simp
  calc
    ∑ γ ∈ posS, walkProb K l γ ≤ ∑ _γ ∈ posS, α ^ l := Finset.sum_le_sum hterm
    _ = (posS.card : ℝ) * α ^ l := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * α ^ l := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (pow_nonneg hα l)
    _ = α ^ l := one_mul _

lemma pmChainQ_ne_zero_adj {U : Type*} [DecidableEq U]
    {J : SimpleGraph U} {L R : Set U}
    (p : U → U → ℝ) (hp_zero : ∀ u v, ¬ J.Adj u v → p u v = 0)
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R})
    {a b : {x : U // x ∈ L}} (h : pmChainQ p φ a b ≠ 0) :
    a ≠ b ∧ J.Adj a.1 (φ b).1 := by
  refine ⟨fun heq => h (by simp [pmChainQ, heq]), ?_⟩
  by_contra hn
  apply h
  unfold pmChainQ
  split_ifs
  · rfl
  · rw [hp_zero _ _ hn, zero_div]

lemma pmChainQRev_ne_zero_adj {U : Type*} [DecidableEq U]
    {J : SimpleGraph U} {L R : Set U}
    (p : U → U → ℝ) (hp_zero : ∀ u v, ¬ J.Adj u v → p u v = 0)
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R})
    {a b : {x : U // x ∈ L}} (h : pmChainQRev p φ a b ≠ 0) :
    a ≠ b ∧ J.Adj b.1 (φ a).1 := by
  refine ⟨fun heq => h (by simp [pmChainQRev, heq]), ?_⟩
  by_contra hn
  apply h
  unfold pmChainQRev
  split_ifs
  · rfl
  · rw [hp_zero _ _ hn, zero_div]

/-- `l`-step non-lazy kernel bound for `pmChainQ` and `pmChainQRev` in high-girth graphs:
for `l ≤ u`, every entry of `Q_F^l` and `(Q_F^*)^l` is at most `(3 / D)^l`. -/
theorem pmChainQ_pow_le_short
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (U : Finset V) (J : SimpleGraph U) [DecidableRel J.Adj]
    (hJU : J ≤ Spec.induceFinset H U)
    {L R : Set U} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts J L R)
    (p : U → U → ℝ) (D : ℝ) (hD : 6 ≤ D)
    (hp_symm : ∀ u v, p u v = p v u)
    (hp_zero : ∀ u v, ¬ J.Adj u v → p u v = 0)
    (hp_bnd : ∀ u v, J.Adj u v → 1 / (2 * D) ≤ p u v ∧ p u v ≤ 3 / (2 * D))
    (hp_deg : ∀ u, ∑ v, p u v = 1)
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) (hφ : ∀ i, J.Adj i.1 (φ i).1)
    (hne : Nonempty {x : U // x ∈ L})
    {u l : ℕ} (hl : l ≤ u) (hgirth : Spec.girthGt H (4 * u))
    (x y : {x : U // x ∈ L}) :
    markovPow (pmChainQ p φ) l x y ≤ (3 / D) ^ l ∧
    markovPow (pmChainQRev p φ) l x y ≤ (3 / D) ^ l := by
  have hgJ : ∀ (z : U) (c : J.Walk z z), c.IsCycle → 2 * (2 * l) < c.length := fun z c hc => by
    have := girthGt_of_le_induce H U J hJU hgirth z c hc; omega
  rcases pmChainQ_props hbip p D hD hp_symm hp_zero hp_bnd hp_deg φ hφ hne with
    ⟨hQ_nn, _, hQR_nn, _, _, _, _, _, _, hQ_le, hQR_le, _⟩
  constructor
  · refine markovPow_le_of_unique_nb J (pmChainQ p φ) (3 / D) (by positivity) hQ_nn hQ_le hgJ
      x y x.1 y.1 (expandFwdWalk φ) (expandFwdWalk_injective φ) fun γ h0 hl' hne0 => ?_
    rw [← h0, ← hl']
    refine expandFwdWalk_mem_nbTrajectories J φ hφ γ fun t =>
      pmChainQ_ne_zero_adj p hp_zero φ (fun hz => hne0 (Finset.prod_eq_zero (Finset.mem_univ t) hz))
  · refine markovPow_le_of_unique_nb J (pmChainQRev p φ) (3 / D) (by positivity) hQR_nn hQR_le hgJ
      x y x.1 y.1 (expandRevWalk φ) (expandRevWalk_injective φ) fun γ h0 hl' hne0 => ?_
    rw [← h0, ← hl']
    refine expandRevWalk_mem_nbTrajectories J φ hφ γ fun t =>
      pmChainQRev_ne_zero_adj p hp_zero φ (fun hz => hne0 (Finset.prod_eq_zero (Finset.mem_univ t) hz))

/-- Averaging persists a uniform `r`-step transition bound to all `l ≥ r`. -/
lemma markovPow_le_of_ge {S : Type*} [Fintype S] [DecidableEq S]
    (K : S → S → ℝ) (hK_nn : ∀ u v, 0 ≤ K u v) (hK_row : ∀ u, ∑ v, K u v = 1)
    {r l : ℕ} (hrl : r ≤ l) {M : ℝ}
    (hM : ∀ x y : S, markovPow K r x y ≤ M) (x y : S) :
    markovPow K l x y ≤ M := by
  have hpow_add : ∀ a b u v, markovPow K (a + b) u v = ∑ z, markovPow K a u z * markovPow K b z v := by
    intro a; induction a with
    | zero => intro b u v; simp [markovPow.eq_1]
    | succ a ih =>
      intro b u v
      rw [Nat.succ_add, markovPow.eq_2]
      simp_rw [ih b, markovPow.eq_2, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hpow_nn : ∀ a u v, 0 ≤ markovPow K a u v := by
    intro a; induction a with
    | zero => intro u v; rw [markovPow.eq_1]; split_ifs <;> norm_num
    | succ a ih =>
      intro u v; rw [markovPow.eq_2]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hK_nn u z) (ih z v)
  rw [show l = (l - r) + r by omega, hpow_add]
  calc
    ∑ z, markovPow K (l - r) x z * markovPow K r z y
        ≤ ∑ z, markovPow K (l - r) x z * M :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hM z y) (hpow_nn _ _ _)
    _ = (∑ z, markovPow K (l - r) x z) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [markovPow_row_sum K hK_row (l - r) x, one_mul]

/-- Any state reachable in `l` steps of `pmChainQ` or `pmChainQRev` from `x` lies in
`Spec.ballFinset H x.1.1 (2 * l)`. -/
lemma pmChainQ_pow_pos_mem_ball
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (U : Finset V) (J : SimpleGraph U) [DecidableRel J.Adj]
    (hJU : J ≤ Spec.induceFinset H U)
    {L R : Set U} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (p : U → U → ℝ) (hp_zero : ∀ u v, ¬ J.Adj u v → p u v = 0)
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) (hφ : ∀ i, J.Adj i.1 (φ i).1)
    (l : ℕ) (x y : {x : U // x ∈ L}) :
    (markovPow (pmChainQ p φ) l x y ≠ 0 → y.1.1 ∈ Spec.ballFinset H x.1.1 (2 * l)) ∧
    (markovPow (pmChainQRev p φ) l x y ≠ 0 → y.1.1 ∈ Spec.ballFinset H x.1.1 (2 * l)) := by
  have hstepFwd : ∀ a b : {x : U // x ∈ L}, pmChainQ p φ a b ≠ 0 →
      ∃ w : H.Walk a.1.1 b.1.1, w.length = 2 := fun a b hab =>
    ⟨SimpleGraph.Walk.cons (hJU (pmChainQ_ne_zero_adj p hp_zero φ hab).2)
      (SimpleGraph.Walk.cons (hJU (hφ b).symm) .nil), rfl⟩
  have hstepRev : ∀ a b : {x : U // x ∈ L}, pmChainQRev p φ a b ≠ 0 →
      ∃ w : H.Walk a.1.1 b.1.1, w.length = 2 := fun a b hab =>
    ⟨SimpleGraph.Walk.cons (hJU (hφ a))
      (SimpleGraph.Walk.cons (hJU (pmChainQRev_ne_zero_adj p hp_zero φ hab).2.symm) .nil), rfl⟩
  have hgen : ∀ (K : {x : U // x ∈ L} → {x : U // x ∈ L} → ℝ),
      (∀ a b, K a b ≠ 0 → ∃ w : H.Walk a.1.1 b.1.1, w.length = 2) →
      ∀ m a b, markovPow K m a b ≠ 0 → ∃ w : H.Walk a.1.1 b.1.1, w.length = 2 * m := by
    intro K hK m; induction m with
    | zero =>
      intro a b hab
      rw [markovPow.eq_1] at hab
      have heq : a = b := by by_contra hne; exact hab (ite_eq_right_iff.mpr fun h => absurd h hne)
      subst heq; exact ⟨.nil, rfl⟩
    | succ m ih =>
      intro a b hab
      rw [markovPow.eq_2] at hab
      obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
      obtain ⟨w1, hw1⟩ := hK a z (left_ne_zero_of_mul hz)
      obtain ⟨w2, hw2⟩ := ih z b (right_ne_zero_of_mul hz)
      exact ⟨w1.append w2, by rw [SimpleGraph.Walk.length_append, hw1, hw2]; omega⟩
  constructor
  · intro h
    obtain ⟨w, hw⟩ := hgen (pmChainQ p φ) hstepFwd l x y h
    simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w.reachable, hw ▸ SimpleGraph.dist_le w⟩
  · intro h
    obtain ⟨w, hw⟩ := hgen (pmChainQRev p φ) hstepRev l x y h
    simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w.reachable, hw ▸ SimpleGraph.dist_le w⟩

/-- High girth excludes positive-length closed `Q_F`-walks of length `≤ u`,
and pairs `(Q_F-walk x→z of length k₁, Q_F^*-walk x→z of length k₂)` with `1 ≤ k₁ + k₂ ≤ u`. -/
theorem pmChainQ_closed_and_join_long
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (U : Finset V) (J : SimpleGraph U) [DecidableRel J.Adj]
    (hJU : J ≤ Spec.induceFinset H U)
    {L R : Set U} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (p : U → U → ℝ) (hp_zero : ∀ u v, ¬ J.Adj u v → p u v = 0)
    (φ : {x : U // x ∈ L} ≃ {y : U // y ∈ R}) (hφ : ∀ i, J.Adj i.1 (φ i).1)
    {u : ℕ} (hgirth : Spec.girthGt H (4 * u)) :
    (∀ (k : ℕ) (z : {x : U // x ∈ L}), 1 ≤ k → markovPow (pmChainQ p φ) k z z ≠ 0 → u < k) ∧
    (∀ (k : ℕ) (z : {x : U // x ∈ L}), 1 ≤ k → markovPow (pmChainQRev p φ) k z z ≠ 0 → u < k) ∧
    (∀ (k₁ k₂ : ℕ) (x z : {x : U // x ∈ L}),
      1 ≤ k₁ + k₂ →
      markovPow (pmChainQ p φ) k₁ x z ≠ 0 →
      markovPow (pmChainQRev p φ) k₂ x z ≠ 0 →
      u < k₁ + k₂) := by
  have hgJ : ∀ (v : U) (c : J.Walk v v), c.IsCycle → 2 * u < c.length := fun v c hc => by
    have := girthGt_of_le_induce H U J hJU hgirth v c hc; omega
  have hno_closed_nb : ∀ (k : ℕ) (v : U) (γ : Fin (k + 1) → U),
      1 ≤ k → k ≤ 2 * u → γ ∈ nbTrajectories J k v v → False := by
    intro k v γ hk hku hmem
    rw [nbTrajectories.eq_1, Finset.mem_filter] at hmem
    rcases hmem.2 with ⟨h0, hlast, hadj, hnb⟩
    let w := walkOfTrajectory γ hadj
    have hw_nb : IsNonbacktracking w :=
      walkOfTrajectory_isNonbacktracking γ hadj (fun i hi => hnb ⟨i, by omega⟩)
    have hw_len : w.length = k := walkOfTrajectory_length γ hadj
    have hw_path : w.IsPath := isPath_of_isNonbacktracking_of_high_girth hgJ hw_nb (by omega)
    cases hw : w.copy h0 hlast with
    | nil =>
      have := congrArg SimpleGraph.Walk.length hw
      simp [hw_len] at this; omega
    | cons hadj' q =>
      have hnd : (SimpleGraph.Walk.cons hadj' q).support.Nodup := by
        rw [← hw, SimpleGraph.Walk.support_copy]; exact hw_path.support_nodup
      exact (List.nodup_cons.mp hnd).1 q.end_mem_support
  have hextract_fwd : ∀ (k : ℕ) (a b : {x : U // x ∈ L}),
      markovPow (pmChainQ p φ) k a b ≠ 0 →
      ∃ γ : Fin (k + 1) → {x : U // x ∈ L},
        γ 0 = a ∧ γ (Fin.last k) = b ∧
        ∀ t : Fin k, γ t.castSucc ≠ γ t.succ ∧ J.Adj (γ t.castSucc).1 (φ (γ t.succ)).1 := by
    intro k a b hab
    rw [← sum_walkProb_eq_markovPow (pmChainQ p φ) k a b] at hab
    obtain ⟨γ, hγmem, hγne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
    rcases (Finset.mem_filter.mp hγmem).2 with ⟨h0, hl⟩
    exact ⟨γ, h0, hl, fun t =>
      pmChainQ_ne_zero_adj p hp_zero φ (fun hz => hγne (Finset.prod_eq_zero (Finset.mem_univ t) hz))⟩
  have hextract_rev : ∀ (k : ℕ) (a b : {x : U // x ∈ L}),
      markovPow (pmChainQRev p φ) k a b ≠ 0 →
      ∃ γ : Fin (k + 1) → {x : U // x ∈ L},
        γ 0 = a ∧ γ (Fin.last k) = b ∧
        ∀ t : Fin k, γ t.castSucc ≠ γ t.succ ∧ J.Adj (γ t.succ).1 (φ (γ t.castSucc)).1 := by
    intro k a b hab
    rw [← sum_walkProb_eq_markovPow (pmChainQRev p φ) k a b] at hab
    obtain ⟨γ, hγmem, hγne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
    rcases (Finset.mem_filter.mp hγmem).2 with ⟨h0, hl⟩
    exact ⟨γ, h0, hl, fun t =>
      pmChainQRev_ne_zero_adj p hp_zero φ (fun hz => hγne (Finset.prod_eq_zero (Finset.mem_univ t) hz))⟩
  refine ⟨fun k z hk hne => ?_, fun k z hk hne => ?_, fun k₁ k₂ x z hsum_pos h1 h2 => ?_⟩
  · by_contra hle
    obtain ⟨γ, h0, hl, hstep⟩ := hextract_fwd k z z hne
    have hnb := expandFwdWalk_mem_nbTrajectories J φ hφ γ hstep
    rw [h0, hl] at hnb
    exact hno_closed_nb (2 * k) z.1 (expandFwdWalk φ γ) (by omega) (by omega) hnb
  · by_contra hle
    obtain ⟨γ, h0, hl, hstep⟩ := hextract_rev k z z hne
    have hnb := expandRevWalk_mem_nbTrajectories J φ hφ γ hstep
    rw [h0, hl] at hnb
    exact hno_closed_nb (2 * k) z.1 (expandRevWalk φ γ) (by omega) (by omega) hnb
  · by_contra hle
    obtain ⟨γ₁, h10, h1l, hstep₁⟩ := hextract_fwd k₁ x z h1
    obtain ⟨γ₂, h20, h2l, hstep₂⟩ := hextract_rev k₂ x z h2
    let γ₂' : Fin (k₂ + 1) → {x : U // x ∈ L} := revWalk γ₂
    have hstep₂' : ∀ t : Fin k₂, γ₂' t.castSucc ≠ γ₂' t.succ ∧ J.Adj (γ₂' t.castSucc).1 (φ (γ₂' t.succ)).1 := by
      intro t
      have h := hstep₂ ⟨k₂ - 1 - t.1, by omega⟩
      have e1 : γ₂' t.castSucc = γ₂ (⟨k₂ - 1 - t.1, by omega⟩ : Fin k₂).succ := by
        simp only [γ₂', revWalk, Fin.rev]; congr 1; ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
      have e2 : γ₂' t.succ = γ₂ (⟨k₂ - 1 - t.1, by omega⟩ : Fin k₂).castSucc := by
        simp only [γ₂', revWalk, Fin.rev]; congr 1; ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [e1, e2]; exact ⟨h.1.symm, h.2⟩
    let γ : Fin (k₁ + k₂ + 1) → {x : U // x ∈ L} :=
      fun i => if hi : i.1 ≤ k₁ then γ₁ ⟨i.1, by omega⟩ else γ₂' ⟨i.1 - k₁, by omega⟩
    have hγ0 : γ 0 = x := by simp [γ, h10]
    have hγl : γ (Fin.last (k₁ + k₂)) = x := by
      unfold γ; split_ifs with h
      · have hk20 : k₂ = 0 := by simp only [Fin.val_last] at h; omega
        subst hk20
        have hz_eq : z = x := (h20.symm.trans h2l).symm
        have hidx : (⟨(Fin.last (k₁ + 0)).1, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ :=
          Fin.ext (by simp)
        rw [hidx, h1l, hz_eq]
      · have hidx : (⟨(Fin.last (k₁ + k₂)).1 - k₁, by omega⟩ : Fin (k₂ + 1)) = Fin.last k₂ :=
          Fin.ext (by simp)
        rw [hidx]; simp [γ₂', revWalk_last, h20]
    have hγ_step : ∀ t : Fin (k₁ + k₂),
        γ t.castSucc ≠ γ t.succ ∧ J.Adj (γ t.castSucc).1 (φ (γ t.succ)).1 := by
      intro t
      by_cases ht : t.1 < k₁
      · have h1' : t.castSucc.1 ≤ k₁ := by simp only [Fin.val_castSucc]; omega
        have h2' : t.succ.1 ≤ k₁ := by simp only [Fin.val_succ]; omega
        simp only [γ, h1', h2', ↓reduceDIte]; exact hstep₁ ⟨t.1, ht⟩
      · by_cases hteq : t.1 = k₁
        · have h1' : t.castSucc.1 ≤ k₁ := by simp only [Fin.val_castSucc]; omega
          have h2' : ¬ t.succ.1 ≤ k₁ := by simp only [Fin.val_succ]; omega
          simp only [γ, h1', h2', ↓reduceDIte]
          have e1 : (⟨t.castSucc.1, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ :=
            Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
          have hz0 : γ₁ (Fin.last k₁) = γ₂' 0 := by rw [h1l]; simp [γ₂', revWalk_zero, h2l]
          have hk2_pos : 0 < k₂ := by omega
          have e3 : (⟨t.succ.1 - k₁, by omega⟩ : Fin (k₂ + 1)) = (⟨0, hk2_pos⟩ : Fin k₂).succ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          rw [e1, hz0, e3]
          exact hstep₂' ⟨0, hk2_pos⟩
        · have h1' : ¬ t.castSucc.1 ≤ k₁ := by simp only [Fin.val_castSucc]; omega
          have h2' : ¬ t.succ.1 ≤ k₁ := by simp only [Fin.val_succ]; omega
          simp only [γ, h1', h2', ↓reduceDIte]
          have hk2 : t.1 - k₁ < k₂ := by omega
          have e1 : (⟨t.castSucc.1 - k₁, by omega⟩ : Fin (k₂ + 1)) = (⟨t.1 - k₁, hk2⟩ : Fin k₂).castSucc :=
            Fin.ext (by simp only [Fin.val_castSucc])
          have e2 : (⟨t.succ.1 - k₁, by omega⟩ : Fin (k₂ + 1)) = (⟨t.1 - k₁, hk2⟩ : Fin k₂).succ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          rw [e1, e2]; exact hstep₂' ⟨t.1 - k₁, hk2⟩
    have hnb := expandFwdWalk_mem_nbTrajectories J φ hφ γ hγ_step
    rw [hγ0, hγl] at hnb
    exact hno_closed_nb (2 * (k₁ + k₂)) x.1 (expandFwdWalk φ γ) (by omega) (by omega) hnb

end NonbacktrackingAlternating

end Conjectures.Erdos.P585
