import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.CyclesSwitches
import Conjectures.Erdos.P585.Sec6PathCoverHelpers
import Conjectures.Erdos.P585.Lemma61Chain
import Conjectures.Erdos.P585.Lemma61Bridges

/-!
# Section 6 Lemma 6.1: Coin-Flip Decomposition of Lazy Walks

This module provides:
- Exact coin-flip decomposition of lazy Markov chains `lazyKernel Q` when `∀ u, Q u u = 0`,
  expanding a non-stay trajectory `γ` along a move-indicator bitstring `b : Fin n → Bool`.
- Compatibility of coin-flip expansion with walk reversal `revWalk`.
- Master single-walk and paired-walk coin-flip sum identities, plus unconditioned initial,
  one-time, and two-time self-return marginals for row-stochastic chains.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators

/-! ## Part E: Coin-Flip Decomposition of Lazy Walks -/

section CoinFlipLazy

/-- Move indicator bits of a length-`n` trajectory `ω`: `true` iff step `t` changes state. -/
def moveBits {S : Type*} [DecidableEq S] {n : ℕ} (ω : Fin (n + 1) → S) : Fin n → Bool :=
  fun t => decide (ω t.castSucc ≠ ω t.succ)

/-- Total number of `true` entries in a bitstring `b : Fin n → Bool`. -/
def countTrue {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun t : Fin n => b t = true)).card

/-- Number of `true` entries strictly before index `i` in `b : Fin n → Bool`. -/
def prefixCount {n : ℕ} (b : Fin n → Bool) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun t : Fin n => t.1 < i ∧ b t = true)).card

/-- Reversed bitstring `b ∘ Fin.rev`. -/
def revBits {n : ℕ} (b : Fin n → Bool) : Fin n → Bool :=
  fun t => b (Fin.rev t)

/-- A trajectory `γ` is non-stay if every consecutive step changes state. -/
def IsNonStay {S : Type*} {m : ℕ} (γ : Fin (m + 1) → S) : Prop :=
  ∀ j : Fin m, γ j.castSucc ≠ γ j.succ

lemma prefixCount_zero {n : ℕ} (b : Fin n → Bool) : prefixCount b 0 = 0 := by
  unfold prefixCount
  have : Finset.univ.filter (fun t : Fin n => t.1 < 0 ∧ b t = true) = ∅ := by
    ext t; simp
  rw [this, Finset.card_empty]

lemma prefixCount_le_countTrue {n : ℕ} (b : Fin n → Bool) (i : ℕ) :
    prefixCount b i ≤ countTrue b := by
  unfold prefixCount countTrue
  refine Finset.card_le_card fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ht.2

lemma countTrue_le {n : ℕ} (b : Fin n → Bool) : countTrue b ≤ n := by
  unfold countTrue
  calc
    (Finset.univ.filter (fun t : Fin n => b t = true)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma prefixCount_eq_countTrue {n : ℕ} (b : Fin n → Bool) {i : ℕ} (hi : n ≤ i) :
    prefixCount b i = countTrue b := by
  unfold prefixCount countTrue
  congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro _; exact lt_of_lt_of_le t.2 hi

lemma prefixCount_mono {n : ℕ} (b : Fin n → Bool) {i j : ℕ} (hij : i ≤ j) :
    prefixCount b i ≤ prefixCount b j := by
  unfold prefixCount
  refine Finset.card_le_card fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ⟨lt_of_lt_of_le ht.1 hij, ht.2⟩

lemma prefixCount_succ {n : ℕ} (b : Fin n → Bool) (t : Fin n) :
    prefixCount b (t.1 + 1) = prefixCount b t.1 + if b t = true then 1 else 0 := by
  unfold prefixCount
  by_cases hbt : b t = true
  · simp only [hbt, ↓reduceIte]
    have hset :
        Finset.univ.filter (fun s : Fin n => s.1 < t.1 + 1 ∧ b s = true) =
          insert t (Finset.univ.filter (fun s : Fin n => s.1 < t.1 ∧ b s = true)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hs1, hs2⟩
        by_cases hst : s = t
        · exact Or.inl hst
        · refine Or.inr ⟨?_, hs2⟩
          have hne : s.1 ≠ t.1 := fun h => hst (Fin.ext h)
          omega
      · rintro (rfl | ⟨hs1, hs2⟩)
        · exact ⟨Nat.lt_succ_self _, hbt⟩
        · exact ⟨Nat.lt_succ_of_lt hs1, hs2⟩
    have hnotmem : t ∉ Finset.univ.filter (fun s : Fin n => s.1 < t.1 ∧ b s = true) := by
      simp
    rw [hset, Finset.card_insert_of_notMem hnotmem]
  · rw [show (if b t = true then 1 else 0) = 0 by simp [hbt], add_zero]
    refine congrArg Finset.card ?_
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs1, hs2⟩
      have hne : s ≠ t := fun h => hbt (h ▸ hs2)
      have hne' : s.1 ≠ t.1 := fun h => hne (Fin.ext h)
      exact ⟨by omega, hs2⟩
    · rintro ⟨hs1, hs2⟩
      exact ⟨Nat.lt_succ_of_lt hs1, hs2⟩

lemma prefixCount_lt_of_true {n : ℕ} (b : Fin n → Bool) {t : Fin n} (hbt : b t = true) :
    prefixCount b t.1 < countTrue b := by
  have hsucc := prefixCount_succ b t
  simp only [hbt, ↓reduceIte] at hsucc
  have hle := prefixCount_le_countTrue b (t.1 + 1)
  omega

lemma prefixCount_strictMono_on_true {n : ℕ} (b : Fin n → Bool) {t₁ t₂ : Fin n}
    (h1 : b t₁ = true) (hlt : t₁ < t₂) :
    prefixCount b t₁.1 < prefixCount b t₂.1 := by
  have hsucc := prefixCount_succ b t₁
  simp only [h1, ↓reduceIte] at hsucc
  have hle := prefixCount_mono b (show t₁.1 + 1 ≤ t₂.1 by exact hlt)
  omega

/-- Bijection between the positions where `b t = true` and `Fin (countTrue b)`. -/
noncomputable def moveIdx {n : ℕ} (b : Fin n → Bool) :
    {t : Fin n // b t = true} ≃ Fin (countTrue b) := by
  refine Equiv.ofBijective
    (fun t => ⟨prefixCount b t.1.1, prefixCount_lt_of_true b t.2⟩) ?_
  have hinj : Function.Injective
      (fun t : {t : Fin n // b t = true} =>
        (⟨prefixCount b t.1.1, prefixCount_lt_of_true b t.2⟩ : Fin (countTrue b))) := by
    intro t₁ t₂ h
    have hval : prefixCount b t₁.1.1 = prefixCount b t₂.1.1 := congrArg Fin.val h
    rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq | hgt
    · exact absurd hval (ne_of_lt (prefixCount_strictMono_on_true b t₁.2 hlt))
    · exact Subtype.ext heq
    · exact absurd hval.symm (ne_of_lt (prefixCount_strictMono_on_true b t₂.2 hgt))
  have hcard : Fintype.card {t : Fin n // b t = true} = Fintype.card (Fin (countTrue b)) := by
    rw [Fintype.card_subtype, Fintype.card_fin]; rfl
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

lemma moveIdx_val {n : ℕ} (b : Fin n → Bool) (t : {t : Fin n // b t = true}) :
    (moveIdx b t).1 = prefixCount b t.1.1 := rfl

/-- Expand a length-`countTrue b` walk `γ` along bitstring `b : Fin n → Bool` by repeating states
at `false` steps and advancing `γ` at `true` steps. -/
def expandByBits {S : Type*} {n : ℕ} (b : Fin n → Bool)
    (γ : Fin (countTrue b + 1) → S) : Fin (n + 1) → S :=
  fun i => γ ⟨prefixCount b i.1, Nat.lt_succ_of_le (prefixCount_le_countTrue b i.1)⟩

lemma expandByBits_zero {S : Type*} {n : ℕ} (b : Fin n → Bool)
    (γ : Fin (countTrue b + 1) → S) :
    expandByBits b γ 0 = γ 0 := by
  unfold expandByBits
  congr 1; ext; simp [prefixCount_zero]

lemma expandByBits_last {S : Type*} {n : ℕ} (b : Fin n → Bool)
    (γ : Fin (countTrue b + 1) → S) :
    expandByBits b γ (Fin.last n) = γ (Fin.last (countTrue b)) := by
  unfold expandByBits
  congr 1; ext; simp [prefixCount_eq_countTrue b le_rfl]

lemma expandByBits_step_false {S : Type*} {n : ℕ} (b : Fin n → Bool)
    (γ : Fin (countTrue b + 1) → S) {t : Fin n} (hbt : b t = false) :
    expandByBits b γ t.succ = expandByBits b γ t.castSucc := by
  unfold expandByBits
  congr 1; ext
  simp only [Fin.val_succ, Fin.val_castSucc]
  have h := prefixCount_succ b t
  simp only [hbt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
  exact h

lemma expandByBits_step_true {S : Type*} {n : ℕ} (b : Fin n → Bool)
    (γ : Fin (countTrue b + 1) → S) {t : Fin n} (hbt : b t = true) :
    expandByBits b γ t.castSucc = γ (moveIdx b ⟨t, hbt⟩).castSucc ∧
    expandByBits b γ t.succ = γ (moveIdx b ⟨t, hbt⟩).succ := by
  unfold expandByBits
  constructor
  · rfl
  · congr 1; ext
    simp only [Fin.val_succ, moveIdx_val]
    have h := prefixCount_succ b t
    simp only [hbt, ↓reduceIte] at h
    exact h

lemma expandByBits_hit {n : ℕ} (b : Fin n → Bool) (j : Fin (countTrue b + 1)) :
    ∃ i : Fin (n + 1), prefixCount b i.1 = j.1 := by
  cases j using Fin.cases with
  | zero => exact ⟨0, prefixCount_zero b⟩
  | succ j' =>
    let t := (moveIdx b).symm j'
    refine ⟨t.1.succ, ?_⟩
    have hsucc := prefixCount_succ b t.1
    simp only [t.2, ↓reduceIte] at hsucc
    have hm : prefixCount b t.1.1 = j'.1 := congrArg Fin.val ((moveIdx b).apply_symm_apply j')
    simp only [Fin.val_succ, hsucc, hm]

lemma expandByBits_injective {S : Type*} {n : ℕ} (b : Fin n → Bool) :
    Function.Injective (expandByBits (S := S) b) := by
  intro γ₁ γ₂ h
  ext j
  obtain ⟨i, hi⟩ := expandByBits_hit b j
  have h1 := congrFun h i
  unfold expandByBits at h1
  have hidx : (⟨prefixCount b i.1, Nat.lt_succ_of_le (prefixCount_le_countTrue b i.1)⟩ :
      Fin (countTrue b + 1)) = j := Fin.ext hi
  rw [hidx] at h1
  exact h1

lemma moveBits_expandByBits_of_nonStay {S : Type*} [DecidableEq S] {n : ℕ}
    (b : Fin n → Bool) {γ : Fin (countTrue b + 1) → S} (hns : IsNonStay γ) :
    moveBits (expandByBits b γ) = b := by
  ext t
  unfold moveBits
  cases hbt : b t
  · have hstep := expandByBits_step_false b γ hbt
    simp [hstep]
  · obtain ⟨h1, h2⟩ := expandByBits_step_true b γ hbt
    rw [h1, h2]
    have hne := hns (moveIdx b ⟨t, hbt⟩)
    simp [hne]

/-- Compress a trajectory `ω` by deleting all stay steps. -/
noncomputable def compressWalk {S : Type*} [DecidableEq S] {n : ℕ} (ω : Fin (n + 1) → S) :
    Fin (countTrue (moveBits ω) + 1) → S :=
  Fin.cases (ω 0) (fun j => ω ((moveIdx (moveBits ω)).symm j).1.succ)

lemma compressWalk_zero {S : Type*} [DecidableEq S] {n : ℕ} (ω : Fin (n + 1) → S) :
    compressWalk ω 0 = ω 0 := rfl

lemma expandByBits_compressWalk {S : Type*} [DecidableEq S] {n : ℕ} (ω : Fin (n + 1) → S) :
    expandByBits (moveBits ω) (compressWalk ω) = ω := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ n),
      expandByBits (moveBits ω) (compressWalk ω) ⟨k, Nat.lt_succ_of_le hk⟩ =
        ω ⟨k, Nat.lt_succ_of_le hk⟩ by
    ext i; exact h i.1 (Nat.le_of_lt_succ i.2)
  intro k; induction k with
  | zero =>
    intro _
    exact expandByBits_zero (moveBits ω) (compressWalk ω)
  | succ k ih =>
    intro hk
    let t : Fin n := ⟨k, hk⟩
    have hsucc_eq : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = t.succ := rfl
    have hcast_eq : (⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ : Fin (n + 1)) = t.castSucc := rfl
    rw [hsucc_eq]
    cases hbt : moveBits ω t
    · rw [expandByBits_step_false (moveBits ω) (compressWalk ω) hbt, ← hcast_eq,
        ih (Nat.le_of_lt hk), hcast_eq]
      unfold moveBits at hbt
      have heq : ω t.castSucc = ω t.succ := by simpa [decide_eq_false_iff_not] using hbt
      exact heq
    · rw [(expandByBits_step_true (moveBits ω) (compressWalk ω) hbt).2]
      unfold compressWalk
      simp only [Fin.cases_succ]
      have hsym : (moveIdx (moveBits ω)).symm (moveIdx (moveBits ω) ⟨t, hbt⟩) = ⟨t, hbt⟩ :=
        (moveIdx (moveBits ω)).symm_apply_apply ⟨t, hbt⟩
      rw [hsym]

lemma compressWalk_last {S : Type*} [DecidableEq S] {n : ℕ} (ω : Fin (n + 1) → S) :
    compressWalk ω (Fin.last (countTrue (moveBits ω))) = ω (Fin.last n) := by
  rw [← expandByBits_last (moveBits ω) (compressWalk ω), expandByBits_compressWalk]

lemma compressWalk_isNonStay {S : Type*} [DecidableEq S] {n : ℕ} (ω : Fin (n + 1) → S) :
    IsNonStay (compressWalk ω) := by
  intro j
  let t := (moveIdx (moveBits ω)).symm j
  have hm : moveIdx (moveBits ω) t = j := (moveIdx (moveBits ω)).apply_symm_apply j
  have h12 := expandByBits_step_true (moveBits ω) (compressWalk ω) t.2
  rw [expandByBits_compressWalk, hm] at h12
  rw [← h12.1, ← h12.2]
  have ht2 := t.2
  unfold moveBits at ht2
  exact of_decide_eq_true ht2

lemma moveBits_revWalk {S : Type*} [DecidableEq S] {n : ℕ} (ω : Fin (n + 1) → S) :
    moveBits (revWalk ω) = revBits (moveBits ω) := by
  ext t
  unfold moveBits revBits revWalk
  have h1 : (Fin.rev t.castSucc : Fin (n + 1)) = (Fin.rev t).succ := by
    ext; simp only [Fin.rev, Fin.val_castSucc, Fin.val_succ]; omega
  have h2 : (Fin.rev t.succ : Fin (n + 1)) = (Fin.rev t).castSucc := by
    ext; simp only [Fin.rev, Fin.val_castSucc, Fin.val_succ]; omega
  rw [h1, h2]
  by_cases h : ω (Fin.rev t).castSucc = ω (Fin.rev t).succ
  · simp [h]
  · have h' : ω (Fin.rev t).succ ≠ ω (Fin.rev t).castSucc := Ne.symm h
    simp [h, h']

lemma countTrue_revBits {n : ℕ} (b : Fin n → Bool) :
    countTrue (revBits b) = countTrue b := by
  unfold countTrue revBits
  refine Finset.card_bij (fun t _ => Fin.rev t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht
  · intro t₁ _ t₂ _ h; exact Fin.rev_injective h
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact ⟨Fin.rev s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hs⟩, Fin.rev_rev s⟩

lemma prefixCount_revBits {n : ℕ} (b : Fin n → Bool) {i : ℕ} (hi : i ≤ n) :
    prefixCount (revBits b) i + prefixCount b (n - i) = countTrue b := by
  unfold prefixCount countTrue revBits
  have hcard1 :
      (Finset.univ.filter (fun t : Fin n => t.1 < i ∧ b (Fin.rev t) = true)).card =
        (Finset.univ.filter (fun s : Fin n => n - i ≤ s.1 ∧ b s = true)).card := by
    refine Finset.card_bij (fun t _ => Fin.rev t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨by simp only [Fin.rev]; omega, ht.2⟩
    · intro t₁ _ t₂ _ h; exact Fin.rev_injective h
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨Fin.rev s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simpa using hs.2⟩,
        Fin.rev_rev s⟩
      simp only [Fin.rev]; omega
  rw [hcard1, ← Finset.card_union_of_disjoint]
  · congr 1; ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases hs : n - i ≤ s.1
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨by omega, h⟩
  · rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
    omega

lemma revWalk_expandByBits {S : Type*} {n : ℕ} (b : Fin n → Bool)
    (γ : Fin (countTrue b + 1) → S) :
    revWalk (expandByBits b γ) =
      expandByBits (revBits b)
        (fun j : Fin (countTrue (revBits b) + 1) =>
          revWalk γ ⟨j.1, by rw [← countTrue_revBits b]; exact j.2⟩) := by
  ext i
  unfold revWalk expandByBits
  congr 1; ext
  simp only [Fin.rev]
  have hpc := prefixCount_revBits b (Nat.le_of_lt_succ i.2)
  have hle := prefixCount_le_countTrue b (n - i.1)
  have hrev_idx : n + 1 - (i.1 + 1) = n - i.1 := by omega
  rw [hrev_idx]
  omega

/-- Exact lazy-walk probability identity along a coin-flip expansion. -/
theorem walkProb_lazy_expandByBits {S : Type*} [DecidableEq S]
    (Q : S → S → ℝ) (hQ_diag : ∀ u, Q u u = 0) {n : ℕ}
    (b : Fin n → Bool) {γ : Fin (countTrue b + 1) → S} (hns : IsNonStay γ) :
    walkProb (lazyKernel Q) n (expandByBits b γ) =
      (1 / 2 : ℝ) ^ n * walkProb Q (countTrue b) γ := by
  unfold walkProb
  have hstep : ∀ t : Fin n,
      lazyKernel Q (expandByBits b γ t.castSucc) (expandByBits b γ t.succ) =
        (1 / 2 : ℝ) *
          if hbt : b t = true then
            Q (γ (moveIdx b ⟨t, hbt⟩).castSucc) (γ (moveIdx b ⟨t, hbt⟩).succ)
          else 1 := by
    intro t
    by_cases hbt : b t = true
    · simp only [hbt, ↓reduceDIte]
      obtain ⟨h1, h2⟩ := expandByBits_step_true b γ hbt
      rw [h1, h2]
      have hne := hns (moveIdx b ⟨t, hbt⟩)
      unfold lazyKernel
      simp only [hne, ↓reduceIte]
      ring
    · have hbf : b t = false := Bool.eq_false_iff.mpr hbt
      rw [expandByBits_step_false b γ hbf]
      unfold lazyKernel
      simp [hbt, hQ_diag]
  simp_rw [hstep, Finset.prod_mul_distrib]
  have hhalf : (∏ _t : Fin n, (1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ n := by simp
  rw [hhalf]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin n => b t = true)]
  have hfalse :
      ∏ t ∈ Finset.univ.filter (fun t : Fin n => ¬ b t = true),
        (if hbt : b t = true then
          Q (γ (moveIdx b ⟨t, hbt⟩).castSucc) (γ (moveIdx b ⟨t, hbt⟩).succ) else 1) = 1 := by
    refine Finset.prod_eq_one fun t ht => ?_
    have hnt : ¬ b t = true := (Finset.mem_filter.mp ht).2
    simp [hnt]
  rw [hfalse, mul_one]
  refine Finset.prod_bij (fun t ht => moveIdx b ⟨t, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro t₁ ht₁ t₂ ht₂ h
    exact congrArg Subtype.val ((moveIdx b).injective h)
  · intro j _
    let t := (moveIdx b).symm j
    exact ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, (moveIdx b).apply_symm_apply j⟩
  · intro t ht
    have hbt : b t = true := (Finset.mem_filter.mp ht).2
    simp only [hbt, ↓reduceDIte]

lemma walkProb_eq_zero_of_not_nonStay {S : Type*}
    (Q : S → S → ℝ) (hQ_diag : ∀ u, Q u u = 0) {m : ℕ}
    {γ : Fin (m + 1) → S} (h : ¬ IsNonStay γ) :
    walkProb Q m γ = 0 := by
  unfold IsNonStay at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  unfold walkProb
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, hQ_diag])

lemma sum_bits_half_pow (n : ℕ) :
    ∑ _b : Fin n → Bool, (1 / 2 : ℝ) ^ n = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]

/-- Master coin-flip decomposition: for ANY predicate `R` on length-`n` trajectories and any
zero-diagonal kernel `Q`, summing `walkProb (lazyKernel Q) n` over `{ω | R ω}` decomposes
exact-bijectively over coin-flip bitstrings `b : Fin n → Bool`. -/
theorem sum_walkProb_lazy_by_bits {S : Type*} [Fintype S] [DecidableEq S]
    (Q : S → S → ℝ) (hQ_diag : ∀ u, Q u u = 0) {n : ℕ}
    (R : (Fin (n + 1) → S) → Prop) [DecidablePred R] :
    ∑ ω ∈ Finset.univ.filter R, walkProb (lazyKernel Q) n ω =
      ∑ b : Fin n → Bool, (1 / 2 : ℝ) ^ n *
        ∑ γ ∈ Finset.univ.filter (fun γ : Fin (countTrue b + 1) → S => R (expandByBits b γ)),
          walkProb Q (countTrue b) γ := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := moveBits) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hdrop :
      ∑ γ ∈ Finset.univ.filter (fun γ : Fin (countTrue b + 1) → S => R (expandByBits b γ)),
        walkProb Q (countTrue b) γ =
      ∑ γ ∈ Finset.univ.filter
          (fun γ : Fin (countTrue b + 1) → S => IsNonStay γ ∧ R (expandByBits b γ)),
        walkProb Q (countTrue b) γ := by
    symm
    refine Finset.sum_subset (fun γ hγ => ?_) fun γ hγ hnot => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
      exact hγ.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hγ hnot
      exact walkProb_eq_zero_of_not_nonStay Q hQ_diag (fun hns => hnot hns hγ)
  rw [hdrop, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun γ _ => expandByBits b γ) ?_ ?_ ?_ ?_
  · intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    exact ⟨hγ.2, moveBits_expandByBits_of_nonStay b hγ.1⟩
  · intro γ₁ _ γ₂ _ h; exact expandByBits_injective b h
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rcases hω with ⟨hRω, hmb⟩
    let γ : Fin (countTrue b + 1) → S := fun j =>
      compressWalk ω ⟨j.1, by rw [hmb]; exact j.2⟩
    have hexp : expandByBits b γ = ω := by
      have h1 := expandByBits_compressWalk ω
      ext i
      have h2 := congrFun h1 i
      unfold expandByBits at h2 ⊢
      have hpc : prefixCount b i.1 = prefixCount (moveBits ω) i.1 := by rw [hmb]
      dsimp only [γ]
      rw [← h2]; congr 1; ext; exact hpc
    have hns : IsNonStay γ := by
      intro j
      exact compressWalk_isNonStay ω ⟨j.1, by rw [hmb]; exact j.2⟩
    refine ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hns, by rw [hexp]; exact hRω⟩, hexp⟩
  · intro γ hγ
    have hns : IsNonStay γ := (Finset.mem_filter.mp hγ).2.1
    exact (walkProb_lazy_expandByBits Q hQ_diag b hns).symm

/-- Double coin-flip decomposition for pairs of independent lazy walks `(α, β)`. -/
theorem sum_walkProb_lazy_pair_by_bits {S : Type*} [Fintype S] [DecidableEq S]
    (Q₁ Q₂ : S → S → ℝ) (hQ₁_diag : ∀ u, Q₁ u u = 0) (hQ₂_diag : ∀ u, Q₂ u u = 0)
    {k₁ k₂ : ℕ}
    (P : (Fin (k₁ + 1) → S) → (Fin (k₂ + 1) → S) → Prop)
    [∀ α β, Decidable (P α β)] :
    ∑ α : Fin (k₁ + 1) → S,
      ∑ β ∈ Finset.univ.filter (fun β : Fin (k₂ + 1) → S => P α β),
        walkProb (lazyKernel Q₁) k₁ α * walkProb (lazyKernel Q₂) k₂ β =
    ∑ b₁ : Fin k₁ → Bool, ∑ b₂ : Fin k₂ → Bool,
      (1 / 2 : ℝ) ^ k₁ * (1 / 2 : ℝ) ^ k₂ *
        ∑ γ₁ : Fin (countTrue b₁ + 1) → S,
          ∑ γ₂ ∈ Finset.univ.filter
              (fun γ₂ : Fin (countTrue b₂ + 1) → S => P (expandByBits b₁ γ₁) (expandByBits b₂ γ₂)),
            walkProb Q₁ (countTrue b₁) γ₁ * walkProb Q₂ (countTrue b₂) γ₂ := by
  classical
  have hstep1 :
      ∑ α : Fin (k₁ + 1) → S,
        ∑ β ∈ Finset.univ.filter (fun β : Fin (k₂ + 1) → S => P α β),
          walkProb (lazyKernel Q₁) k₁ α * walkProb (lazyKernel Q₂) k₂ β =
      ∑ b₂ : Fin k₂ → Bool, (1 / 2 : ℝ) ^ k₂ *
        ∑ γ₂ : Fin (countTrue b₂ + 1) → S, walkProb Q₂ (countTrue b₂) γ₂ *
          ∑ α ∈ Finset.univ.filter (fun α => P α (expandByBits b₂ γ₂)),
            walkProb (lazyKernel Q₁) k₁ α := by
    have hinner : ∀ α : Fin (k₁ + 1) → S,
        ∑ β ∈ Finset.univ.filter (fun β : Fin (k₂ + 1) → S => P α β),
          walkProb (lazyKernel Q₁) k₁ α * walkProb (lazyKernel Q₂) k₂ β =
        ∑ b₂ : Fin k₂ → Bool, walkProb (lazyKernel Q₁) k₁ α *
          ((1 / 2 : ℝ) ^ k₂ *
            ∑ γ₂ ∈ Finset.univ.filter (fun γ₂ : Fin (countTrue b₂ + 1) → S => P α (expandByBits b₂ γ₂)),
              walkProb Q₂ (countTrue b₂) γ₂) := fun α => by
      rw [← Finset.mul_sum, sum_walkProb_lazy_by_bits Q₂ hQ₂_diag (fun β => P α β), Finset.mul_sum]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.mul_sum]
    calc
      ∑ α : Fin (k₁ + 1) → S,
          walkProb (lazyKernel Q₁) k₁ α *
            ((1 / 2 : ℝ) ^ k₂ *
              ∑ γ₂ ∈ Finset.univ.filter (fun γ₂ : Fin (countTrue b₂ + 1) → S => P α (expandByBits b₂ γ₂)),
                walkProb Q₂ (countTrue b₂) γ₂)
          = ∑ α : Fin (k₁ + 1) → S, ∑ γ₂ : Fin (countTrue b₂ + 1) → S,
              if P α (expandByBits b₂ γ₂) then
                (1 / 2 : ℝ) ^ k₂ * (walkProb Q₂ (countTrue b₂) γ₂ * walkProb (lazyKernel Q₁) k₁ α)
              else 0 := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ₂ _ => by split_ifs <;> ring
      _ = ∑ γ₂ : Fin (countTrue b₂ + 1) → S, ∑ α : Fin (k₁ + 1) → S,
              if P α (expandByBits b₂ γ₂) then
                (1 / 2 : ℝ) ^ k₂ * (walkProb Q₂ (countTrue b₂) γ₂ * walkProb (lazyKernel Q₁) k₁ α)
              else 0 := Finset.sum_comm
      _ = ∑ γ₂ : Fin (countTrue b₂ + 1) → S,
            (1 / 2 : ℝ) ^ k₂ * (walkProb Q₂ (countTrue b₂) γ₂ *
              ∑ α ∈ Finset.univ.filter (fun α => P α (expandByBits b₂ γ₂)),
                walkProb (lazyKernel Q₁) k₁ α) := by
            refine Finset.sum_congr rfl fun γ₂ _ => ?_
            rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by split_ifs <;> ring
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  have hinner2 : ∀ γ₂ : Fin (countTrue b₂ + 1) → S,
      walkProb Q₂ (countTrue b₂) γ₂ *
        ∑ α ∈ Finset.univ.filter (fun α => P α (expandByBits b₂ γ₂)),
          walkProb (lazyKernel Q₁) k₁ α =
      ∑ b₁ : Fin k₁ → Bool, (1 / 2 : ℝ) ^ k₁ *
        ∑ γ₁ ∈ Finset.univ.filter
            (fun γ₁ : Fin (countTrue b₁ + 1) → S => P (expandByBits b₁ γ₁) (expandByBits b₂ γ₂)),
          walkProb Q₁ (countTrue b₁) γ₁ * walkProb Q₂ (countTrue b₂) γ₂ := fun γ₂ => by
    rw [sum_walkProb_lazy_by_bits Q₁ hQ₁_diag (fun α => P α (expandByBits b₂ γ₂)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [← mul_assoc, mul_comm (walkProb Q₂ (countTrue b₂) γ₂), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun γ₁ _ =>
      mul_comm (walkProb Q₂ (countTrue b₂) γ₂) (walkProb Q₁ (countTrue b₁) γ₁)
  simp_rw [hinner2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => by split_ifs <;> ring

/-- Unconditioned initial marginal formula for row-stochastic chains. -/
theorem sum_walkProb_prefix_uncond {S : Type*} [Fintype S] [DecidableEq S]
    (K : S → S → ℝ) (hK_row : ∀ u, ∑ v, K u v = 1)
    {n k : ℕ} (hk : k ≤ n) (x : S)
    (P : (Fin (k + 1) → S) → Prop) [DecidablePred P] :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin (n + 1) → S => ω 0 = x ∧ P (walkPrefix k hk ω)),
      walkProb K n ω =
    ∑ α ∈ Finset.univ.filter (fun α : Fin (k + 1) → S => α 0 = x ∧ P α),
      walkProb K k α := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : Fin (n + 1) → S => ω (Fin.last n))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ y : S,
      ∑ ω ∈ (Finset.univ.filter (fun ω : Fin (n + 1) → S => ω 0 = x ∧ P (walkPrefix k hk ω))).filter
          (fun ω => ω (Fin.last n) = y), walkProb K n ω =
      ∑ α ∈ Finset.univ.filter (fun α : Fin (k + 1) → S => α 0 = x ∧ P α),
        walkProb K k α * markovPow K (n - k) (α (Fin.last k)) y := by
    intro y
    rw [← sum_walkProb_prefix_eq K hk x y P]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  simp_rw [hfib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.mul_sum, markovPow_row_sum K hK_row (n - k) (α (Fin.last k)), mul_one]

/-- One-time marginal of a row-stochastic chain at time `k ≤ m`. -/
lemma sum_walkProb_at_time {S : Type*} [Fintype S] [DecidableEq S]
    (K : S → S → ℝ) (hK_row : ∀ u, ∑ v, K u v = 1)
    {m k : ℕ} (hk : k ≤ m) (x y : S) :
    ∑ γ ∈ Finset.univ.filter
        (fun γ : Fin (m + 1) → S => γ 0 = x ∧ γ ⟨k, Nat.lt_succ_of_le hk⟩ = y),
      walkProb K m γ = markovPow K k x y := by
  have heq :
      Finset.univ.filter
          (fun γ : Fin (m + 1) → S => γ 0 = x ∧ γ ⟨k, Nat.lt_succ_of_le hk⟩ = y) =
      Finset.univ.filter
          (fun γ : Fin (m + 1) → S => γ 0 = x ∧ walkPrefix k hk γ (Fin.last k) = y) := by
    ext γ
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [walkPrefix, Fin.last]
  rw [heq, sum_walkProb_prefix_uncond K hK_row hk x (fun α => α (Fin.last k) = y),
    sum_walkProb_eq_markovPow]

/-- Two-time self-revisit marginal `Pr(γ k₁ = γ k₂)` of a row-stochastic chain. -/
lemma sum_walkProb_self_return {S : Type*} [Fintype S] [DecidableEq S]
    (K : S → S → ℝ) (hK_row : ∀ u, ∑ v, K u v = 1)
    {m k₁ k₂ : ℕ} (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ m) (x : S) :
    ∑ γ ∈ Finset.univ.filter
        (fun γ : Fin (m + 1) → S => γ 0 = x ∧ γ ⟨k₁, by omega⟩ = γ ⟨k₂, by omega⟩),
      walkProb K m γ =
    ∑ z : S, markovPow K k₁ x z * markovPow K (k₂ - k₁) z z := by
  have htrunc :
      ∑ γ ∈ Finset.univ.filter
          (fun γ : Fin (m + 1) → S => γ 0 = x ∧ γ ⟨k₁, by omega⟩ = γ ⟨k₂, by omega⟩),
        walkProb K m γ =
      ∑ α ∈ Finset.univ.filter
          (fun α : Fin (k₂ + 1) → S => α 0 = x ∧ α ⟨k₁, by omega⟩ = α (Fin.last k₂)),
        walkProb K k₂ α := by
    rw [← sum_walkProb_prefix_uncond K hK_row hk2 x
      (fun α => α ⟨k₁, by omega⟩ = α (Fin.last k₂))]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext γ
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [walkPrefix, Fin.last]
  rw [htrunc]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun α : Fin (k₂ + 1) → S => α (Fin.last k₂))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hfib :
      (Finset.univ.filter
          (fun α : Fin (k₂ + 1) → S => α 0 = x ∧ α ⟨k₁, by omega⟩ = α (Fin.last k₂))).filter
          (fun α => α (Fin.last k₂) = z) =
      Finset.univ.filter
          (fun α : Fin (k₂ + 1) → S =>
            α 0 = x ∧ α (Fin.last k₂) = z ∧ walkPrefix k₁ hk12 α (Fin.last k₁) = z) := by
    ext α
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, walkPrefix, Fin.last]
    constructor
    · rintro ⟨⟨h0, h12⟩, hz⟩; exact ⟨h0, hz, h12.trans hz⟩
    · rintro ⟨h0, hz, h1z⟩; exact ⟨⟨h0, h1z.trans hz.symm⟩, hz⟩
  rw [hfib, sum_walkProb_prefix_eq K hk12 x z (fun β => β (Fin.last k₁) = z)]
  have hcongr :
      ∑ β ∈ Finset.univ.filter (fun β : Fin (k₁ + 1) → S => β 0 = x ∧ β (Fin.last k₁) = z),
        walkProb K k₁ β * markovPow K (k₂ - k₁) (β (Fin.last k₁)) z =
      ∑ β ∈ Finset.univ.filter (fun β : Fin (k₁ + 1) → S => β 0 = x ∧ β (Fin.last k₁) = z),
        walkProb K k₁ β * markovPow K (k₂ - k₁) z z := by
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [(Finset.mem_filter.mp hβ).2.2]
  rw [hcongr, ← Finset.sum_mul, sum_walkProb_eq_markovPow]

/-- Union bound for finite sums of nonnegative terms over a binary union. -/
lemma lemma61_sum_union_le {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s₁ ∪ s₂, f a ≤ ∑ a ∈ s₁, f a + ∑ a ∈ s₂, f a := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hi : 0 ≤ ∑ a ∈ s₁ ∩ s₂, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

/-- Union bound for finite sums of nonnegative terms over a `biUnion`. -/
lemma lemma61_sum_biUnion_le {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih => ?_
  rw [Finset.biUnion_insert, Finset.sum_insert ha]
  have hu := lemma61_sum_union_le (s₁ := t a) (s₂ := s.biUnion t) hf
  linarith

end CoinFlipLazy

end Conjectures.Erdos.P585
