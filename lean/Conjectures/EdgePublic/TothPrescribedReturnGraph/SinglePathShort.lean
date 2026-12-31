import Mathlib
import Conjectures.EdgePublic.TothPrescribedReturnGraph.LayeredNetwork
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ExposureKernel
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ExposureSchur
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DiscreteHeat
import Conjectures.EdgePublic.TothPrescribedReturnGraph.NashDecay
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ConfinedExit
import Conjectures.EdgePublic.TothPrescribedReturnGraph.SliceFlows
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TorusBootstrap
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DelayedTail
import Conjectures.EdgePublic.TothPrescribedReturnGraph.FlipEntropy
import Conjectures.EdgePublic.TothPrescribedReturnGraph.SinglePathComp

/-!
# Section 16.3 Single-Path Delayed-Return Upper Bound & Multi-Path Entropy Tail (`D4`)

Proves:
- `single_path_short_hit_lower`: zero-blocks unfolded RW lower bound on short returns `hitStep ≤ n₀*(S+1)`.
- `single_path_delay_upper`: `P(hit T₀ from a ∧ hitStep > n₀*(S+1)) ≤ C_{d,m} * β^(-d/2) * n₀^(1 - d/2)`.
- `finite_torus_D4_bound`: multi-path entropy tail `(D4)` on the finite layered torus via
  `FlipEntropy.cfgProb_total_hit_gt_le` with `c = N_ent^(d/2 - 1)`.
-/

namespace TothPRG

open scoped Matrix Classical

noncomputable section

/-! ## Section 1: Unfolded Discrete RW, Markov Splitting, and Product Cylinders -/

/-- Position after `t` layers of the unfolded discrete RW starting at `(s₀, a)` with jump bits `b`. -/
def rwPos {d L N m : ℕ} [NeZero L] (hd : 0 < d) (s₀ : Fin (numLayers d N))
    (a : Tor d L) (b : Fin m → Bool) : ℕ → Tor d L
  | 0 => a
  | t + 1 =>
      if ht : t < m then
        if b ⟨t, ht⟩ then mate (layerM hd (cycLayer s₀ t)) (rwPos hd s₀ a b t)
        else rwPos hd s₀ a b t
      else rwPos hd s₀ a b t

/-- Probability weight of a length-`m` jump bit sequence `b : Fin m → Bool`. -/
def rwProb (β : ℝ) (N : ℕ) {m : ℕ} (b : Fin m → Bool) : ℝ :=
  ∏ t : Fin m, if b t then pEdge β N else 1 - pEdge β N

private lemma rwProb_nonneg {β : ℝ} {N m : ℕ} (hβ : 0 < β) (hN : 0 < N) (b : Fin m → Bool) :
    0 ≤ rwProb β N b := by
  apply Finset.prod_nonneg; intro t _
  have h1 := (pEdge_pos hβ hN).le
  have h2 := sub_nonneg.mpr (pEdge_lt_one (β := β) (N := N)).le
  cases b t <;> simp [h1, h2]

private lemma rwPos_congr_prefix {d L N m₁ m₂ : ℕ} [NeZero L] (hd : 0 < d)
    (s₀ : Fin (numLayers d N)) (a : Tor d L)
    (b₁ : Fin m₁ → Bool) (b₂ : Fin m₂ → Bool) (k : ℕ) (hk₁ : k ≤ m₁) (hk₂ : k ≤ m₂)
    (hagree : ∀ t : Fin k, b₁ ⟨t.val, by omega⟩ = b₂ ⟨t.val, by omega⟩) :
    rwPos hd s₀ a b₁ k = rwPos hd s₀ a b₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rwPos, show k < m₁ by omega, show k < m₂ by omega, dite_true]
    rw [ih (by omega) (by omega) (fun t => hagree ⟨t.val, by omega⟩), hagree ⟨k, by omega⟩]

/-- Splitting equivalence `(Fin (m₁ + m₂) → Bool) ≃ (Fin m₁ → Bool) × (Fin m₂ → Bool)`. -/
private def splitBitsEquiv (m₁ m₂ : ℕ) :
    (Fin (m₁ + m₂) → Bool) ≃ (Fin m₁ → Bool) × (Fin m₂ → Bool) where
  toFun b := (fun i => b ⟨i.val, by omega⟩, fun j => b ⟨m₁ + j.val, by omega⟩)
  invFun p i := if h : i.val < m₁ then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - m₁, by omega⟩
  left_inv b := by
    funext i; dsimp only
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    ext i
    · simp [i.isLt]
    · simp [show ¬ m₁ + i.val < m₁ by omega]

private lemma rwProb_split {β : ℝ} {N m₁ m₂ : ℕ} (b : Fin (m₁ + m₂) → Bool) :
    rwProb β N b =
      rwProb β N (splitBitsEquiv m₁ m₂ b).1 * rwProb β N (splitBitsEquiv m₁ m₂ b).2 := by
  unfold rwProb splitBitsEquiv
  exact Fin.prod_univ_add _

private lemma rwPos_split {d L N m₁ m₂ : ℕ} [NeZero L] (hd : 0 < d)
    (s₀ : Fin (numLayers d N)) (a : Tor d L) (b : Fin (m₁ + m₂) → Bool) :
    rwPos hd s₀ a b m₁ = rwPos hd s₀ a (splitBitsEquiv m₁ m₂ b).1 m₁ ∧
    ∀ k ≤ m₂, rwPos hd s₀ a b (m₁ + k) =
      rwPos hd (cycLayer s₀ m₁) (rwPos hd s₀ a (splitBitsEquiv m₁ m₂ b).1 m₁)
        (splitBitsEquiv m₁ m₂ b).2 k := by
  have h1 : rwPos hd s₀ a b m₁ = rwPos hd s₀ a (splitBitsEquiv m₁ m₂ b).1 m₁ :=
    rwPos_congr_prefix hd s₀ a b _ m₁ (by omega) le_rfl (fun _ => rfl)
  refine ⟨h1, ?_⟩
  intro k hk; induction k with
  | zero => simpa [rwPos] using h1
  | succ k ih =>
    rw [show m₁ + (k + 1) = (m₁ + k) + 1 by omega]
    simp only [rwPos, show m₁ + k < m₁ + m₂ by omega, show k < m₂ by omega, dite_true]
    rw [ih (by omega), cycLayer_add_val]
    rfl

/-- Exact identity: summing `rwProb` over length-`m` bit paths reaching `y` gives `rwSegMat`. -/
private lemma sum_rwProb_eq_rwSegMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (_hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (m : ℕ) (a y : Tor d L) :
    ∑ b : Fin m → Bool, (if rwPos hd s₀ a b m = y then rwProb β N b else 0) =
      rwSegMat (L := L) hd β s₀ m y a := by
  induction m generalizing y with
  | zero =>
    have huniq : ∀ b : Fin 0 → Bool, b = Fin.elim0 := fun b => funext (fun i => i.elim0)
    rw [Fintype.sum_eq_single Fin.elim0 (fun b hb => absurd (huniq b) hb)]
    simp only [rwPos, rwProb, Finset.univ_eq_empty, Finset.prod_empty, rwSegMat, Matrix.one_apply]
    by_cases h : y = a
    · subst h; simp
    · simp [h, Ne.symm h]
  | succ m ih =>
    rw [← Equiv.sum_comp (splitBitsEquiv m 1).symm, Fintype.sum_prod_type]
    have hstep : ∀ (b₁ : Fin m → Bool) (b₂ : Fin 1 → Bool),
        let b := (splitBitsEquiv m 1).symm (b₁, b₂)
        (if rwPos hd s₀ a b (m + 1) = y then rwProb β N b else 0) =
          (if (if b₂ 0 then mate (layerM hd (cycLayer s₀ m)) (rwPos hd s₀ a b₁ m) else rwPos hd s₀ a b₁ m) = y then
            rwProb β N b₁ * (if b₂ 0 then pEdge β N else 1 - pEdge β N) else 0) := by
      intro b₁ b₂ b
      have hsp := rwPos_split hd s₀ a b
      have hpos : rwPos hd s₀ a b (m + 1) =
          if b₂ 0 then mate (layerM hd (cycLayer s₀ m)) (rwPos hd s₀ a b₁ m) else rwPos hd s₀ a b₁ m := by
        have h1 := hsp.2 1 le_rfl
        simp only [b, Equiv.apply_symm_apply] at h1
        rw [h1]; simp only [rwPos, zero_lt_one, dite_true, cycLayer_zero]; rfl
      have hpr : rwProb β N b = rwProb β N b₁ * (if b₂ 0 then pEdge β N else 1 - pEdge β N) := by
        rw [rwProb_split]; simp only [b, Equiv.apply_symm_apply]; simp [rwProb]
      rw [hpos, hpr]
    simp_rw [hstep]
    have hbool : ∀ b₁ : Fin m → Bool,
        ∑ b₂ : Fin 1 → Bool,
          (if (if b₂ 0 then mate (layerM hd (cycLayer s₀ m)) (rwPos hd s₀ a b₁ m) else rwPos hd s₀ a b₁ m) = y then
            rwProb β N b₁ * (if b₂ 0 then pEdge β N else 1 - pEdge β N) else 0) =
        (if rwPos hd s₀ a b₁ m = y then rwProb β N b₁ * (1 - pEdge β N) else 0) +
        (if rwPos hd s₀ a b₁ m = mate (layerM hd (cycLayer s₀ m)) y then rwProb β N b₁ * pEdge β N else 0) := by
      intro b₁
      let e1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
      rw [← Equiv.sum_comp e1.symm, Fintype.sum_bool]
      have hsym : ∀ z : Tor d L, mate (layerM hd (cycLayer s₀ m)) z = y ↔ z = mate (layerM hd (cycLayer s₀ m)) y := by
        intro z; constructor
        · intro h; rw [← h, mate_invol hL]
        · intro h; rw [h, mate_invol hL]
      have htrue : e1.symm true 0 = true := rfl
      have hfalse : e1.symm false 0 = false := rfl
      rw [htrue, hfalse]
      simp only [hsym, Bool.false_eq_true, ite_true, ite_false]
      ring
    simp_rw [hbool, Finset.sum_add_distrib]
    have hmul1 : ∑ b₁ : Fin m → Bool, (if rwPos hd s₀ a b₁ m = y then rwProb β N b₁ * (1 - pEdge β N) else 0) =
        (1 - pEdge β N) * rwSegMat (L := L) hd β s₀ m y a := by
      rw [← ih y, Finset.mul_sum]; apply Finset.sum_congr rfl; intro b₁ _; split_ifs <;> ring
    have hmul2 : ∑ b₁ : Fin m → Bool, (if rwPos hd s₀ a b₁ m = mate (layerM hd (cycLayer s₀ m)) y then rwProb β N b₁ * pEdge β N else 0) =
        pEdge β N * rwSegMat (L := L) hd β s₀ m (mate (layerM hd (cycLayer s₀ m)) y) a := by
      rw [← ih (mate (layerM hd (cycLayer s₀ m)) y), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b₁ _; split_ifs <;> ring
    rw [hmul1, hmul2]
    change _ = (rwLayerMat (L := L) hd β (cycLayer s₀ m) * rwSegMat (L := L) hd β s₀ m) y a
    rw [Matrix.mul_apply]
    set sm := cycLayer s₀ m
    set my := mate (layerM hd sm) y
    have hne : y ≠ my := (mate_ne hL (layerM hd sm) y).symm
    rw [← Finset.sum_subset (s₁ := {y, my}) (Finset.subset_univ _), Finset.sum_pair hne]
    · unfold rwLayerMat
      have hmy : mate (layerM hd sm) my = y := mate_invol hL (layerM hd sm) y
      simp only [ite_true, hne, ite_false, hmy]
    · intro z _ hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hmz : y ≠ mate (layerM hd sm) z := by
        intro h; have h1 := congrArg (mate (layerM hd sm)) h; rw [mate_invol hL] at h1; exact hz.2 h1.symm
      simp [rwLayerMat, Ne.symm hz.1, hmz]

/-- Markov 2-segment split at time `t₁ ≤ m`. -/
private lemma sum_rwProb_split2 {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) {m t₁ : ℕ} (ht₁ : t₁ ≤ m) (a u₁ y : Tor d L) :
    ∑ b : Fin m → Bool,
        (if rwPos hd s₀ a b t₁ = u₁ ∧ rwPos hd s₀ a b m = y then rwProb β N b else 0) =
      rwSegMat (L := L) hd β s₀ t₁ u₁ a * rwSegMat (L := L) hd β (cycLayer s₀ t₁) (m - t₁) y u₁ := by
  set r := m - t₁
  have hm : m = t₁ + r := by omega
  clear_value r
  revert ht₁; subst hm; intro _
  rw [← Equiv.sum_comp (splitBitsEquiv t₁ r).symm, Fintype.sum_prod_type]
  have hterm : ∀ (b₁ : Fin t₁ → Bool) (b₂ : Fin r → Bool),
      let b := (splitBitsEquiv t₁ r).symm (b₁, b₂)
      (if rwPos hd s₀ a b t₁ = u₁ ∧ rwPos hd s₀ a b (t₁ + r) = y then rwProb β N b else 0) =
      (if rwPos hd s₀ a b₁ t₁ = u₁ then rwProb β N b₁ else 0) *
      (if rwPos hd (cycLayer s₀ t₁) u₁ b₂ r = y then rwProb β N b₂ else 0) := by
    intro b₁ b₂ b
    have hsp := rwPos_split hd s₀ a b
    have h1 : rwPos hd s₀ a b t₁ = rwPos hd s₀ a b₁ t₁ := by simpa [b] using hsp.1
    have h2 : rwPos hd s₀ a b (t₁ + r) = rwPos hd (cycLayer s₀ t₁) (rwPos hd s₀ a b₁ t₁) b₂ r := by
      simpa [b] using hsp.2 r le_rfl
    have hpr : rwProb β N b = rwProb β N b₁ * rwProb β N b₂ := by simpa [b] using rwProb_split (β := β) (N := N) b
    rw [h1, h2, hpr]
    by_cases hA : rwPos hd s₀ a b₁ t₁ = u₁
    · subst hA; by_cases hB : rwPos hd (cycLayer s₀ t₁) (rwPos hd s₀ a b₁ t₁) b₂ r = y <;> simp [hB]
    · simp [hA]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_rwProb_eq_rwSegMat hL hd hN, sum_rwProb_eq_rwSegMat hL hd hN]

/-- Markov 3-segment split with forced jump `b ⟨t₁, _⟩ = true` at `t₁ < t₂ ≤ m`. -/
private lemma sum_rwProb_split3_jump1 {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) {m t₁ t₂ : ℕ} (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ m)
    (a u₁ u₂ y : Tor d L) :
    ∑ b : Fin m → Bool,
        (if rwPos hd s₀ a b t₁ = u₁ ∧ b ⟨t₁, by omega⟩ = true ∧
            rwPos hd s₀ a b t₂ = u₂ ∧ rwPos hd s₀ a b m = y then rwProb β N b else 0) =
      rwSegMat (L := L) hd β s₀ t₁ u₁ a * pEdge β N *
      rwSegMat (L := L) hd β (cycLayer s₀ (t₁ + 1)) (t₂ - t₁ - 1) u₂ (mate (layerM hd (cycLayer s₀ t₁)) u₁) *
      rwSegMat (L := L) hd β (cycLayer s₀ t₂) (m - t₂) y u₂ := by
  set r₃ := m - t₂
  have hm : m = t₂ + r₃ := by omega
  clear_value r₃
  revert ht₂; subst hm; intro _
  rw [← Equiv.sum_comp (splitBitsEquiv t₂ r₃).symm, Fintype.sum_prod_type]
  have houter : ∀ (b₁₂ : Fin t₂ → Bool) (b₃ : Fin r₃ → Bool),
      let b := (splitBitsEquiv t₂ r₃).symm (b₁₂, b₃)
      (if rwPos hd s₀ a b t₁ = u₁ ∧ b ⟨t₁, by omega⟩ = true ∧
          rwPos hd s₀ a b t₂ = u₂ ∧ rwPos hd s₀ a b (t₂ + r₃) = y then rwProb β N b else 0) =
      (if rwPos hd s₀ a b₁₂ t₁ = u₁ ∧ b₁₂ ⟨t₁, ht₁₂⟩ = true ∧ rwPos hd s₀ a b₁₂ t₂ = u₂ then rwProb β N b₁₂ else 0) *
      (if rwPos hd (cycLayer s₀ t₂) u₂ b₃ r₃ = y then rwProb β N b₃ else 0) := by
    intro b₁₂ b₃ b
    have hsp := rwPos_split hd s₀ a b
    have hp_t₁ : rwPos hd s₀ a b t₁ = rwPos hd s₀ a b₁₂ t₁ :=
      rwPos_congr_prefix hd s₀ a b b₁₂ t₁ (by omega) (by omega) (fun i => by simp [b, splitBitsEquiv, show i.val < t₂ by omega])
    have hb_t₁ : b ⟨t₁, by omega⟩ = b₁₂ ⟨t₁, ht₁₂⟩ := by simp [b, splitBitsEquiv, ht₁₂]
    have hp_t₂ : rwPos hd s₀ a b t₂ = rwPos hd s₀ a b₁₂ t₂ := by simpa [b] using hsp.1
    have hp_m : rwPos hd s₀ a b (t₂ + r₃) = rwPos hd (cycLayer s₀ t₂) (rwPos hd s₀ a b₁₂ t₂) b₃ r₃ := by
      simpa [b] using hsp.2 r₃ le_rfl
    have hpr : rwProb β N b = rwProb β N b₁₂ * rwProb β N b₃ := by simpa [b] using rwProb_split (β := β) (N := N) b
    rw [hp_t₁, hb_t₁, hp_t₂, hp_m, hpr]
    by_cases hA : rwPos hd s₀ a b₁₂ t₁ = u₁ ∧ b₁₂ ⟨t₁, ht₁₂⟩ = true ∧ rwPos hd s₀ a b₁₂ t₂ = u₂
    · rcases hA with ⟨hA1, hA2, hA3⟩; rw [hA3]
      by_cases hB : rwPos hd (cycLayer s₀ t₂) u₂ b₃ r₃ = y <;> simp [hA1, hA2, hB]
    · simp only [hA, ite_false, zero_mul]
      split_ifs with hC
      · exact absurd ⟨hC.1, hC.2.1, hC.2.2.1⟩ hA
      · rfl
  simp_rw [houter, ← Finset.mul_sum, ← Finset.sum_mul, sum_rwProb_eq_rwSegMat hL hd hN]
  clear houter
  congr 1
  set r₂ := t₂ - t₁ - 1
  have ht₂_eq : t₂ = (t₁ + 1) + r₂ := by omega
  clear_value r₂
  revert ht₁₂; subst ht₂_eq; intro _
  rw [← Equiv.sum_comp (splitBitsEquiv (t₁ + 1) r₂).symm, Fintype.sum_prod_type]
  have hmid : ∀ (b₁ : Fin (t₁ + 1) → Bool) (b₂ : Fin r₂ → Bool),
      let b := (splitBitsEquiv (t₁ + 1) r₂).symm (b₁, b₂)
      (if rwPos hd s₀ a b t₁ = u₁ ∧ b ⟨t₁, by omega⟩ = true ∧ rwPos hd s₀ a b ((t₁ + 1) + r₂) = u₂ then rwProb β N b else 0) =
      (if rwPos hd s₀ a b₁ t₁ = u₁ ∧ b₁ ⟨t₁, by omega⟩ = true then rwProb β N b₁ else 0) *
      (if rwPos hd (cycLayer s₀ (t₁ + 1)) (mate (layerM hd (cycLayer s₀ t₁)) u₁) b₂ r₂ = u₂ then rwProb β N b₂ else 0) := by
    intro b₁ b₂ b
    have hsp := rwPos_split hd s₀ a b
    have hp_t₁ : rwPos hd s₀ a b t₁ = rwPos hd s₀ a b₁ t₁ :=
      rwPos_congr_prefix hd s₀ a b b₁ t₁ (by omega) (by omega) (fun i => by simp [b, splitBitsEquiv])
    have hb_t₁ : b ⟨t₁, by omega⟩ = b₁ ⟨t₁, by omega⟩ := by simp [b, splitBitsEquiv]
    have hp_end : rwPos hd s₀ a b ((t₁ + 1) + r₂) =
        rwPos hd (cycLayer s₀ (t₁ + 1)) (rwPos hd s₀ a b₁ (t₁ + 1)) b₂ r₂ := by
      simpa [b] using hsp.2 r₂ le_rfl
    have hpr : rwProb β N b = rwProb β N b₁ * rwProb β N b₂ := by simpa [b] using rwProb_split (β := β) (N := N) b
    rw [hp_t₁, hb_t₁, hp_end, hpr]
    by_cases hA : rwPos hd s₀ a b₁ t₁ = u₁ ∧ b₁ ⟨t₁, by omega⟩ = true
    · have hstep1 : rwPos hd s₀ a b₁ (t₁ + 1) = mate (layerM hd (cycLayer s₀ t₁)) u₁ := by
        simp [rwPos, hA.1, hA.2]
      rw [hstep1]
      by_cases hB : rwPos hd (cycLayer s₀ (t₁ + 1)) (mate (layerM hd (cycLayer s₀ t₁)) u₁) b₂ r₂ = u₂ <;>
        simp [hA.1, hA.2, hB]
    · simp only [hA, ite_false, zero_mul]
      split_ifs with hC
      · exact absurd ⟨hC.1, hC.2.1⟩ hA
      · rfl
  simp_rw [hmid, ← Finset.mul_sum, ← Finset.sum_mul, sum_rwProb_eq_rwSegMat hL hd hN]
  congr 1
  rw [← Equiv.sum_comp (splitBitsEquiv t₁ 1).symm, Fintype.sum_prod_type]
  have hlast : ∀ (b₀ : Fin t₁ → Bool) (bbit : Fin 1 → Bool),
      let b := (splitBitsEquiv t₁ 1).symm (b₀, bbit)
      (if rwPos hd s₀ a b t₁ = u₁ ∧ b ⟨t₁, by omega⟩ = true then rwProb β N b else 0) =
      (if rwPos hd s₀ a b₀ t₁ = u₁ then rwProb β N b₀ else 0) *
      (if bbit 0 = true then pEdge β N else 0) := by
    intro b₀ bbit b
    have hsp := rwPos_split hd s₀ a b
    have h1 : rwPos hd s₀ a b t₁ = rwPos hd s₀ a b₀ t₁ := by simpa [b] using hsp.1
    have h2 : b ⟨t₁, by omega⟩ = bbit 0 := by simp [b, splitBitsEquiv]
    have hpr : rwProb β N b = rwProb β N b₀ * (if bbit 0 then pEdge β N else 1 - pEdge β N) := by
      rw [rwProb_split]; simp only [b, Equiv.apply_symm_apply]; simp [rwProb]
    rw [h1, h2, hpr]
    cases hb : bbit 0 <;> by_cases hp : rwPos hd s₀ a b₀ t₁ = u₁ <;> simp [hp]
  simp_rw [hlast, ← Finset.mul_sum, ← Finset.sum_mul, sum_rwProb_eq_rwSegMat hL hd hN]
  congr 1
  let e1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [← Equiv.sum_comp e1.symm, Fintype.sum_bool]; simp [e1]

/-- Markov 3-segment split with forced jump `b ⟨t₂, _⟩ = true` at `t₁ < t₂ < m`. -/
private lemma sum_rwProb_split3_jump2 {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) {m t₁ t₂ : ℕ} (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < m)
    (a u₁ u₂ y : Tor d L) :
    ∑ b : Fin m → Bool,
        (if rwPos hd s₀ a b t₁ = u₁ ∧ rwPos hd s₀ a b t₂ = u₂ ∧
            b ⟨t₂, ht₂⟩ = true ∧ rwPos hd s₀ a b m = y then rwProb β N b else 0) =
      rwSegMat (L := L) hd β s₀ t₁ u₁ a *
      rwSegMat (L := L) hd β (cycLayer s₀ t₁) (t₂ - t₁) u₂ u₁ *
      pEdge β N *
      rwSegMat (L := L) hd β (cycLayer s₀ (t₂ + 1)) (m - t₂ - 1) y (mate (layerM hd (cycLayer s₀ t₂)) u₂) := by
  set r₃ := m - t₂ - 1
  have hm : m = (t₂ + 1) + r₃ := by omega
  clear_value r₃
  revert ht₂; subst hm; intro _
  rw [← Equiv.sum_comp (splitBitsEquiv (t₂ + 1) r₃).symm, Fintype.sum_prod_type]
  have houter : ∀ (b₁₂ : Fin (t₂ + 1) → Bool) (b₃ : Fin r₃ → Bool),
      let b := (splitBitsEquiv (t₂ + 1) r₃).symm (b₁₂, b₃)
      (if rwPos hd s₀ a b t₁ = u₁ ∧ rwPos hd s₀ a b t₂ = u₂ ∧
          b ⟨t₂, by omega⟩ = true ∧ rwPos hd s₀ a b ((t₂ + 1) + r₃) = y then rwProb β N b else 0) =
      (if rwPos hd s₀ a b₁₂ t₁ = u₁ ∧ rwPos hd s₀ a b₁₂ t₂ = u₂ ∧ b₁₂ ⟨t₂, by omega⟩ = true then rwProb β N b₁₂ else 0) *
      (if rwPos hd (cycLayer s₀ (t₂ + 1)) (mate (layerM hd (cycLayer s₀ t₂)) u₂) b₃ r₃ = y then rwProb β N b₃ else 0) := by
    intro b₁₂ b₃ b
    have hsp := rwPos_split hd s₀ a b
    have hp_t₁ : rwPos hd s₀ a b t₁ = rwPos hd s₀ a b₁₂ t₁ :=
      rwPos_congr_prefix hd s₀ a b b₁₂ t₁ (by omega) (by omega) (fun i => by have := i.isLt; simp [b, splitBitsEquiv, show i.val ≤ t₂ by omega])
    have hp_t₂ : rwPos hd s₀ a b t₂ = rwPos hd s₀ a b₁₂ t₂ :=
      rwPos_congr_prefix hd s₀ a b b₁₂ t₂ (by omega) (by omega) (fun i => by have := i.isLt; simp [b, splitBitsEquiv, show i.val ≤ t₂ by omega])
    have hb_t₂ : b ⟨t₂, by omega⟩ = b₁₂ ⟨t₂, by omega⟩ := by simp [b, splitBitsEquiv]
    have hp_m : rwPos hd s₀ a b ((t₂ + 1) + r₃) =
        rwPos hd (cycLayer s₀ (t₂ + 1)) (rwPos hd s₀ a b₁₂ (t₂ + 1)) b₃ r₃ := by
      simpa [b] using hsp.2 r₃ le_rfl
    have hpr : rwProb β N b = rwProb β N b₁₂ * rwProb β N b₃ := by simpa [b] using rwProb_split (β := β) (N := N) b
    rw [hp_t₁, hp_t₂, hb_t₂, hp_m, hpr]
    by_cases hA : rwPos hd s₀ a b₁₂ t₁ = u₁ ∧ rwPos hd s₀ a b₁₂ t₂ = u₂ ∧ b₁₂ ⟨t₂, by omega⟩ = true
    · have hstep2 : rwPos hd s₀ a b₁₂ (t₂ + 1) = mate (layerM hd (cycLayer s₀ t₂)) u₂ := by
        simp [rwPos, hA.2.1, hA.2.2]
      rw [hstep2]
      by_cases hB : rwPos hd (cycLayer s₀ (t₂ + 1)) (mate (layerM hd (cycLayer s₀ t₂)) u₂) b₃ r₃ = y <;>
        simp [hA.1, hA.2.1, hA.2.2, hB]
    · simp only [hA, ite_false, zero_mul]
      split_ifs with hC
      · exact absurd ⟨hC.1, hC.2.1, hC.2.2.1⟩ hA
      · rfl
  simp_rw [houter, ← Finset.mul_sum, ← Finset.sum_mul, sum_rwProb_eq_rwSegMat hL hd hN]
  congr 1
  rw [← Equiv.sum_comp (splitBitsEquiv t₂ 1).symm, Fintype.sum_prod_type]
  have hbit : ∀ (b₀ : Fin t₂ → Bool) (bbit : Fin 1 → Bool),
      let b := (splitBitsEquiv t₂ 1).symm (b₀, bbit)
      (if rwPos hd s₀ a b t₁ = u₁ ∧ rwPos hd s₀ a b t₂ = u₂ ∧ b ⟨t₂, by omega⟩ = true then rwProb β N b else 0) =
      (if rwPos hd s₀ a b₀ t₁ = u₁ ∧ rwPos hd s₀ a b₀ t₂ = u₂ then rwProb β N b₀ else 0) *
      (if bbit 0 = true then pEdge β N else 0) := by
    intro b₀ bbit b
    have hsp := rwPos_split hd s₀ a b
    have h1 : rwPos hd s₀ a b t₁ = rwPos hd s₀ a b₀ t₁ :=
      rwPos_congr_prefix hd s₀ a b b₀ t₁ (by omega) (by omega) (fun i => by simp [b, splitBitsEquiv, show i.val < t₂ by omega])
    have h2 : rwPos hd s₀ a b t₂ = rwPos hd s₀ a b₀ t₂ := by simpa [b] using hsp.1
    have h3 : b ⟨t₂, by omega⟩ = bbit 0 := by simp [b, splitBitsEquiv]
    have hpr : rwProb β N b = rwProb β N b₀ * (if bbit 0 then pEdge β N else 1 - pEdge β N) := by
      rw [rwProb_split]; simp only [b, Equiv.apply_symm_apply]; simp [rwProb]
    rw [h1, h2, h3, hpr]
    cases hb : bbit 0 <;> by_cases hp : rwPos hd s₀ a b₀ t₁ = u₁ ∧ rwPos hd s₀ a b₀ t₂ = u₂ <;> simp [hp]
  simp_rw [hbit, ← Finset.mul_sum, ← Finset.sum_mul, sum_rwProb_split2 hL hd hN β s₀ (by omega : t₁ ≤ t₂)]
  congr 1
  let e1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [← Equiv.sum_comp e1.symm, Fintype.sum_bool]; simp [e1]

/-- Exact probability of a product cylinder `{ω | ∀ i ∈ Q, ω i = val i}` under `cfgMass β q`. -/
private lemma cfgProb_cylinder {d L N : ℕ} [NeZero L] {hd : 0 < d}
    (β q : ℝ) (Q : Finset (SwIdx d L N hd)) (val : SwIdx d L N hd → Bool) :
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ∀ i ∈ Q, ω i = val i) =
      ∏ i ∈ Q, if val i then swProb β q i else 1 - swProb β q i := by
  let Q_compl : Finset (SwIdx d L N hd) := Finset.univ \ Q
  let _ : DecidableEq ↥Q := Classical.decEq _
  let _ : DecidableEq ↥Q_compl := Classical.decEq _
  have hdisj : Disjoint Q Q_compl := Finset.disjoint_sdiff
  have hunion : Q ∪ Q_compl = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Q)
  let eSplit : SwCfg d L N hd ≃ ((i : Q) → Bool) × ((j : Q_compl) → Bool) :=
    { toFun := fun ω => (fun i => ω i.1, fun j => ω j.1)
      invFun := fun p i => if h : i ∈ Q then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
      left_inv := fun ω => by funext i; by_cases h : i ∈ Q <;> simp [h]
      right_inv := fun p => by
        ext i
        · simp [i.2]
        · have hn : i.1 ∉ Q := (Finset.mem_sdiff.mp i.2).2
          simp [hn] }
  unfold cfgProb
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
  let valQ : (i : Q) → Bool := fun i => val i.1
  have honly : ∀ (p₁ : (i : Q) → Bool) (p₂ : (j : Q_compl) → Bool),
      (if ∀ i ∈ Q, eSplit.symm (p₁, p₂) i = val i then cfgMass β q (eSplit.symm (p₁, p₂)) else 0) =
      (if p₁ = valQ then
        (∏ i ∈ Q, if val i then swProb β q i else 1 - swProb β q i) *
        (∏ j : Q_compl, if p₂ j then swProb β q j.1 else 1 - swProb β q j.1)
       else 0) := by
    intro p₁ p₂
    have hiff : (∀ i ∈ Q, eSplit.symm (p₁, p₂) i = val i) ↔ p₁ = valQ := by
      constructor
      · intro h; funext i; simpa [eSplit, i.2, valQ] using h i.1 i.2
      · intro h i hi; subst h; simp [eSplit, hi, valQ]
    rw [if_congr hiff rfl rfl]
    by_cases hp : p₁ = valQ
    · subst hp; simp only [ite_true]
      unfold cfgMass
      rw [← hunion, Finset.prod_union hdisj]
      congr 1
      · apply Finset.prod_congr rfl; intro i hi; simp [eSplit, hi, valQ]
      · rw [← Finset.prod_coe_sort Q_compl]
        apply Finset.prod_congr rfl; intro j _
        have hn : j.1 ∉ Q := (Finset.mem_sdiff.mp j.2).2
        simp [eSplit, hn]
    · simp [hp]
  trans ∑ p₁ : (i : Q) → Bool, ∑ p₂ : (j : Q_compl) → Bool,
      (if p₁ = valQ then
        (∏ i ∈ Q, if val i then swProb β q i else 1 - swProb β q i) *
        (∏ j : Q_compl, if p₂ j then swProb β q j.1 else 1 - swProb β q j.1)
       else 0)
  · exact Finset.sum_congr rfl (fun p₁ _ => Finset.sum_congr rfl (fun p₂ _ => by convert honly p₁ p₂))
  rw [Fintype.sum_eq_single valQ (fun p₁ hp₁ => by simp [hp₁])]
  simp only [ite_true, ← Finset.mul_sum]
  have hsum1 : ∑ p₂ : (j : Q_compl) → Bool, ∏ j : Q_compl, (if p₂ j then swProb β q j.1 else 1 - swProb β q j.1) = 1 := by
    rw [← Fintype.prod_sum (fun (j : Q_compl) (b : Bool) => if b then swProb β q j.1 else 1 - swProb β q j.1)]
    apply Finset.prod_eq_one; intro j _
    rw [Fintype.sum_bool]; simp
  rw [hsum1, mul_one]

/-- Two vertices query the same edge switch iff they share the layer and are equal or mates. -/
private lemma edgeSwOf_eq_iff {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (s₁ s₂ : Fin (numLayers d N)) (x₁ x₂ : Tor d L) :
    edgeSwOf hL hd s₁ x₁ = edgeSwOf hL hd s₂ x₂ ↔
      s₁ = s₂ ∧ (x₂ = x₁ ∨ x₂ = mate (layerM hd s₁) x₁) := by
  constructor
  · intro heq
    have hs₁ : (edgeSwOf hL hd s₁ x₁).1.1 = s₁ := by unfold edgeSwOf; split_ifs <;> rfl
    have hs₂ : (edgeSwOf hL hd s₂ x₂).1.1 = s₂ := by unfold edgeSwOf; split_ifs <;> rfl
    have hs : s₁ = s₂ := by rw [← hs₁, ← hs₂, heq]
    subst hs; refine ⟨rfl, ?_⟩
    have hv := congrArg (fun e : EdgeSw d L N hd => e.1.2) heq
    unfold edgeSwOf at hv
    cases h1 : isAnchor (layerM hd s₁) x₁ <;> cases h2 : isAnchor (layerM hd s₁) x₂
    · simp only [h1, h2, Bool.false_eq_true, dite_false] at hv; left
      have hstep := congrArg (fun z => stepT z (mdir (layerM hd s₁))) hv
      simp only [stepT_prevT] at hstep; exact hstep.symm
    · simp only [h1, h2, Bool.false_eq_true, dite_true, dite_false] at hv; right
      unfold mate; simp only [h1, Bool.false_eq_true, ite_false]; exact hv.symm
    · simp only [h1, h2, Bool.false_eq_true, dite_true, dite_false] at hv; right
      unfold mate; simp only [h1, ite_true]
      rw [hv, stepT_prevT]
    · simp only [h1, h2, dite_true] at hv; left; exact hv.symm
  · rintro ⟨rfl, rfl | rfl⟩
    · rfl
    · exact (edgeSwOf_mate hL hd s₁ x₁).symm

/-! ## Section 2: Zero-Blocks Short-Return Lower Bound (`single_path_short_hit_lower`) -/

/-- Edge switch queried at step `t` of the unfolded walk from `(s₀, a)`. -/
private def qSw {d L N m : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (s₀ : Fin (numLayers d N)) (a : Tor d L) (b : Fin m → Bool) (t : Fin m) : EdgeSw d L N hd :=
  edgeSwOf hL hd (cycLayer s₀ t.val) (rwPos hd s₀ a b t.val)

/-- Good unfolded trajectory: hits `y ∈ T₀` at period `j`, avoids `T₀` at interior seams `1..j-1`,
and never jumps on a repeated edge switch. -/
private def GoodTraj {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (a : Tor d L)
    (j : ℕ) (y : Tor d L) (b : Fin (j * numLayers d N) → Bool) : Prop :=
  rwPos hd s₀ a b (j * numLayers d N) = y ∧
  (∀ k : ℕ, 0 < k → k < j → rwPos hd s₀ a b (k * numLayers d N) ∉ T₀) ∧
  (∀ t₁ t₂ : Fin (j * numLayers d N), t₁ ≠ t₂ →
    qSw hL hd s₀ a b t₁ = qSw hL hd s₀ a b t₂ → b t₁ = false ∧ b t₂ = false)

/-- Cylinder event realizing trajectory `b` with no soft-pin kills at seams `1..j`. -/
private def Cyl {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (s₀ : Fin (numLayers d N)) (a : Tor d L) (j : ℕ)
    (b : Fin (j * numLayers d N) → Bool) (ω : SwCfg d L N hd) : Prop :=
  (∀ t : Fin (j * numLayers d N), ω (Sum.inl (qSw hL hd s₀ a b t)) = b t) ∧
  (∀ k : Fin j, ω (Sum.inr (rwPos hd s₀ a b ((k.val + 1) * numLayers d N))) = false)

/-- Cylinder probability lower bound: `cfgProb (Cyl j b) ≥ (1 - n₀ * q) * rwProb β N b`. -/
private lemma cfgProb_cyl_ge {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (a : Tor d L)
    {n₀ j : ℕ} (hjn : j ≤ n₀) (y : Tor d L) (b : Fin (j * numLayers d N) → Bool)
    (hgood : GoodTraj hL hd s₀ T₀ a j y b) :
    (1 - (n₀ : ℝ) * q) * rwProb β N b ≤ cfgProb (L := L) (N := N) (hd := hd) β q (Cyl hL hd s₀ a j b) := by
  let S := numLayers d N
  let Q_e : Finset (SwIdx d L N hd) := Finset.univ.image (fun t : Fin (j * S) => (Sum.inl (qSw hL hd s₀ a b t) : SwIdx d L N hd))
  let Q_s : Finset (SwIdx d L N hd) := Finset.univ.image (fun k : Fin j => (Sum.inr (rwPos hd s₀ a b ((k.val + 1) * S)) : SwIdx d L N hd))
  let Q : Finset (SwIdx d L N hd) := Q_e ∪ Q_s
  let val : SwIdx d L N hd → Bool := fun i =>
    match i with
    | Sum.inl e => decide (∃ t : Fin (j * S), qSw hL hd s₀ a b t = e ∧ b t = true)
    | Sum.inr _ => false
  have hval_eq : ∀ t : Fin (j * S), val (Sum.inl (qSw hL hd s₀ a b t)) = b t := by
    intro t; simp only [val]
    cases hb : b t
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro t' ht' hbt'
      by_cases heq : t' = t
      · subst heq; rw [hb] at hbt'; exact Bool.false_ne_true hbt'
      · have := (hgood.2.2 t' t heq ht').1; rw [this] at hbt'; exact Bool.false_ne_true hbt'
    · simp only [decide_eq_true_eq]; exact ⟨t, rfl, hb⟩
  have hcyl_eq : ∀ ω, Cyl hL hd s₀ a j b ω ↔ ∀ i ∈ Q, ω i = val i := by
    intro ω; constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Finset.mem_union.mp hi with he | hs
      · rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩; rw [hval_eq t]; exact h1 t
      · rcases Finset.mem_image.mp hs with ⟨k, _, rfl⟩; exact h2 k
    · intro hall
      refine ⟨fun t => ?_, fun k => ?_⟩
      · have := hall _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩))
        rwa [hval_eq t] at this
      · exact hall _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
  have hprob_eq : cfgProb (L := L) (N := N) (hd := hd) β q (Cyl hL hd s₀ a j b) =
      ∏ i ∈ Q, if val i then swProb β q i else 1 - swProb β q i := by
    rw [← cfgProb_cylinder β q Q val]
    unfold cfgProb; apply Finset.sum_congr rfl; intro ω _
    by_cases h : Cyl hL hd s₀ a j b ω
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ((hcyl_eq ω).mp h))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (mt (hcyl_eq ω).mpr h))]
  rw [hprob_eq]
  have hdisj : Disjoint Q_e Q_s := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rcases Finset.mem_image.mp hi1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hi2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [Finset.prod_union hdisj]
  -- Bound `Q_s` product by `≥ 1 - n₀ * q`:
  have hQs_prod : 1 - (n₀ : ℝ) * q ≤ ∏ i ∈ Q_s, (if val i then swProb β q i else 1 - swProb β q i) := by
    have hval_s : ∏ i ∈ Q_s, (if val i then swProb β q i else 1 - swProb β q i) = (1 - q) ^ Q_s.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl; intro i hi
      rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
      simp [val, swProb]
    rw [hval_s]
    have hcard_le : Q_s.card ≤ n₀ :=
      (Finset.card_image_le).trans (by simp [hjn])
    have hbern : ∀ k : ℕ, 1 - (k : ℝ) * q ≤ (1 - q) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        push_cast; rw [pow_succ]
        have h1q0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
        have h1 : (1 - (k : ℝ) * q) * (1 - q) ≤ (1 - q) ^ k * (1 - q) :=
          mul_le_mul_of_nonneg_right ih h1q0
        have hkq : 0 ≤ (k : ℝ) * q * q := by positivity
        nlinarith only [h1, hkq]
    have hcardR : (Q_s.card : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hcard_le
    linarith only [hbern Q_s.card, mul_le_mul_of_nonneg_right hcardR hq0]
  -- Bound `Q_e` product by `≥ rwProb β N b`:
  have hQe_prod : rwProb β N b ≤ ∏ i ∈ Q_e, (if val i then swProb β q i else 1 - swProb β q i) := by
    unfold rwProb
    rw [← Finset.prod_fiberwise_of_maps_to
      (g := fun t : Fin (j * S) => (Sum.inl (qSw hL hd s₀ a b t) : SwIdx d L N hd))
      (fun t _ => Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)]
    have hprod_le : ∀ (s : Finset (SwIdx d L N hd)) (f g : SwIdx d L N hd → ℝ),
        (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
      intro s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        exact mul_le_mul (hfg x (Finset.mem_insert_self x s))
          (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
          ((hf x (Finset.mem_insert_self x s)).trans (hfg x (Finset.mem_insert_self x s)))
    apply hprod_le Q_e
    · intro i _
      apply Finset.prod_nonneg; intro t _
      have hp0 := (pEdge_pos hβ hN).le
      have hp1 := sub_nonneg.mpr (pEdge_lt_one (β := β) (N := N)).le
      cases b t <;> simp [hp0, hp1]
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨t₀, _, rfl⟩
      set fib := Finset.univ.filter (fun t : Fin (j * S) => (Sum.inl (qSw hL hd s₀ a b t) : SwIdx d L N hd) = Sum.inl (qSw hL hd s₀ a b t₀))
      have ht₀_mem : t₀ ∈ fib := Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, rfl⟩
      rw [hval_eq t₀]
      cases hb₀ : b t₀
      · simp only [Bool.false_eq_true, ite_false, swProb]
        have hall_f : ∀ t ∈ fib, b t = false := by
          intro t ht
          have heq : qSw hL hd s₀ a b t = qSw hL hd s₀ a b t₀ := by
            have := (Finset.mem_filter.mp ht).2; injection this
          by_cases htt : t = t₀
          · rw [htt]; exact hb₀
          · exact (hgood.2.2 t t₀ htt heq).1
        have hfib_eq : ∏ t ∈ fib, (if b t then pEdge β N else 1 - pEdge β N) = (1 - pEdge β N) ^ fib.card := by
          rw [← Finset.prod_const]
          apply Finset.prod_congr rfl; intro t ht; simp [hall_f t ht]
        rw [hfib_eq]
        have hpos : 1 ≤ fib.card := Finset.card_pos.mpr ⟨t₀, ht₀_mem⟩
        have h0 : 0 ≤ 1 - pEdge β N := sub_nonneg.mpr pEdge_lt_one.le
        have h1 : 1 - pEdge β N ≤ 1 := by linarith only [(pEdge_pos hβ hN).le]
        simpa [pow_one] using pow_le_pow_of_le_one h0 h1 hpos
      · simp only [ite_true, swProb]
        have hfib_sing : fib = {t₀} := by
          ext t; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; have heq : qSw hL hd s₀ a b t = qSw hL hd s₀ a b t₀ := by injection h
            by_contra hne
            have := (hgood.2.2 t t₀ hne heq).2; rw [hb₀] at this; exact Bool.noConfusion this
          · rintro rfl; rfl
        rw [hfib_sing, Finset.prod_singleton, hb₀]; simp
  have hQe_nn : 0 ≤ ∏ i ∈ Q_e, (if val i then swProb β q i else 1 - swProb β q i) :=
    (rwProb_nonneg hβ hN b).trans hQe_prod
  by_cases hpos : 0 ≤ 1 - (n₀ : ℝ) * q
  · rw [mul_comm]
    exact mul_le_mul hQe_prod hQs_prod hpos hQe_nn
  · push Not at hpos
    have hLHS : (1 - (n₀ : ℝ) * q) * rwProb β N b ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hpos.le (rwProb_nonneg hβ hN b)
    have hQs_nn : 0 ≤ ∏ i ∈ Q_s, (if val i then swProb β q i else 1 - swProb β q i) := by
      apply Finset.prod_nonneg; intro i hi
      rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
      simp [val, swProb, sub_nonneg.mpr hq1]
    exact hLHS.trans (mul_nonneg hQe_nn hQs_nn)

/-- On `Cyl j b` (with `GoodTraj j y b`, `1 ≤ j`, `y ∈ T₀`), the network path from `(s₀, a)`
hits `testPins s₀ T₀` at exact step `j * (S + 1)` at vertex `Sum.inl (s₀, y)`. -/
private lemma cyl_imp_hit {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (T₀ : Finset (Tor d L)) {a y : Tor d L} (ha : a ∈ T₀) (hy : y ∈ T₀)
    {j : ℕ} (hj1 : 1 ≤ j) (b : Fin (j * numLayers d N) → Bool)
    (hgood : GoodTraj hL hd ⟨0, numLayers_pos hd hN⟩ T₀ a j y b)
    {ω : SwCfg d L N hd} (hω : Cyl hL hd ⟨0, numLayers_pos hd hN⟩ a j b ω) :
    let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
    let P := softPins d L N ∪ testPins s₀ T₀
    hitStep hL hd hN P ω (Sum.inl (s₀, a)) = j * (numLayers d N + 1) ∧
    nextPinV hL hd hN P ω (Sum.inl (s₀, a)) = Sum.inl (s₀, y) := by
  intro s₀ P
  let S := numLayers d N
  have hS_pos : 0 < S := numLayers_pos hd hN
  -- First show `segPerm 0 r (rwPos (k*S)) = rwPos (k*S + r)` for `k < j`, `r ≤ S`:
  have hseg_eq : ∀ (k : ℕ) (hk : k < j) (r : ℕ) (hr : r ≤ S),
      segPerm hL hd ω 0 r (by omega) (rwPos hd s₀ a b (k * S)) = rwPos hd s₀ a b (k * S + r) := by
    intro k hk r
    induction r with
    | zero => intro _; simp [segPerm]
    | succ r ih =>
      intro hr
      have hseg_s : segPerm hL hd ω 0 (r + 1) (by omega) (rwPos hd s₀ a b (k * S)) =
          layerPerm hL hd ω ⟨r, by omega⟩ (segPerm hL hd ω 0 r (by omega) (rwPos hd s₀ a b (k * S))) := by
        simp [segPerm]
      rw [hseg_s, ih (by omega)]
      have ht_lt : k * S + r < j * S := by
        have h1 : (k + 1) * S ≤ j * S := Nat.mul_le_mul_right S (by omega)
        nlinarith only [h1, hr]
      have hcyc : cycLayer s₀ (k * S + r) = ⟨r, by omega⟩ := by
        apply Fin.ext; dsimp only [cycLayer, s₀]
        rw [Nat.zero_add, show k * S + r = r + k * S by ring, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega : r < S)]
      have hbit := hω.1 ⟨k * S + r, ht_lt⟩
      dsimp only [qSw] at hbit; rw [hcyc] at hbit
      rw [show k * S + (r + 1) = (k * S + r) + 1 by omega]
      conv_rhs => rw [rwPos, dite_eq_left_of_eq_true (eq_true ht_lt)]
      rw [hcyc]
      unfold layerPerm; dsimp only [Equiv.coe_fn_mk]; rw [hbit]
  -- Next show by induction on `k ≤ j` that `netPerm^[k*(S+1)] (s₀, a) = (s₀, rwPos (k*S))`:
  have hiter_k : ∀ k : ℕ, k ≤ j →
      ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[k * (S + 1)]) (Sum.inl (s₀, a)) =
        Sum.inl (s₀, rwPos hd s₀ a b (k * S)) := by
    intro k; induction k with
    | zero => intro _; simp [rwPos]
    | succ k ih =>
      intro hk
      rw [show (k + 1) * (S + 1) = (S + 1) + k * (S + 1) by ring, Function.iterate_add_apply,
        ih (by omega), show S + 1 = 1 + S by ring, Function.iterate_add_apply,
        Function.iterate_one]
      have hto : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[S])
          (Sum.inl (s₀, rwPos hd s₀ a b (k * S))) =
          Sum.inr (torusPerm hL hd ω (rwPos hd s₀ a b (k * S)), false) :=
        netPerm_period_from_zero hL hd hN ω _
      rw [hto, netPerm_from_seam_false]
      have htor : torusPerm hL hd ω (rwPos hd s₀ a b (k * S)) = rwPos hd s₀ a b ((k + 1) * S) := by
        have h := hseg_eq k (by omega) S le_rfl
        simpa [torusPerm, show k * S + S = (k + 1) * S by ring] using h
      rw [htor, hω.2 ⟨k, by omega⟩]; simp [s₀]
  -- Check intermediate steps `0 < m < j * (S + 1)` are NOT in `P`:
  have hno_early : ∀ m : ℕ, 0 < m → m < j * (S + 1) →
      ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[m]) (Sum.inl (s₀, a)) ∉ P := by
    intro m hm0 hmlt
    set k := m / (S + 1)
    set r := m % (S + 1)
    have hm_eq : m = r + k * (S + 1) := by
      have := Nat.div_add_mod m (S + 1); dsimp only [k, r]; linarith
    have hr_lt : r < S + 1 := Nat.mod_lt m (by omega)
    have hk_lt : k < j := Nat.div_lt_of_lt_mul (by nlinarith only [hmlt])
    rw [hm_eq, Function.iterate_add_apply, hiter_k k hk_lt.le]
    by_cases hrS : r < S
    · rw [netPerm_iterate_inl hL hd hN ω 0 r (by omega)]
      simp only [zero_add, P, Finset.mem_union, softPins, testPins, Finset.mem_image,
        Finset.mem_univ, true_and, not_or, not_exists]
      refine ⟨fun x h => Sum.inr_ne_inl h, fun z ⟨hzT, h⟩ => ?_⟩
      injection h with h'; have h1 := (Prod.mk.inj h').1; have h2 := (Prod.mk.inj h').2
      have hr0 : r = 0 := (congrArg Fin.val h1).symm
      have hk_pos : 0 < k := by
        by_contra hk0; have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hk0', hr0] at hm_eq; simp at hm_eq; omega
      have h2' : rwPos hd s₀ a b (k * S) = z := by
        have : segPerm hL hd ω 0 r (by omega) (rwPos hd s₀ a b (k * S)) = rwPos hd s₀ a b (k * S) := by
          generalize_proofs hp; revert hp; rw [hr0]; intro _; simp [segPerm]
        rw [this] at h2; exact h2.symm
      exact hgood.2.1 k hk_pos hk_lt (h2'.symm ▸ hzT)
    · have hr_eq : r = S := by omega
      rw [hr_eq, netPerm_period_from_zero hL hd hN ω]
      simp only [P, Finset.mem_union, softPins, testPins, Finset.mem_image,
        Finset.mem_univ, true_and, not_or, not_exists]
      refine ⟨fun x h => by injection h with h'; exact Bool.noConfusion (Prod.mk.inj h').2,
        fun z ⟨_, h⟩ => Sum.inl_ne_inr h⟩
  have hhit_j : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[j * (S + 1)]) (Sum.inl (s₀, a)) =
      Sum.inl (s₀, y) := by
    rw [hiter_k j le_rfl, hgood.1]
  have hyP : (Sum.inl (s₀, y) : VNet d L N) ∈ P :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
  have haP : (Sum.inl (s₀, a) : VNet d L N) ∈ P :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hspec := hitStep_spec hL hd hN P ω haP
  have hstep_eq : hitStep hL hd hN P ω (Sum.inl (s₀, a)) = j * (S + 1) := by
    apply le_antisymm
    · exact hspec.2.2.2 (j * (S + 1)) (by positivity) (hhit_j.symm ▸ hyP)
    · by_contra hlt; push Not at hlt
      exact hno_early _ hspec.1 hlt hspec.2.2.1
  refine ⟨hstep_eq, ?_⟩
  unfold nextPinV; rw [hstep_eq, hhit_j]

/-- Pairwise disjointness of `Cyl j b` across `(j, y, b)` with `GoodTraj j y b`. -/
private lemma cyl_disjoint {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (T₀ : Finset (Tor d L)) {a : Tor d L} (ha : a ∈ T₀)
    {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) {y₁ y₂ : Tor d L} (hy₁ : y₁ ∈ T₀) (hy₂ : y₂ ∈ T₀)
    {b₁ : Fin (j₁ * numLayers d N) → Bool} {b₂ : Fin (j₂ * numLayers d N) → Bool}
    (hg₁ : GoodTraj hL hd ⟨0, numLayers_pos hd hN⟩ T₀ a j₁ y₁ b₁)
    (hg₂ : GoodTraj hL hd ⟨0, numLayers_pos hd hN⟩ T₀ a j₂ y₂ b₂)
    {ω : SwCfg d L N hd}
    (hω₁ : Cyl hL hd ⟨0, numLayers_pos hd hN⟩ a j₁ b₁ ω)
    (hω₂ : Cyl hL hd ⟨0, numLayers_pos hd hN⟩ a j₂ b₂ ω) :
    j₁ = j₂ ∧ y₁ = y₂ ∧ HEq b₁ b₂ := by
  have h1 := cyl_imp_hit hL hd hN T₀ ha hy₁ hj₁ b₁ hg₁ hω₁
  have h2 := cyl_imp_hit hL hd hN T₀ ha hy₂ hj₂ b₂ hg₂ hω₂
  have hj : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (h1.1.symm.trans h2.1)
  have hy : y₁ = y₂ := by
    have h := h1.2.symm.trans h2.2
    injection h with h'; exact (Prod.mk.inj h').2
  subst hj; subst hy
  refine ⟨rfl, rfl, heq_of_eq ?_⟩
  have hpos_bit : ∀ t : ℕ, (ht : t < j₁ * numLayers d N) →
      rwPos hd ⟨0, numLayers_pos hd hN⟩ a b₁ t = rwPos hd ⟨0, numLayers_pos hd hN⟩ a b₂ t ∧
      b₁ ⟨t, ht⟩ = b₂ ⟨t, ht⟩ := by
    intro t; induction t with
    | zero =>
      intro ht; refine ⟨rfl, ?_⟩
      have hq : qSw hL hd ⟨0, numLayers_pos hd hN⟩ a b₁ ⟨0, ht⟩ =
          qSw hL hd ⟨0, numLayers_pos hd hN⟩ a b₂ ⟨0, ht⟩ := rfl
      rw [← hω₁.1 ⟨0, ht⟩, hq, hω₂.1 ⟨0, ht⟩]
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hp : rwPos hd ⟨0, numLayers_pos hd hN⟩ a b₁ (t + 1) =
          rwPos hd ⟨0, numLayers_pos hd hN⟩ a b₂ (t + 1) := by
        simp only [rwPos, show t < j₁ * numLayers d N by omega, dite_true, hprev.1, hprev.2]
      refine ⟨hp, ?_⟩
      have hq : qSw hL hd ⟨0, numLayers_pos hd hN⟩ a b₁ ⟨t + 1, ht⟩ =
          qSw hL hd ⟨0, numLayers_pos hd hN⟩ a b₂ ⟨t + 1, ht⟩ := by
        unfold qSw; rw [hp]
      rw [← hω₁.1 ⟨t + 1, ht⟩, hq, hω₂.1 ⟨t + 1, ht⟩]
  funext t; exact (hpos_bit t.val t.isLt).2

/-- Zero-blocks short-return lower bound:
`P(hit T₀ from a ∧ hitStep ≤ n₀ * (S + 1)) ≥ (1 - n₀ * q) * (∑_{j=1}^{n₀} ∑_{y∈T₀} (rw^j) y a - LossA - LossB)`. -/
theorem single_path_short_hit_lower {d L N : ℕ} [NeZero L] (hL : Even L) (hd3 : 3 ≤ d)
    (hN : 0 < N) (hN6 : 6 ∣ N) {β q M_pt M_third : ℝ}
    (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hMpt : 0 ≤ M_pt) (hM3 : 0 ≤ M_third)
    (T₀ : Finset (Tor d L)) {a : Tor d L} (ha : a ∈ T₀) (n₀ : ℕ) (hnq : (n₀ : ℝ) * q ≤ 1)
    (hRwPeriod : ∀ j ∈ Finset.Icc 1 n₀, ∀ u v : Tor d L,
      ((rwPeriodMat (L := L) (by omega : 0 < d) hN β) ^ j) u v ≤ M_pt)
    (hRwThird : ∀ (s : Fin (numLayers d N)) {k : ℕ}, 2 * d * (N / 3) ≤ k →
      ∀ u v : Tor d L, rwSegMat (L := L) (by omega : 0 < d) β s k u v ≤ M_third) :
    let hd : 0 < d := by omega
    let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
    let P := softPins d L N ∪ testPins s₀ T₀
    (1 - (n₀ : ℝ) * q) *
      ((∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ((rwPeriodMat (L := L) hd hN β) ^ j) y a) -
       (T₀.card : ℝ) ^ 2 * (n₀ : ℝ) ^ 2 * M_pt ^ 2 -
       8 * (d : ℝ) * (T₀.card : ℝ) * (n₀ : ℝ) ^ 3 * β * M_third ^ 2) ≤
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀ ∧
      hitStep hL hd hN P ω (Sum.inl (s₀, a)) ≤ n₀ * (numLayers d N + 1)) := by
  intro hd s₀ P
  let S := numLayers d N
  have hS_pos : 0 < S := numLayers_pos hd hN
  have hN_ge6 : 6 ≤ N := by obtain ⟨k6, hk6⟩ := hN6; omega
  -- Step 1: By pairwise disjointness of `Cyl j b` over `j ∈ Icc 1 n₀`, `y ∈ T₀`, `GoodTraj j y b`:
  have hstep1 : ∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ∑ b : Fin (j * S) → Bool,
      (if GoodTraj hL hd s₀ T₀ a j y b then (1 - (n₀ : ℝ) * q) * rwProb β N b else 0) ≤
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀ ∧
        hitStep hL hd hN P ω (Sum.inl (s₀, a)) ≤ n₀ * (S + 1)) := by
    have hcyl_le : ∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ∑ b : Fin (j * S) → Bool,
        (if GoodTraj hL hd s₀ T₀ a j y b then (1 - (n₀ : ℝ) * q) * rwProb β N b else 0) ≤
        ∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ∑ b : Fin (j * S) → Bool,
        (if GoodTraj hL hd s₀ T₀ a j y b then cfgProb (L := L) (N := N) (hd := hd) β q (Cyl hL hd s₀ a j b) else 0) := by
      apply Finset.sum_le_sum; intro j hj
      apply Finset.sum_le_sum; intro y _
      apply Finset.sum_le_sum; intro b _
      split_ifs with hg
      · exact cfgProb_cyl_ge hL hd hN hβ hq0 hq1 s₀ T₀ a (Finset.mem_Icc.mp hj).2 y b hg
      · exact le_rfl
    refine hcyl_le.trans ?_
    unfold cfgProb
    -- Swap sums over `(j, y, b)` and `ω` from inside out:
    have hswap' : (∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ∑ b : Fin (j * S) → Bool,
        if GoodTraj hL hd s₀ T₀ a j y b then ∑ ω : SwCfg d L N hd, if Cyl hL hd s₀ a j b ω then cfgMass β q ω else 0 else 0) =
        ∑ ω : SwCfg d L N hd, ∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ∑ b : Fin (j * S) → Bool,
          if GoodTraj hL hd s₀ T₀ a j y b ∧ Cyl hL hd s₀ a j b ω then cfgMass β q ω else 0 := by
      have hpush : ∀ (j : ℕ) (y : Tor d L) (b : Fin (j * S) → Bool),
          (if GoodTraj hL hd s₀ T₀ a j y b then
            ∑ ω : SwCfg d L N hd, if Cyl hL hd s₀ a j b ω then cfgMass β q ω else 0 else 0) =
          ∑ ω : SwCfg d L N hd, if GoodTraj hL hd s₀ T₀ a j y b ∧ Cyl hL hd s₀ a j b ω then cfgMass β q ω else 0 := by
        intro j y b; by_cases hg : GoodTraj hL hd s₀ T₀ a j y b <;> simp [hg]
      simp_rw [hpush]
      trans ∑ j ∈ Finset.Icc 1 n₀, ∑ ω : SwCfg d L N hd, ∑ y ∈ T₀, ∑ b : Fin (j * S) → Bool,
          if GoodTraj hL hd s₀ T₀ a j y b ∧ Cyl hL hd s₀ a j b ω then cfgMass β q ω else 0
      · apply Finset.sum_congr rfl; intro j _
        trans ∑ y ∈ T₀, ∑ ω : SwCfg d L N hd, ∑ b : Fin (j * S) → Bool,
            if GoodTraj hL hd s₀ T₀ a j y b ∧ Cyl hL hd s₀ a j b ω then cfgMass β q ω else 0
        · apply Finset.sum_congr rfl; intro y _; exact Finset.sum_comm
        · exact Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap']
    apply Finset.sum_le_sum; intro ω _
    by_cases hex : ∃ j ∈ Finset.Icc 1 n₀, ∃ y ∈ T₀, ∃ b : Fin (j * S) → Bool,
        GoodTraj hL hd s₀ T₀ a j y b ∧ Cyl hL hd s₀ a j b ω
    · obtain ⟨j₀, hj₀, y₀, hy₀, b₀, hg₀, hc₀⟩ := hex
      have hhit := cyl_imp_hit hL hd hN T₀ ha hy₀ (Finset.mem_Icc.mp hj₀).1 b₀ hg₀ hc₀
      have hcond : nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀ ∧
          hitStep hL hd hN P ω (Sum.inl (s₀, a)) ≤ n₀ * (S + 1) := by
        refine ⟨hhit.2 ▸ Finset.mem_image.mpr ⟨y₀, hy₀, rfl⟩, ?_⟩
        rw [hhit.1]; exact Nat.mul_le_mul_right (S + 1) (Finset.mem_Icc.mp hj₀).2
      simp only [hcond, and_self, ite_true]
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single y₀]
        · rw [Finset.sum_eq_single b₀]
          · simp [hg₀, hc₀]
          · intro b _ hb; split_ifs with h
            · exfalso
              have hdisj := cyl_disjoint hL hd hN T₀ ha (Finset.mem_Icc.mp hj₀).1 (Finset.mem_Icc.mp hj₀).1
                hy₀ hy₀ h.1 hg₀ h.2 hc₀
              exact hb (eq_of_heq hdisj.2.2)
            · rfl
          · intro h; exact absurd (Finset.mem_univ b₀) h
        · intro y hy hne; apply Finset.sum_eq_zero; intro b _
          split_ifs with h
          · exfalso
            have hdisj := cyl_disjoint hL hd hN T₀ ha (Finset.mem_Icc.mp hj₀).1 (Finset.mem_Icc.mp hj₀).1
              hy hy₀ h.1 hg₀ h.2 hc₀
            exact hne hdisj.2.1
          · rfl
        · intro h; exact absurd hy₀ h
      · intro j hj hne; apply Finset.sum_eq_zero; intro y hy; apply Finset.sum_eq_zero; intro b _
        split_ifs with h
        · exfalso
          have hdisj := cyl_disjoint hL hd hN T₀ ha (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj₀).1
            hy hy₀ h.1 hg₀ h.2 hc₀
          exact hne hdisj.1
        · rfl
      · intro h; exact absurd hj₀ h
    · push Not at hex
      have h0 : ∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ∑ b : Fin (j * S) → Bool,
          (if GoodTraj hL hd s₀ T₀ a j y b ∧ Cyl hL hd s₀ a j b ω then cfgMass β q ω else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j hj; apply Finset.sum_eq_zero; intro y hy
        apply Finset.sum_eq_zero; intro b _
        by_cases hg : GoodTraj hL hd s₀ T₀ a j y b
        · simp [hg, hex j hj y hy b hg]
        · simp [hg]
      rw [h0]; split_ifs
      · exact cfgMass_nonneg hβ hN hq0 hq1 ω
      · exact le_rfl
  -- Step 2: Lower bound `∑ (if GoodTraj then rwProb else 0)` by `Main - LossA - LossB`:
  have hfactor_out : (1 - (n₀ : ℝ) * q) *
      (∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ∑ b : Fin (j * S) → Bool,
        if GoodTraj hL hd s₀ T₀ a j y b then rwProb β N b else 0) =
      ∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ∑ b : Fin (j * S) → Bool,
        if GoodTraj hL hd s₀ T₀ a j y b then (1 - (n₀ : ℝ) * q) * rwProb β N b else 0 := by
    simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro b _
    split_ifs <;> ring
  have hq_ok : 0 ≤ 1 - (n₀ : ℝ) * q := sub_nonneg.mpr hnq
  refine (mul_le_mul_of_nonneg_left ?_ hq_ok).trans (hfactor_out.symm ▸ hstep1)
  -- For each `j ∈ Icc 1 n₀` and `y ∈ T₀`, split `rwPos (j*S) = y` into `GoodTraj`, `BadA` (internal hit), and `BadB` (jump collision):
  have hper_jy : ∀ j ∈ Finset.Icc 1 n₀, ∀ y ∈ T₀,
      ((rwPeriodMat (L := L) hd hN β) ^ j) y a -
        (∑ k ∈ Finset.Ioo 0 j, ∑ z ∈ T₀,
          ((rwPeriodMat (L := L) hd hN β) ^ k) z a * ((rwPeriodMat (L := L) hd hN β) ^ (j - k)) y z) -
        (∑ k₁ ∈ Finset.range j, ∑ k₂ ∈ Finset.Ioo k₁ j, ∑ r ∈ Finset.range S,
          ∑ u₁ : Tor d L,
            ((rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a * pEdge β N *
                rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) u₁ (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
                rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y u₁) +
             (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a * pEdge β N *
                rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
                rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁)) +
             (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
                rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) u₁ u₁ * pEdge β N *
                rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) u₁)) +
             (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
                rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) u₁ * pEdge β N *
                rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁))))) ≤
      ∑ b : Fin (j * S) → Bool, (if GoodTraj hL hd s₀ T₀ a j y b then rwProb β N b else 0) := by
    intro j hj y hy
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hmain_eq : ((rwPeriodMat (L := L) hd hN β) ^ j) y a =
        ∑ b : Fin (j * S) → Bool, (if rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) := by
      have hlen : 2 * d * (j * N) = j * S := by dsimp only [S]; unfold numLayers; ring
      rw [rwPeriodMat_pow_eq_rwSegMat hL, hlen, ← sum_rwProb_eq_rwSegMat hL hd hN]
    -- First rewrite the `BadA` double sum as a sum over `b`:
    have hA_eq : ∑ k ∈ Finset.Ioo 0 j, ∑ z ∈ T₀,
          ((rwPeriodMat (L := L) hd hN β) ^ k) z a * ((rwPeriodMat (L := L) hd hN β) ^ (j - k)) y z =
        ∑ b : Fin (j * S) → Bool, ∑ k ∈ Finset.Ioo 0 j, ∑ z ∈ T₀,
          (if rwPos hd s₀ a b (k * S) = z ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) := by
      have htermA : ∀ k ∈ Finset.Ioo 0 j, ∀ z ∈ T₀,
          ((rwPeriodMat (L := L) hd hN β) ^ k) z a * ((rwPeriodMat (L := L) hd hN β) ^ (j - k)) y z =
          ∑ b : Fin (j * S) → Bool,
            (if rwPos hd s₀ a b (k * S) = z ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) := by
        intro k hk z _
        have hkj : k < j := (Finset.mem_Ioo.mp hk).2
        rw [sum_rwProb_split2 hL hd hN β s₀ (Nat.mul_le_mul_right S hkj.le)]
        rw [cycLayer_mul_numLayers, ← Nat.sub_mul]
        rw [rwPeriodMat_pow_eq_rwSegMat hL, rwPeriodMat_pow_eq_rwSegMat hL]
        have h1 : 2 * d * (k * N) = k * S := by dsimp only [S]; unfold numLayers; ring
        have h2 : 2 * d * ((j - k) * N) = (j - k) * S := by dsimp only [S]; unfold numLayers; ring
        rw [h1, h2]
      calc _ = ∑ k ∈ Finset.Ioo 0 j, ∑ z ∈ T₀, ∑ b : Fin (j * S) → Bool,
              (if rwPos hd s₀ a b (k * S) = z ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) :=
            Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun z hz => htermA k hk z hz))
        _ = ∑ k ∈ Finset.Ioo 0 j, ∑ b : Fin (j * S) → Bool, ∑ z ∈ T₀,
              (if rwPos hd s₀ a b (k * S) = z ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) :=
            Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    -- Next rewrite the `BadB` 4-term sum as a sum over `b`:
    let Bterm : (Fin (j * S) → Bool) → ℝ := fun b =>
      ∑ k₁ ∈ Finset.range j, ∑ k₂ ∈ Finset.Ioo k₁ j, ∑ r ∈ Finset.range S, ∑ u₁ : Tor d L,
        if hk : k₁ * S + r < k₂ * S + r ∧ k₂ * S + r < j * S then
          (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ b ⟨k₁ * S + r, by omega⟩ = true ∧
              rwPos hd s₀ a b (k₂ * S + r) = u₁ ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) +
          (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ b ⟨k₁ * S + r, by omega⟩ = true ∧
              rwPos hd s₀ a b (k₂ * S + r) = mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁ ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) +
          (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ rwPos hd s₀ a b (k₂ * S + r) = u₁ ∧
              b ⟨k₂ * S + r, hk.2⟩ = true ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) +
          (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ rwPos hd s₀ a b (k₂ * S + r) = mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁ ∧
              b ⟨k₂ * S + r, hk.2⟩ = true ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0)
        else 0
    have hB_eq : (∑ k₁ ∈ Finset.range j, ∑ k₂ ∈ Finset.Ioo k₁ j, ∑ r ∈ Finset.range S, ∑ u₁ : Tor d L,
          ((rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a * pEdge β N *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) u₁ (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y u₁) +
           (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a * pEdge β N *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁)) +
           (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) u₁ u₁ * pEdge β N *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) u₁)) +
           (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) u₁ * pEdge β N *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁))))) =
        ∑ b : Fin (j * S) → Bool, Bterm b := by
      have hinner : ∀ k₁ ∈ Finset.range j, ∀ k₂ ∈ Finset.Ioo k₁ j, ∀ r ∈ Finset.range S, ∀ u₁ : Tor d L,
          ((rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a * pEdge β N *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) u₁ (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y u₁) +
           (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a * pEdge β N *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁)) +
           (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) u₁ u₁ * pEdge β N *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) u₁)) +
           (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) u₁ * pEdge β N *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁)))) =
          ∑ b : Fin (j * S) → Bool,
            if hk : k₁ * S + r < k₂ * S + r ∧ k₂ * S + r < j * S then
              (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ b ⟨k₁ * S + r, by omega⟩ = true ∧
                  rwPos hd s₀ a b (k₂ * S + r) = u₁ ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) +
              (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ b ⟨k₁ * S + r, by omega⟩ = true ∧
                  rwPos hd s₀ a b (k₂ * S + r) = mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁ ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) +
              (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ rwPos hd s₀ a b (k₂ * S + r) = u₁ ∧
                  b ⟨k₂ * S + r, hk.2⟩ = true ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) +
              (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ rwPos hd s₀ a b (k₂ * S + r) = mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁ ∧
                  b ⟨k₂ * S + r, hk.2⟩ = true ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0)
            else 0 := by
        intro k₁ hk₁ k₂ hk₂ r hr u₁
        have hk₁₂ : k₁ < k₂ := (Finset.mem_Ioo.mp hk₂).1
        have hk₂j : k₂ < j := (Finset.mem_Ioo.mp hk₂).2
        have hrS : r < S := Finset.mem_range.mp hr
        have hlt1 : k₁ * S + r < k₂ * S + r := by
          have : (k₁ + 1) * S ≤ k₂ * S := Nat.mul_le_mul_right S (by omega)
          nlinarith only [this, hS_pos]
        have hlt2 : k₂ * S + r < j * S := by
          have : (k₂ + 1) * S ≤ j * S := Nat.mul_le_mul_right S (by omega)
          nlinarith only [this, hrS]
        have hkcond : k₁ * S + r < k₂ * S + r ∧ k₂ * S + r < j * S := ⟨hlt1, hlt2⟩
        simp_rw [dite_eq_left_of_eq_true (eq_true hkcond), Finset.sum_add_distrib]
        have hd1 : k₂ * S + r - (k₁ * S + r) = (k₂ - k₁) * S := by
          rw [Nat.sub_mul]; omega
        have hd2 : j * S - (k₂ * S + r) = (j - k₂) * S - r := by
          rw [Nat.sub_mul]; omega
        have hs1 := sum_rwProb_split3_jump1 hL hd hN β s₀ hlt1 hlt2.le a u₁ u₁ y
        have hs2 := sum_rwProb_split3_jump1 hL hd hN β s₀ hlt1 hlt2.le a u₁ (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) y
        have hs3 := sum_rwProb_split3_jump2 hL hd hN β s₀ hlt1 hlt2 a u₁ u₁ y
        have hs4 := sum_rwProb_split3_jump2 hL hd hN β s₀ hlt1 hlt2 a u₁ (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) y
        rw [hs1, hs2, hs3, hs4, hd1, hd2]
      -- Push `∑ b` out of the 4 nested sums:
      dsimp only [Bterm]
      trans ∑ k₁ ∈ Finset.range j, ∑ k₂ ∈ Finset.Ioo k₁ j, ∑ r ∈ Finset.range S, ∑ u₁ : Tor d L,
          ∑ b : Fin (j * S) → Bool,
            if hk : k₁ * S + r < k₂ * S + r ∧ k₂ * S + r < j * S then
              (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ b ⟨k₁ * S + r, by omega⟩ = true ∧
                  rwPos hd s₀ a b (k₂ * S + r) = u₁ ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) +
              (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ b ⟨k₁ * S + r, by omega⟩ = true ∧
                  rwPos hd s₀ a b (k₂ * S + r) = mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁ ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) +
              (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ rwPos hd s₀ a b (k₂ * S + r) = u₁ ∧
                  b ⟨k₂ * S + r, hk.2⟩ = true ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) +
              (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ rwPos hd s₀ a b (k₂ * S + r) = mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁ ∧
                  b ⟨k₂ * S + r, hk.2⟩ = true ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0)
            else 0
      · exact Finset.sum_congr rfl (fun k₁ hk₁ => Finset.sum_congr rfl (fun k₂ hk₂ =>
          Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl (fun u₁ _ => hinner k₁ hk₁ k₂ hk₂ r hr u₁))))
      · simp_rw [Finset.sum_comm (s := Finset.univ (α := Tor d L))]
        simp_rw [Finset.sum_comm (s := Finset.range S)]
        simp_rw [Finset.sum_comm (s := Finset.Ioo _ j)]
        exact Finset.sum_comm
    -- Now compare pointwise for every `b : Fin (j * S) → Bool`!
    rw [hmain_eq, hA_eq, hB_eq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro b _
    let Aterm : ℝ := ∑ k ∈ Finset.Ioo 0 j, ∑ z ∈ T₀,
        (if rwPos hd s₀ a b (k * S) = z ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0)
    change (if rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) - Aterm - Bterm b ≤ _
    have hpr_nn : 0 ≤ rwProb β N b := rwProb_nonneg hβ hN b
    have hA_nn : 0 ≤ Aterm :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> linarith))
    have hB_nn : 0 ≤ Bterm b := by
      apply Finset.sum_nonneg; intro _ _; apply Finset.sum_nonneg; intro _ _
      apply Finset.sum_nonneg; intro _ _; apply Finset.sum_nonneg; intro _ _
      split_ifs <;> linarith
    by_cases hgood : GoodTraj hL hd s₀ T₀ a j y b
    · have hy : rwPos hd s₀ a b (j * S) = y := hgood.1
      rw [ite_eq_left_of_eq_true _ _ (eq_true hgood), ite_eq_left_of_eq_true _ _ (eq_true hy)]
      linarith only [hA_nn, hB_nn]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hgood)]
      by_cases hy_eq : rwPos hd s₀ a b (j * S) = y
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy_eq)]
        unfold GoodTraj at hgood
        push Not at hgood
        have hbad := hgood hy_eq
        by_cases hint : ∃ k, 0 < k ∧ k < j ∧ rwPos hd s₀ a b (k * S) ∈ T₀
        · obtain ⟨k, hk0, hkj, hkz⟩ := hint
          have hAge : rwProb β N b ≤ Aterm := by
            refine le_trans ?_ (Finset.single_le_sum (fun k' _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> linarith))
              (Finset.mem_Ioo.mpr ⟨hk0, hkj⟩))
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> linarith) hkz)
            simp [hy_eq]
          linarith only [hAge, hB_nn]
        · push Not at hint
          obtain ⟨t₁, t₂, hne, hqeq, htrue⟩ := hbad hint
          have hord : ∃ ta tb : Fin (j * S), ta.val < tb.val ∧
              qSw hL hd s₀ a b ta = qSw hL hd s₀ a b tb ∧ (b ta = true ∨ b tb = true) := by
            have hbit : b t₁ = true ∨ b t₂ = true := by
              cases hb1 : b t₁ <;> cases hb2 : b t₂
              · exact False.elim (htrue hb1 hb2)
              · exact Or.inr rfl
              · exact Or.inl rfl
              · exact Or.inl rfl
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · exact ⟨t₁, t₂, hlt, hqeq, hbit⟩
            · exact ⟨t₂, t₁, hgt, hqeq.symm, hbit.symm⟩
          obtain ⟨ta, tb, hlt, hqab, hbit⟩ := hord
          have hqiff := (edgeSwOf_eq_iff hL hd _ _ _ _).mp hqab
          have hmod_eq : ta.val % S = tb.val % S := by
            have h := congrArg Fin.val hqiff.1
            simpa [cycLayer, s₀] using h
          let k₁ := ta.val / S
          let k₂ := tb.val / S
          let r := ta.val % S
          have hta_eq : k₁ * S + r = ta.val := by
            have := Nat.div_add_mod ta.val S; dsimp only [k₁, r]; linarith
          have htb_eq : k₂ * S + r = tb.val := by
            have := Nat.div_add_mod tb.val S; dsimp only [k₂, r]; rw [← hmod_eq] at this; linarith
          have hk₁_lt : k₁ < j := Nat.div_lt_of_lt_mul (by nlinarith only [ta.isLt])
          have hk₂_lt : k₂ < j := Nat.div_lt_of_lt_mul (by nlinarith only [tb.isLt])
          have hk₁₂ : k₁ < k₂ := by
            by_contra hge; push Not at hge
            have : k₂ * S + r ≤ k₁ * S + r := by nlinarith only [hge, hS_pos]
            omega
          have hr_lt : r < S := Nat.mod_lt ta.val hS_pos
          let u₁ := rwPos hd s₀ a b ta.val
          have hBge : rwProb β N b ≤ Bterm b := by
            let f4 : ℕ → ℕ → ℕ → Tor d L → ℝ := fun k₁' k₂' r' u' =>
              if hk : k₁' * S + r' < k₂' * S + r' ∧ k₂' * S + r' < j * S then
                (if rwPos hd s₀ a b (k₁' * S + r') = u' ∧ b ⟨k₁' * S + r', by omega⟩ = true ∧
                    rwPos hd s₀ a b (k₂' * S + r') = u' ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) +
                (if rwPos hd s₀ a b (k₁' * S + r') = u' ∧ b ⟨k₁' * S + r', by omega⟩ = true ∧
                    rwPos hd s₀ a b (k₂' * S + r') = mate (layerM hd (cycLayer s₀ (k₁' * S + r'))) u' ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) +
                (if rwPos hd s₀ a b (k₁' * S + r') = u' ∧ rwPos hd s₀ a b (k₂' * S + r') = u' ∧
                    b ⟨k₂' * S + r', hk.2⟩ = true ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) +
                (if rwPos hd s₀ a b (k₁' * S + r') = u' ∧ rwPos hd s₀ a b (k₂' * S + r') = mate (layerM hd (cycLayer s₀ (k₁' * S + r'))) u' ∧
                    b ⟨k₂' * S + r', hk.2⟩ = true ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0)
              else 0
            have hf4_nn : ∀ k₁' k₂' r' u', 0 ≤ f4 k₁' k₂' r' u' := fun _ _ _ _ => by
              dsimp only [f4]; split_ifs <;> linarith
            have hB_def : Bterm b = ∑ k₁' ∈ Finset.range j, ∑ k₂' ∈ Finset.Ioo k₁' j,
                ∑ r' ∈ Finset.range S, ∑ u' : Tor d L, f4 k₁' k₂' r' u' := rfl
            rw [hB_def]
            have h1 := Finset.single_le_sum (f := fun k₁' => ∑ k₂' ∈ Finset.Ioo k₁' j, ∑ r' ∈ Finset.range S, ∑ u' : Tor d L, f4 k₁' k₂' r' u')
              (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hf4_nn _ _ _ _))))
              (Finset.mem_range.mpr hk₁_lt)
            have h2 := Finset.single_le_sum (f := fun k₂' => ∑ r' ∈ Finset.range S, ∑ u' : Tor d L, f4 k₁ k₂' r' u')
              (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hf4_nn _ _ _ _)))
              (Finset.mem_Ioo.mpr ⟨hk₁₂, hk₂_lt⟩)
            have h3 := Finset.single_le_sum (f := fun r' => ∑ u' : Tor d L, f4 k₁ k₂ r' u')
              (fun _ _ => Finset.sum_nonneg (fun _ _ => hf4_nn _ _ _ _))
              (Finset.mem_range.mpr hr_lt)
            have h4 := Finset.single_le_sum (f := fun u' => f4 k₁ k₂ r u')
              (fun _ _ => hf4_nn _ _ _ _) (Finset.mem_univ u₁)
            refine le_trans ?_ (h4.trans (h3.trans (h2.trans h1)))
            dsimp only [f4]
            have hkcond : k₁ * S + r < k₂ * S + r ∧ k₂ * S + r < j * S := ⟨by omega, by omega⟩
            rw [dite_eq_left_of_eq_true (eq_true hkcond)]
            have hta_fin : (⟨k₁ * S + r, by omega⟩ : Fin (j * S)) = ta := Fin.ext hta_eq
            have htb_fin : (⟨k₂ * S + r, hkcond.2⟩ : Fin (j * S)) = tb := Fin.ext htb_eq
            rw [hta_fin, htb_fin]
            have hp1 : rwPos hd s₀ a b (k₁ * S + r) = u₁ := by rw [hta_eq]
            have hp2_cases : rwPos hd s₀ a b (k₂ * S + r) = u₁ ∨
                rwPos hd s₀ a b (k₂ * S + r) = mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁ := by
              rw [hta_eq, htb_eq]; exact hqiff.2
            rcases hbit with hba | hbb <;> rcases hp2_cases with hu | hm
            · have h1 : (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ b ta = true ∧
                  rwPos hd s₀ a b (k₂ * S + r) = u₁ ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) = rwProb β N b := by
                simp [hp1, hba, hu, hy_eq]
              rw [h1]; split_ifs <;> linarith only [hpr_nn]
            · have h2 : (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ b ta = true ∧
                  rwPos hd s₀ a b (k₂ * S + r) = mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁ ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) = rwProb β N b := by
                simp [hp1, hba, hm, hy_eq]
              rw [h2]; split_ifs <;> linarith only [hpr_nn]
            · have h3 : (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ rwPos hd s₀ a b (k₂ * S + r) = u₁ ∧
                  b tb = true ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) = rwProb β N b := by
                simp [hp1, hbb, hu, hy_eq]
              rw [h3]; split_ifs <;> linarith only [hpr_nn]
            · have h4 : (if rwPos hd s₀ a b (k₁ * S + r) = u₁ ∧ rwPos hd s₀ a b (k₂ * S + r) = mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁ ∧
                  b tb = true ∧ rwPos hd s₀ a b (j * S) = y then rwProb β N b else 0) = rwProb β N b := by
                simp [hp1, hbb, hm, hy_eq]
              rw [h4]; split_ifs <;> linarith only [hpr_nn]
          linarith only [hA_nn, hBge]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy_eq)]; linarith only [hA_nn, hB_nn]
  -- Step 3: Bound the summed `LossA` and `LossB` over `j ∈ Icc 1 n₀`, `y ∈ T₀`!
  have hLossA : ∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ∑ k ∈ Finset.Ioo 0 j, ∑ z ∈ T₀,
      ((rwPeriodMat (L := L) hd hN β) ^ k) z a * ((rwPeriodMat (L := L) hd hN β) ^ (j - k)) y z ≤
      (T₀.card : ℝ) ^ 2 * (n₀ : ℝ) ^ 2 * M_pt ^ 2 := by
    have hnn : ∀ j ∈ Finset.Icc 1 n₀, ∀ u v, 0 ≤ ((rwPeriodMat (L := L) hd hN β) ^ j) u v := fun j _ u v => by
      rw [rwPeriodMat_pow_eq_rwSegMat hL]; exact (rwSegMat_doubly_stoch hL hd hN hβ _ _).1 u v
    calc ∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀, ∑ k ∈ Finset.Ioo 0 j, ∑ z ∈ T₀,
            ((rwPeriodMat (L := L) hd hN β) ^ k) z a * ((rwPeriodMat (L := L) hd hN β) ^ (j - k)) y z
        ≤ ∑ j ∈ Finset.Icc 1 n₀, ∑ _y ∈ T₀, ∑ _k ∈ Finset.Ioo 0 j, ∑ _z ∈ T₀, (M_pt * M_pt) := by
          apply Finset.sum_le_sum; intro j hj
          have hjn := (Finset.mem_Icc.mp hj).2
          apply Finset.sum_le_sum; intro y _
          apply Finset.sum_le_sum; intro k hk
          have hk1 : k ∈ Finset.Icc 1 n₀ := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioo.mp hk).1; omega,
            by have := (Finset.mem_Ioo.mp hk).2; omega⟩
          have hjk : j - k ∈ Finset.Icc 1 n₀ := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioo.mp hk).2; omega,
            by omega⟩
          apply Finset.sum_le_sum; intro z _
          exact mul_le_mul (hRwPeriod k hk1 z a) (hRwPeriod (j - k) hjk y z) (hnn (j - k) hjk y z) hMpt
      _ = ∑ j ∈ Finset.Icc 1 n₀, (T₀.card : ℝ) * (((Finset.Ioo 0 j).card : ℝ) * ((T₀.card : ℝ) * (M_pt * M_pt))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _j ∈ Finset.Icc 1 n₀, (T₀.card : ℝ) * ((n₀ : ℝ) * ((T₀.card : ℝ) * (M_pt * M_pt))) := by
          apply Finset.sum_le_sum; intro j hj
          have hcard : (Finset.Ioo 0 j).card ≤ n₀ := by
            have := (Finset.mem_Icc.mp hj).2; simp; omega
          have hcardR : ((Finset.Ioo 0 j).card : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcardR (by positivity)) (Nat.cast_nonneg _)
      _ = (T₀.card : ℝ) ^ 2 * (n₀ : ℝ) ^ 2 * M_pt ^ 2 := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hsub : n₀ + 1 - 1 = n₀ := by omega
          rw [hsub]; ring
  -- Helper for 1 term of `LossB`: for fixed `(j, y, k₁, k₂, r)` and bijection `σ : Tor d L ≃ Tor d L`,
  -- summing `Seg1(u₁, a) * Seg2(σ u₁, τ u₁) * Seg3(y, ρ u₁)` is `≤ M_third ^ 2`!
  have h3seg_sum : ∀ (s₁ s₂ s₃ : Fin (numLayers d N)) (k₁' k₂' k₃' : ℕ)
      (σ τ ρ : Tor d L → Tor d L) (hρ : Function.Bijective ρ),
      2 * d * (N / 3) ≤ k₂' → (2 * d * (N / 3) ≤ k₁' ∨ 2 * d * (N / 3) ≤ k₃') →
      ∀ y : Tor d L,
      ∑ u₁ : Tor d L,
        rwSegMat (L := L) hd β s₁ k₁' u₁ a *
        rwSegMat (L := L) hd β s₂ k₂' (σ u₁) (τ u₁) *
        rwSegMat (L := L) hd β s₃ k₃' y (ρ u₁) ≤ M_third ^ 2 := by
    intro s₁ s₂ s₃ k₁' k₂' k₃' σ τ ρ hρ hk₂ h13 y
    have hnn1 := fun u => (rwSegMat_doubly_stoch hL hd hN hβ s₁ k₁').1 u a
    have hnn2 := fun u => (rwSegMat_doubly_stoch hL hd hN hβ s₂ k₂').1 (σ u) (τ u)
    have hnn3 := fun u => (rwSegMat_doubly_stoch hL hd hN hβ s₃ k₃').1 y (ρ u)
    rcases h13 with hk₁ | hk₃
    · calc ∑ u₁ : Tor d L, rwSegMat hd β s₁ k₁' u₁ a * rwSegMat hd β s₂ k₂' (σ u₁) (τ u₁) * rwSegMat hd β s₃ k₃' y (ρ u₁)
          ≤ ∑ u₁ : Tor d L, (M_third * M_third) * rwSegMat hd β s₃ k₃' y (ρ u₁) :=
            Finset.sum_le_sum (fun u₁ _ => mul_le_mul_of_nonneg_right
              (mul_le_mul (hRwThird s₁ hk₁ u₁ a) (hRwThird s₂ hk₂ (σ u₁) (τ u₁)) (hnn2 u₁) hM3) (hnn3 u₁))
        _ = M_third ^ 2 * ∑ u₁ : Tor d L, rwSegMat hd β s₃ k₃' y (ρ u₁) := by rw [← Finset.mul_sum, sq]
        _ = M_third ^ 2 := by
            rw [Fintype.sum_bijective ρ hρ _ _ (fun _ => rfl),
              (rwSegMat_doubly_stoch hL hd hN hβ s₃ k₃').2.1 y, mul_one]
    · calc ∑ u₁ : Tor d L, rwSegMat hd β s₁ k₁' u₁ a * rwSegMat hd β s₂ k₂' (σ u₁) (τ u₁) * rwSegMat hd β s₃ k₃' y (ρ u₁)
          ≤ ∑ u₁ : Tor d L, rwSegMat hd β s₁ k₁' u₁ a * (M_third * M_third) := by
            apply Finset.sum_le_sum; intro u₁ _
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hRwThird s₂ hk₂ (σ u₁) (τ u₁)) (hRwThird s₃ hk₃ y (ρ u₁)) (hnn3 u₁) hM3) (hnn1 u₁)
        _ = (∑ u₁ : Tor d L, rwSegMat hd β s₁ k₁' u₁ a) * M_third ^ 2 := by rw [← Finset.sum_mul, sq]
        _ = M_third ^ 2 := by rw [(rwSegMat_doubly_stoch hL hd hN hβ s₁ k₁').2.2 a, one_mul]
  have hLossB : ∑ j ∈ Finset.Icc 1 n₀, ∑ y ∈ T₀,
      ∑ k₁ ∈ Finset.range j, ∑ k₂ ∈ Finset.Ioo k₁ j, ∑ r ∈ Finset.range S, ∑ u₁ : Tor d L,
        ((rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a * pEdge β N *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) u₁ (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y u₁) +
         (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a * pEdge β N *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁)) +
         (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) u₁ u₁ * pEdge β N *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) u₁)) +
         (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) u₁ * pEdge β N *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁)))) ≤
      8 * (d : ℝ) * (T₀.card : ℝ) * (n₀ : ℝ) ^ 3 * β * M_third ^ 2 := by
    have hbij_mate : ∀ m' : Fin (2 * d), Function.Bijective (mate (L := L) m') := fun m' =>
      Function.Involutive.bijective (mate_invol hL m')
    have hp_nn : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
    have hinnerB : ∀ j ∈ Finset.Icc 1 n₀, ∀ y ∈ T₀, ∀ k₁ ∈ Finset.range j,
        ∀ k₂ ∈ Finset.Ioo k₁ j, ∀ r ∈ Finset.range S,
        ∑ u₁ : Tor d L,
          ((rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a * pEdge β N *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) u₁ (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y u₁) +
           (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a * pEdge β N *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁)) +
           (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) u₁ u₁ * pEdge β N *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) u₁)) +
           (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) u₁ * pEdge β N *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁)))) ≤
        4 * pEdge β N * M_third ^ 2 := by
      intro j _ y _ k₁ _ k₂ hk₂ r hr
      have hk₁₂ : 1 ≤ k₂ - k₁ := by have := (Finset.mem_Ioo.mp hk₂).1; omega
      have hk₂j : 1 ≤ j - k₂ := by have := (Finset.mem_Ioo.mp hk₂).2; omega
      have hrS : r < S := Finset.mem_range.mp hr
      have hS_def : S = 2 * d * N := rfl
      have hlen2_a : 2 * d * (N / 3) ≤ (k₂ - k₁) * S - 1 := by
        have h1 : S ≤ (k₂ - k₁) * S := Nat.le_mul_of_pos_left S hk₁₂
        have hN3 : 3 * (N / 3) ≤ N := Nat.mul_div_le N 3
        have h2 : 2 * d * (N / 3) + 1 ≤ 2 * d * N := by nlinarith only [hN3, hN_ge6, hd3]
        omega
      have hlen2_b : 2 * d * (N / 3) ≤ (k₂ - k₁) * S := by omega
      have hlen13_a : 2 * d * (N / 3) ≤ k₁ * S + r ∨ 2 * d * (N / 3) ≤ (j - k₂) * S - r := by
        have hN3 : 3 * (N / 3) ≤ N := Nat.mul_div_le N 3
        by_cases hrh : d * N ≤ r
        · left; nlinarith only [hrh, hN3, hd3]
        · right; have h1 : S ≤ (j - k₂) * S := Nat.le_mul_of_pos_left S hk₂j
          have h2 : 2 * d * (N / 3) + r ≤ S := by nlinarith only [hrh, hN3, hS_def, hd3]
          omega
      have hlen13_b : 2 * d * (N / 3) ≤ k₁ * S + r ∨ 2 * d * (N / 3) ≤ (j - k₂) * S - r - 1 := by
        have hN3 : 3 * (N / 3) ≤ N := Nat.mul_div_le N 3
        by_cases hrh : d * N ≤ r
        · left; nlinarith only [hrh, hN3, hd3]
        · right; have h1 : S ≤ (j - k₂) * S := Nat.le_mul_of_pos_left S hk₂j
          have h2 : 2 * d * (N / 3) + r + 1 ≤ S := by nlinarith only [hrh, hN3, hS_def, hd3, hN_ge6]
          omega
      simp_rw [Finset.sum_add_distrib]
      have ht1 : ∑ u₁ : Tor d L,
          rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a * pEdge β N *
          rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) u₁ (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
          rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y u₁ ≤ pEdge β N * M_third ^ 2 := by
        have hpull : ∀ u₁ : Tor d L,
            rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a * pEdge β N *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) u₁ (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y u₁ =
            pEdge β N * (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) u₁ (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y u₁) := fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (h3seg_sum _ _ _ _ _ _ id _ id Function.bijective_id hlen2_a hlen13_a y) hp_nn
      have ht2 : ∑ u₁ : Tor d L,
          rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a * pEdge β N *
          rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
          rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) ≤ pEdge β N * M_third ^ 2 := by
        have hpull : ∀ u₁ : Tor d L,
            rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a * pEdge β N *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) =
            pEdge β N * (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r + 1)) ((k₂ - k₁) * S - 1) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r)) ((j - k₂) * S - r) y (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁)) := fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (h3seg_sum _ _ _ _ _ _ _ _ _ (hbij_mate _) hlen2_a hlen13_a y) hp_nn
      have ht3 : ∑ u₁ : Tor d L,
          rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
          rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) u₁ u₁ * pEdge β N *
          rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) u₁) ≤ pEdge β N * M_third ^ 2 := by
        have hpull : ∀ u₁ : Tor d L,
            rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) u₁ u₁ * pEdge β N *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) u₁) =
            pEdge β N * (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) u₁ u₁ *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) u₁)) := fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (h3seg_sum _ _ _ _ _ _ id id _ (hbij_mate _) hlen2_b hlen13_b y) hp_nn
      have ht4 : ∑ u₁ : Tor d L,
          rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
          rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) u₁ * pEdge β N *
          rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁)) ≤ pEdge β N * M_third ^ 2 := by
        have hpull : ∀ u₁ : Tor d L,
            rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) u₁ * pEdge β N *
            rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁)) =
            pEdge β N * (rwSegMat (L := L) hd β s₀ (k₁ * S + r) u₁ a *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₁ * S + r)) ((k₂ - k₁) * S) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁) u₁ *
              rwSegMat (L := L) hd β (cycLayer s₀ (k₂ * S + r + 1)) ((j - k₂) * S - r - 1) y (mate (layerM hd (cycLayer s₀ (k₂ * S + r))) (mate (layerM hd (cycLayer s₀ (k₁ * S + r))) u₁))) := fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (h3seg_sum _ _ _ _ _ _ _ id _ ((hbij_mate _).comp (hbij_mate _)) hlen2_b hlen13_b y) hp_nn
      linarith only [ht1, ht2, ht3, ht4]
    have hSp : (S : ℝ) * (4 * pEdge β N * M_third ^ 2) ≤ 8 * (d : ℝ) * β * M_third ^ 2 := by
      have hS_cast : (S : ℝ) = 2 * (d : ℝ) * (N : ℝ) := by unfold S numLayers; push_cast; ring
      have hp_le : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      calc (S : ℝ) * (4 * pEdge β N * M_third ^ 2)
          ≤ (2 * (d : ℝ) * (N : ℝ)) * (4 * (β / (N : ℝ)) * M_third ^ 2) := by
            rw [hS_cast]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp_le (by norm_num)) (sq_nonneg _)) (by positivity)
        _ = 8 * (d : ℝ) * β * M_third ^ 2 := by field_simp; ring
    calc _ ≤ ∑ j ∈ Finset.Icc 1 n₀, ∑ _y ∈ T₀, ∑ _k₁ ∈ Finset.range j, ∑ _k₂ ∈ Finset.Ioo _k₁ j,
            ∑ _r ∈ Finset.range S, (4 * pEdge β N * M_third ^ 2) :=
          Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun y hy =>
            Finset.sum_le_sum (fun k₁ hk₁ => Finset.sum_le_sum (fun k₂ hk₂ =>
              Finset.sum_le_sum (fun r hr => hinnerB j hj y hy k₁ hk₁ k₂ hk₂ r hr)))))
      _ ≤ ∑ j ∈ Finset.Icc 1 n₀, ∑ _y ∈ T₀, ∑ _k₁ ∈ Finset.range j, ∑ _k₂ ∈ Finset.Ioo _k₁ j,
            (8 * (d : ℝ) * β * M_third ^ 2) := by
          apply Finset.sum_le_sum; intro j _; apply Finset.sum_le_sum; intro y _
          apply Finset.sum_le_sum; intro k₁ _; apply Finset.sum_le_sum; intro k₂ _
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; exact hSp
      _ ≤ ∑ _j ∈ Finset.Icc 1 n₀, ∑ _y ∈ T₀, ((n₀ : ℝ) * ((n₀ : ℝ) * (8 * (d : ℝ) * β * M_third ^ 2))) := by
          apply Finset.sum_le_sum; intro j hj
          have hjn := (Finset.mem_Icc.mp hj).2
          apply Finset.sum_le_sum; intro y _
          have h1 : ∑ k₁ ∈ Finset.range j, ∑ _k₂ ∈ Finset.Ioo k₁ j, (8 * (d : ℝ) * β * M_third ^ 2) ≤
              ∑ _k₁ ∈ Finset.range j, ((n₀ : ℝ) * (8 * (d : ℝ) * β * M_third ^ 2)) := by
            apply Finset.sum_le_sum; intro k₁ _
            simp only [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j - k₁ - 1 ≤ n₀ by omega)) (by positivity)
          refine h1.trans ?_
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) (by positivity)
      _ = 8 * (d : ℝ) * (T₀.card : ℝ) * (n₀ : ℝ) ^ 3 * β * M_third ^ 2 := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hsub : n₀ + 1 - 1 = n₀ := by omega
          rw [hsub]; ring
  have hsum_all := Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun y hy => hper_jy j hj y hy))
  simp_rw [Finset.sum_sub_distrib] at hsum_all
  linarith only [hsum_all, hLossA, hLossB]

end
end TothPRG
