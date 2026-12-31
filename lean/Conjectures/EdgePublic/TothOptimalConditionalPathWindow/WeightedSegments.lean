import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LocalDensityD7
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DisplacementMomentsD8
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposedJumpL1
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ConfinedExit

/-!
# Section 16.7.2 Weighted Half-Segment Pointwise Bounds & Weighted `L¹` Comparison `(D9)`

This module establishes the discrete-layer weighted comparison machinery of Section 16.7.2:
1. Spatial polynomial weight (`wtZ`), transpose symmetry of `extSegBoxSeq` along `layDir`,
   hole-preservation (`extLayerMat_preserves_hole`), and the canonical all-pinned configuration
   `rwCfg` whose exposed kernel coincides identically with the ordinary random walk (`rwLayerMat`,
   `rwSegBoxSeq`) and satisfies `GoodExposureD7` trivially.
2. Weighted half-segment pointwise bound (`extSegBoxSeq_weighted_pt_le`) for both `extSegBoxSeq`
   and (via `rwCfg`) `rwSegBoxSeq`.
3. Weighted `L¹` difference bound `(D9)` (`weighted_l1_diff_D9`) via the exact
   `C_k = min (extLayerBox_k) (rwLayerBox_k)` matrix telescope preserving holes at every step,
   combined with `extSegBoxSeq_weighted_l1_le_D8` and `ExposedJumpL1.cfgExp_l1_extLayer_rwLayer_le`.
4. Boxed midpoint splitting bound (`weighted_midpoint_D10_box`) for `1 ≤ j ≤ 2 ⌊D⌋`.
-/

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


/-! ## Section 1: Polynomial Spatial Weight, Transpose Symmetry, Hole Preservation, and `rwCfg` -/

set_option maxHeartbeats 1200000 in
/-- Spatial polynomial weight `(1 + rhoZ (liftT x₀ v) (liftT x₀ u) / a)^pMom` on `Tor d L`. -/
def wtZ {d L : ℕ} [NeZero L] (a : ℝ) (pMom : ℕ) (x₀ : Fin d → ℤ) (v u : Tor d L) : ℝ :=
  (1 + rhoZ (liftT x₀ v) (liftT x₀ u) / a) ^ pMom

set_option maxHeartbeats 1200000 in
lemma wtZ_nonneg {d L : ℕ} [NeZero L] {a : ℝ} (ha : 0 < a) (pMom : ℕ) (x₀ : Fin d → ℤ) (v u : Tor d L) :
    0 ≤ wtZ a pMom x₀ v u := by
  unfold wtZ; exact pow_nonneg (add_nonneg zero_le_one (div_nonneg (rhoZ_nonneg _ _) ha.le)) _

set_option maxHeartbeats 1200000 in
lemma wtZ_symm {d L : ℕ} [NeZero L] (a : ℝ) (pMom : ℕ) (x₀ : Fin d → ℤ) (v u : Tor d L) :
    wtZ a pMom x₀ v u = wtZ a pMom x₀ u v := by
  unfold wtZ; rw [rhoZ_symm]

set_option maxHeartbeats 1200000 in
lemma wtZ_self {d L : ℕ} [NeZero L] (a : ℝ) (pMom : ℕ) (x₀ : Fin d → ℤ) (u : Tor d L) :
    wtZ a pMom x₀ u u = 1 := by
  unfold wtZ; rw [rhoZ_self]; simp

set_option maxHeartbeats 1200000 in
/-- Submultiplicativity: `wtZ a P x₀ v u ≤ wtZ a P x₀ v w * wtZ a P x₀ w u`. -/
lemma wtZ_submul {d L : ℕ} [NeZero L] {a : ℝ} (ha : 0 < a) (pMom : ℕ)
    (x₀ : Fin d → ℤ) (v w u : Tor d L) :
    wtZ a pMom x₀ v u ≤ wtZ a pMom x₀ v w * wtZ a pMom x₀ w u := by
  unfold wtZ
  rw [← mul_pow]
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (rhoZ_nonneg _ _) ha.le))
  have htri : rhoZ (liftT x₀ v) (liftT x₀ u) ≤
      rhoZ (liftT x₀ v) (liftT x₀ w) + rhoZ (liftT x₀ w) (liftT x₀ u) :=
    rhoZ_tri (liftT x₀ v) (liftT x₀ w) (liftT x₀ u)
  have h1 : rhoZ (liftT x₀ v) (liftT x₀ u) / a ≤
      rhoZ (liftT x₀ v) (liftT x₀ w) / a + rhoZ (liftT x₀ w) (liftT x₀ u) / a := by
    rw [← add_div]; exact div_le_div_of_nonneg_right htri ha.le
  have hprod : 0 ≤ (rhoZ (liftT x₀ v) (liftT x₀ w) / a) * (rhoZ (liftT x₀ w) (liftT x₀ u) / a) :=
    mul_nonneg (div_nonneg (rhoZ_nonneg _ _) ha.le) (div_nonneg (rhoZ_nonneg _ _) ha.le)
  linarith

set_option maxHeartbeats 1200000 in
/-- Additive triangle splitting: `wtZ a P x₀ v u ≤ 2^P * (wtZ a P x₀ v w + wtZ a P x₀ w u)`. -/
lemma wtZ_tri_add {d L : ℕ} [NeZero L] {a : ℝ} (ha : 0 < a) (pMom : ℕ)
    (x₀ : Fin d → ℤ) (v w u : Tor d L) :
    wtZ a pMom x₀ v u ≤ (2 : ℝ) ^ pMom * (wtZ a pMom x₀ v w + wtZ a pMom x₀ w u) := by
  have htri : rhoZ (liftT x₀ v) (liftT x₀ u) ≤
      rhoZ (liftT x₀ v) (liftT x₀ w) + rhoZ (liftT x₀ w) (liftT x₀ u) :=
    rhoZ_tri (liftT x₀ v) (liftT x₀ w) (liftT x₀ u)
  have hdiv : 1 + rhoZ (liftT x₀ v) (liftT x₀ u) / a ≤
      2 * max (1 + rhoZ (liftT x₀ v) (liftT x₀ w) / a) (1 + rhoZ (liftT x₀ w) (liftT x₀ u) / a) := by
    have h1 : rhoZ (liftT x₀ v) (liftT x₀ u) / a ≤
        rhoZ (liftT x₀ v) (liftT x₀ w) / a + rhoZ (liftT x₀ w) (liftT x₀ u) / a := by
      rw [← add_div]; exact div_le_div_of_nonneg_right htri ha.le
    rcases le_total (rhoZ (liftT x₀ v) (liftT x₀ w) / a) (rhoZ (liftT x₀ w) (liftT x₀ u) / a) with hle | hle
    · rw [max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
  have hpow : wtZ a pMom x₀ v u ≤
      (2 : ℝ) ^ pMom * (max (1 + rhoZ (liftT x₀ v) (liftT x₀ w) / a) (1 + rhoZ (liftT x₀ w) (liftT x₀ u) / a)) ^ pMom := by
    unfold wtZ; rw [← mul_pow]
    exact pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (rhoZ_nonneg _ _) ha.le)) hdiv pMom
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total (1 + rhoZ (liftT x₀ v) (liftT x₀ w) / a) (1 + rhoZ (liftT x₀ w) (liftT x₀ u) / a) with hle | hle
  · rw [max_eq_right hle]
    have := wtZ_nonneg ha pMom x₀ v w
    unfold wtZ at this ⊢; linarith
  · rw [max_eq_left hle]
    have := wtZ_nonneg ha pMom x₀ w u
    unfold wtZ at this ⊢; linarith

set_option maxHeartbeats 1200000 in
/-- Adjacent vertices inside `L/4` have `wtZ a P ≤ 2^P` whenever `1 ≤ a`. -/
lemma wtZ_adj_le {d L : ℕ} [NeZero L] {a : ℝ} (ha1 : 1 ≤ a) (pMom : ℕ)
    {x₀ : Fin d → ℤ} {v u : Tor d L}
    (hv : rhoT v (redT x₀) < (L : ℝ) / 4) (hu : rhoT u (redT x₀) < (L : ℝ) / 4)
    (hvu : rhoT v u ≤ 1) :
    wtZ a pMom x₀ v u ≤ (2 : ℝ) ^ pMom := by
  unfold wtZ
  rw [rhoZ_liftT_eq_rhoT hv hu]
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (rhoT_nonneg _ _) (by linarith)))
  have h1 : rhoT v u / a ≤ 1 := (div_le_one (by linarith)).mpr (hvu.trans ha1)
  linarith

set_option maxHeartbeats 1200000 in
/-- Symmetry of `extLayerBox`. -/
lemma extLayerBox_transpose {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) :
    (extLayerBox hL hd hN β P ω x₀ A s)ᵀ = extLayerBox hL hd hN β P ω x₀ A s := by
  ext y x
  simp only [Matrix.transpose_apply, extLayerBox]
  have hsym := congrFun (congrFun (extLayerMat_symm hL hd hN β P ω s) x) y
  simp only [Matrix.transpose_apply] at hsym
  by_cases h1 : y ∈ boxT x₀ A <;> by_cases h2 : x ∈ boxT x₀ A <;> simp [h1, h2, hsym]

set_option maxHeartbeats 1200000 in
/-- Transpose of `extSegBoxSeq lay m` reverses the layer schedule. -/
lemma extSegBoxSeq_transpose {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (m : ℕ) :
    (extSegBoxSeq hL hd hN β P ω x₀ A lay m)ᵀ =
      extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (m - 1 - k)) m := by
  induction m generalizing lay with
  | zero => simp [extSegBoxSeq]
  | succ m ih =>
    have hsplit : extSegBoxSeq hL hd hN β P ω x₀ A lay (m + 1) =
        extLayerBox hL hd hN β P ω x₀ A (lay m) * extSegBoxSeq hL hd hN β P ω x₀ A lay m := rfl
    rw [hsplit, Matrix.transpose_mul, extLayerBox_transpose, ih]
    have hadd : extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (m + 1 - 1 - k)) (m + 1) =
        extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (m + 1 - 1 - (1 + k))) m *
        extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (m + 1 - 1 - k)) 1 := by
      have h1 := extSegBoxSeq_add hL hd hN β P ω x₀ A (fun k => lay (m + 1 - 1 - k)) 1 m
      rwa [Nat.add_comm 1 m] at h1
    rw [hadd]
    have h1 : extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (m + 1 - 1 - k)) 1 =
        extLayerBox hL hd hN β P ω x₀ A (lay m) := by
      simp [extSegBoxSeq]
    have h2 : (fun k => lay (m + 1 - 1 - (1 + k))) = (fun k => lay (m - 1 - k)) := by
      funext k; congr 1; omega
    rw [h1, h2]

set_option maxHeartbeats 1200000 in
/-- Reversing `layDir dir s_start` of length `m` yields `layDir (!dir) (holeLayerDir dir s_start m)`. -/
lemma layDir_rev_eq {d N : ℕ} (dir : Bool) (s_start : Fin (numLayers d N)) {m k : ℕ} (hk : k < m) :
    layDir dir s_start (m - 1 - k) = layDir (!dir) (holeLayerDir dir s_start m) k := by
  cases dir
  · simp only [layDir, holeLayerDir, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
    exact cycLayer_sub_eq_cycLayerBack s_start hk
  · simp only [layDir, holeLayerDir, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply Fin.ext
    let S := numLayers d N
    have hS : 0 < S := Nat.zero_lt_of_lt s_start.isLt
    simp only [cycLayerBack, cycLayer]
    have h1 : (s_start.val + S - m % S) % S + k ≡ s_start.val + S - m % S + k [MOD S] :=
      (Nat.mod_modEq _ S).add_right k
    have hm1 : m - 1 - k + 1 = m - k := by omega
    rw [hm1]
    have hmk_le : (m - k) % S ≤ S := (Nat.mod_lt _ hS).le
    have hm_le : m % S ≤ S := (Nat.mod_lt _ hS).le
    have hmod_sum : (m - k) % S + k ≡ m % S [MOD S] := by
      have h2 : (m - k) % S + k ≡ (m - k) + k [MOD S] := (Nat.mod_modEq _ S).add_right k
      rw [Nat.sub_add_cancel (by omega)] at h2
      exact h2.trans (Nat.mod_modEq m S).symm
    have h3 : s_start.val + S - m % S + k + m % S = s_start.val + S + k := by omega
    have h4 : s_start.val + S - (m - k) % S + ((m - k) % S + k) = s_start.val + S + k := by omega
    have h5 : s_start.val + S - (m - k) % S + m % S ≡ s_start.val + S - (m - k) % S + ((m - k) % S + k) [MOD S] :=
      hmod_sum.symm.add_left _
    rw [h4, ← h3] at h5
    exact (Nat.ModEq.add_right_cancel' (m % S) h5).trans h1.symm

set_option maxHeartbeats 1200000 in
/-- Exact transpose identity for `extSegBoxSeq` along `layDir`. -/
lemma extSegBoxSeq_layDir_transpose {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (dir : Bool) (s_start : Fin (numLayers d N)) (m : ℕ) :
    (extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_start) m)ᵀ =
      extSegBoxSeq hL hd hN β P ω x₀ A (layDir (!dir) (holeLayerDir dir s_start m)) m := by
  rw [extSegBoxSeq_transpose]
  have hcongr : ∀ (l₁ l₂ : ℕ → Fin (numLayers d N)) (k : ℕ),
      (∀ r < k, l₁ r = l₂ r) →
      extSegBoxSeq hL hd hN β P ω x₀ A l₁ k = extSegBoxSeq hL hd hN β P ω x₀ A l₂ k := by
    intro l₁ l₂ k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro h; change extLayerBox _ _ _ _ _ _ _ _ (l₁ k) * extSegBoxSeq _ _ _ _ _ _ _ _ l₁ k =
        extLayerBox _ _ _ _ _ _ _ _ (l₂ k) * extSegBoxSeq _ _ _ _ _ _ _ _ l₂ k
      rw [h k (Nat.lt_succ_self k), ih (fun r hr => h r (by omega))]
  exact hcongr _ _ m (fun k hk => layDir_rev_eq dir s_start hk)

set_option maxHeartbeats 1200000 in
/-- Shift identity for `holeLayerDir`. -/
lemma holeLayerDir_add {d N : ℕ} (dir : Bool) (s_start : Fin (numLayers d N)) (a b : ℕ) :
    holeLayerDir dir (holeLayerDir dir s_start a) b = holeLayerDir dir s_start (a + b) := by
  cases dir
  · simp only [holeLayerDir, Bool.false_eq_true, ↓reduceIte]
    apply Fin.ext; simp only [cycLayer, Nat.mod_add_mod, Nat.add_assoc]
  · simp only [holeLayerDir, ↓reduceIte]
    apply Fin.ext
    let S := numLayers d N
    have hS : 0 < S := Nat.zero_lt_of_lt s_start.isLt
    simp only [cycLayerBack]
    have ha := (Nat.mod_lt a hS).le
    have hb := (Nat.mod_lt b hS).le
    have hab := (Nat.mod_lt (a + b) hS).le
    have h1 : (s_start.val + S - a % S) % S + S - b % S ≡
        s_start.val + S - a % S + (S - b % S) [MOD S] := by
      rw [show (s_start.val + S - a % S) % S + S - b % S = (s_start.val + S - a % S) % S + (S - b % S) by omega]
      exact (Nat.mod_modEq _ S).add_right _
    have hmod : a % S + b % S ≡ (a + b) % S [MOD S] := by rw [Nat.ModEq, ← Nat.add_mod, Nat.mod_mod]
    have h2 : s_start.val + S - (a + b) % S + (a % S + b % S) ≡
        s_start.val + S - a % S + (S - b % S) + (a % S + b % S) [MOD S] := by
      have hrhs : s_start.val + S - a % S + (S - b % S) + (a % S + b % S) = s_start.val + 2 * S := by omega
      rw [hrhs]
      have hlhs := hmod.add_left (s_start.val + S - (a + b) % S)
      rw [show s_start.val + S - (a + b) % S + (a + b) % S = s_start.val + S by omega] at hlhs
      exact hlhs.trans (by
        rw [Nat.ModEq, show s_start.val + 2 * S = (s_start.val + S) + S by omega]
        exact (Nat.add_mod_right (s_start.val + S) S).symm)
    exact h1.trans (Nat.ModEq.add_right_cancel' (a % S + b % S) h2).symm

set_option maxHeartbeats 1200000 in
/-- Single-layer hole preservation in both directions `dir : Bool`:
`extLayerMat` vanishes between an unblocked site at `holeLayerDir k` and a blocked site at `holeLayerDir (k+1)`. -/
lemma extLayerMat_preserves_hole {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (dir : Bool) (s_start : Fin (numLayers d N)) (k : ℕ) {z w : Tor d L}
    (hw : w ∉ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) (holeLayerDir dir s_start k) ω)
    (hz : z ∈ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) (holeLayerDir dir s_start (k + 1)) ω) :
    extLayerMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω (layDir dir s_start k) z w = 0 := by
  set P := softPins d L N ∪ testPins s₀ T₀
  cases dir
  · -- Forward: `layDir k = holeLayerDir k`, `holeLayerDir (k+1) = nextLayer (layDir k)`
    have hcur : holeLayerDir false s_start k = layDir false s_start k := rfl
    have hnext : holeLayerDir false s_start (k + 1) = nextLayer (layDir false s_start k) := by
      simpa [holeLayerDir, layDir] using cycLayer_succ s_start k
    rw [hcur] at hw; rw [hnext] at hz
    unfold extLayerMat
    by_cases hopen : w ∉ blockedAtLayer hL hd hN P (layDir false s_start k) ω ∧
        mate (layerM hd (layDir false s_start k)) w ∉ blockedAtLayer hL hd hN P (layDir false s_start k) ω
    · rw [if_pos hopen]
      have hopen' := (openPair_iff_nextLayer hL hd hN s₀ T₀ ω (layDir false s_start k) w).mp hopen
      have hne1 : z ≠ w := fun h => hopen'.1 (h ▸ hz)
      have hne2 : z ≠ mate (layerM hd (layDir false s_start k)) w := fun h => hopen'.2 (h ▸ hz)
      simp [hne1, hne2]
    · rw [if_neg hopen]
      have hne : z ≠ layerPerm hL hd ω (layDir false s_start k) w := by
        intro h; rw [h] at hz
        exact hw ((layerPerm_mem_blockedAtLayer hL hd hN s₀ T₀ ω (layDir false s_start k) w).mp hz)
      simp [hne]
  · -- Backward: `layDir k = holeLayerDir (k+1)`, `holeLayerDir k = nextLayer (layDir k)`
    have hprev : holeLayerDir true s_start k = nextLayer (layDir true s_start k) := by
      simpa [holeLayerDir, layDir] using (nextLayer_cycLayerBack_succ s_start k).symm
    have hcur : holeLayerDir true s_start (k + 1) = layDir true s_start k := rfl
    rw [hprev] at hw; rw [hcur] at hz
    unfold extLayerMat
    by_cases hopen : w ∉ blockedAtLayer hL hd hN P (layDir true s_start k) ω ∧
        mate (layerM hd (layDir true s_start k)) w ∉ blockedAtLayer hL hd hN P (layDir true s_start k) ω
    · rw [if_pos hopen]
      have hne1 : z ≠ w := fun h => hopen.1 (h ▸ hz)
      have hne2 : z ≠ mate (layerM hd (layDir true s_start k)) w := fun h => hopen.2 (h ▸ hz)
      simp [hne1, hne2]
    · rw [if_neg hopen]
      have hne : z ≠ layerPerm hL hd ω (layDir true s_start k) w := by
        intro h
        have hinv : layerPerm hL hd ω (layDir true s_start k) z = w := by
          rw [h, layerPerm_apply_eq, layerPerm_apply_eq]
          by_cases hsw : ω (Sum.inl (edgeSwOf hL hd (layDir true s_start k) w)) = true
          · simp [hsw, edgeSwOf_mate, mate_invol hL]
          · simp [hsw]
        have h1 := (layerPerm_mem_blockedAtLayer hL hd hN s₀ T₀ ω (layDir true s_start k) z).mpr hz
        rw [hinv] at h1; exact hw h1
      simp [hne]

set_option maxHeartbeats 1200000 in
/-- Multi-layer hole preservation: `extSegBoxSeq` vanishes from an unblocked start to a blocked end. -/
lemma extSegBoxSeq_layDir_hole_zero {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (dir : Bool) (s_start : Fin (numLayers d N)) (m : ℕ) {v u : Tor d L}
    (hu : u ∉ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) (holeLayerDir dir s_start 0) ω)
    (hv : v ∈ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) (holeLayerDir dir s_start m) ω) :
    extSegBoxSeq hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω x₀ A (layDir dir s_start) m v u = 0 := by
  set P := softPins d L N ∪ testPins s₀ T₀
  induction m generalizing v with
  | zero =>
    have hne : v ≠ u := fun h => hu (h ▸ hv)
    simp [extSegBoxSeq, Matrix.one_apply, hne]
  | succ m ih =>
    change (extLayerBox hL hd hN β P ω x₀ A (layDir dir s_start m) *
      extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_start) m) v u = 0
    rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro w _
    by_cases hw : w ∈ blockedAtLayer hL hd hN P (holeLayerDir dir s_start m) ω
    · rw [ih hw, mul_zero]
    · have h0 : extLayerBox hL hd hN β P ω x₀ A (layDir dir s_start m) v w = 0 := by
        unfold extLayerBox
        rw [extLayerMat_preserves_hole hL hd hN β s₀ T₀ ω dir s_start m hw hv]
        simp
      rw [h0, zero_mul]

set_option maxHeartbeats 1200000 in
/-- Monotonicity of `extSegBoxSeq` in the box radius `A ≤ A_big`. -/
lemma extSegBoxSeq_mono_A {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) {A A_big : ℝ} (hA : A ≤ A_big) (lay : ℕ → Fin (numLayers d N)) (m : ℕ)
    (v u : Tor d L) :
    extSegBoxSeq hL hd hN β P ω x₀ A lay m v u ≤
      extSegBoxSeq hL hd hN β P ω x₀ A_big lay m v u := by
  have hbox : boxT (L := L) x₀ A ⊆ boxT (L := L) x₀ A_big := by
    intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans hA⟩
  induction m generalizing v with
  | zero => simp [extSegBoxSeq]
  | succ m ih =>
    change (extLayerBox hL hd hN β P ω x₀ A (lay m) * extSegBoxSeq hL hd hN β P ω x₀ A lay m) v u ≤
      (extLayerBox hL hd hN β P ω x₀ A_big (lay m) * extSegBoxSeq hL hd hN β P ω x₀ A_big lay m) v u
    simp only [Matrix.mul_apply]
    apply Finset.sum_le_sum; intro z _
    have hlayer_le : extLayerBox hL hd hN β P ω x₀ A (lay m) v z ≤
        extLayerBox hL hd hN β P ω x₀ A_big (lay m) v z := by
      unfold extLayerBox
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 ⟨hbox h1.1, hbox h1.2⟩
      · exact extLayerMat_nonneg hL hd hN hβ P ω (lay m) v z
      · exact le_rfl
    have hlayer_nn : 0 ≤ extLayerBox hL hd hN β P ω x₀ A_big (lay m) v z := by
      unfold extLayerBox; split_ifs
      · exact extLayerMat_nonneg hL hd hN hβ P ω (lay m) v z
      · exact le_rfl
    exact mul_le_mul hlayer_le (ih z) (extSegBoxSeq_nonneg hL hd hN hβ P ω x₀ A lay m z u) hlayer_nn

set_option maxHeartbeats 1200000 in
/-- Support of `extSegBoxSeq` for `m ≥ 1` lies inside `boxT x₀ A × boxT x₀ A`. -/
lemma extSegBoxSeq_eq_zero_of_not_mem_box {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) {m : ℕ} (hm : 1 ≤ m) {v u : Tor d L}
    (hnot : v ∉ boxT x₀ A ∨ u ∉ boxT x₀ A) :
    extSegBoxSeq hL hd hN β P ω x₀ A lay m v u = 0 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rcases hnot with hv | hu
  · change (extLayerBox hL hd hN β P ω x₀ A (lay m') * extSegBoxSeq hL hd hN β P ω x₀ A lay m') v u = 0
    rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro z _
    simp [extLayerBox, hv]
  · have hadd : extSegBoxSeq hL hd hN β P ω x₀ A lay (m' + 1) =
        extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (1 + k)) m' *
        extSegBoxSeq hL hd hN β P ω x₀ A lay 1 := by
      rw [Nat.add_comm m' 1]; exact extSegBoxSeq_add hL hd hN β P ω x₀ A lay 1 m'
    rw [hadd, Matrix.mul_apply]; apply Finset.sum_eq_zero; intro z _
    simp [extSegBoxSeq, extLayerBox, hu]

set_option maxHeartbeats 1200000 in
/-- Canonical all-pinned, zero-edge-switch configuration `rwCfg`:
every edge switch is `false` and every soft-pin switch is `true`. -/
def rwCfg {d L N : ℕ} [NeZero L] {hd : 0 < d} : SwCfg d L N hd :=
  fun idx => match idx with
  | Sum.inl _ => false
  | Sum.inr _ => true

set_option maxHeartbeats 1200000 in
lemma blockedAtLayer_rwCfg_empty {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (s : Fin (numLayers d N)) :
    blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) s (rwCfg (d := d) (L := L) (N := N) (hd := hd)) = ∅ := by
  ext x; simp only [Finset.notMem_empty, iff_false]
  intro hmem
  have hblk : ∀ k : ℕ, ((netPerm hL hd hN (rwCfg (hd := hd)) : VNet d L N → VNet d L N)^[k])
      (Sum.inl (s, x)) ∉ softPins d L N ∪ testPins s₀ T₀ :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).2).2
  have hsw_inl : ∀ (s' : Fin (numLayers d N)) (y : Tor d L),
      swPerm hL hd (rwCfg (d := d) (L := L) (N := N) (hd := hd)) (Sum.inl (s', y)) = Sum.inl (s', y) := by
    intro s' y; rfl
  have hsw_inr : ∀ y : Tor d L,
      swPerm hL hd (rwCfg (d := d) (L := L) (N := N) (hd := hd)) (Sum.inr (y, false)) = Sum.inr (y, true) := by
    intro y; rfl
  have hstep_inl : ∀ (s' : Fin (numLayers d N)),
      netPerm hL hd hN (rwCfg (hd := hd)) (Sum.inl (s', x)) =
        if h : s'.val + 1 < numLayers d N then Sum.inl (⟨s'.val + 1, h⟩, x) else Sum.inr (x, false) := by
    intro s'; unfold netPerm; simp only [Equiv.Perm.mul_apply, hsw_inl]; rfl
  have hstep_inr : netPerm hL hd hN (rwCfg (hd := hd)) (Sum.inr (x, false)) = Sum.inr (x, true) := by
    unfold netPerm; simp only [Equiv.Perm.mul_apply, hsw_inr]; rfl
  have hreach : ∀ (k : ℕ) (s' : Fin (numLayers d N)),
      k = numLayers d N - s'.val →
      ((netPerm hL hd hN (rwCfg (hd := hd)) : VNet d L N → VNet d L N)^[k]) (Sum.inl (s', x)) = Sum.inr (x, false) := by
    intro k; induction k with
    | zero => intro s' hk; have := s'.isLt; omega
    | succ k ih =>
      intro s' hk
      rw [Function.iterate_succ_apply, hstep_inl s']
      by_cases hlt : s'.val + 1 < numLayers d N
      · rw [dif_pos hlt]; exact ih ⟨s'.val + 1, hlt⟩ (by dsimp only; omega)
      · rw [dif_neg hlt]; have hk0 : k = 0 := by have := s'.isLt; omega
        subst hk0; rfl
  have hit := hreach (numLayers d N - s.val) s rfl
  have hit1 : ((netPerm hL hd hN (rwCfg (hd := hd)) : VNet d L N → VNet d L N)^[numLayers d N - s.val + 1])
      (Sum.inl (s, x)) = Sum.inr (x, true) := by
    rw [Function.iterate_succ_apply', hit, hstep_inr]
  have hpin : (Sum.inr (x, true) : VNet d L N) ∈ softPins d L N ∪ testPins s₀ T₀ :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
  exact hblk (numLayers d N - s.val + 1) (hit1.symm ▸ hpin)

set_option maxHeartbeats 1200000 in
/-- Under `rwCfg`, `extLayerMat` equals `rwLayerMat` identically. -/
lemma extLayerMat_rwCfg_eq_rwLayerMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (s : Fin (numLayers d N)) :
    extLayerMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) (rwCfg (hd := hd)) s = rwLayerMat hd β s := by
  ext y x; unfold extLayerMat rwLayerMat
  rw [blockedAtLayer_rwCfg_empty hL hd hN s₀ T₀ s]; simp

set_option maxHeartbeats 1200000 in
/-- Ordinary random-walk single-layer box matrix on `boxT x₀ A`. -/
def rwLayerBox {d L N : ℕ} [NeZero L] (hd : 0 < d) (β : ℝ) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) : Matrix (Tor d L) (Tor d L) ℝ :=
  fun y x => if y ∈ boxT x₀ A ∧ x ∈ boxT x₀ A then rwLayerMat hd β s y x else 0

set_option maxHeartbeats 1200000 in
/-- Ordinary random-walk box-killed multi-layer matrix along arbitrary schedule `lay`. -/
def rwSegBoxSeq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (x₀ : Fin d → ℤ) (A : ℝ) (lay : ℕ → Fin (numLayers d N)) (m : ℕ) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  extSegBoxSeq hL hd hN β Finset.univ (rwCfg (hd := hd)) x₀ A lay m

set_option maxHeartbeats 1200000 in
lemma extLayerBox_rwCfg_eq_rwLayerBox {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) :
    extLayerBox hL hd hN β (softPins d L N ∪ testPins s₀ T₀) (rwCfg (hd := hd)) x₀ A s =
      rwLayerBox hd β x₀ A s := by
  ext y x; unfold extLayerBox rwLayerBox; rw [extLayerMat_rwCfg_eq_rwLayerMat]

set_option maxHeartbeats 1200000 in
lemma extLayerBox_univ_eq_rwLayerBox {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) :
    extLayerBox hL hd hN β Finset.univ ω x₀ A s = rwLayerBox hd β x₀ A s := by
  ext y x; unfold extLayerBox rwLayerBox; rw [extLayerMat_univ_eq_rwLayerMat]

set_option maxHeartbeats 1200000 in
/-- `extSegBoxSeq` for `rwCfg` equals `rwSegBoxSeq` identically. -/
lemma extSegBoxSeq_rwCfg_eq_rwSegBoxSeq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (m : ℕ) :
    extSegBoxSeq hL hd hN β (softPins d L N ∪ testPins s₀ T₀) (rwCfg (hd := hd)) x₀ A lay m =
      rwSegBoxSeq hL hd hN β x₀ A lay m := by
  unfold rwSegBoxSeq
  induction m with
  | zero => rfl
  | succ m ih =>
    change extLayerBox hL hd hN β (softPins d L N ∪ testPins s₀ T₀) (rwCfg (hd := hd)) x₀ A (lay m) *
        extSegBoxSeq hL hd hN β (softPins d L N ∪ testPins s₀ T₀) (rwCfg (hd := hd)) x₀ A lay m =
      extLayerBox hL hd hN β Finset.univ (rwCfg (hd := hd)) x₀ A (lay m) *
        extSegBoxSeq hL hd hN β Finset.univ (rwCfg (hd := hd)) x₀ A lay m
    rw [extLayerBox_rwCfg_eq_rwLayerBox, extLayerBox_univ_eq_rwLayerBox, ih]

set_option maxHeartbeats 1200000 in
/-- `rwCfg` satisfies `GoodExposureD7` unconditionally (0 bad rounds, 0 blocked sites, 0 forced jumps). -/
lemma goodExposureD7_rwCfg {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) {β A C_d7 : ℝ} (hβ1 : 1 ≤ β) (hCd7 : 0 ≤ C_d7)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (x₀ : Fin d → ℤ) :
    GoodExposureD7 bt hL hN β s₀ T₀ x₀ A C_d7 (rwCfg (hd := bt.hd)) := by
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  refine ⟨?_, ?_, ?_⟩
  · have hemp : Finset.univ.filter (fun r : Fin N =>
        ¬ (JumpFreeRound hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) (rwCfg (hd := bt.hd))
            (cycLayer s₀ (2 * d * r.val)) ∧
           nashSparseT (blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀)
            (cycLayer s₀ (2 * d * r.val)) (rwCfg (hd := bt.hd))) x₀ A bt.M_nash (L / 4 + 2))) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
      constructor
      · intro k e _ _; rfl
      · intro z _
        rw [blockedAtLayer_rwCfg_empty]
        have h0 : ((cubeZ x₀ (L / 4 + 2)).filter (fun w => redT (L := L) w ∈ (∅ : Finset (Tor d L)))).filter
            (fun w => rhoZ w z ≤ (bt.M_nash : ℝ)) = ∅ := by ext w; simp
        rw [h0, Finset.card_empty]; have := bt.hd; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · intro s z _ r hr1
    rw [blockedAtLayer_rwCfg_empty]
    have h0 : (cubeZ x₀ (Nat.floor (A + 1))).filter (fun w => rhoZ w z ≤ r ∧ redT (L := L) w ∈ (∅ : Finset (Tor d L))) = ∅ := by
      ext w; simp
    rw [h0, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ 1 + r / Real.sqrt β := by positivity
    exact mul_nonneg (mul_nonneg hCd7 (Real.rpow_nonneg hβ0.le _)) (pow_nonneg this _)
  · intro s R_u _ z _ r hr1
    have hsum0 : ∑ i ∈ Finset.range (2 * d * R_u),
        (((cubeZ x₀ (Nat.floor (A + 1))).filter (fun w =>
          rhoZ w z ≤ r ∧
          (rwCfg (hd := bt.hd)) (Sum.inl (edgeSwOf hL bt.hd (cycLayer (cycLayer s₀ (2 * d * s.val)) i) (redT w))) = true ∧
          (redT (L := L) w ∈ blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) (cycLayer (cycLayer s₀ (2 * d * s.val)) i) (rwCfg (hd := bt.hd)) ∨
           mate (layerM bt.hd (cycLayer (cycLayer s₀ (2 * d * s.val)) i)) (redT (L := L) w) ∈
             blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) (cycLayer (cycLayer s₀ (2 * d * s.val)) i) (rwCfg (hd := bt.hd))))).card : ℝ) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have h0 : (cubeZ x₀ (Nat.floor (A + 1))).filter (fun w =>
          rhoZ w z ≤ r ∧
          (rwCfg (hd := bt.hd)) (Sum.inl (edgeSwOf hL bt.hd (cycLayer (cycLayer s₀ (2 * d * s.val)) i) (redT w))) = true ∧
          (redT (L := L) w ∈ blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) (cycLayer (cycLayer s₀ (2 * d * s.val)) i) (rwCfg (hd := bt.hd)) ∨
           mate (layerM bt.hd (cycLayer (cycLayer s₀ (2 * d * s.val)) i)) (redT (L := L) w) ∈
             blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) (cycLayer (cycLayer s₀ (2 * d * s.val)) i) (rwCfg (hd := bt.hd)))) = ∅ := by
        ext w; simp [rwCfg]
      rw [h0, Finset.card_empty, Nat.cast_zero]
    rw [hsum0]
    have : 0 ≤ 1 + r / Real.sqrt β := by positivity
    exact mul_nonneg (mul_nonneg hCd7 (Real.rpow_nonneg hβ0.le _)) (pow_nonneg this _)

end
end TothOCW
