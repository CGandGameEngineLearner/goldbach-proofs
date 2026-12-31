import Conjectures.EdgePublic.TothQuantitativePrefixLaw

/-!
# Local Finite-Volume Contact Rates and Convergence to Infinite-Volume Constants

Defines the finite-volume local edge predicates `isSameLoc`, `isMixHalf`, `isMixLoc`
and their finite-volume probabilities `rho_L`, `mixHalf_L`, `twoMix_L`.
Proves:
1. Full torus symmetry (translation, coordinate permutation, and midpoint reflection),
   giving `twoMix_L = 2 * mixHalf_L` and edge-independence of `isEffEdge`, `isSameLoc`, `isMixLoc`.
2. Quantitative convergence of `(eta_L, lambda_L, rho_L, twoMix_L)` to `(η, lam, rho, 2 * mix)`
   at rate `O(Z_fn(V)^(-chi_exp d))` together with `1 / 8 ≤ η ≤ 1` and `|lam|, |rho|, |mix| ≤ 1`.
-/

namespace Conjectures.EdgePublic.TothBridgeContactMeasures.LocalRates

open MeasureTheory Finset TothCapstone
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel WindowParamsQ31 BallDecouplingQ31 LocalRateAndBoxQ3 CycleWindowQ14
open BoxVarianceQ5 NearestArcPrep NearestArcTail SparsityBootstrap PoissonInsertion
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30
open Usha411
open scoped Classical

noncomputable section

/-- Local same-long-cycle edge event: both endpoints have cycle length `> a_h` and
a directed arc of length `∈ [1, a_h]` connects them in at least one direction. -/
def isSameLoc (d l a_h : ℕ) (σ : Equiv.Perm (X d l)) (e : E d l) : Prop :=
  let x := e.1
  let y := x + eVecT d (l + 3) e.2
  a_h < len d l σ x ∧ a_h < len d l σ y ∧
    ((∃ j : ℕ, 1 ≤ j ∧ j ≤ a_h ∧ (σ : X d l → X d l)^[j] x = y) ∨
     (∃ j : ℕ, 1 ≤ j ∧ j ≤ a_h ∧ (σ : X d l → X d l)^[j] y = x))

/-- Ordered mixed-cycle edge event: `x` has cycle length `> a_h` and `y` has cycle length `≤ a_h`. -/
def isMixHalf (d l a_h : ℕ) (σ : Equiv.Perm (X d l)) (e : E d l) : Prop :=
  let x := e.1
  let y := x + eVecT d (l + 3) e.2
  a_h < len d l σ x ∧ len d l σ y ≤ a_h

/-- Unordered mixed-cycle edge event: one endpoint has cycle length `> a_h` and the other `≤ a_h`. -/
def isMixLoc (d l a_h : ℕ) (σ : Equiv.Perm (X d l)) (e : E d l) : Prop :=
  let x := e.1
  let y := x + eVecT d (l + 3) e.2
  (a_h < len d l σ x ∧ len d l σ y ≤ a_h) ∨
  (len d l σ x ≤ a_h ∧ a_h < len d l σ y)

/-- Finite-volume local same-cycle rate `ρ_L(a) = P(isSameLoc (a_loc l) σ (0, e_0))`. -/
def rho_L (d l : ℕ) (hd : 1 ≤ d) (a : ℝ) : ℝ :=
  avg d l a (fun σ => if isSameLoc d l (a_loc l) σ (0, ⟨0, hd⟩) then (1 : ℝ) else 0)

/-- Finite-volume ordered mixed-cycle rate `mixHalf_L(a) = P(isMixHalf (a_loc l) σ (0, e_0))`. -/
def mixHalf_L (d l : ℕ) (hd : 1 ≤ d) (a : ℝ) : ℝ :=
  avg d l a (fun σ => if isMixHalf d l (a_loc l) σ (0, ⟨0, hd⟩) then (1 : ℝ) else 0)

/-- Finite-volume unordered mixed-cycle rate `twoMix_L(a) = P(isMixLoc (a_loc l) σ (0, e_0))`. -/
def twoMix_L (d l : ℕ) (hd : 1 ≤ d) (a : ℝ) : ℝ :=
  avg d l a (fun σ => if isMixLoc d l (a_loc l) σ (0, ⟨0, hd⟩) then (1 : ℝ) else 0)

/-! ### Conjugation and Reflection Symmetries on the Finite Torus -/

lemma iterate_conj_apply {α : Type*} (σ ρ : Equiv.Perm α) (x : α) (j : ℕ) :
    ((ρ * σ * ρ⁻¹ : Equiv.Perm α) : α → α)^[j] (ρ x) = ρ ((σ : α → α)^[j] x) := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [Equiv.Perm.mul_apply]

lemma isSameLoc_conj_iff {d l a_h : ℕ} (σ ρ : Equiv.Perm (X d l)) (e e' : E d l)
    (h1 : ρ e.1 = e'.1) (h2 : ρ (e.1 + eVecT d (l + 3) e.2) = e'.1 + eVecT d (l + 3) e'.2) :
    isSameLoc d l a_h (ρ * σ * ρ⁻¹) e' ↔ isSameLoc d l a_h σ e := by
  unfold isSameLoc
  dsimp only
  have hl1 : len d l (ρ * σ * ρ⁻¹) e'.1 = len d l σ e.1 := by rw [← h1, len_conj]
  have hl2 : len d l (ρ * σ * ρ⁻¹) (e'.1 + eVecT d (l + 3) e'.2) =
      len d l σ (e.1 + eVecT d (l + 3) e.2) := by rw [← h2, len_conj]
  rw [hl1, hl2]
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ ?_
  · refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← h2, ← h1, iterate_conj_apply]; exact ρ.injective.eq_iff
  · refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← h2, ← h1, iterate_conj_apply]; exact ρ.injective.eq_iff

lemma isMixHalf_conj_iff {d l a_h : ℕ} (σ ρ : Equiv.Perm (X d l)) (e e' : E d l)
    (h1 : ρ e.1 = e'.1) (h2 : ρ (e.1 + eVecT d (l + 3) e.2) = e'.1 + eVecT d (l + 3) e'.2) :
    isMixHalf d l a_h (ρ * σ * ρ⁻¹) e' ↔ isMixHalf d l a_h σ e := by
  unfold isMixHalf
  dsimp only
  have hl1 : len d l (ρ * σ * ρ⁻¹) e'.1 = len d l σ e.1 := by rw [← h1, len_conj]
  have hl2 : len d l (ρ * σ * ρ⁻¹) (e'.1 + eVecT d (l + 3) e'.2) =
      len d l σ (e.1 + eVecT d (l + 3) e.2) := by rw [← h2, len_conj]
  rw [hl1, hl2]

lemma isMixLoc_conj_iff {d l a_h : ℕ} (σ ρ : Equiv.Perm (X d l)) (e e' : E d l)
    (h1 : ρ e.1 = e'.1) (h2 : ρ (e.1 + eVecT d (l + 3) e.2) = e'.1 + eVecT d (l + 3) e'.2) :
    isMixLoc d l a_h (ρ * σ * ρ⁻¹) e' ↔ isMixLoc d l a_h σ e := by
  unfold isMixLoc
  dsimp only
  have hl1 : len d l (ρ * σ * ρ⁻¹) e'.1 = len d l σ e.1 := by rw [← h1, len_conj]
  have hl2 : len d l (ρ * σ * ρ⁻¹) (e'.1 + eVecT d (l + 3) e'.2) =
      len d l σ (e.1 + eVecT d (l + 3) e.2) := by rw [← h2, len_conj]
  rw [hl1, hl2]

/-- Point reflection `x ↦ c - x` on the torus `X d l`. -/
def reflX {d l : ℕ} (c : X d l) : Equiv.Perm (X d l) where
  toFun x := c - x
  invFun x := c - x
  left_inv x := sub_sub_cancel c x
  right_inv x := sub_sub_cancel c x

/-- Induced reflection on torus edges preserving the pair of endpoints of each edge. -/
def reflE {d l : ℕ} (c : X d l) : Equiv.Perm (E d l) where
  toFun e := (c - (e.1 + eVecT d (l + 3) e.2), e.2)
  invFun e := (c - (e.1 + eVecT d (l + 3) e.2), e.2)
  left_inv e := by
    ext i
    · change (c - (c - (e.1 + eVecT d (l + 3) e.2) + eVecT d (l + 3) e.2)) i = e.1 i
      simp only [Pi.sub_apply, Pi.add_apply]; abel
    · rfl
  right_inv e := by
    ext i
    · change (c - (c - (e.1 + eVecT d (l + 3) e.2) + eVecT d (l + 3) e.2)) i = e.1 i
      simp only [Pi.sub_apply, Pi.add_apply]; abel
    · rfl

private lemma step_eq_swap_eVecT {d l : ℕ} (e : E d l) :
    step d l e = Equiv.swap e.1 (e.1 + eVecT d (l + 3) e.2) := by
  ext x i
  have htip : (fun j => e.1 j + if j = e.2 then (1 : ZMod (l + 3)) else 0) =
      e.1 + eVecT d (l + 3) e.2 := by
    funext j; simp [eVecT]
  unfold step
  rw [htip]

lemma step_reflE {d l : ℕ} (c : X d l) (e : E d l) :
    step d l (reflE c e) = reflX c * step d l e * (reflX c)⁻¹ := by
  ext x
  have h1 : (reflE c e).1 = reflX c (e.1 + eVecT d (l + 3) e.2) := rfl
  have h2 : (reflE c e).1 + eVecT d (l + 3) (reflE c e).2 = reflX c e.1 := by
    change (c - (e.1 + eVecT d (l + 3) e.2)) + eVecT d (l + 3) e.2 = c - e.1
    abel
  rw [step_eq_swap_eVecT, step_eq_swap_eVecT, h2, h1]
  simp only [Equiv.Perm.mul_apply]
  have hsymm : (reflX c)⁻¹ x = reflX c x := rfl
  rw [hsymm]
  have hinv : ∀ u : X d l, reflX c (reflX c u) = u := fun u => sub_sub_cancel c u
  by_cases hx1 : x = reflX c e.1
  · subst hx1; rw [hinv, Equiv.swap_apply_right, Equiv.swap_apply_left]
  · by_cases hx2 : x = reflX c (e.1 + eVecT d (l + 3) e.2)
    · subst hx2; rw [hinv, Equiv.swap_apply_left, Equiv.swap_apply_right]
    · have hy1 : reflX c x ≠ e.1 := fun h => hx1 (by rw [← h, hinv])
      have hy2 : reflX c x ≠ e.1 + eVecT d (l + 3) e.2 := fun h => hx2 (by rw [← h, hinv])
      rw [Equiv.swap_apply_of_ne_of_ne hx2 hx1, Equiv.swap_apply_of_ne_of_ne hy1 hy2, hinv]

lemma list_prod_reflE {d l : ℕ} (c : X d l) (L : List (E d l)) :
    (L.map fun e => step d l (reflE c e)).prod =
      reflX c * (L.map (step d l)).prod * (reflX c)⁻¹ := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, step_reflE, ih]
    group

lemma twoMix_L_eq_two_mul_mixHalf_L {d l : ℕ} (hd : 1 ≤ d) (a : ℝ) :
    twoMix_L d l hd a = 2 * mixHalf_L d l hd a := by
  let i0 : Fin d := ⟨0, hd⟩
  let y : X d l := eVecT d (l + 3) i0
  have hsplit : (fun σ : Equiv.Perm (X d l) =>
      if isMixLoc d l (a_loc l) σ (0, i0) then (1 : ℝ) else 0) =
      (fun σ => (if isMixHalf d l (a_loc l) σ (0, i0) then (1 : ℝ) else 0) +
        (if len d l σ 0 ≤ a_loc l ∧ a_loc l < len d l σ y then (1 : ℝ) else 0)) := by
    funext σ
    unfold isMixLoc isMixHalf
    dsimp only [zero_add]
    by_cases h1 : a_loc l < len d l σ 0
    · by_cases h2 : len d l σ y ≤ a_loc l
      · have hn1 : ¬ len d l σ 0 ≤ a_loc l := by omega
        have hn2 : ¬ a_loc l < len d l σ y := by omega
        simp [h1, h2, hn1, hn2, y]
      · have h2' : a_loc l < len d l σ y := by omega
        have hn1 : ¬ len d l σ 0 ≤ a_loc l := by omega
        simp [h1, h2, hn1, h2', y]
    · have h1' : len d l σ 0 ≤ a_loc l := by omega
      by_cases h2 : a_loc l < len d l σ y
      · simp [h1, h1', h2, y]
      · simp [h1, h1', h2, y]
  have hrefl : avg d l a (fun σ => if len d l σ 0 ≤ a_loc l ∧ a_loc l < len d l σ y then (1 : ℝ) else 0) =
      mixHalf_L d l hd a := by
    unfold mixHalf_L
    rw [avg_eq_seqAvg, avg_eq_seqAvg,
      ← seqAvg_relabel (reflE y) a
        (fun n w => if len d l (net d l n w) 0 ≤ a_loc l ∧ a_loc l < len d l (net d l n w) y then (1 : ℝ) else 0)]
    apply congrArg (seqAvg d l a)
    funext n w
    have hnet : net d l n (fun t => reflE y (w t)) =
        reflX y * net d l n w * (reflX y)⁻¹ := by
      simpa only [net, List.map_map, Function.comp_def] using
        list_prod_reflE y ((List.finRange n).map w)
    rw [hnet]
    have hl0 : len d l (reflX y * net d l n w * (reflX y)⁻¹) 0 = len d l (net d l n w) y := by
      have h := len_conj d l (net d l n w) (reflX y) y
      have h0 : reflX y y = 0 := sub_self y
      rwa [h0] at h
    have hly : len d l (reflX y * net d l n w * (reflX y)⁻¹) y = len d l (net d l n w) 0 := by
      have h := len_conj d l (net d l n w) (reflX y) 0
      have hy0 : reflX y 0 = y := sub_zero y
      rwa [hy0] at h
    rw [hl0, hly]
    have hiff : (len d l (net d l n w) y ≤ a_loc l ∧ a_loc l < len d l (net d l n w) 0) ↔
        isMixHalf d l (a_loc l) (net d l n w) (0, i0) := by
      unfold isMixHalf; dsimp only; rw [zero_add]; exact and_comm
    simp only [hiff]; rfl
  unfold twoMix_L
  rw [hsplit, avg_add, hrefl]
  unfold mixHalf_L
  ring

private lemma avg_edge_eq_zero_dir {d l : ℕ} (hd : 1 ≤ d) (a : ℝ)
    (P : Equiv.Perm (X d l) → E d l → Prop)
    (hconj : ∀ (σ ρ : Equiv.Perm (X d l)) (e e' : E d l),
      ρ e.1 = e'.1 → ρ (e.1 + eVecT d (l + 3) e.2) = e'.1 + eVecT d (l + 3) e'.2 →
      (P (ρ * σ * ρ⁻¹) e' ↔ P σ e))
    (e : E d l) :
    avg d l a (fun σ => if P σ e then (1 : ℝ) else 0) =
      avg d l a (fun σ => if P σ (0, ⟨0, hd⟩) then (1 : ℝ) else 0) := by
  -- Step 1: Translate `e.1` to `0`:
  have htrans : avg d l a (fun σ => if P σ e then (1 : ℝ) else 0) =
      avg d l a (fun σ => if P σ (0, e.2) then (1 : ℝ) else 0) := by
    rw [← avg_translate d l a e.1 (fun σ => if P σ e then (1 : ℝ) else 0)]
    apply congrArg (avg d l a); funext σ
    have h1 : (Equiv.addRight e.1) (0 : X d l) = e.1 := zero_add e.1
    have h2 : (Equiv.addRight e.1) (0 + eVecT d (l + 3) e.2) = e.1 + eVecT d (l + 3) e.2 := by
      change (0 + eVecT d (l + 3) e.2) + e.1 = e.1 + eVecT d (l + 3) e.2; abel
    have hiff := hconj σ (Equiv.addRight e.1) (0, e.2) e h1 h2
    simp only [hiff]
  rw [htrans]
  -- Step 2: Swap axis `e.2` with `⟨0, hd⟩`:
  let j0 : Fin d := ⟨0, hd⟩
  let ρ := Equiv.swap j0 e.2
  let A := coordSwapX (l := l) ρ
  have hdir : ρ⁻¹ j0 = e.2 := by simp [ρ]
  have hv : A (0 + eVecT d (l + 3) j0) = 0 + eVecT d (l + 3) e.2 := by
    simp only [A, zero_add, coordSwapX_eVecT, hdir]
  rw [avg_eq_seqAvg, avg_eq_seqAvg,
    ← seqAvg_relabel (coordSwapE (l := l) ρ) a
      (fun n w => if P (net d l n w) (0, e.2) then (1 : ℝ) else 0)]
  apply congrArg (seqAvg d l a); funext n w
  have hnet : net d l n (fun t => coordSwapE ρ (w t)) =
      A * net d l n w * (A : Equiv.Perm (X d l))⁻¹ := by
    simpa only [net, A, List.map_map, Function.comp_def] using
      list_prod_coordSwapE ρ ((List.finRange n).map w)
  rw [hnet]
  have hiff := hconj (net d l n w) A (0, j0) (0, e.2) (coordSwapX_zero ρ) hv
  simp only [hiff]
  rfl

lemma avg_isEffEdge_eq_lambda_L {d l : ℕ} (hd : 1 ≤ d) (a : ℝ) (e : E d l) :
    avg d l a (fun σ => if isEffEdge d l (a_loc l) σ e then (1 : ℝ) else 0) =
      lambda_L d l hd a :=
  avg_edge_eq_zero_dir hd a (fun σ e' => isEffEdge d l (a_loc l) σ e')
    (fun σ ρ e1 e2 h1 h2 => isEffEdge_conj_iff σ ρ e1 e2 h1 h2) e

lemma avg_isSameLoc_eq_rho_L {d l : ℕ} (hd : 1 ≤ d) (a : ℝ) (e : E d l) :
    avg d l a (fun σ => if isSameLoc d l (a_loc l) σ e then (1 : ℝ) else 0) =
      rho_L d l hd a :=
  avg_edge_eq_zero_dir hd a (fun σ e' => isSameLoc d l (a_loc l) σ e')
    (fun σ ρ e1 e2 h1 h2 => isSameLoc_conj_iff σ ρ e1 e2 h1 h2) e

lemma avg_isMixHalf_eq_mixHalf_L {d l : ℕ} (hd : 1 ≤ d) (a : ℝ) (e : E d l) :
    avg d l a (fun σ => if isMixHalf d l (a_loc l) σ e then (1 : ℝ) else 0) =
      mixHalf_L d l hd a :=
  avg_edge_eq_zero_dir hd a (fun σ e' => isMixHalf d l (a_loc l) σ e')
    (fun σ ρ e1 e2 h1 h2 => isMixHalf_conj_iff σ ρ e1 e2 h1 h2) e

lemma avg_isMixLoc_eq_twoMix_L {d l : ℕ} (hd : 1 ≤ d) (a : ℝ) (e : E d l) :
    avg d l a (fun σ => if isMixLoc d l (a_loc l) σ e then (1 : ℝ) else 0) =
      twoMix_L d l hd a :=
  avg_edge_eq_zero_dir hd a (fun σ e' => isMixLoc d l (a_loc l) σ e')
    (fun σ ρ e1 e2 h1 h2 => isMixLoc_conj_iff σ ρ e1 e2 h1 h2) e

/-! ### Quantitative Convergence to Infinite-Volume Constants `(η, lam, rho, 2 * mix)` -/

private lemma lamSameLoc {d l k : ℕ} (i : Fin d) (σ : Equiv.Perm (X d l)) :
    isSameLoc d l k σ (0, i) ↔
      lamBrief σ k 0 0 ∧ lamBrief σ k (eVecT d (l + 3) i) (eVecT d (l + 3) i) ∧
      (¬ lamBrief σ k 0 (eVecT d (l + 3) i) ∨ ¬ lamBrief σ k (eVecT d (l + 3) i) 0) := by
  simp only [isSameLoc, zero_add, lt_len_iff_iter_ne, lamBrief]
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ ?_
  · constructor
    · rintro ⟨j, hj1, hjk, heq⟩ hall; exact hall j (by omega) hjk heq
    · intro hnot; push Not at hnot; rcases hnot with ⟨j, hj0, hjk, heq⟩; exact ⟨j, by omega, hjk, heq⟩
  · constructor
    · rintro ⟨j, hj1, hjk, heq⟩ hall; exact hall j (by omega) hjk heq
    · intro hnot; push Not at hnot; rcases hnot with ⟨j, hj0, hjk, heq⟩; exact ⟨j, by omega, hjk, heq⟩

private lemma lamMixHalfLoc {d l k : ℕ} (i : Fin d) (σ : Equiv.Perm (X d l)) :
    isMixHalf d l k σ (0, i) ↔
      lamBrief σ k 0 0 ∧ ¬ lamBrief σ k (eVecT d (l + 3) i) (eVecT d (l + 3) i) := by
  simp only [isMixHalf, zero_add, lt_len_iff_iter_ne, lamBrief]
  refine and_congr_right fun _ => ?_
  rw [← not_lt, lt_len_iff_iter_ne]
  rfl

private def lamSameInf {d : ℕ} (ν : Equiv.Perm (Lat d)) (y : Lat d) : Prop :=
  (lamAvoid ν 0 0 ∧ lamAvoid ν y y ∧ ∃ j : ℕ, ((ν : Lat d → Lat d)^[j]) 0 = y) ∨
  (lamAvoid ν 0 0 ∧ lamAvoid ν y y ∧ ∃ j : ℕ, ((ν : Lat d → Lat d)^[j]) y = 0)

private def lamMixHalfInf {d : ℕ} (ν : Equiv.Perm (Lat d)) (y : Lat d) : Prop :=
  lamAvoid ν 0 0 ∧ ¬ lamAvoid ν y y

private lemma lamSameInf_iff {d : ℕ} (ν : Equiv.Perm (Lat d)) (y : Lat d) (hy : y ≠ 0) :
    lamSameInf ν y ↔
      lamAvoid ν 0 0 ∧ lamAvoid ν y y ∧ (¬ lamAvoid ν 0 y ∨ ¬ lamAvoid ν y 0) := by
  unfold lamSameInf lamAvoid
  constructor
  · rintro (⟨h0, hy', j, heq⟩ | ⟨h0, hy', j, heq⟩)
    · refine ⟨h0, hy', Or.inl fun hall => ?_⟩
      cases j with
      | zero => exact hy heq.symm
      | succ k => exact hall (k + 1) (Nat.succ_pos k) heq
    · refine ⟨h0, hy', Or.inr fun hall => ?_⟩
      cases j with
      | zero => exact hy heq
      | succ k => exact hall (k + 1) (Nat.succ_pos k) heq
  · rintro ⟨h0, hy', hnot | hnot⟩
    · push Not at hnot; rcases hnot with ⟨j, _, heq⟩; exact Or.inl ⟨h0, hy', j, heq⟩
    · push Not at hnot; rcases hnot with ⟨j, _, heq⟩; exact Or.inr ⟨h0, hy', j, heq⟩

private lemma lamNot {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Ω → Prop} {s : ℝ}
    (h : μ.real {ω | ¬ (A ω ↔ B ω)} ≤ s) :
    μ.real {ω | ¬ (¬ A ω ↔ ¬ B ω)} ≤ s := by
  refine (measureReal_mono ?_).trans h
  intro ω hω hab; exact hω (not_congr hab)

private lemma lamOr {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B C D : Ω → Prop} {s t : ℝ}
    (h : μ.real {ω | ¬ (A ω ↔ B ω)} ≤ s) (h' : μ.real {ω | ¬ (C ω ↔ D ω)} ≤ t) :
    μ.real {ω | ¬ (A ω ∨ C ω ↔ B ω ∨ D ω)} ≤ s + t := by
  refine (measureReal_mono (s₂ := {ω | ¬ (A ω ↔ B ω)} ∪ {ω | ¬ (C ω ↔ D ω)}) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add h h'))
  intro ω hω
  by_cases hab : A ω ↔ B ω
  · exact .inr (fun hcd => hω (or_congr hab hcd))
  · exact .inl hab

private lemma rhoMixFinish {d l : ℕ} (hd : 1 ≤ d) (i : Fin d) (β : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Equiv.Perm (X d l)) (ν : Ω → Equiv.Perm (Lat d))
    (hlaw : ∀ P : Equiv.Perm (X d l) → Prop, μ.real {ω | P (p ω)} ≤
      avg d l β (fun σ => if P σ then (1 : ℝ) else 0))
    {B : ℝ} (hat : ∀ x z : Lat d, (x = 0 ∨ x = lamTip i) → (z = 0 ∨ z = lamTip i) →
      μ.real {ω | ¬ (lamBrief (p ω) (a_loc l) (red (l + 3) x) (red (l + 3) z)
        ↔ lamAvoid (ν ω) x z)} ≤ B) :
    |rho_L d l hd β - μ.real {ω | lamSameInf (ν ω) (lamTip i)}| ≤ 4 * B ∧
    |mixHalf_L d l hd β - μ.real {ω | lamMixHalfInf (ν ω) (lamTip i)}| ≤ 2 * B := by
  have hzero := hat 0 0 (.inl rfl) (.inl rfl)
  have hyy := hat (lamTip i) (lamTip i) (.inr rfl) (.inr rfl)
  have h0y := hat 0 (lamTip i) (.inl rfl) (.inr rfl)
  have hy0 := hat (lamTip i) 0 (.inr rfl) (.inl rfl)
  have hy : lamTip i ≠ 0 := by
    intro he; simpa [lamTip] using congrFun he i
  have hv := lamRed (l := l) i
  simp only [hv.1, hv.2] at hzero hyy h0y hy0
  constructor
  · have hrot : rho_L d l hd β =
        avg d l β (fun σ => if isSameLoc d l (a_loc l) σ (0, i) then (1 : ℝ) else 0) :=
      (avg_isSameLoc_eq_rho_L hd β (0, i)).symm
    rw [hrot, lamLaw μ β p hlaw (fun σ => isSameLoc d l (a_loc l) σ (0, i))]
    apply UshaCut.close_prob
    simp only [Set.mem_ofPred_eq, lamSameLoc, lamSameInf_iff _ _ hy]
    have hh := lamBoth hzero (lamBoth hyy (lamOr (lamNot h0y) (lamNot hy0)))
    exact hh.trans (by linarith)
  · have hrot : mixHalf_L d l hd β =
        avg d l β (fun σ => if isMixHalf d l (a_loc l) σ (0, i) then (1 : ℝ) else 0) :=
      (avg_isMixHalf_eq_mixHalf_L hd β (0, i)).symm
    rw [hrot, lamLaw μ β p hlaw (fun σ => isMixHalf d l (a_loc l) σ (0, i))]
    apply UshaCut.close_prob
    simp only [Set.mem_ofPred_eq, lamMixHalfLoc, lamMixHalfInf]
    have hh := lamBoth hzero (lamNot hyy)
    exact hh.trans (by linarith)

private lemma rhoMixWitness {d l : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hb : β₀_Q5 d ≤ β)
    (hβ : 0 < β) (hM : β ≤ M) (hd₀ : 0 < d)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (ν : Ω → Equiv.Perm (Lat d)) (hν : ∀ᵐ ω ∂μ, ν ω = πInf bells β hβ hd₀ hRange ω)
    (i : Fin d) (hvol : 2 * (a_loc l * a_loc l + 4) ≤ l + 3) :
    let k := a_loc l
    let D := 4 * (6 * C_win_up d M * Φ_fn d k +
      (2 * (k : ℝ) ^ 2 + 5) ^ d * ((2 * (d : ℝ) * β) ^ k / (k.factorial : ℝ)))
    |rho_L d l hd₀ β - μ.real {ω | lamSameInf (ν ω) (lamTip i)}| ≤ D ∧
    |twoMix_L d l hd₀ β - 2 * μ.real {ω | lamMixHalfInf (ν ω) (lamTip i)}| ≤ D := by
  intro k D
  have hk : 4 ≤ k := a_loc_ge_4 l
  have hpos : ∀ x : Lat d, (x = 0 ∨ x = lamTip i) → ∀ j, (x j).natAbs ≤ 1 := by
    rintro x (rfl | rfl) j
    · simp
    · unfold lamTip; split <;> simp
  have hfin := rhoMixFinish hd₀ i β μ (contTorusPerm bells β (l + 3) hd₀) ν
    (fun P => UshaTail.prob_by_avg hβ hd₀ μ bells hRange hMeas hPois l P)
    (B := 6 * C_win_up d M * Φ_fn d k + (2 * (k : ℝ) ^ 2 + 5) ^ d *
      ((2 * (d : ℝ) * β) ^ k / (k.factorial : ℝ))) (fun x z hx hz => by
      refine lamControl hβ hd₀ μ bells hRange hMeas hPois ν hν hvol x z (hpos x hx) (hpos z hz) ?_
      by_cases he : x = z
      · subst z
        exact UshaPair.late_same hd hb hβ hd₀ μ bells hRange hMeas hPois ν hν k hk hM x
      · refine UshaPair.late_pair hd hb hβ hd₀ μ bells hRange hMeas hPois ν hν k hk hM i x z ?_
        change (x = 0 ∧ z = lamTip i) ∨ (x = lamTip i ∧ z = 0)
        rcases hx with hx | hx <;> rcases hz with hz | hz
        · exact (he (hx.trans hz.symm)).elim
        · exact Or.inl ⟨hx, hz⟩
        · exact Or.inr ⟨hx, hz⟩
        · exact (he (hx.trans hz.symm)).elim)
  refine ⟨hfin.1, ?_⟩
  rw [twoMix_L_eq_two_mul_mixHalf_L hd₀ β, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [hfin.2]

/-- Master local-rate convergence theorem: for every `d ≥ 3` and `M : ℝ`, all four finite-volume
rates `(eta_L, lambda_L, rho_L, twoMix_L)` converge quantitatively to `(η, lam, rho, 2 * mix)`
at rate `O(Z_fn(V)^(-chi_exp d))`, and the infinite-volume constants satisfy `1 / 8 ≤ η ≤ 1`
and `|lam|, |rho|, |mix| ≤ 1`. -/
theorem all_local_rates_conv {d : ℕ} (hd : 3 ≤ d) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (l : ℕ) (β : ℝ),
      N ≤ l → 1 < β → β₀_Q5 d ≤ β → β ≤ M →
      let X := (Fin d → ℤ)
      let E := X × Fin d
      let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
      let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
        (bells : E → Ω → Finset ℝ),
      let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
        ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
      (∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
      (∀ e s t, Measurable (count e s t)) →
      (∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
        (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
        (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
        (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
          ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
      let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
        ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
      let step := fun (ω : Ω) (p r : ℝ × X) =>
        p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
          ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))
      ∀ π : ℝ → Ω → Equiv.Perm X,
      (∀ t x, Measurable (fun ω => π t ω x)) →
      (∀ t : ℝ, 0 ≤ t → t ≤ β →
       μ {ω | ¬ (∀ x y, π t ω x = y ↔
         (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0, x) (a, y) ∧
          ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
      let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
      let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x
      let η := (μ {ω | free ω 0}).toReal
      ∀ i : Fin d,
      let y : X := fun j => if j = i then 1 else 0
      let one := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k 0 = y
      let two := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k y = 0
      let rho := (μ {ω | one ω ∨ two ω}).toReal
      let mix := (μ {ω | free ω 0 ∧ ¬ free ω y}).toReal
      let lam := (μ {ω | free ω 0 ∧ free ω y ∧ ¬ one ω ∧ ¬ two ω}).toReal
      |eta_L d l β - η| ≤ C * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) ∧
      |lambda_L d l (by omega) β - lam| ≤ C * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) ∧
      |rho_L d l (by omega) β - rho| ≤ C * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) ∧
      |twoMix_L d l (by omega) β - 2 * mix| ≤ C * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) ∧
      (1 / 8 : ℝ) ≤ η ∧ η ≤ 1 ∧ |lam| ≤ 1 ∧ |rho| ≤ 1 ∧ |mix| ≤ 1 := by
  obtain ⟨Ce, hCe_pos, Ne, hNe⟩ := Usha411.etaWindow hd M
  obtain ⟨Cl, hCl_pos, Nl, hNl⟩ := Usha411.lambdaRate hd M
  obtain ⟨Nz, hz⟩ := exists_N_Z_fn_ge d hd 1
  let A := Real.exp (2 ^ (5 * d) * (2 * (d : ℝ) * M)) + d
  let W := 6 * |C_win_up d M| + A
  let H := ((8 * d + 1 : ℕ) : ℝ) ^ (d - 2)
  have hA : 0 < A := by unfold A; positivity
  have hW : 0 < W := by unfold W; positivity
  have hH : 0 < H := by unfold H; positivity
  let C_tot : ℝ := Ce + Cl + 4 * W * H
  have hC_pos : 0 < C_tot := by positivity
  -- Choose `Nz_eta` so `C_tot * Z_fn(V)^(-chi_exp d) ≤ 1 / 8`:
  have hchi_pos : 0 < chi_exp d := by
    unfold chi_exp
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_pos (by linarith) (by linarith)
  let Z_req : ℝ := max 1 ((8 * C_tot) ^ (1 / chi_exp d))
  obtain ⟨Nz_eta, hNz_eta⟩ := exists_N_Z_fn_ge d hd Z_req
  -- Choose `N_eta_lo` so `eta_L_bounds` holds (`1 / 4 ≤ eta_L`):
  let B_req : ℝ := max 4 (4 * B_boot d M * (k_boot d M : ℝ))
  let N_tot : ℕ := max (max Ne Nl) (max (max Nz (4 ^ 8)) (max Nz_eta (L₀_Q5 d M + ⌈B_req ^ 2⌉₊ + 16)))
  refine ⟨C_tot, hC_pos, N_tot, ?_⟩
  intro l β hl h1 hb hm X E tip touches Ω m μ hp bells count hr hmeas hpois quiet step
    π hπ hpath orbit free η i y one two rho mix lam
  have hβ : 0 < β := zero_lt_one.trans h1
  have hd₀ : 0 < d := by omega
  have hl_Ne : Ne ≤ l := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hl
  have hl_Nl : Nl ≤ l := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hl
  have hl_Nz : Nz ≤ l := (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)).trans hl
  have hl_48 : 4 ^ 8 ≤ l := (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)).trans hl
  have hl_Nz_eta : Nz_eta ≤ l := (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)).trans hl
  have hl_eta : L₀_Q5 d M + ⌈B_req ^ 2⌉₊ + 16 ≤ l :=
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)).trans hl
  have hZ_pos : 0 < (Z_fn (V d l : ℝ)) ^ (-chi_exp d) :=
    Real.rpow_pos_of_pos (Z_fn_pos (Nat.cast_nonneg _)) _
  -- 1. `etaWindow` + `lambdaRate`:
  have hetaW := hNe l β hl_Ne h1 hb hm
  have hlamR := hNl l β hl_Nl h1 hb hm Ω μ bells hr hmeas hpois π hπ hpath i
  have heta_bd : |eta_L d l β - η| ≤ C_tot * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := by
    have htri : |eta_L d l β - η| ≤ |eta_L d l β - pLong d l (a_loc l) β| + |pLong d l (a_loc l) β - η| :=
      abs_sub_le _ _ _
    have hle : Ce + Cl ≤ C_tot := by dsimp only [C_tot]; linarith [show (0 : ℝ) < 4 * W * H by positivity]
    calc |eta_L d l β - η|
        ≤ (Ce + Cl) * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := by nlinarith [htri, hetaW, hlamR.2]
      _ ≤ C_tot * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := mul_le_mul_of_nonneg_right hle hZ_pos.le
  have hlam_bd : |lambda_L d l hd₀ β - lam| ≤ C_tot * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := by
    have hle : Cl ≤ C_tot := by dsimp only [C_tot]; linarith [show (0 : ℝ) < 4 * W * H by positivity]
    exact hlamR.1.trans (mul_le_mul_of_nonneg_right hle hZ_pos.le)
  -- 2. `rho_L` and `twoMix_L` via `rhoMixWitness`:
  have ha : ∀ᵐ ω ∂μ, π β ω = πInf bells β hβ hd₀ hr ω :=
    ae_iff.mpr (ae_eq_πInf_of_frozen_spec hβ hd₀ μ bells hr hmeas hpois π
      (hpath β hβ.le le_rfl))
  obtain ⟨hv, hk, ht⟩ := lamBounds hd l hl_48
  have hres := rhoMixWitness hd hb hβ hm hd₀ μ bells hr hmeas hpois (π β) ha i hv
  have hφ := lamPhi hd (hz l hl_Nz) hk ht
  let k := a_loc l
  have hcost : 4 * (6 * C_win_up d M * Φ_fn d k +
      (2 * (k : ℝ) ^ 2 + 5) ^ d * ((2 * (d : ℝ) * β) ^ k / (k.factorial : ℝ))) ≤
      C_tot * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := by
    have h4WH_le : 4 * W * H ≤ C_tot := by dsimp only [C_tot]; linarith
    calc _ ≤ 4 * (6 * |C_win_up d M| * Φ_fn d k + A * Φ_fn d k) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
              (Φ_fn_pos d (Nat.cast_nonneg k)).le)
            (lamFast hd (a_loc_ge_4 l) hβ hm)) (by norm_num)
      _ = (4 * W) * Φ_fn d k := by rw [← add_mul, ← mul_assoc]
      _ ≤ (4 * W) * (H * (Z_fn (V d l : ℝ)) ^ (-chi_exp d)) :=
          mul_le_mul_of_nonneg_left hφ (by positivity)
      _ = (4 * W * H) * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := (mul_assoc _ _ _).symm
      _ ≤ C_tot * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := mul_le_mul_of_nonneg_right h4WH_le hZ_pos.le
  have hrho_bd : |rho_L d l hd₀ β - rho| ≤ C_tot * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) :=
    hres.1.trans hcost
  have hmix_bd : |twoMix_L d l hd₀ β - 2 * mix| ≤ C_tot * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) :=
    hres.2.trans hcost
  -- 3. Bounds `1 / 8 ≤ η ≤ 1` and `|lam|, |rho|, |mix| ≤ 1`:
  have hprob_bd : ∀ s : Set Ω, 0 ≤ (μ s).toReal ∧ (μ s).toReal ≤ 1 := fun s =>
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        ((measure_mono (Set.subset_univ s)).trans_eq (by simp))⟩
  have hη_le1 : η ≤ 1 := (hprob_bd {ω | free ω 0}).2
  have hlam_abs : |lam| ≤ 1 := by
    have h := hprob_bd {ω | free ω 0 ∧ free ω y ∧ ¬ one ω ∧ ¬ two ω}
    rw [abs_of_nonneg h.1]; exact h.2
  have hrho_abs : |rho| ≤ 1 := by
    have h := hprob_bd {ω | one ω ∨ two ω}
    rw [abs_of_nonneg h.1]; exact h.2
  have hmix_abs : |mix| ≤ 1 := by
    have h := hprob_bd {ω | free ω 0 ∧ ¬ free ω y}
    rw [abs_of_nonneg h.1]; exact h.2
  have hV_ge_l : (l : ℝ) ≤ (V d l : ℝ) := by
    have h1 : l + 3 ≤ V d l := by
      unfold V; exact Nat.le_self_pow (by omega) (l + 3)
    exact_mod_cast (by omega : l ≤ V d l)
  have hV16 : 16 ≤ V d l := by
    have h1 : l + 3 ≤ V d l := by unfold V; exact Nat.le_self_pow (by omega) (l + 3)
    omega
  have hV_big : (4 * B_boot d M * (k_boot d M : ℝ)) ^ 2 ≤ (V d l : ℝ) := by
    have hB_nn : 0 ≤ 4 * B_boot d M * (k_boot d M : ℝ) := by
      have := p_boot_pos (by linarith : 0 < M)
      have := le_trans zero_le_one (C0_boot_ge_one d)
      unfold B_boot; positivity
    have hle1 : (4 * B_boot d M * (k_boot d M : ℝ)) ^ 2 ≤ B_req ^ 2 :=
      pow_le_pow_left₀ hB_nn (le_max_right _ _) 2
    have hle2 : B_req ^ 2 ≤ (⌈B_req ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hle3 : (⌈B_req ^ 2⌉₊ : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : ⌈B_req ^ 2⌉₊ ≤ l)
    linarith
  have heta_quarter : (1 / 4 : ℝ) ≤ eta_L d l β :=
    (eta_L_bounds hd hb hm (by omega : L₀_Q5 d M ≤ l + 3) hV_big hV16).1
  have hC_eighth : C_tot * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) ≤ 1 / 8 := by
    have hZ_ge : Z_req ≤ Z_fn (V d l : ℝ) := hNz_eta l hl_Nz_eta
    have hZ_ge1 : (8 * C_tot) ^ (1 / chi_exp d) ≤ Z_fn (V d l : ℝ) := (le_max_right _ _).trans hZ_ge
    have hZ_pos' : 0 < Z_fn (V d l : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hZ_ge)
    have hpow : 8 * C_tot ≤ (Z_fn (V d l : ℝ)) ^ (chi_exp d) := by
      have := Real.rpow_le_rpow (by positivity) hZ_ge1 hchi_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hchi_pos.ne', Real.rpow_one] at this
    rw [Real.rpow_neg hZ_pos'.le, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hZ_pos' _) (by norm_num)]
    linarith
  have hη_ge : (1 / 8 : ℝ) ≤ η := by
    have hab := abs_sub_le_iff.mp (heta_bd.trans hC_eighth)
    linarith
  exact ⟨heta_bd, hlam_bd, hrho_bd, hmix_bd, hη_ge, hη_le1, hlam_abs, hrho_abs, hmix_abs⟩

end

end Conjectures.EdgePublic.TothBridgeContactMeasures.LocalRates
