import Conjectures.EdgePublic.TothBridgeContactMeasures.PalmVarianceH

/-!
# Dynamic Contact Weight `L²` Concentration for `W_H_push`

Proves `L²` convergence of the cut-segment contact weights of the pushforward dynamic matrix
`W_H_push` to `lam` (off-diagonal) and `2 * mix` (diagonal):
1. Pushforward identity `endpL = postRunL j * (step (f j) * τ_j) * (postRunL j)⁻¹` (`τ_j = runL j * postRunL j`)
   and exact bell-sum formulas for `W_same_cut (W_H_push)` and `W_diff_cut (W_H_push)`.
2. Exact 4-case transposition analysis for `σ' = step e * τ` off `isBadM d l M_cut τ e`.
3. Bounds on the three error sources: 1-point Palm `badM_frac` via Q14 + Q28, deterministic
   `z`-averaged `cutHit_frac ≤ 4 / k`, and cut-good complement `1_{¬ G_cut}` via `hsqrt_wsq` + `huncut`.
4. Master theorems `seqAvg_W_diff_cut_H_sq_le` and `seqAvg_W_same_cut_H_sq_le`.
-/

namespace Conjectures.EdgePublic.TothBridgeContactMeasures.ContactWeightsH

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel CyclicFourierFejer PoissonInsertion NearestArcPrep NearestArcTail BoxReconnectQ25
open LocalRateAndBoxQ3 CutSegmentQ26 BallDecouplingQ31 WindowGoodEventQ31 WindowParamsQ31
open SparsityBootstrap BoxVarianceQ5 CycleWindowPrep CycleWindowQ14
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open Conjectures.EdgePublic.TothBridgeContactMeasures.ArcMatrixRewire
open Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgSplit
open Conjectures.EdgePublic.TothBridgeContactMeasures.LocalRates
open Conjectures.EdgePublic.TothBridgeContactMeasures.ContactWeightsC
open Conjectures.EdgePublic.TothBridgeContactMeasures.PalmVarianceH
open scoped Classical

noncomputable section

private lemma sq_sub_three_le (a b c d : ℝ) :
    (a - d) ^ 2 ≤ 3 * (a - b) ^ 2 + 3 * (b - c) ^ 2 + 3 * (c - d) ^ 2 := by
  nlinarith [sq_nonneg (a - b - (b - c)), sq_nonneg (a - b - (c - d)), sq_nonneg (b - c - (c - d))]

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast; rw [pow_succ]; linarith

private lemma nat_sq_le_four_pow (n : ℕ) : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
  have h1 := nat_le_two_pow n
  have h2 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma ne_edgeEnd2 {d l : ℕ} (e : E d l) :
    e.1 ≠ edgeEnd2 e := by
  intro h
  have h1 := congrFun h e.2
  simp only [edgeEnd2, Pi.add_apply, eVecT, ↓reduceIte] at h1
  have h2 : (1 : ZMod (l + 3)) = 0 := by
    have hsub := congrArg (fun z : ZMod (l + 3) => z - e.1 e.2) h1.symm
    simpa using hsub
  have : NeZero (l + 3) := ⟨by omega⟩
  have hlt : 1 < l + 3 := by omega
  have hval := congrArg ZMod.val h2
  rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt hlt] at hval
  omega

private lemma step_eq_swap_edgeEnd2 {d l : ℕ} (e : E d l) :
    step d l e = Equiv.swap e.1 (edgeEnd2 e) := rfl

private lemma step_apply_fst_eq_edgeEnd2 {d l : ℕ} (e : E d l) :
    step d l e e.1 = edgeEnd2 e := by
  rw [step_eq_swap_edgeEnd2, Equiv.swap_apply_left]

private lemma step_apply_edgeEnd2_eq_fst {d l : ℕ} (e : E d l) :
    step d l e (edgeEnd2 e) = e.1 := by
  rw [step_eq_swap_edgeEnd2, Equiv.swap_apply_right]

/-! ### Section 1: Pushforward Factorization and Cut-Weight Bell Sums -/

lemma endpL_eq_post_mul_step_mul_runL {d l n : ℕ} (f : Fin n → E d l) (j : Fin n) :
    endpL d l n f = postRunL d l n f j.val * step d l (f j) * runL d l n f j.val := by
  unfold endpL postRunL runL
  have hrange : List.range n = List.range j.val ++ [j.val] ++ (List.range n).drop (j.val + 1) := by
    refine List.ext_getElem ?_ ?_
    · simp; omega
    · intro i h1 h2
      simp only [List.length_range] at h1
      rw [List.getElem_range]
      by_cases hi1 : i < j.val
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_range]
      · by_cases hi2 : i = j.val
        · subst hi2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_drop, List.getElem_range, List.length_append, List.length_range, List.length_singleton]
          omega
  let g : ℕ → Equiv.Perm (X d l) := fun r => if h : r < n then step d l (f ⟨r, h⟩) else 1
  have hgj : g j.val = step d l (f j) := by dsimp only [g]; simp [j.isLt]
  have hmap : (List.range n).map g =
      (List.range j.val).map g ++ [g j.val] ++ ((List.range n).drop (j.val + 1)).map g := by
    conv_lhs => rw [hrange]
    simp [List.map_append]
  have hrev : ((List.range n).map g).reverse =
      (((List.range n).drop (j.val + 1)).map g).reverse ++ [g j.val] ++ ((List.range j.val).map g).reverse := by
    rw [hmap, List.reverse_append, List.reverse_append]; simp [List.append_assoc]
  change ((List.range n).map g).reverse.prod =
    (((List.range n).drop (j.val + 1)).map g).reverse.prod * step d l (f j) *
      ((List.range j.val).map g).reverse.prod
  rw [hrev, List.prod_append, List.prod_append, List.prod_singleton, hgj]

lemma endpL_eq_conj_step_mul_tau {d l n : ℕ} (f : Fin n → E d l) (j : Fin n) :
    endpL d l n f =
      postRunL d l n f j.val * (step d l (f j) * (runL d l n f j.val * postRunL d l n f j.val)) *
        (postRunL d l n f j.val)⁻¹ := by
  rw [endpL_eq_post_mul_step_mul_runL f j]
  group

private lemma W_same_cut_eq_sum_ind {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) (W : X d l → X d l → ℝ) :
    W_same_cut σ T hT W =
      ∑ x : X d l, ∑ y : X d l,
        W x y * (if ∃ r : Fin k, x ∈ inArc σ T hT r ∧ y ∈ inArc σ T hT r then (1 : ℝ) else 0) := by
  unfold W_same_cut
  have hind : ∀ x y : X d l,
      (∑ r : Fin k, if x ∈ inArc σ T hT r ∧ y ∈ inArc σ T hT r then (1 : ℝ) else 0) =
      if ∃ r : Fin k, x ∈ inArc σ T hT r ∧ y ∈ inArc σ T hT r then (1 : ℝ) else 0 := fun x y => by
    by_cases h : ∃ r : Fin k, x ∈ inArc σ T hT r ∧ y ∈ inArc σ T hT r
    · rcases h with ⟨r0, hxr0, hyr0⟩
      rw [ite_eq_left_iff.mpr fun hc => absurd ⟨r0, hxr0, hyr0⟩ hc]
      rw [Finset.sum_eq_single r0]
      · exact ite_eq_left_iff.mpr fun hc => absurd ⟨hxr0, hyr0⟩ hc
      · intro r _ hrne
        exact ite_eq_right_iff.mpr fun ⟨hxr, _⟩ =>
          False.elim (Finset.disjoint_left.mp (inArc_disjoint σ T hT hrne) hxr hxr0)
      · intro hmem; exact absurd (Finset.mem_univ r0) hmem
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc h]
      exact Finset.sum_eq_zero fun r _ => ite_eq_right_iff.mpr fun hr => absurd ⟨r, hr⟩ h
  have hstep : ∀ r : Fin k,
      (∑ x ∈ inArc σ T hT r, ∑ y ∈ inArc σ T hT r, W x y) =
      ∑ x : X d l, ∑ y : X d l, W x y * (if x ∈ inArc σ T hT r ∧ y ∈ inArc σ T hT r then (1 : ℝ) else 0) := fun r => by
    have hf : ∀ A : Finset (X d l), Finset.univ.filter (fun z : X d l => z ∈ A) = A := fun A => by ext z; simp
    calc ∑ x ∈ inArc σ T hT r, ∑ y ∈ inArc σ T hT r, W x y
        = ∑ x : X d l, if x ∈ inArc σ T hT r then ∑ y ∈ inArc σ T hT r, W x y else 0 := by
          rw [← Finset.sum_filter, hf]
      _ = ∑ x : X d l, ∑ y : X d l, W x y * (if x ∈ inArc σ T hT r ∧ y ∈ inArc σ T hT r then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ inArc σ T hT r
          · rw [ite_eq_left_iff.mpr fun hc => absurd hx hc]
            conv_lhs => rw [← hf (inArc σ T hT r), Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : y ∈ inArc σ T hT r
            · rw [ite_eq_left_iff.mpr fun hc => absurd hy hc, ite_eq_left_iff.mpr fun hc => absurd ⟨hx, hy⟩ hc, mul_one]
            · rw [ite_eq_right_iff.mpr fun hc => absurd hc hy, ite_eq_right_iff.mpr fun hc => absurd hc.2 hy, mul_zero]
          · rw [ite_eq_right_iff.mpr fun hc => absurd hc hx]
            symm; exact Finset.sum_eq_zero fun y _ => by
              rw [ite_eq_right_iff.mpr fun hc => absurd hc.1 hx, mul_zero]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, hind]

private lemma W_diff_cut_eq_sum_ind {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) (W : X d l → X d l → ℝ) :
    W_diff_cut σ T hT W =
      ∑ x : X d l, ∑ y : X d l,
        W x y * (if ∃ i r : Fin k, i ≠ r ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT r then (1 : ℝ) else 0) := by
  unfold W_diff_cut
  have hind : ∀ x y : X d l,
      (∑ i : Fin k, ∑ r : Fin k, if i ≠ r ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT r then (1 : ℝ) else 0) =
      if ∃ i r : Fin k, i ≠ r ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT r then (1 : ℝ) else 0 := fun x y => by
    by_cases h : ∃ i r : Fin k, i ≠ r ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT r
    · rcases h with ⟨i0, r0, hir, hxi0, hyr0⟩
      rw [ite_eq_left_iff.mpr fun hc => absurd ⟨i0, r0, hir, hxi0, hyr0⟩ hc]
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single r0]
        · exact ite_eq_left_iff.mpr fun hc => absurd ⟨hir, hxi0, hyr0⟩ hc
        · intro r _ hrne
          exact ite_eq_right_iff.mpr fun ⟨_, _, hyr⟩ =>
            False.elim (Finset.disjoint_left.mp (inArc_disjoint σ T hT hrne) hyr hyr0)
        · intro hmem; exact absurd (Finset.mem_univ r0) hmem
      · intro i _ hine
        exact Finset.sum_eq_zero fun r _ =>
          ite_eq_right_iff.mpr fun ⟨_, hxi, _⟩ =>
            False.elim (Finset.disjoint_left.mp (inArc_disjoint σ T hT hine) hxi hxi0)
      · intro hmem; exact absurd (Finset.mem_univ i0) hmem
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc h]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ =>
        ite_eq_right_iff.mpr fun hir => absurd ⟨i, r, hir⟩ h
  have hstep : ∀ i : Fin k,
      (∑ r ∈ (Finset.univ : Finset (Fin k)).erase i, ∑ x ∈ inArc σ T hT i, ∑ y ∈ inArc σ T hT r, W x y) =
      ∑ r : Fin k, ∑ x : X d l, ∑ y : X d l,
        W x y * (if i ≠ r ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT r then (1 : ℝ) else 0) := fun i => by
    have herase : (Finset.univ : Finset (Fin k)).erase i = Finset.univ.filter (fun r : Fin k => r ≠ i) := by
      ext r; simp
    rw [herase, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hri : r = i
    · subst hri
      rw [ite_eq_right_iff.mpr fun hc => absurd rfl hc]
      symm; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        rw [ite_eq_right_iff.mpr fun hc => absurd rfl hc.1, mul_zero]
    · have hir : i ≠ r := Ne.symm hri
      rw [ite_eq_left_iff.mpr fun hc => absurd hri hc]
      have hf : ∀ A : Finset (X d l), Finset.univ.filter (fun z : X d l => z ∈ A) = A := fun A => by ext z; simp
      calc ∑ x ∈ inArc σ T hT i, ∑ y ∈ inArc σ T hT r, W x y
          = ∑ x : X d l, if x ∈ inArc σ T hT i then ∑ y ∈ inArc σ T hT r, W x y else 0 := by
            rw [← Finset.sum_filter, hf]
        _ = ∑ x : X d l, ∑ y : X d l, W x y * (if i ≠ r ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT r then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ inArc σ T hT i
            · rw [ite_eq_left_iff.mpr fun hc => absurd hx hc]
              conv_lhs => rw [← hf (inArc σ T hT r), Finset.sum_filter]
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hy : y ∈ inArc σ T hT r
              · rw [ite_eq_left_iff.mpr fun hc => absurd hy hc, ite_eq_left_iff.mpr fun hc => absurd ⟨hir, hx, hy⟩ hc, mul_one]
              · rw [ite_eq_right_iff.mpr fun hc => absurd hc hy, ite_eq_right_iff.mpr fun hc => absurd hc.2.2 hy, mul_zero]
            · rw [ite_eq_right_iff.mpr fun hc => absurd hc hx]
              symm; exact Finset.sum_eq_zero fun y _ => by
                rw [ite_eq_right_iff.mpr fun hc => absurd hc.2.1 hx, mul_zero]
  simp_rw [hstep]
  have hswap : ∀ i : Fin k,
      (∑ r : Fin k, ∑ x : X d l, ∑ y : X d l,
        W x y * (if i ≠ r ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT r then (1 : ℝ) else 0)) =
      ∑ x : X d l, ∑ y : X d l, ∑ r : Fin k,
        W x y * (if i ≠ r ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT r then (1 : ℝ) else 0) := fun i => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hind]
  simp_rw [← Finset.mul_sum]

private lemma sum_W_H_push_mul {d l n : ℕ} (β : ℝ) (f : Fin n → E d l) (F : X d l → X d l → ℝ) :
    (∑ x : X d l, ∑ y : X d l, W_H_push d l β n f x y * F x y) =
      (1 / (β * (d : ℝ) * (V d l : ℝ))) *
        ∑ j : Fin n, F (postRunL d l n f j.val (edgeEnd2 (f j))) (postRunL d l n f j.val (f j).1) := by
  unfold W_H_push W_H_raw
  have hkey : ∀ j : Fin n,
      endpL d l n f ((runL d l n f j.val)⁻¹ (f j).1) = postRunL d l n f j.val (edgeEnd2 (f j)) ∧
      endpL d l n f ((runL d l n f j.val)⁻¹ (step d l (f j) (f j).1)) = postRunL d l n f j.val (f j).1 := fun j => by
    rw [endpL_eq_post_mul_step_mul_runL f j]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
      step_apply_fst_eq_edgeEnd2, step_apply_edgeEnd2_eq_fst, and_self]
  have hrew : ∀ x y : X d l,
      ((1 / (β * (d : ℝ) * (V d l : ℝ))) *
        ∑ j : Fin n, if (runL d l n f j.val)⁻¹ (f j).1 = (endpL d l n f)⁻¹ x ∧
            (runL d l n f j.val)⁻¹ (step d l (f j) (f j).1) = (endpL d l n f)⁻¹ y then (1 : ℝ) else 0) * F x y =
      (1 / (β * (d : ℝ) * (V d l : ℝ))) *
        ∑ j : Fin n, if postRunL d l n f j.val (edgeEnd2 (f j)) = x ∧
            postRunL d l n f j.val (f j).1 = y then F x y else 0 := fun x y => by
    rw [mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have heq_inv : ∀ (u v : X d l), u = (endpL d l n f)⁻¹ v ↔ endpL d l n f u = v := fun u v =>
      ⟨fun h => by rw [h, Equiv.Perm.inv_def, Equiv.apply_symm_apply],
       fun h => by rw [← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩
    have hiff : ((runL d l n f j.val)⁻¹ (f j).1 = (endpL d l n f)⁻¹ x ∧
          (runL d l n f j.val)⁻¹ (step d l (f j) (f j).1) = (endpL d l n f)⁻¹ y) ↔
        (postRunL d l n f j.val (edgeEnd2 (f j)) = x ∧ postRunL d l n f j.val (f j).1 = y) := by
      rw [← (hkey j).1, ← (hkey j).2]
      exact and_congr (heq_inv _ _) (heq_inv _ _)
    by_cases hc : postRunL d l n f j.val (edgeEnd2 (f j)) = x ∧ postRunL d l n f j.val (f j).1 = y
    · rw [ite_eq_left_iff.mpr fun h => absurd (hiff.mpr hc) h, ite_eq_left_iff.mpr fun h => absurd hc h, one_mul]
    · rw [ite_eq_right_iff.mpr fun h => absurd (hiff.mp h) hc, ite_eq_right_iff.mpr fun h => absurd h hc, zero_mul]
  simp_rw [hrew, ← Finset.mul_sum]
  congr 1
  have hswap : ∀ x : X d l,
      (∑ y : X d l, ∑ j : Fin n,
        if postRunL d l n f j.val (edgeEnd2 (f j)) = x ∧ postRunL d l n f j.val (f j).1 = y then F x y else 0) =
      ∑ j : Fin n, ∑ y : X d l,
        if postRunL d l n f j.val (edgeEnd2 (f j)) = x ∧ postRunL d l n f j.val (f j).1 = y then F x y else 0 := fun _ =>
    Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (postRunL d l n f j.val (edgeEnd2 (f j)))]
  · rw [Finset.sum_eq_single (postRunL d l n f j.val (f j).1)]
    · simp
    · intro y _ hyne; exact ite_eq_right_iff.mpr fun h => absurd h.2.symm hyne
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro x _ hxne
    exact Finset.sum_eq_zero fun y _ => ite_eq_right_iff.mpr fun h => absurd h.1.symm hxne
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma W_same_cut_W_H_push_eq {d l k n : ℕ} (β : ℝ) (f : Fin n → E d l)
    (T : Fin k → X d l) (hT : Function.Injective T) :
    W_same_cut (endpL d l n f) T hT (W_H_push d l β n f) =
      (1 / (β * (d : ℝ) * (V d l : ℝ))) *
        ∑ j : Fin n,
          if ∃ r : Fin k,
              postRunL d l n f j.val (edgeEnd2 (f j)) ∈ inArc (endpL d l n f) T hT r ∧
              postRunL d l n f j.val (f j).1 ∈ inArc (endpL d l n f) T hT r
          then (1 : ℝ) else 0 := by
  rw [W_same_cut_eq_sum_ind, sum_W_H_push_mul]

lemma W_diff_cut_W_H_push_eq {d l k n : ℕ} (β : ℝ) (f : Fin n → E d l)
    (T : Fin k → X d l) (hT : Function.Injective T) :
    W_diff_cut (endpL d l n f) T hT (W_H_push d l β n f) =
      (1 / (β * (d : ℝ) * (V d l : ℝ))) *
        ∑ j : Fin n,
          if ∃ i r : Fin k, i ≠ r ∧
              postRunL d l n f j.val (edgeEnd2 (f j)) ∈ inArc (endpL d l n f) T hT i ∧
              postRunL d l n f j.val (f j).1 ∈ inArc (endpL d l n f) T hT r
          then (1 : ℝ) else 0 := by
  rw [W_diff_cut_eq_sum_ind, sum_W_H_push_mul]

/-! ### Section 2: 4-Case Transposition Analysis for `σ' = step e * τ` -/

/-- Bad medium-scale event for `(τ, e)` between `a_loc l + 1` and `M_cut`. -/
def isBadM (d l M_cut : ℕ) (τ : Equiv.Perm (X d l)) (e : E d l) : Prop :=
  (a_loc l + 1 ≤ len d l τ e.1 ∧ len d l τ e.1 ≤ M_cut) ∨
  (a_loc l + 1 ≤ len d l τ (edgeEnd2 e) ∧ len d l τ (edgeEnd2 e) ≤ M_cut) ∨
  hasFirstHit d l τ e.1 (edgeEnd2 e) (a_loc l + 1) M_cut ∨
  hasFirstHit d l τ (edgeEnd2 e) e.1 (a_loc l + 1) M_cut

/-- Cut-good event: all cut segments and all uncut cycles have length `≤ M_cut`. -/
def G_cut {d l k : ℕ} (M_cut : ℕ) (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) : Prop :=
  (∀ r : Fin k, inLen σ T hT r ≤ M_cut) ∧
  (∀ v : X d l, (∀ r : Fin k, v ∉ inArc σ T hT r) → len d l σ v ≤ M_cut)

private lemma perm_iter_conj {α : Type*} (p σ' : Equiv.Perm α) (m : ℕ) (x : α) :
    ((p * σ' * p⁻¹ : Equiv.Perm α) : α → α)^[m] (p x) = p ((σ' : α → α)^[m] x) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [Equiv.Perm.coe_mul]

private lemma len_conj_apply {d l : ℕ} (p σ' : Equiv.Perm (X d l)) (x : X d l) :
    len d l (p * σ' * p⁻¹) (p x) = len d l σ' x := by
  unfold len
  congr 1; refine List.filter_congr fun j _ => ?_
  apply decide_eq_decide.mpr
  rw [perm_iter_conj]
  exact and_congr Iff.rfl p.injective.eq_iff

private lemma swap_mul_iter_eq {α : Type*} [DecidableEq α] (a b : α) (τ : Equiv.Perm α)
    (u : α) (K : ℕ) (havoid : ∀ m : ℕ, 1 ≤ m → m ≤ K → (τ : α → α)^[m] u ≠ a ∧ (τ : α → α)^[m] u ≠ b) :
    ∀ m : ℕ, m ≤ K → ((Equiv.swap a b * τ : Equiv.Perm α) : α → α)^[m] u = (τ : α → α)^[m] u := by
  intro m hm
  induction m with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    change Equiv.swap a b (τ ((τ : α → α)^[r] u)) = _
    rw [← Function.iterate_succ_apply' (τ : α → α) r u]
    have hav := havoid (r + 1) (by omega) hm
    exact Equiv.swap_apply_of_ne_of_ne hav.1 hav.2

private lemma len_le_of_iter_eq {d l : ℕ} (σ : Equiv.Perm (X d l)) (x : X d l) {m : ℕ}
    (hm1 : 1 ≤ m) (hiter : (σ : X d l → X d l)^[m] x = x) : len d l σ x ≤ m := by
  by_contra hgt
  push Not at hgt
  have hlt := (lt_len_iff_iter_ne σ x).mp hgt m hm1 le_rfl
  exact hlt hiter

private lemma len_eq_of_iter_eq {d l : ℕ} (σ : Equiv.Perm (X d l)) {x y : X d l} {m : ℕ}
    (hiter : (σ : X d l → X d l)^[m] x = y) : len d l σ y = len d l σ x := by
  have hsym : ∀ r : ℕ, (σ : X d l → X d l)^[r] y = y ↔ (σ : X d l → X d l)^[r] x = x := fun r => by
    rw [← hiter, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    exact (Equiv.Perm.iterate_eq_pow σ m ▸ (σ ^ m).injective.eq_iff)
  unfold len; congr 1; refine List.filter_congr fun j _ => ?_
  exact decide_eq_decide.mpr (and_congr Iff.rfl (hsym j))

private lemma iter_ne_of_len_ne {d l : ℕ} (τ : Equiv.Perm (X d l)) {u v : X d l}
    (hne : len d l τ u ≠ len d l τ v) (m : ℕ) : (τ : X d l → X d l)^[m] u ≠ v := by
  intro heq; exact hne (len_eq_of_iter_eq τ heq).symm

private lemma iter_len_eq_self {d l : ℕ} (τ : Equiv.Perm (X d l)) (u : X d l) :
    (τ : X d l → X d l)^[len d l τ u] u = u := by
  exact (len_spec d l τ u).2.2.1

private lemma not_iter_le_of_not_firstHit {d l M : ℕ} (τ : Equiv.Perm (X d l)) {u v : X d l}
    (hshort : ∀ m : ℕ, 1 ≤ m → m ≤ a_loc l → (τ : X d l → X d l)^[m] u ≠ v)
    (hno : ¬ hasFirstHit d l τ u v (a_loc l + 1) M) :
    ∀ m : ℕ, 1 ≤ m → m ≤ M → (τ : X d l → X d l)^[m] u ≠ v := by
  intro m hm1 hmM heq
  have hex : ∃ r : ℕ, 0 < r ∧ (τ : X d l → X d l)^[r] u = v := ⟨m, by omega, heq⟩
  let r0 := Nat.find hex
  have hr0_spec := Nat.find_spec hex
  have hr0_le : r0 ≤ m := Nat.find_min' hex ⟨by omega, heq⟩
  have hr0_gt : a_loc l < r0 := by
    by_contra hle; push Not at hle
    exact hshort r0 (by omega) hle hr0_spec.2
  have hmin : ∀ j, 0 < j → j < r0 → (τ : X d l → X d l)^[j] u ≠ v := fun j hj1 hjlt heqj =>
    Nat.find_min hex hjlt ⟨hj1, heqj⟩
  exact hno ⟨r0, by omega, by omega, hr0_spec.2, hmin⟩

private lemma not_same_inArc_of_iter_ne {d l k M_cut : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) {x y : X d l}
    (hxy : x ≠ y) (hG : ∀ r : Fin k, inLen σ T hT r ≤ M_cut)
    (hno : ∀ m : ℕ, 1 ≤ m → m ≤ M_cut → (σ : X d l → X d l)^[m] x ≠ y ∧ (σ : X d l → X d l)^[m] y ≠ x) :
    ∀ r : Fin k, ¬ (x ∈ inArc σ T hT r ∧ y ∈ inArc σ T hT r) := by
  rintro r ⟨hx, hy⟩
  rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
  have hpI := Finset.mem_Icc.mp hp
  have hqI := Finset.mem_Icc.mp hq
  have hrM := hG r
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have h1 : (σ : X d l → X d l)^[q - p] ((σ : X d l → X d l)^[p] (T ((segPerm σ T hT)⁻¹ r))) =
        (σ : X d l → X d l)^[q] (T ((segPerm σ T hT)⁻¹ r)) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hpq)]
    exact (hno (q - p) (by omega) (by omega)).1 h1
  · exact hxy rfl
  · have h1 : (σ : X d l → X d l)^[p - q] ((σ : X d l → X d l)^[q] (T ((segPerm σ T hT)⁻¹ r))) =
        (σ : X d l → X d l)^[p] (T ((segPerm σ T hT)⁻¹ r)) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hqp)]
    exact (hno (p - q) (by omega) (by omega)).2 h1

private lemma step_mul_case1_eff {d l M_cut : ℕ} (τ : Equiv.Perm (X d l)) (e : E d l)
    (hnb : ¬ isBadM d l M_cut τ e) (heff : isEffEdge d l (a_loc l) τ e) :
    let σ' := step d l e * τ
    let a := e.1
    let b := edgeEnd2 e
    M_cut < len d l σ' a ∧ M_cut < len d l σ' b ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ M_cut → (σ' : X d l → X d l)^[m] a ≠ b ∧ (σ' : X d l → X d l)^[m] b ≠ a := by
  intro σ' a b
  unfold isBadM at hnb; push Not at hnb
  rcases hnb with ⟨hba, hbb, hfh1, hfh2⟩
  rcases heff with ⟨hla, hlb, hshort⟩
  have hMa : M_cut < len d l τ a := hba (by omega)
  have hMb : M_cut < len d l τ b := hbb (by change a_loc l + 1 ≤ len d l τ (e.1 + eVecT d (l + 3) e.2); omega)
  have hno_ab := not_iter_le_of_not_firstHit τ (fun m hm1 hma => (hshort m hm1 hma).1) hfh1
  have hno_ba := not_iter_le_of_not_firstHit τ (fun m hm1 hma => (hshort m hm1 hma).2) hfh2
  have ha_ne : ∀ m : ℕ, 1 ≤ m → m ≤ M_cut → (τ : X d l → X d l)^[m] a ≠ a ∧ (τ : X d l → X d l)^[m] a ≠ b :=
    fun m hm1 hmM => ⟨(lt_len_iff_iter_ne τ a).mp hMa m hm1 hmM, hno_ab m hm1 hmM⟩
  have hb_ne : ∀ m : ℕ, 1 ≤ m → m ≤ M_cut → (τ : X d l → X d l)^[m] b ≠ a ∧ (τ : X d l → X d l)^[m] b ≠ b :=
    fun m hm1 hmM => ⟨hno_ba m hm1 hmM, (lt_len_iff_iter_ne τ b).mp hMb m hm1 hmM⟩
  have hσ'_eq : σ' = Equiv.swap a b * τ := by dsimp only [σ', a, b]; rw [step_eq_swap_edgeEnd2]
  have hiter_a := swap_mul_iter_eq a b τ a M_cut ha_ne
  have hiter_b := swap_mul_iter_eq a b τ b M_cut hb_ne
  rw [← hσ'_eq] at hiter_a hiter_b
  refine ⟨(lt_len_iff_iter_ne σ' a).mpr fun m hm1 hmM => by rw [hiter_a m hmM]; exact (ha_ne m hm1 hmM).1,
    (lt_len_iff_iter_ne σ' b).mpr fun m hm1 hmM => by rw [hiter_b m hmM]; exact (hb_ne m hm1 hmM).2,
    fun m hm1 hmM => ⟨by rw [hiter_a m hmM]; exact (ha_ne m hm1 hmM).2,
      by rw [hiter_b m hmM]; exact (hb_ne m hm1 hmM).1⟩⟩

private lemma step_mul_mix_half {d l M_cut : ℕ} (τ : Equiv.Perm (X d l)) {a b : X d l}
    (hMa : M_cut < len d l τ a) (hlb : len d l τ b ≤ a_loc l) (haM : a_loc l ≤ M_cut) :
    let σ' := Equiv.swap a b * τ
    M_cut < len d l σ' a ∧ M_cut < len d l σ' b ∧
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ a_loc l ∧ (σ' : X d l → X d l)^[m] b = a := by
  intro σ'
  have hne_len : len d l τ a ≠ len d l τ b := by omega
  have ha_ne : ∀ m : ℕ, 1 ≤ m → m ≤ M_cut → (τ : X d l → X d l)^[m] a ≠ a ∧ (τ : X d l → X d l)^[m] a ≠ b :=
    fun m hm1 hmM => ⟨(lt_len_iff_iter_ne τ a).mp hMa m hm1 hmM, iter_ne_of_len_ne τ hne_len m⟩
  have hiter_a := swap_mul_iter_eq a b τ a M_cut ha_ne
  have hMa' : M_cut < len d l σ' a :=
    (lt_len_iff_iter_ne σ' a).mpr fun m hm1 hmM => by rw [hiter_a m hmM]; exact (ha_ne m hm1 hmM).1
  let Lb := len d l τ b
  have hLb1 : 1 ≤ Lb := (len_spec d l τ b).1
  have hb_ne : ∀ m : ℕ, 1 ≤ m → m ≤ Lb - 1 → (τ : X d l → X d l)^[m] b ≠ a ∧ (τ : X d l → X d l)^[m] b ≠ b :=
    fun m hm1 hmL => ⟨iter_ne_of_len_ne τ hne_len.symm m,
      (lt_len_iff_iter_ne τ b).mp (by omega : Lb - 1 < len d l τ b) m hm1 hmL⟩
  have hiter_b := swap_mul_iter_eq a b τ b (Lb - 1) hb_ne
  have hhit : (σ' : X d l → X d l)^[Lb] b = a := by
    have hsplit : Lb = (Lb - 1).succ := by omega
    rw [hsplit, Function.iterate_succ_apply', hiter_b (Lb - 1) le_rfl]
    change Equiv.swap a b (τ ((τ : X d l → X d l)^[Lb - 1] b)) = a
    rw [← Function.iterate_succ_apply' (τ : X d l → X d l) (Lb - 1) b, ← hsplit, iter_len_eq_self τ b,
      Equiv.swap_apply_right]
  have hMb' : M_cut < len d l σ' b := by rw [← len_eq_of_iter_eq σ' hhit]; exact hMa'
  exact ⟨hMa', hMb', Lb, hLb1, hlb, hhit⟩

private lemma step_mul_short_hit {d l : ℕ} (τ : Equiv.Perm (X d l)) {a b : X d l} (_hab : a ≠ b)
    {m : ℕ} (hm1 : 1 ≤ m) (hm_le : m ≤ a_loc l) (heq : (τ : X d l → X d l)^[m] a = b) :
    len d l (Equiv.swap a b * τ) a ≤ a_loc l := by
  have hex : ∃ r : ℕ, 0 < r ∧ (τ : X d l → X d l)^[r] a = b := ⟨m, by omega, heq⟩
  let r0 := Nat.find hex
  have hr0 := Nat.find_spec hex
  have hr0_le : r0 ≤ m := Nat.find_min' hex ⟨by omega, heq⟩
  have havoid : ∀ r : ℕ, 1 ≤ r → r ≤ r0 - 1 → (τ : X d l → X d l)^[r] a ≠ a ∧ (τ : X d l → X d l)^[r] a ≠ b := by
    intro r hr1 hrlt
    refine ⟨fun hself => ?_, fun hhit => Nat.find_min hex (by omega) ⟨by omega, hhit⟩⟩
    have hdiff : (τ : X d l → X d l)^[r0 - r] a = b := by
      have h1 : (τ : X d l → X d l)^[r0 - r] ((τ : X d l → X d l)^[r] a) = (τ : X d l → X d l)^[r0] a := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      rw [hself] at h1; exact h1.trans hr0.2
    exact Nat.find_min hex (by omega) ⟨by omega, hdiff⟩
  have hiter := swap_mul_iter_eq a b τ a (r0 - 1) havoid
  have hret : ((Equiv.swap a b * τ : Equiv.Perm (X d l)) : X d l → X d l)^[r0] a = a := by
    have hsp : r0 = (r0 - 1).succ := by omega
    rw [hsp, Function.iterate_succ_apply', hiter (r0 - 1) le_rfl]
    change Equiv.swap a b (τ ((τ : X d l → X d l)^[r0 - 1] a)) = a
    rw [← Function.iterate_succ_apply' (τ : X d l → X d l) (r0 - 1) a, ← hsp, hr0.2, Equiv.swap_apply_right]
  exact (len_le_of_iter_eq _ a (by omega) hret).trans (by omega)

private lemma step_mul_both_short {d l : ℕ} (τ : Equiv.Perm (X d l)) {a b : X d l}
    (hla : len d l τ a ≤ a_loc l) (hlb : len d l τ b ≤ a_loc l)
    (hno : ∀ m : ℕ, 1 ≤ m → m ≤ a_loc l → (τ : X d l → X d l)^[m] a ≠ b ∧ (τ : X d l → X d l)^[m] b ≠ a) :
    len d l (Equiv.swap a b * τ) a ≤ 2 * a_loc l := by
  let La := len d l τ a
  let Lb := len d l τ b
  have hLa1 : 1 ≤ La := (len_spec d l τ a).1
  have hLb1 : 1 ≤ Lb := (len_spec d l τ b).1
  have ha_ne : ∀ r : ℕ, 1 ≤ r → r ≤ La - 1 → (τ : X d l → X d l)^[r] a ≠ a ∧ (τ : X d l → X d l)^[r] a ≠ b :=
    fun r hr1 hrL => ⟨(lt_len_iff_iter_ne τ a).mp (by omega : La - 1 < len d l τ a) r hr1 hrL, (hno r hr1 (by omega)).1⟩
  have hb_ne : ∀ r : ℕ, 1 ≤ r → r ≤ Lb - 1 → (τ : X d l → X d l)^[r] b ≠ a ∧ (τ : X d l → X d l)^[r] b ≠ b :=
    fun r hr1 hrL => ⟨(hno r hr1 (by omega)).2, (lt_len_iff_iter_ne τ b).mp (by omega : Lb - 1 < len d l τ b) r hr1 hrL⟩
  have hia := swap_mul_iter_eq a b τ a (La - 1) ha_ne
  have hib := swap_mul_iter_eq a b τ b (Lb - 1) hb_ne
  have hab_step : ((Equiv.swap a b * τ : Equiv.Perm (X d l)) : X d l → X d l)^[La] a = b := by
    have hsp : La = (La - 1).succ := by omega
    rw [hsp, Function.iterate_succ_apply', hia (La - 1) le_rfl]
    change Equiv.swap a b (τ ((τ : X d l → X d l)^[La - 1] a)) = b
    rw [← Function.iterate_succ_apply' (τ : X d l → X d l) (La - 1) a, ← hsp, iter_len_eq_self τ a,
      Equiv.swap_apply_left]
  have hba_step : ((Equiv.swap a b * τ : Equiv.Perm (X d l)) : X d l → X d l)^[Lb] b = a := by
    have hsp : Lb = (Lb - 1).succ := by omega
    rw [hsp, Function.iterate_succ_apply', hib (Lb - 1) le_rfl]
    change Equiv.swap a b (τ ((τ : X d l → X d l)^[Lb - 1] b)) = a
    rw [← Function.iterate_succ_apply' (τ : X d l → X d l) (Lb - 1) b, ← hsp, iter_len_eq_self τ b,
      Equiv.swap_apply_right]
  have hret : ((Equiv.swap a b * τ : Equiv.Perm (X d l)) : X d l → X d l)^[La + Lb] a = a := by
    rw [add_comm La Lb, Function.iterate_add_apply, hab_step, hba_step]
  exact (len_le_of_iter_eq _ a (by omega) hret).trans (by omega)

/-- Core 4-case bell classification on `G_cut M_cut σ T hT`: off `isBadM` and `cutNbhd (2 * a_loc l)`,
`diff_cut` matches `isEffEdge` and `same_cut` matches `isMixLoc` exactly. -/
private lemma transposition_bell_match {d l k M_cut : ℕ} (haM : a_loc l ≤ M_cut)
    (p τ : Equiv.Perm (X d l)) (e : E d l) (T : Fin k → X d l) (hT : Function.Injective T)
    (hG : G_cut M_cut (p * (step d l e * τ) * p⁻¹) T hT) :
    let σ := p * (step d l e * τ) * p⁻¹
    let x := p (edgeEnd2 e)
    let y := p e.1
    let cutHit : Prop := x ∈ cutNbhd σ T (2 * a_loc l) ∨ y ∈ cutNbhd σ T (2 * a_loc l)
    (|(if ∃ i r : Fin k, i ≠ r ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT r then (1 : ℝ) else 0) -
        (if isEffEdge d l (a_loc l) τ e then (1 : ℝ) else 0)| ≤
      (if isBadM d l M_cut τ e then (1 : ℝ) else 0) + (if cutHit then (1 : ℝ) else 0)) ∧
    (|(if ∃ r : Fin k, x ∈ inArc σ T hT r ∧ y ∈ inArc σ T hT r then (1 : ℝ) else 0) -
        (if isMixLoc d l (a_loc l) τ e then (1 : ℝ) else 0)| ≤
      (if isBadM d l M_cut τ e then (1 : ℝ) else 0) + (if cutHit then (1 : ℝ) else 0)) := by
  intro σ x y cutHit
  by_cases hbad : isBadM d l M_cut τ e
  · rw [ite_eq_left_iff.mpr fun hc => absurd hbad hc]
    constructor <;> (split_ifs <;> norm_num)
  by_cases hcut : cutHit
  · rw [ite_eq_left_iff.mpr fun hc => absurd hcut hc]
    constructor <;> (split_ifs <;> norm_num)
  rw [ite_eq_right_iff.mpr fun hc => absurd hc hbad, ite_eq_right_iff.mpr fun hc => absurd hc hcut, add_zero]
  have hnx : x ∉ cutNbhd σ T (2 * a_loc l) := fun hx => hcut (Or.inl hx)
  have hny : y ∉ cutNbhd σ T (2 * a_loc l) := fun hy => hcut (Or.inr hy)
  have hxy : x ≠ y := fun h => ne_edgeEnd2 e (p.injective h).symm
  have hcut_of_long : ∀ v : X d l, M_cut < len d l σ v → ∃ r : Fin k, v ∈ inArc σ T hT r := fun v hv => by
    by_contra hnone; push Not at hnone
    exact absurd (hG.2 v hnone) (not_le.mpr hv)
  have hnot_in_of_short : ∀ v : X d l, v ∉ cutNbhd σ T (2 * a_loc l) → len d l σ v ≤ 2 * a_loc l →
      ∀ r : Fin k, v ∉ inArc σ T hT r := fun v hnv hlv r hvr =>
    hnv (mem_cutNbhd_of_inArc_len_le σ T hT hvr hlv)
  -- Case split across the 4 exhaustive local regimes of `(τ, e)`:
  by_cases heff : isEffEdge d l (a_loc l) τ e
  · -- Case 1: `isEffEdge` → `diff = 1`, `same = 0`, `mix = False`
    have hnmix : ¬ isMixLoc d l (a_loc l) τ e := by
      unfold isMixLoc; rcases heff with ⟨h1, h2, _⟩; omega
    obtain ⟨hMa, hMb, hno⟩ := step_mul_case1_eff τ e hbad heff
    have hMy : M_cut < len d l σ y := by rw [len_conj_apply]; exact hMa
    have hMx : M_cut < len d l σ x := by rw [len_conj_apply]; exact hMb
    obtain ⟨i0, hxi0⟩ := hcut_of_long x hMx
    obtain ⟨r0, hyr0⟩ := hcut_of_long y hMy
    have hno_xy : ∀ m : ℕ, 1 ≤ m → m ≤ M_cut → (σ : X d l → X d l)^[m] x ≠ y ∧ (σ : X d l → X d l)^[m] y ≠ x :=
      fun m hm1 hmM => ⟨fun h => (hno m hm1 hmM).2 (p.injective (by rw [← perm_iter_conj]; exact h)),
        fun h => (hno m hm1 hmM).1 (p.injective (by rw [← perm_iter_conj]; exact h))⟩
    have hnsame : ¬ ∃ r : Fin k, x ∈ inArc σ T hT r ∧ y ∈ inArc σ T hT r := by
      rintro ⟨r, hr⟩; exact not_same_inArc_of_iter_ne σ T hT hxy hG.1 hno_xy r hr
    have hne_ir : i0 ≠ r0 := fun heq => hnsame ⟨i0, hxi0, heq ▸ hyr0⟩
    have hdiff : ∃ i r : Fin k, i ≠ r ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT r := ⟨i0, r0, hne_ir, hxi0, hyr0⟩
    constructor
    · rw [ite_eq_left_iff.mpr fun hc => absurd hdiff hc, ite_eq_left_iff.mpr fun hc => absurd heff hc]; norm_num
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc hnsame, ite_eq_right_iff.mpr fun hc => absurd hc hnmix]; norm_num
  · by_cases hmix : isMixLoc d l (a_loc l) τ e
    · -- Case 2: `isMixLoc` → `same = 1`, `diff = 0`, `eff = False`
      have hsame : ∃ r : Fin k, x ∈ inArc σ T hT r ∧ y ∈ inArc σ T hT r := by
        unfold isBadM at hbad; push Not at hbad
        rcases hmix with ⟨hla, hlb⟩ | ⟨hla, hlb⟩
        · have hMa : M_cut < len d l τ e.1 := hbad.1 (by omega)
          have hlb' : len d l τ (edgeEnd2 e) ≤ a_loc l := hlb
          obtain ⟨hMa', hMb', m, hm1, hma, hhit⟩ := step_mul_mix_half τ hMa hlb' haM
          have hσ'_eq : step d l e * τ = Equiv.swap e.1 (edgeEnd2 e) * τ := by rw [step_eq_swap_edgeEnd2]
          have hMx : M_cut < len d l σ x := by rw [len_conj_apply, hσ'_eq]; exact hMb'
          obtain ⟨r0, hxr0⟩ := hcut_of_long x hMx
          have hiter_xy : (σ : X d l → X d l)^[m] x = y := by
            dsimp only [σ, x, y]; rw [perm_iter_conj, hσ'_eq, hhit]
          have hyr0 : y ∈ inArc σ T hT r0 := by
            by_contra hnyr0
            exact hnx (mem_cutNbhd_of_inArc_step_out σ T hT hxr0 hm1 (by omega : m ≤ 2 * a_loc l) hiter_xy hnyr0)
          exact ⟨r0, hxr0, hyr0⟩
        · have hMb : M_cut < len d l τ (edgeEnd2 e) := hbad.2.1 (by change a_loc l + 1 ≤ len d l τ (e.1 + eVecT d (l + 3) e.2); omega)
          obtain ⟨hMb', hMa', m, hm1, hma, hhit⟩ := step_mul_mix_half τ hMb hla haM
          have hσ'_eq : step d l e * τ = Equiv.swap (edgeEnd2 e) e.1 * τ := by
            rw [step_eq_swap_edgeEnd2, Equiv.swap_comm]
          have hMy : M_cut < len d l σ y := by rw [len_conj_apply, hσ'_eq]; exact hMa'
          obtain ⟨r0, hyr0⟩ := hcut_of_long y hMy
          have hiter_yx : (σ : X d l → X d l)^[m] y = x := by
            dsimp only [σ, x, y]; rw [perm_iter_conj, hσ'_eq, hhit]
          have hxr0 : x ∈ inArc σ T hT r0 := by
            by_contra hnxr0
            exact hny (mem_cutNbhd_of_inArc_step_out σ T hT hyr0 hm1 (by omega : m ≤ 2 * a_loc l) hiter_yx hnxr0)
          exact ⟨r0, hxr0, hyr0⟩
      have hndiff : ¬ ∃ i r : Fin k, i ≠ r ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT r := by
        rcases hsame with ⟨r0, hxr0, hyr0⟩
        rintro ⟨i, r, hir, hxi, hyr⟩
        have hi : i = r0 := by
          by_contra hne; exact Finset.disjoint_left.mp (inArc_disjoint σ T hT hne) hxi hxr0
        have hr : r = r0 := by
          by_contra hne; exact Finset.disjoint_left.mp (inArc_disjoint σ T hT hne) hyr hyr0
        exact hir (hi.trans hr.symm)
      constructor
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc hndiff, ite_eq_right_iff.mpr fun hc => absurd hc heff]; norm_num
      · rw [ite_eq_left_iff.mpr fun hc => absurd hsame hc, ite_eq_left_iff.mpr fun hc => absurd hmix hc]; norm_num
    · -- Cases 3 & 4: `¬ isEffEdge ∧ ¬ isMixLoc` → at least one of `x, y` has `len σ ≤ 2 * a_loc l` → not in any `inArc`!
      have hshort_xy : len d l σ y ≤ 2 * a_loc l ∨ len d l σ x ≤ 2 * a_loc l := by
        by_cases hsame_loc : ∃ m : ℕ, 1 ≤ m ∧ m ≤ a_loc l ∧
            ((τ : X d l → X d l)^[m] e.1 = edgeEnd2 e ∨ (τ : X d l → X d l)^[m] (edgeEnd2 e) = e.1)
        · rcases hsame_loc with ⟨m, hm1, hma, hab | hba⟩
          · left; rw [len_conj_apply, step_eq_swap_edgeEnd2]
            exact (step_mul_short_hit τ (ne_edgeEnd2 e) hm1 hma hab).trans (by omega)
          · right; rw [len_conj_apply, step_eq_swap_edgeEnd2, Equiv.swap_comm]
            exact (step_mul_short_hit τ (ne_edgeEnd2 e).symm hm1 hma hba).trans (by omega)
        · push Not at hsame_loc
          have hshort_a : len d l τ e.1 ≤ a_loc l := by
            by_contra hga; push Not at hga
            by_cases hgb : a_loc l < len d l τ (edgeEnd2 e)
            · exact heff ⟨hga, hgb, hsame_loc⟩
            · push Not at hgb; exact hmix (Or.inl ⟨hga, hgb⟩)
          have hshort_b : len d l τ (edgeEnd2 e) ≤ a_loc l := by
            by_contra hgb; push Not at hgb
            exact hmix (Or.inr ⟨hshort_a, hgb⟩)
          left; rw [len_conj_apply, step_eq_swap_edgeEnd2]
          exact step_mul_both_short τ hshort_a hshort_b hsame_loc
      have hnot_both : ∀ i r : Fin k, ¬ (x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT r) := by
        intro i r ⟨hxi, hyr⟩
        rcases hshort_xy with hsy | hsx
        · exact hnot_in_of_short y hny hsy r hyr
        · exact hnot_in_of_short x hnx hsx i hxi
      have hndiff : ¬ ∃ i r : Fin k, i ≠ r ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT r := by
        rintro ⟨i, r, _, hxi, hyr⟩; exact hnot_both i r ⟨hxi, hyr⟩
      have hnsame : ¬ ∃ r : Fin k, x ∈ inArc σ T hT r ∧ y ∈ inArc σ T hT r := by
        rintro ⟨r, hxr, hyr⟩; exact hnot_both r r ⟨hxr, hyr⟩
      constructor
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc hndiff, ite_eq_right_iff.mpr fun hc => absurd hc heff]; norm_num
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc hnsame, ite_eq_right_iff.mpr fun hc => absurd hc hmix]; norm_num

/-! ### Section 3: Bounds on `badMFrac`, `cutHitFrac`, and `¬ G_cut` -/

private def badMFrac (d l M_cut : ℕ) (β : ℝ) (n : ℕ) (f : Fin n → E d l) : ℝ :=
  (1 / (β * (d : ℝ) * (V d l : ℝ))) *
    ∑ j : Fin n, if isBadM d l M_cut (runL d l n f j.val * postRunL d l n f j.val) (f j) then (1 : ℝ) else 0

private def cutHitFrac (d l k : ℕ) (β : ℝ) (T : Fin k → X d l) (n : ℕ) (f : Fin n → E d l) : ℝ :=
  (1 / (β * (d : ℝ) * (V d l : ℝ))) *
    ∑ j : Fin n,
      if postRunL d l n f j.val (edgeEnd2 (f j)) ∈ cutNbhd (endpL d l n f) T (2 * a_loc l) ∨
         postRunL d l n f j.val (f j).1 ∈ cutNbhd (endpL d l n f) T (2 * a_loc l)
      then (1 : ℝ) else 0

private def badMUpper (d l M_cut : ℕ) (β : ℝ) : ℝ :=
  (16 * (d : ℝ) + 6) * C_win d β * (Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (M_cut : ℝ) / (V d l : ℝ)) +
    8 * Real.exp (-((a_loc l + 1 : ℕ) : ℝ))

private lemma avg_len_window_eq_zero {d l n m : ℕ} (β : ℝ) (x : X d l) :
    avg d l β (fun σ => if n ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0) =
      avg d l β (fun σ => if n ≤ len d l σ 0 ∧ len d l σ 0 ≤ m then (1 : ℝ) else 0) := by
  rw [← avg_translate d l β x (fun σ => if n ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0)]
  refine congrArg (avg d l β) (funext fun σ => ?_)
  have hx0 : Equiv.addRight x 0 = x := by simp
  have hlen := len_conj_apply (Equiv.addRight x) σ 0
  rw [hx0] at hlen
  rw [hlen]

private lemma avg_isBadM_le {d l M_cut : ℕ} (hd : 3 ≤ d) {β : ℝ}
    (hβ : β₀_Q5 d ≤ β) (hL : L₀_Q5 d β ≤ l + 3)
    (ha4 : 4 ≤ a_loc l + 1) (hM_lo : a_loc l + 1 ≤ M_cut) (hM_hi : M_cut ≤ V d l)
    (hq2_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (M_cut : ℝ)))
    (e : E d l) :
    avg d l β (fun τ => if isBadM d l M_cut τ e then (1 : ℝ) else 0) ≤ badMUpper d l M_cut β := by
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  let p1 (τ : Equiv.Perm (X d l)) : ℝ := if a_loc l + 1 ≤ len d l τ e.1 ∧ len d l τ e.1 ≤ M_cut then 1 else 0
  let p2 (τ : Equiv.Perm (X d l)) : ℝ := if a_loc l + 1 ≤ len d l τ (edgeEnd2 e) ∧ len d l τ (edgeEnd2 e) ≤ M_cut then 1 else 0
  let p3 (τ : Equiv.Perm (X d l)) : ℝ := if hasFirstHit d l τ e.1 (edgeEnd2 e) (a_loc l + 1) M_cut then 1 else 0
  let p4 (τ : Equiv.Perm (X d l)) : ℝ := if hasFirstHit d l τ (edgeEnd2 e) e.1 (a_loc l + 1) M_cut then 1 else 0
  have hpt : ∀ τ : Equiv.Perm (X d l),
      (if isBadM d l M_cut τ e then (1 : ℝ) else 0) ≤ p1 τ + p2 τ + p3 τ + p4 τ := fun τ => by
    have hp1 : 0 ≤ p1 τ := by dsimp only [p1]; split_ifs <;> norm_num
    have hp2 : 0 ≤ p2 τ := by dsimp only [p2]; split_ifs <;> norm_num
    have hp3 : 0 ≤ p3 τ := by dsimp only [p3]; split_ifs <;> norm_num
    have hp4 : 0 ≤ p4 τ := by dsimp only [p4]; split_ifs <;> norm_num
    by_cases hbad : isBadM d l M_cut τ e
    · rw [ite_eq_left_iff.mpr fun hc => absurd hbad hc]
      rcases hbad with h1 | h2 | h3 | h4
      · have : p1 τ = 1 := by dsimp only [p1]; exact ite_eq_left_iff.mpr fun hc => absurd h1 hc
        linarith
      · have : p2 τ = 1 := by dsimp only [p2]; exact ite_eq_left_iff.mpr fun hc => absurd h2 hc
        linarith
      · have : p3 τ = 1 := by dsimp only [p3]; exact ite_eq_left_iff.mpr fun hc => absurd h3 hc
        linarith
      · have : p4 τ = 1 := by dsimp only [p4]; exact ite_eq_left_iff.mpr fun hc => absurd h4 hc
        linarith
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc hbad]; linarith
  have hmono := avg_mono d l β hβpos.le _ (fun τ => p1 τ + p2 τ + p3 τ + p4 τ) hpt
  rw [avg_add, avg_add, avg_add] at hmono
  have hwin : avg d l β (fun σ => if a_loc l + 1 ≤ len d l σ 0 ∧ len d l σ 0 ≤ M_cut then (1 : ℝ) else 0) ≤
      C_win d β * (Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (M_cut : ℝ) / (V d l : ℝ)) :=
    prob_cycle_window_le hd hβ hL ha4 hM_lo hM_hi hq2_lo 0
  have hwin_nn : 0 ≤ avg d l β (fun σ => if a_loc l + 1 ≤ len d l σ 0 ∧ len d l σ 0 ≤ M_cut then (1 : ℝ) else 0) :=
    avg_nonneg d l hβpos.le fun _ => by split_ifs <;> norm_num
  have hp1 : avg d l β p1 = avg d l β (fun σ => if a_loc l + 1 ≤ len d l σ 0 ∧ len d l σ 0 ≤ M_cut then (1 : ℝ) else 0) :=
    avg_len_window_eq_zero β e.1
  have hp2 : avg d l β p2 = avg d l β (fun σ => if a_loc l + 1 ≤ len d l σ 0 ∧ len d l σ 0 ≤ M_cut then (1 : ℝ) else 0) :=
    avg_len_window_eq_zero β (edgeEnd2 e)
  have hp3 : avg d l β p3 ≤
      (8 * (d : ℝ) + 2 / β) * avg d l β (fun σ => if a_loc l + 1 ≤ len d l σ 0 ∧ len d l σ 0 ≤ M_cut then (1 : ℝ) else 0) +
      (4 / β) * Real.exp (-((a_loc l + 1 : ℕ) : ℝ)) :=
    prob_nn_firstHit_le_Q28 hβ1 (by omega) e.1 e.2
  have hp4 : avg d l β p4 ≤
      (8 * (d : ℝ) + 2 / β) * avg d l β (fun σ => if a_loc l + 1 ≤ len d l σ 0 ∧ len d l σ 0 ≤ M_cut then (1 : ℝ) else 0) +
      (4 / β) * Real.exp (-((a_loc l + 1 : ℕ) : ℝ)) :=
    prob_nn_firstHit_rev_le_Q28 hβ1 (by omega) e.1 e.2
  have hinv_le1 : 1 / β ≤ 1 := (div_le_one hβpos).mpr hβ1
  have h2β : 2 / β ≤ 2 := by linarith [show 2 / β = 2 * (1 / β) by ring]
  have h4β : 4 / β ≤ 4 := by linarith [show 4 / β = 4 * (1 / β) by ring]
  have hcoef : 2 + 2 * (8 * (d : ℝ) + 2 / β) ≤ 16 * (d : ℝ) + 6 := by linarith
  have hexp_nn : 0 ≤ Real.exp (-((a_loc l + 1 : ℕ) : ℝ)) := (Real.exp_pos _).le
  have hsum : avg d l β p1 + avg d l β p2 + avg d l β p3 + avg d l β p4 ≤
      (16 * (d : ℝ) + 6) * avg d l β (fun σ => if a_loc l + 1 ≤ len d l σ 0 ∧ len d l σ 0 ≤ M_cut then (1 : ℝ) else 0) +
      8 * Real.exp (-((a_loc l + 1 : ℕ) : ℝ)) := by
    have h1 := add_le_add (add_le_add (le_of_eq hp1) (le_of_eq hp2)) (add_le_add hp3 hp4)
    have h2 : (2 + 2 * (8 * (d : ℝ) + 2 / β)) *
        avg d l β (fun σ => if a_loc l + 1 ≤ len d l σ 0 ∧ len d l σ 0 ≤ M_cut then (1 : ℝ) else 0) ≤
        (16 * (d : ℝ) + 6) * avg d l β (fun σ => if a_loc l + 1 ≤ len d l σ 0 ∧ len d l σ 0 ≤ M_cut then (1 : ℝ) else 0) :=
      mul_le_mul_of_nonneg_right hcoef hwin_nn
    have h3 : 2 * ((4 / β) * Real.exp (-((a_loc l + 1 : ℕ) : ℝ))) ≤ 8 * Real.exp (-((a_loc l + 1 : ℕ) : ℝ)) := by
      have : 2 * (4 / β) ≤ 8 := by linarith
      nlinarith
    linarith
  have hmul_win : (16 * (d : ℝ) + 6) * avg d l β (fun σ => if a_loc l + 1 ≤ len d l σ 0 ∧ len d l σ 0 ≤ M_cut then (1 : ℝ) else 0) ≤
      (16 * (d : ℝ) + 6) * (C_win d β * (Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (M_cut : ℝ) / (V d l : ℝ))) :=
    mul_le_mul_of_nonneg_left hwin (by positivity)
  unfold badMUpper
  exact hmono.trans (hsum.trans (by linarith))

private lemma seqAvg_badMFrac_le {d l M_cut : ℕ} (hd : 3 ≤ d) {β : ℝ}
    (hβ : β₀_Q5 d ≤ β) (hL : L₀_Q5 d β ≤ l + 3)
    (ha4 : 4 ≤ a_loc l + 1) (hM_lo : a_loc l + 1 ≤ M_cut) (hM_hi : M_cut ≤ V d l)
    (hq2_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (M_cut : ℝ))) :
    seqAvg d l β (badMFrac d l M_cut β) ≤ badMUpper d l M_cut β := by
  have hd1 : 1 ≤ d := by omega
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ_pos : 0 < β := by linarith
  have hE_card : (Fintype.card (E d l) : ℝ) = (d : ℝ) * (V d l : ℝ) := by rw [card_E]; push_cast; ring
  unfold badMFrac
  rw [seqAvg_mul_const, seqAvg_palm_one β (fun e σ => if isBadM d l M_cut σ e then (1 : ℝ) else 0) zero_le_one
    (fun _ _ => by split_ifs <;> norm_num)]
  calc (1 / (β * (d : ℝ) * (V d l : ℝ))) * (β * ∑ e : E d l, avg d l β (fun σ => if isBadM d l M_cut σ e then (1 : ℝ) else 0))
      ≤ (1 / (β * (d : ℝ) * (V d l : ℝ))) * (β * ∑ _e : E d l, badMUpper d l M_cut β) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun e _ => avg_isBadM_le hd hβ hL ha4 hM_lo hM_hi hq2_lo e) hβ_pos.le) (by positivity)
    _ = badMUpper d l M_cut β := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hE_card]
        field_simp [hβ_pos.ne', hd_pos.ne', hV_pos.ne']

private lemma card_z_mem_cutNbhd_le {d l r k a : ℕ} (σ : Equiv.Perm (X d l))
    (t : BoxInj d l r k) (v : X d l) :
    ((Finset.univ : Finset (X d l)).filter fun z : X d l =>
        v ∈ cutNbhd σ (shiftedCut t z) a).card ≤ k * (a + 1) := by
  let S : Finset (X d l) := (Finset.univ : Finset (Fin k)).biUnion fun i =>
    (Finset.range (a + 1)).image fun q => (σ : X d l → X d l)^[q] v - (t i).1
  have hsub : (Finset.univ : Finset (X d l)).filter (fun z : X d l => v ∈ cutNbhd σ (shiftedCut t z) a) ⊆ S := by
    intro z hz
    have hmem := (Finset.mem_filter.mp hz).2
    unfold cutNbhd at hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hqmem⟩
    rcases Finset.mem_image.mp hqmem with ⟨q, hqr, hveq⟩
    have hiter : (σ : X d l → X d l)^[q] v = shiftedCut t z i := by
      rw [← hveq]
      have hinv : ∀ (m : ℕ) (u : X d l),
          (σ : X d l → X d l)^[m] (((σ⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[m] u) = u := by
        intro m; induction m with
        | zero => intro u; rfl
        | succ m ih => intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact hinv q _
    have hzeq : (σ : X d l → X d l)^[q] v - (t i).1 = z := by
      rw [hiter]; unfold shiftedCut; abel
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨q, hqr, hzeq⟩⟩
  calc _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ ∑ _i : Fin k, ((Finset.range (a + 1)).image fun q => (σ : X d l → X d l)^[q] v - (t _i).1).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, (Finset.range (a + 1)).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = k * (a + 1) := by simp

private lemma zt_avg_cutHitFrac_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo : ℝ}
    (hβ : 1 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo) :
    let r := r_param d l
    let k := k_param d l
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t => seqAvg d l β (cutHitFrac d l k β (shiftedCut t z))) ≤
      4 / (k : ℝ) := by
  intro r k
  have hd1 : 1 ≤ d := by omega
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hβ_pos : 0 < β := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := hSpec.hk_ge16; omega)
  have hcardB_pos : (0 : ℝ) < (Fintype.card (BoxInj d l r k) : ℝ) :=
    Nat.cast_pos.mpr (card_boxInj_pos hSpec.hr_le hSpec.hkr)
  let lam0 : ℝ := β * (d : ℝ) * (V d l : ℝ)
  have hlam0_pos : 0 < lam0 := by positivity
  -- Swap `∑ z` inside `boxInjAvg` and `seqAvg`:
  have hch_bd : ∀ (z : X d l) (t : BoxInj d l r k) (n : ℕ) (f : Fin n → E d l),
      |cutHitFrac d l k β (shiftedCut t z) n f| ≤ (1 / lam0) * (2 : ℝ) ^ n := fun z t n f => by
    unfold cutHitFrac
    have hnn : 0 ≤ (1 / lam0) * ∑ j : Fin n,
        if postRunL d l n f j.val (edgeEnd2 (f j)) ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l) ∨
           postRunL d l n f j.val (f j).1 ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l)
        then (1 : ℝ) else 0 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    rw [abs_of_nonneg hnn]
    calc _ ≤ (1 / lam0) * ∑ _j : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num) (by positivity)
      _ = (1 / lam0) * (n : ℝ) := by simp
      _ ≤ (1 / lam0) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left (nat_le_two_pow n) (by positivity)
  have hswap_t : (1 / (V d l : ℝ)) * ∑ z : X d l,
        boxInjAvg d l r k (fun t => seqAvg d l β (cutHitFrac d l k β (shiftedCut t z))) =
      boxInjAvg d l r k (fun t =>
        seqAvg d l β (fun n f => (1 / (V d l : ℝ)) * ∑ z : X d l, cutHitFrac d l k β (shiftedCut t z) n f)) := by
    unfold boxInjAvg
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hcomm : (1 / (V d l : ℝ)) * ((1 / (Fintype.card (BoxInj d l r k) : ℝ)) *
        ∑ t : BoxInj d l r k, ∑ z : X d l, seqAvg d l β (cutHitFrac d l k β (shiftedCut t z))) =
        (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ t : BoxInj d l r k,
          (1 / (V d l : ℝ)) * ∑ z : X d l, seqAvg d l β (cutHitFrac d l k β (shiftedCut t z)) := by
      rw [← mul_assoc, mul_comm (1 / (V d l : ℝ)), mul_assoc, Finset.mul_sum]
    rw [hcomm]; congr 1; refine Finset.sum_congr rfl fun t _ => ?_
    symm; dsimp only
    rw [seqAvg_mul_const, seqAvg_fin_sum_of_pow d l β (Finset.univ : Finset (X d l))
      (fun z n f => cutHitFrac d l k β (shiftedCut t z) n f) (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
      (fun z _ n f => hch_bd z t n f)]
  rw [hswap_t]
  have hper_t : ∀ t : BoxInj d l r k,
      seqAvg d l β (fun n f => (1 / (V d l : ℝ)) * ∑ z : X d l, cutHitFrac d l k β (shiftedCut t z) n f) ≤
        4 / (k : ℝ) := fun t => by
    have hpt : ∀ (n : ℕ) (f : Fin n → E d l),
        (1 / (V d l : ℝ)) * ∑ z : X d l, cutHitFrac d l k β (shiftedCut t z) n f ≤
        (4 / (k : ℝ)) * ((1 / lam0) * (n : ℝ)) := fun n f => by
      unfold cutHitFrac
      have hrew : (1 / (V d l : ℝ)) * ∑ z : X d l, (1 / lam0) * ∑ j : Fin n,
            (if postRunL d l n f j.val (edgeEnd2 (f j)) ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l) ∨
                postRunL d l n f j.val (f j).1 ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l)
             then (1 : ℝ) else 0) =
          (1 / lam0) * ∑ j : Fin n, (1 / (V d l : ℝ)) * ∑ z : X d l,
            if postRunL d l n f j.val (edgeEnd2 (f j)) ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l) ∨
               postRunL d l n f j.val (f j).1 ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l)
            then (1 : ℝ) else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm (1 / (V d l : ℝ)), mul_assoc, Finset.mul_sum]
      rw [hrew]
      have hj_le : ∀ j : Fin n,
          (1 / (V d l : ℝ)) * ∑ z : X d l,
            (if postRunL d l n f j.val (edgeEnd2 (f j)) ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l) ∨
                postRunL d l n f j.val (f j).1 ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l)
             then (1 : ℝ) else 0) ≤ 4 / (k : ℝ) := fun j => by
        have hor : ∀ z : X d l,
            (if postRunL d l n f j.val (edgeEnd2 (f j)) ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l) ∨
                postRunL d l n f j.val (f j).1 ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l)
             then (1 : ℝ) else 0) ≤
            (if postRunL d l n f j.val (edgeEnd2 (f j)) ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l) then (1 : ℝ) else 0) +
            (if postRunL d l n f j.val (f j).1 ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l) then (1 : ℝ) else 0) := by
          intro z
          by_cases h1 : postRunL d l n f j.val (edgeEnd2 (f j)) ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l) <;>
            by_cases h2 : postRunL d l n f j.val (f j).1 ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l) <;>
            simp [h1, h2]
        have hsum_v : ∀ v : X d l,
            (∑ z : X d l, if v ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l) then (1 : ℝ) else 0) ≤
              (k : ℝ) * ((2 * a_loc l + 1 : ℕ) : ℝ) := fun v => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_z_mem_cutNbhd_le (endpL d l n f) t v
        have hsum2 : (∑ z : X d l, if postRunL d l n f j.val (edgeEnd2 (f j)) ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l) ∨
              postRunL d l n f j.val (f j).1 ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l)
            then (1 : ℝ) else 0) ≤ 2 * (k : ℝ) * ((2 * a_loc l + 1 : ℕ) : ℝ) := by
          calc _ ≤ ∑ z : X d l, ((if postRunL d l n f j.val (edgeEnd2 (f j)) ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l) then (1 : ℝ) else 0) +
                (if postRunL d l n f j.val (f j).1 ∈ cutNbhd (endpL d l n f) (shiftedCut t z) (2 * a_loc l) then (1 : ℝ) else 0)) :=
                Finset.sum_le_sum fun z _ => hor z
            _ = _ + _ := Finset.sum_add_distrib
            _ ≤ (k : ℝ) * ((2 * a_loc l + 1 : ℕ) : ℝ) + (k : ℝ) * ((2 * a_loc l + 1 : ℕ) : ℝ) := by
                exact add_le_add (hsum_v _) (hsum_v _)
            _ = 2 * (k : ℝ) * ((2 * a_loc l + 1 : ℕ) : ℝ) := by ring
        have h2a : ((2 * a_loc l + 1 : ℕ) : ℝ) ≤ 2 * ((a_loc l + 1 : ℕ) : ℝ) := by push_cast; linarith
        calc (1 / (V d l : ℝ)) * ∑ z : X d l, _
            ≤ (1 / (V d l : ℝ)) * (2 * (k : ℝ) * ((2 * a_loc l + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum2 (by positivity)
          _ ≤ (1 / (V d l : ℝ)) * (2 * (k : ℝ) * (2 * ((a_loc l + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2a (by positivity)) (by positivity)
          _ = 4 * ((k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ)) := by ring
          _ ≤ 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hSpec.hcut_ovl (by norm_num)
          _ = 4 / (k : ℝ) := by ring
      calc (1 / lam0) * ∑ j : Fin n, _
          ≤ (1 / lam0) * ∑ _j : Fin n, (4 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj_le j) (by positivity)
        _ = (4 / (k : ℝ)) * ((1 / lam0) * (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hB : 0 ≤ (1 + 4 / (k : ℝ)) * (1 / lam0) := by positivity
    have hmo := seqAvg_mono_of_pow
      (φ := fun n f => (1 / (V d l : ℝ)) * ∑ z : X d l, cutHitFrac d l k β (shiftedCut t z) n f)
      (ψ := fun n _ => (4 / (k : ℝ)) * ((1 / lam0) * (n : ℝ)))
      d l hβ_pos.le hB (by norm_num : (0 : ℝ) ≤ 2)
      (fun n f => by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hVcard : (Fintype.card (X d l) : ℝ) = (V d l : ℝ) := by simp [X, V, ZMod.card]
        calc (1 / (V d l : ℝ)) * |∑ z : X d l, cutHitFrac d l k β (shiftedCut t z) n f|
            ≤ (1 / (V d l : ℝ)) * ∑ _z : X d l, ((1 / lam0) * (2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => hch_bd z t n f)) (by positivity)
          _ = (1 / lam0) * (2 : ℝ) ^ n := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hVcard, ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]
          _ ≤ (1 + 4 / (k : ℝ)) * (1 / lam0) * (2 : ℝ) ^ n := by
              have : 0 ≤ (4 / (k : ℝ)) * (1 / lam0) * (2 : ℝ) ^ n := by positivity
              linarith)
      (fun n _ => by
        rw [abs_of_nonneg (by positivity)]
        calc (4 / (k : ℝ)) * ((1 / lam0) * (n : ℝ)) ≤ (4 / (k : ℝ)) * ((1 / lam0) * (2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (nat_le_two_pow n) (by positivity)) (by positivity)
          _ ≤ (1 + 4 / (k : ℝ)) * (1 / lam0) * (2 : ℝ) ^ n := by
              have : 0 ≤ (1 / lam0) * (2 : ℝ) ^ n := by positivity
              linarith)
      hpt
    have hRHS : seqAvg d l β (fun n _ => (4 / (k : ℝ)) * ((1 / lam0) * (n : ℝ))) = 4 / (k : ℝ) := by
      rw [seqAvg_mul_const, seqAvg_mul_const, seqAvg_count_eq]
      have hmean1 : (1 / lam0) * ((d : ℝ) * (V d l : ℝ) * β) = 1 := by
        dsimp only [lam0]; field_simp [hβ_pos.ne', hd_pos.ne', hV_pos.ne']
      rw [hmean1, mul_one]
    exact hmo.trans_eq hRHS
  unfold boxInjAvg
  calc (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ t : BoxInj d l r k, _
      ≤ (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ _t : BoxInj d l r k, (4 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hper_t t) (by positivity)
    _ = 4 / (k : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hcardB_pos.ne', one_mul]

private lemma zt_avg_not_G_cut_le {d l M_cut : ℕ} (hd : 3 ≤ d) (hM1 : 1 ≤ M_cut)
    {β M C_p c_lam_lo : ℝ} (hβ : 1 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo) :
    let r := r_param d l
    let k := k_param d l
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        seqAvg d l β (fun n f =>
          if G_cut M_cut (endpL d l n f) (shiftedCut t z) (shiftedCut_injective t z) then (0 : ℝ) else 1)) ≤
      ((V d l : ℝ) / (M_cut : ℝ)) * (2 * C_p / Real.sqrt (k : ℝ)) := by
  intro r k
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hM_pos : (0 : ℝ) < (M_cut : ℝ) := Nat.cast_pos.mpr hM1
  have hβ_pos : 0 < β := by linarith
  have hpt : ∀ (T : Fin k → X d l) (hT : Function.Injective T) (σ : Equiv.Perm (X d l)),
      (if G_cut M_cut σ T hT then (0 : ℝ) else 1) ≤
      ((V d l : ℝ) / (M_cut : ℝ)) * (Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) + maxUncut σ T) := fun T hT σ => by
    have hnn1 : 0 ≤ Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ maxUncut σ T := by unfold maxUncut; positivity
    by_cases hG : G_cut M_cut σ T hT
    · rw [ite_eq_left_iff.mpr fun hc => absurd hG hc]; positivity
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc hG]
      unfold G_cut at hG; push Not at hG
      have hge : (M_cut : ℝ) / (V d l : ℝ) ≤ Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) + maxUncut σ T := by
        by_cases h1 : ∃ r0 : Fin k, M_cut < inLen σ T hT r0
        · rcases h1 with ⟨r0, hr0⟩
          have hw_nn : 0 ≤ segWeight σ T hT r0 := by unfold segWeight; positivity
          have hw_ge : (M_cut : ℝ) / (V d l : ℝ) ≤ segWeight σ T hT r0 :=
            div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt hr0) hV_pos.le
          have hsq_le : (segWeight σ T hT r0) ^ 2 ≤ ∑ j : Fin k, (segWeight σ T hT j) ^ 2 :=
            Finset.single_le_sum (f := fun j => (segWeight σ T hT j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ r0)
          have hsqrt : segWeight σ T hT r0 ≤ Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) := by
            rw [← Real.sqrt_sq hw_nn]; exact Real.sqrt_le_sqrt hsq_le
          linarith
        · push Not at h1
          rcases hG h1 with ⟨v, hnv, hlv⟩
          have hmem_filt : v ∈ Finset.univ.filter (fun u : X d l => ∀ j : Fin k, T j ∉ cycleFinset σ u) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
            have hbi := biUnion_inArc_eq σ T hT
            have hvbi : v ∈ (Finset.univ : Finset (Fin k)).biUnion (inArc σ T hT) := by
              rw [hbi]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hj⟩⟩
            rcases Finset.mem_biUnion.mp hvbi with ⟨r0, _, hvr0⟩
            exact hnv r0 hvr0
          have hsup_ge : len d l σ v ≤ (Finset.univ.filter (fun u : X d l => ∀ j : Fin k, T j ∉ cycleFinset σ u)).sup (fun u => len d l σ u) :=
            Finset.le_sup (f := fun u => len d l σ u) hmem_filt
          have hmax_ge : (M_cut : ℝ) / (V d l : ℝ) ≤ maxUncut σ T := by
            unfold maxUncut; exact div_le_div_of_nonneg_right (by exact_mod_cast (le_of_lt hlv).trans hsup_ge) hV_pos.le
          linarith
      calc (1 : ℝ) = ((V d l : ℝ) / (M_cut : ℝ)) * ((M_cut : ℝ) / (V d l : ℝ)) := by field_simp [hV_pos.ne', hM_pos.ne']
        _ ≤ ((V d l : ℝ) / (M_cut : ℝ)) * (Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) + maxUncut σ T) :=
            mul_le_mul_of_nonneg_left hge (by positivity)
  have hper : ∀ (z : X d l) (t : BoxInj d l r k),
      seqAvg d l β (fun n f =>
        if G_cut M_cut (endpL d l n f) (shiftedCut t z) (shiftedCut_injective t z) then (0 : ℝ) else 1) ≤
      ((V d l : ℝ) / (M_cut : ℝ)) *
        (avg d l β (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) +
         avg d l β (fun σ => maxUncut σ (shiftedCut t z))) := fun z t => by
    rw [seqAvg_endpL_eq_avg d l β (fun σ => if G_cut M_cut σ (shiftedCut t z) (shiftedCut_injective t z) then (0 : ℝ) else 1)]
    have hm := avg_mono d l β hβ_pos.le _ _ (hpt (shiftedCut t z) (shiftedCut_injective t z))
    rw [avg_mul_const, avg_add] at hm; exact hm
  have hzt_le : (1 / (V d l : ℝ)) * ∑ z : X d l,
        boxInjAvg d l r k (fun t =>
          seqAvg d l β (fun n f =>
            if G_cut M_cut (endpL d l n f) (shiftedCut t z) (shiftedCut_injective t z) then (0 : ℝ) else 1)) ≤
      ((V d l : ℝ) / (M_cut : ℝ)) *
        ((1 / (V d l : ℝ)) * ∑ z : X d l,
            boxInjAvg d l r k (fun t => avg d l β (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) +
         (1 / (V d l : ℝ)) * ∑ z : X d l,
            boxInjAvg d l r k (fun t => avg d l β (fun σ => maxUncut σ (shiftedCut t z)))) := by
    have hcardB_nn : (0 : ℝ) ≤ 1 / (Fintype.card (BoxInj d l r k) : ℝ) := by positivity
    have hsum_z : (1 / (V d l : ℝ)) * ∑ z : X d l,
          boxInjAvg d l r k (fun t =>
            seqAvg d l β (fun n f =>
              if G_cut M_cut (endpL d l n f) (shiftedCut t z) (shiftedCut_injective t z) then (0 : ℝ) else 1)) ≤
        (1 / (V d l : ℝ)) * ∑ z : X d l,
          boxInjAvg d l r k (fun t =>
            ((V d l : ℝ) / (M_cut : ℝ)) *
              (avg d l β (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) +
               avg d l β (fun σ => maxUncut σ (shiftedCut t z)))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hper z t) hcardB_nn) (by positivity)
    refine hsum_z.trans_eq ?_
    unfold boxInjAvg
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    ring
  have hsum_Cp :
      (1 / (V d l : ℝ)) * ∑ z : X d l,
          boxInjAvg d l r k (fun t => avg d l β (fun σ => Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) +
      (1 / (V d l : ℝ)) * ∑ z : X d l,
          boxInjAvg d l r k (fun t => avg d l β (fun σ => maxUncut σ (shiftedCut t z))) ≤
      2 * C_p / Real.sqrt (k : ℝ) := by
    have h1 := add_le_add hSpec.hsqrt_wsq hSpec.huncut
    exact h1.trans_eq (by ring)
  exact hzt_le.trans (mul_le_mul_of_nonneg_left hsum_Cp (by positivity))

/-! ### Section 4: Master `L²` Concentration Theorems for `W_diff_cut` and `W_same_cut` -/

private lemma seqAvg_W_H_sub_empH_sq_per_cut {d l k M_cut : ℕ} (hd1 : 1 ≤ d)
    {β : ℝ} (hβ_pos : 0 < β) (T : Fin k → X d l) (hT : Function.Injective T)
    (W_fn : ∀ (n : ℕ), (Fin n → E d l) → ℝ)
    (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (hW_bounds : ∀ (n : ℕ) (f : Fin n → E d l),
      0 ≤ W_fn n f ∧ W_fn n f ≤ (n : ℝ) / (β * (d : ℝ) * (V d l : ℝ)))
    (hW_match : ∀ (n : ℕ) (f : Fin n → E d l),
      G_cut M_cut (endpL d l n f) T hT →
      |W_fn n f - empH d l β P n f| ≤ badMFrac d l M_cut β n f + cutHitFrac d l k β T n f) :
    let lam0 := β * (d : ℝ) * (V d l : ℝ)
    seqAvg d l β (fun n f => (W_fn n f - empH d l β P n f) ^ 2) ≤
      2 * seqAvg d l β (badMFrac d l M_cut β) +
      2 * seqAvg d l β (cutHitFrac d l k β T) +
      4 * seqAvg d l β (fun n f => if G_cut M_cut (endpL d l n f) T hT then (0 : ℝ) else 1) +
      4 * (1 / lam0) := by
  intro lam0
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hlam0_pos : 0 < lam0 := by positivity
  have hEb_all : ∀ (n : ℕ) (f : Fin n → E d l), 0 ≤ empH d l β P n f ∧ empH d l β P n f ≤ (n : ℝ) / lam0 := fun n f => by
    unfold empH
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num), ?_⟩
    calc _ ≤ (1 / lam0) * ∑ _j : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num) (by positivity)
      _ = (n : ℝ) / lam0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  have hpt : ∀ (n : ℕ) (f : Fin n → E d l),
      (W_fn n f - empH d l β P n f) ^ 2 ≤
      2 * badMFrac d l M_cut β n f + 2 * cutHitFrac d l k β T n f +
      4 * (if G_cut M_cut (endpL d l n f) T hT then (0 : ℝ) else 1) +
      4 * (((n : ℝ) - lam0) ^ 2 / lam0 ^ 2) := fun n f => by
    have hWb := hW_bounds n f
    have hEb := hEb_all n f
    have hbm_nn : 0 ≤ badMFrac d l M_cut β n f :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    have hch_nn : 0 ≤ cutHitFrac d l k β T n f :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    have hab : |W_fn n f - empH d l β P n f| ≤ (n : ℝ) / lam0 := abs_le.mpr ⟨by linarith, by linarith⟩
    by_cases hn2 : (n : ℝ) ≤ 2 * lam0
    · have hratio : (n : ℝ) / lam0 ≤ 2 := (div_le_iff₀ hlam0_pos).mpr (by linarith)
      by_cases hG : G_cut M_cut (endpL d l n f) T hT
      · rw [ite_eq_left_iff.mpr fun hc => absurd hG hc]
        have hsq : (W_fn n f - empH d l β P n f) ^ 2 ≤ 2 * |W_fn n f - empH d l β P n f| := by
          rw [← sq_abs]
          calc |W_fn n f - empH d l β P n f| ^ 2 = |W_fn n f - empH d l β P n f| * |W_fn n f - empH d l β P n f| := sq _
            _ ≤ ((n : ℝ) / lam0) * |W_fn n f - empH d l β P n f| := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
            _ ≤ 2 * |W_fn n f - empH d l β P n f| := mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
        have hmt := hW_match n f hG
        linarith [show 0 ≤ 4 * (((n : ℝ) - lam0) ^ 2 / lam0 ^ 2) by positivity]
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc hG]
        have hsq : (W_fn n f - empH d l β P n f) ^ 2 ≤ 4 := by
          rw [← sq_abs]
          calc |W_fn n f - empH d l β P n f| ^ 2 ≤ ((n : ℝ) / lam0) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
            _ ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
            _ = 4 := by norm_num
        linarith [show 0 ≤ 4 * (((n : ℝ) - lam0) ^ 2 / lam0 ^ 2) by positivity]
    · have hgt : 2 * lam0 < (n : ℝ) := not_le.mp hn2
      have hsq : (W_fn n f - empH d l β P n f) ^ 2 ≤ ((n : ℝ) / lam0) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      have h4 : ((n : ℝ) / lam0) ^ 2 ≤ 4 * (((n : ℝ) - lam0) ^ 2 / lam0 ^ 2) := by
        rw [div_pow, mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg lam0)
      have hG_nn : 0 ≤ (if G_cut M_cut (endpL d l n f) T hT then (0 : ℝ) else 1) := by split_ifs <;> norm_num
      linarith
  have h14 : ∀ n : ℕ, (1 : ℝ) ≤ (4 : ℝ) ^ n := fun n => one_le_pow₀ (by norm_num)
  have h24 : ∀ n : ℕ, (n : ℝ) ≤ (4 : ℝ) ^ n := fun n => (nat_le_two_pow n).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  let M0 : ℝ := 1 / lam0 ^ 2 + 1 / lam0 + 1
  have hM0_ge1 : 1 ≤ M0 := by dsimp only [M0]; linarith [show (0 : ℝ) ≤ 1 / lam0 ^ 2 + 1 / lam0 by positivity]
  have hM_ge : ∀ n : ℕ, (1 : ℝ) ≤ M0 * (4 : ℝ) ^ n := fun n => one_le_mul_of_one_le_of_one_le hM0_ge1 (h14 n)
  have hinv_le : ∀ n : ℕ, (n : ℝ) / lam0 ≤ M0 * (4 : ℝ) ^ n := fun n => by
    have hdiv : (n : ℝ) / lam0 ≤ (1 / lam0) * (4 : ℝ) ^ n := by rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (h24 n) hlam0_pos.le
    have hle : 1 / lam0 ≤ M0 := by dsimp only [M0]; linarith [show (0 : ℝ) ≤ 1 / lam0 ^ 2 + 1 by positivity]
    exact hdiv.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  have hsq_le : ∀ n : ℕ, (n : ℝ) ^ 2 / lam0 ^ 2 ≤ M0 * (4 : ℝ) ^ n := fun n => by
    have hdiv : (n : ℝ) ^ 2 / lam0 ^ 2 ≤ (1 / lam0 ^ 2) * (4 : ℝ) ^ n := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (nat_sq_le_four_pow n) (sq_nonneg _)
    have hle : 1 / lam0 ^ 2 ≤ M0 := by dsimp only [M0]; linarith [show (0 : ℝ) ≤ 1 / lam0 + 1 by positivity]
    exact hdiv.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  have hbd1 : ∀ n f, |2 * badMFrac d l M_cut β n f| ≤ 2 * M0 * (4 : ℝ) ^ n := fun n f => by
    have hnn : 0 ≤ badMFrac d l M_cut β n f := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    have hle : badMFrac d l M_cut β n f ≤ (n : ℝ) / lam0 := by
      unfold badMFrac
      calc _ ≤ (1 / lam0) * ∑ _j : Fin n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num) (by positivity)
        _ = (n : ℝ) / lam0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
    rw [abs_of_nonneg (by positivity)]; linarith [hinv_le n]
  have hbd2 : ∀ n f, |2 * cutHitFrac d l k β T n f| ≤ 2 * M0 * (4 : ℝ) ^ n := fun n f => by
    have hnn : 0 ≤ cutHitFrac d l k β T n f := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    have hle : cutHitFrac d l k β T n f ≤ (n : ℝ) / lam0 := by
      unfold cutHitFrac
      calc _ ≤ (1 / lam0) * ∑ _j : Fin n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num) (by positivity)
        _ = (n : ℝ) / lam0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
    rw [abs_of_nonneg (by positivity)]; linarith [hinv_le n]
  have hbd3 : ∀ n f, |4 * (if G_cut M_cut (endpL d l n f) T hT then (0 : ℝ) else 1)| ≤ 4 * M0 * (4 : ℝ) ^ n := fun n f => by
    have hle : |4 * (if G_cut M_cut (endpL d l n f) T hT then (0 : ℝ) else 1)| ≤ 4 := by split_ifs <;> norm_num
    linarith [hM_ge n]
  have hbd4 : ∀ (n : ℕ) (_ : Fin n → E d l), |4 * (((n : ℝ) - lam0) ^ 2 / lam0 ^ 2)| ≤ 8 * M0 * (4 : ℝ) ^ n := fun n _ => by
    rw [abs_of_nonneg (by positivity)]
    have hn2 : ((n : ℝ) - lam0) ^ 2 / lam0 ^ 2 ≤ (n : ℝ) ^ 2 / lam0 ^ 2 + 1 := by
      rw [← div_add_same (sq_pos_of_pos hlam0_pos).ne']
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (sq_nonneg _)
    linarith [hsq_le n, hM_ge n]
  have hBtot : 0 ≤ 16 * M0 := by positivity
  have hmo := seqAvg_mono_of_pow
    (φ := fun n f => (W_fn n f - empH d l β P n f) ^ 2)
    (ψ := fun n f => 2 * badMFrac d l M_cut β n f + 2 * cutHitFrac d l k β T n f +
      4 * (if G_cut M_cut (endpL d l n f) T hT then (0 : ℝ) else 1) + 4 * (((n : ℝ) - lam0) ^ 2 / lam0 ^ 2))
    d l hβ_pos.le hBtot (by norm_num : (0 : ℝ) ≤ 4)
    (fun n f => by
      have hWb := hW_bounds n f; have hEb := hEb_all n f
      have hab : |W_fn n f - empH d l β P n f| ≤ (n : ℝ) / lam0 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsq : (W_fn n f - empH d l β P n f) ^ 2 ≤ (n : ℝ) ^ 2 / lam0 ^ 2 := by
        rw [← sq_abs, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      linarith [hsq_le n, hM_ge n])
    (fun n f => ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hbd1 n f) (hbd2 n f))) (hbd3 n f)))
      (hbd4 n f))).trans (by linarith [hM_ge n]))
    hpt
  have hadd1 := seqAvg_add_of_pow
    (φ := fun n f => 2 * badMFrac d l M_cut β n f + 2 * cutHitFrac d l k β T n f +
      4 * (if G_cut M_cut (endpL d l n f) T hT then (0 : ℝ) else 1))
    (ψ := fun n _ => 4 * (((n : ℝ) - lam0) ^ 2 / lam0 ^ 2))
    d l β hBtot (by norm_num : (0 : ℝ) ≤ 4)
    (fun n f => ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hbd1 n f) (hbd2 n f))) (hbd3 n f))).trans (by linarith [hM_ge n]))
    (fun n f => (hbd4 n f).trans (by linarith [hM_ge n]))
  have hadd2 := seqAvg_add_of_pow
    (φ := fun n f => 2 * badMFrac d l M_cut β n f + 2 * cutHitFrac d l k β T n f)
    (ψ := fun n f => 4 * (if G_cut M_cut (endpL d l n f) T hT then (0 : ℝ) else 1))
    d l β hBtot (by norm_num : (0 : ℝ) ≤ 4)
    (fun n f => ((abs_add_le _ _).trans (add_le_add (hbd1 n f) (hbd2 n f))).trans (by linarith [hM_ge n]))
    (fun n f => (hbd3 n f).trans (by linarith [hM_ge n]))
  have hadd3 := seqAvg_add_of_pow
    (φ := fun n f => 2 * badMFrac d l M_cut β n f)
    (ψ := fun n f => 2 * cutHitFrac d l k β T n f)
    d l β hBtot (by norm_num : (0 : ℝ) ≤ 4)
    (fun n f => (hbd1 n f).trans (by linarith [hM_ge n]))
    (fun n f => (hbd2 n f).trans (by linarith [hM_ge n]))
  rw [hadd1, hadd2, hadd3, seqAvg_mul_const, seqAvg_mul_const, seqAvg_mul_const, seqAvg_mul_const,
    seqAvg_rel_count_var hd1 hβ_pos] at hmo
  exact hmo

private lemma zt_seqAvg_W_H_sub_empH_sq_le {d l M_cut : ℕ} (hd : 3 ≤ d)
    {β M C_p c_lam_lo : ℝ} (hβ : β₀_Q5 d ≤ β) (hL : L₀_Q5 d β ≤ l + 3)
    (ha4 : 4 ≤ a_loc l + 1) (hM_lo : a_loc l + 1 ≤ M_cut) (hM_hi : M_cut ≤ V d l)
    (hq2_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (M_cut : ℝ)))
    (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo)
    (W_fn : ∀ (T : Fin (k_param d l) → X d l) (_hT : Function.Injective T) (n : ℕ), (Fin n → E d l) → ℝ)
    (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (hW_bounds : ∀ (T : Fin (k_param d l) → X d l) (hT : Function.Injective T) (n : ℕ) (f : Fin n → E d l),
      0 ≤ W_fn T hT n f ∧ W_fn T hT n f ≤ (n : ℝ) / (β * (d : ℝ) * (V d l : ℝ)))
    (hW_match : ∀ (T : Fin (k_param d l) → X d l) (hT : Function.Injective T) (n : ℕ) (f : Fin n → E d l),
      G_cut M_cut (endpL d l n f) T hT →
      |W_fn T hT n f - empH d l β P n f| ≤
        badMFrac d l M_cut β n f + cutHitFrac d l (k_param d l) β T n f) :
    let r := r_param d l
    let k := k_param d l
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        seqAvg d l β (fun n f =>
          (W_fn (shiftedCut t z) (shiftedCut_injective t z) n f - empH d l β P n f) ^ 2)) ≤
      2 * badMUpper d l M_cut β + 8 / (k : ℝ) +
        4 * ((V d l : ℝ) / (M_cut : ℝ)) * (2 * C_p / Real.sqrt (k : ℝ)) +
        4 / (V d l : ℝ) := by
  intro r k
  have hd1 : 1 ≤ d := by omega
  have hM1 : 1 ≤ M_cut := by omega
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  let lam0 : ℝ := β * (d : ℝ) * (V d l : ℝ)
  have hcardB_pos : (0 : ℝ) < (Fintype.card (BoxInj d l r k) : ℝ) :=
    Nat.cast_pos.mpr (card_boxInj_pos hSpec.hr_le hSpec.hkr)
  have hVcard : (Fintype.card (X d l) : ℝ) = (V d l : ℝ) := by simp [X, V, ZMod.card]
  have hper_zt : ∀ (z : X d l) (t : BoxInj d l r k),
      seqAvg d l β (fun n f => (W_fn (shiftedCut t z) (shiftedCut_injective t z) n f - empH d l β P n f) ^ 2) ≤
      2 * seqAvg d l β (badMFrac d l M_cut β) +
      2 * seqAvg d l β (cutHitFrac d l k β (shiftedCut t z)) +
      4 * seqAvg d l β (fun n f => if G_cut M_cut (endpL d l n f) (shiftedCut t z) (shiftedCut_injective t z) then (0 : ℝ) else 1) +
      4 * (1 / lam0) := fun z t =>
    seqAvg_W_H_sub_empH_sq_per_cut hd1 hβ_pos (shiftedCut t z) (shiftedCut_injective t z)
      (W_fn (shiftedCut t z) (shiftedCut_injective t z)) P
      (hW_bounds (shiftedCut t z) (shiftedCut_injective t z))
      (hW_match (shiftedCut t z) (shiftedCut_injective t z))
  -- Average `hper_zt` over `z` and `t`:
  have hzt_const : ∀ c : ℝ, (1 / (V d l : ℝ)) * ∑ _z : X d l, boxInjAvg d l r k (fun _ => c) = c := fun c => by
    unfold boxInjAvg
    have h1 : (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ _t : BoxInj d l r k, c = c := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hcardB_pos.ne', one_mul]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hVcard, ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]
  have hsum_all :
      (1 / (V d l : ℝ)) * ∑ z : X d l,
        boxInjAvg d l r k (fun t =>
          seqAvg d l β (fun n f => (W_fn (shiftedCut t z) (shiftedCut_injective t z) n f - empH d l β P n f) ^ 2)) ≤
      2 * seqAvg d l β (badMFrac d l M_cut β) +
      2 * ((1 / (V d l : ℝ)) * ∑ z : X d l, boxInjAvg d l r k (fun t => seqAvg d l β (cutHitFrac d l k β (shiftedCut t z)))) +
      4 * ((1 / (V d l : ℝ)) * ∑ z : X d l, boxInjAvg d l r k (fun t =>
        seqAvg d l β (fun n f => if G_cut M_cut (endpL d l n f) (shiftedCut t z) (shiftedCut_injective t z) then (0 : ℝ) else 1))) +
      4 * (1 / lam0) := by
    have hcardB_nn : (0 : ℝ) ≤ 1 / (Fintype.card (BoxInj d l r k) : ℝ) := by positivity
    have h1 : (1 / (V d l : ℝ)) * ∑ z : X d l,
          boxInjAvg d l r k (fun t =>
            seqAvg d l β (fun n f => (W_fn (shiftedCut t z) (shiftedCut_injective t z) n f - empH d l β P n f) ^ 2)) ≤
        (1 / (V d l : ℝ)) * ∑ z : X d l,
          boxInjAvg d l r k (fun t =>
            2 * seqAvg d l β (badMFrac d l M_cut β) +
            2 * seqAvg d l β (cutHitFrac d l k β (shiftedCut t z)) +
            4 * seqAvg d l β (fun n f => if G_cut M_cut (endpL d l n f) (shiftedCut t z) (shiftedCut_injective t z) then (0 : ℝ) else 1) +
            4 * (1 / lam0)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hper_zt z t) hcardB_nn) (by positivity)
    refine h1.trans_eq ?_
    have hexpand : ∀ (a c : ℝ) (f1 f2 : X d l → BoxInj d l r k → ℝ),
        (1 / (V d l : ℝ)) * ∑ z : X d l, boxInjAvg d l r k (fun t => a + 2 * f1 z t + 4 * f2 z t + c) =
        a + 2 * ((1 / (V d l : ℝ)) * ∑ z : X d l, boxInjAvg d l r k (fun t => f1 z t)) +
        4 * ((1 / (V d l : ℝ)) * ∑ z : X d l, boxInjAvg d l r k (fun t => f2 z t)) + c := fun a c f1 f2 => by
      have hb : ∀ z : X d l, boxInjAvg d l r k (fun t => a + 2 * f1 z t + 4 * f2 z t + c) =
          boxInjAvg d l r k (fun _ => a) + 2 * boxInjAvg d l r k (fun t => f1 z t) +
          4 * boxInjAvg d l r k (fun t => f2 z t) + boxInjAvg d l r k (fun _ => c) := fun z => by
        unfold boxInjAvg
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      simp_rw [hb, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [mul_add, mul_add, mul_add]
      have hca := hzt_const a
      have hcc := hzt_const c
      linarith
    exact hexpand _ _ _ _
  have hb1 := mul_le_mul_of_nonneg_left (seqAvg_badMFrac_le hd hβ hL ha4 hM_lo hM_hi hq2_lo) (by norm_num : (0 : ℝ) ≤ 2)
  have hb2 := mul_le_mul_of_nonneg_left (zt_avg_cutHitFrac_le hd hβ1 hSpec) (by norm_num : (0 : ℝ) ≤ 2)
  have hb3 := mul_le_mul_of_nonneg_left (zt_avg_not_G_cut_le hd hM1 hβ1 hSpec) (by norm_num : (0 : ℝ) ≤ 4)
  have hb4 : 4 * (1 / lam0) ≤ 4 / (V d l : ℝ) := by
    rw [show 4 * (1 / lam0) = 4 / lam0 by ring]
    refine div_le_div_of_nonneg_left (by norm_num) hV_pos ?_
    dsimp only [lam0]; have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    exact le_mul_of_one_le_left hV_pos.le (one_le_mul_of_one_le_of_one_le hβ1 hd1R)
  have hcomb := add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4
  exact hsum_all.trans (hcomb.trans_eq (by ring))

private lemma zt_seqAvg_W_H_target_sq_le {d l M_cut : ℕ} (hd : 3 ≤ d)
    {β M C_p c_lam_lo μ_L target : ℝ} (hβ : β₀_Q5 d ≤ β) (hL : L₀_Q5 d β ≤ l + 3)
    (ha4 : 4 ≤ a_loc l + 1) (hM_lo : a_loc l + 1 ≤ M_cut) (hM_hi : M_cut ≤ V d l)
    (hq2_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (M_cut : ℝ)))
    (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo)
    (W_fn : ∀ (T : Fin (k_param d l) → X d l) (_hT : Function.Injective T) (n : ℕ), (Fin n → E d l) → ℝ)
    (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (hW_bounds : ∀ (T : Fin (k_param d l) → X d l) (hT : Function.Injective T) (n : ℕ) (f : Fin n → E d l),
      0 ≤ W_fn T hT n f ∧ W_fn T hT n f ≤ (n : ℝ) / (β * (d : ℝ) * (V d l : ℝ)))
    (hW_match : ∀ (T : Fin (k_param d l) → X d l) (hT : Function.Injective T) (n : ℕ) (f : Fin n → E d l),
      G_cut M_cut (endpL d l n f) T hT →
      |W_fn T hT n f - empH d l β P n f| ≤
        badMFrac d l M_cut β n f + cutHitFrac d l (k_param d l) β T n f)
    (hemp_var : seqAvg d l β (fun n f => (empH d l β P n f - μ_L) ^ 2) ≤
      (9 + 12 * (2 : ℝ) ^ d) / (k_param d l : ℝ) + 12 / (V d l : ℝ)) :
    let r := r_param d l
    let k := k_param d l
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        seqAvg d l β (fun n f =>
          (W_fn (shiftedCut t z) (shiftedCut_injective t z) n f - target) ^ 2)) ≤
      3 * (2 * badMUpper d l M_cut β + 8 / (k : ℝ) +
          4 * ((V d l : ℝ) / (M_cut : ℝ)) * (2 * C_p / Real.sqrt (k : ℝ)) + 4 / (V d l : ℝ)) +
      3 * ((9 + 12 * (2 : ℝ) ^ d) / (k : ℝ) + 12 / (V d l : ℝ)) +
      3 * (μ_L - target) ^ 2 := by
  intro r k
  have hd1 : 1 ≤ d := by omega
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ_pos : 0 < β := by linarith
  let lam0 : ℝ := β * (d : ℝ) * (V d l : ℝ)
  have hlam0_pos : 0 < lam0 := by positivity
  have hcardB_pos : (0 : ℝ) < (Fintype.card (BoxInj d l r k) : ℝ) :=
    Nat.cast_pos.mpr (card_boxInj_pos hSpec.hr_le hSpec.hkr)
  have hVcard : (Fintype.card (X d l) : ℝ) = (V d l : ℝ) := by simp [X, V, ZMod.card]
  have hper_zt : ∀ (z : X d l) (t : BoxInj d l r k),
      seqAvg d l β (fun n f => (W_fn (shiftedCut t z) (shiftedCut_injective t z) n f - target) ^ 2) ≤
      3 * seqAvg d l β (fun n f => (W_fn (shiftedCut t z) (shiftedCut_injective t z) n f - empH d l β P n f) ^ 2) +
      3 * seqAvg d l β (fun n f => (empH d l β P n f - μ_L) ^ 2) +
      3 * (μ_L - target) ^ 2 := fun z t => by
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let K0 : ℝ := 1 / lam0 ^ 2 + μ_L ^ 2 + target ^ 2 + 1
    have hK0_ge1 : 1 ≤ K0 := by
      dsimp only [K0]; linarith [show (0 : ℝ) ≤ 1 / lam0 ^ 2 + μ_L ^ 2 + target ^ 2 by positivity]
    have hBtot : 0 ≤ 24 * K0 := by positivity
    have h14 : ∀ n : ℕ, (1 : ℝ) ≤ (4 : ℝ) ^ n := fun n => one_le_pow₀ (by norm_num)
    have hK4 : ∀ n : ℕ, (1 : ℝ) ≤ K0 * (4 : ℝ) ^ n := fun n => one_le_mul_of_one_le_of_one_le hK0_ge1 (h14 n)
    have hsq_bd : ∀ n f,
        (W_fn T hT n f - target) ^ 2 ≤ 2 * K0 * (4 : ℝ) ^ n ∧
        (W_fn T hT n f - empH d l β P n f) ^ 2 ≤ 2 * K0 * (4 : ℝ) ^ n ∧
        (empH d l β P n f - μ_L) ^ 2 ≤ 2 * K0 * (4 : ℝ) ^ n := fun n f => by
      have hWb := hW_bounds T hT n f
      have hEb : 0 ≤ empH d l β P n f ∧ empH d l β P n f ≤ (n : ℝ) / lam0 := by
        unfold empH
        refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num), ?_⟩
        calc _ ≤ (1 / lam0) * ∑ _j : Fin n, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num) (by positivity)
          _ = (n : ℝ) / lam0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
      have hdiv2 : (n : ℝ) ^ 2 / lam0 ^ 2 ≤ (1 / lam0 ^ 2) * (4 : ℝ) ^ n := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (nat_sq_le_four_pow n) (sq_nonneg _)
      have h4p : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
      have hWsq : (W_fn T hT n f) ^ 2 ≤ (n : ℝ) ^ 2 / lam0 ^ 2 := by rw [← div_pow]; exact pow_le_pow_left₀ hWb.1 hWb.2 2
      have hEsq : (empH d l β P n f) ^ 2 ≤ (n : ℝ) ^ 2 / lam0 ^ 2 := by rw [← div_pow]; exact pow_le_pow_left₀ hEb.1 hEb.2 2
      have hK_n : (1 / lam0 ^ 2) * (4 : ℝ) ^ n + μ_L ^ 2 + target ^ 2 ≤ K0 * (4 : ℝ) ^ n := by
        have : μ_L ^ 2 + target ^ 2 ≤ (μ_L ^ 2 + target ^ 2) * (4 : ℝ) ^ n :=
          le_mul_of_one_le_right (by positivity) (h14 n)
        dsimp only [K0]; linarith
      refine ⟨?_, ?_, ?_⟩
      · have h2 : (W_fn T hT n f - target) ^ 2 ≤ 2 * (W_fn T hT n f) ^ 2 + 2 * target ^ 2 := by
          nlinarith [sq_nonneg (W_fn T hT n f + target)]
        linarith [sq_nonneg μ_L]
      · have h2 : (W_fn T hT n f - empH d l β P n f) ^ 2 ≤ (n : ℝ) ^ 2 / lam0 ^ 2 := by
          have hab : |W_fn T hT n f - empH d l β P n f| ≤ (n : ℝ) / lam0 := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [← sq_abs, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
        linarith [sq_nonneg μ_L, sq_nonneg target, hK4 n]
      · have h2 : (empH d l β P n f - μ_L) ^ 2 ≤ 2 * (empH d l β P n f) ^ 2 + 2 * μ_L ^ 2 := by
          nlinarith [sq_nonneg (empH d l β P n f + μ_L)]
        linarith [sq_nonneg target]
    have hconst_le : (μ_L - target) ^ 2 ≤ 2 * K0 := by
      have : (μ_L - target) ^ 2 ≤ 2 * μ_L ^ 2 + 2 * target ^ 2 := by nlinarith [sq_nonneg (μ_L + target)]
      dsimp only [K0]; linarith [show (0 : ℝ) ≤ 1 / lam0 ^ 2 by positivity]
    have hmo := seqAvg_mono_of_pow
      (φ := fun n f => (W_fn T hT n f - target) ^ 2)
      (ψ := fun n f => 3 * (W_fn T hT n f - empH d l β P n f) ^ 2 + 3 * (empH d l β P n f - μ_L) ^ 2 + 3 * (μ_L - target) ^ 2)
      d l hβ_pos.le hBtot (by norm_num : (0 : ℝ) ≤ 4)
      (fun n f => by rw [abs_of_nonneg (sq_nonneg _)]; linarith [(hsq_bd n f).1, hK4 n])
      (fun n f => by
        rw [abs_of_nonneg (by positivity)]
        have hc4 : (μ_L - target) ^ 2 ≤ 2 * K0 * (4 : ℝ) ^ n := hconst_le.trans (le_mul_of_one_le_right (by positivity) (h14 n))
        linarith [(hsq_bd n f).2.1, (hsq_bd n f).2.2, hK4 n])
      (fun n f => sq_sub_three_le (W_fn T hT n f) (empH d l β P n f) μ_L target)
    have hadd1 := seqAvg_add_of_pow
      (φ := fun n f => 3 * (W_fn T hT n f - empH d l β P n f) ^ 2 + 3 * (empH d l β P n f - μ_L) ^ 2)
      (ψ := fun _ _ => 3 * (μ_L - target) ^ 2)
      d l β hBtot (by norm_num : (0 : ℝ) ≤ 4)
      (fun n f => by rw [abs_of_nonneg (by positivity)]; linarith [(hsq_bd n f).2.1, (hsq_bd n f).2.2, hK4 n])
      (fun n _ => by
        rw [abs_of_nonneg (by positivity)]
        have hc4 : (μ_L - target) ^ 2 ≤ 2 * K0 * (4 : ℝ) ^ n := hconst_le.trans (le_mul_of_one_le_right (by positivity) (h14 n))
        linarith [hK4 n])
    have hadd2 := seqAvg_add_of_pow
      (φ := fun n f => 3 * (W_fn T hT n f - empH d l β P n f) ^ 2)
      (ψ := fun n f => 3 * (empH d l β P n f - μ_L) ^ 2)
      d l β hBtot (by norm_num : (0 : ℝ) ≤ 4)
      (fun n f => by rw [abs_of_nonneg (by positivity)]; linarith [(hsq_bd n f).2.1, hK4 n])
      (fun n f => by rw [abs_of_nonneg (by positivity)]; linarith [(hsq_bd n f).2.2, hK4 n])
    rw [hadd1, hadd2, seqAvg_mul_const, seqAvg_mul_const, seqAvg_const] at hmo
    exact hmo
  have hzt_const : ∀ c : ℝ, (1 / (V d l : ℝ)) * ∑ _z : X d l, boxInjAvg d l r k (fun _ => c) = c := fun c => by
    unfold boxInjAvg
    have h1 : (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ _t : BoxInj d l r k, c = c := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hcardB_pos.ne', one_mul]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hVcard, ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]
  have hcardB_nn : (0 : ℝ) ≤ 1 / (Fintype.card (BoxInj d l r k) : ℝ) := by positivity
  have hsum_all :
      (1 / (V d l : ℝ)) * ∑ z : X d l,
        boxInjAvg d l r k (fun t =>
          seqAvg d l β (fun n f => (W_fn (shiftedCut t z) (shiftedCut_injective t z) n f - target) ^ 2)) ≤
      3 * ((1 / (V d l : ℝ)) * ∑ z : X d l,
        boxInjAvg d l r k (fun t =>
          seqAvg d l β (fun n f => (W_fn (shiftedCut t z) (shiftedCut_injective t z) n f - empH d l β P n f) ^ 2))) +
      3 * seqAvg d l β (fun n f => (empH d l β P n f - μ_L) ^ 2) +
      3 * (μ_L - target) ^ 2 := by
    have h1 : (1 / (V d l : ℝ)) * ∑ z : X d l,
          boxInjAvg d l r k (fun t =>
            seqAvg d l β (fun n f => (W_fn (shiftedCut t z) (shiftedCut_injective t z) n f - target) ^ 2)) ≤
        (1 / (V d l : ℝ)) * ∑ z : X d l,
          boxInjAvg d l r k (fun t =>
            3 * seqAvg d l β (fun n f => (W_fn (shiftedCut t z) (shiftedCut_injective t z) n f - empH d l β P n f) ^ 2) +
            3 * seqAvg d l β (fun n f => (empH d l β P n f - μ_L) ^ 2) + 3 * (μ_L - target) ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hper_zt z t) hcardB_nn) (by positivity)
    refine h1.trans_eq ?_
    have hb : ∀ z : X d l,
        boxInjAvg d l r k (fun t =>
          3 * seqAvg d l β (fun n f => (W_fn (shiftedCut t z) (shiftedCut_injective t z) n f - empH d l β P n f) ^ 2) +
          3 * seqAvg d l β (fun n f => (empH d l β P n f - μ_L) ^ 2) + 3 * (μ_L - target) ^ 2) =
        3 * boxInjAvg d l r k (fun t =>
          seqAvg d l β (fun n f => (W_fn (shiftedCut t z) (shiftedCut_injective t z) n f - empH d l β P n f) ^ 2)) +
        boxInjAvg d l r k (fun _ => 3 * seqAvg d l β (fun n f => (empH d l β P n f - μ_L) ^ 2) + 3 * (μ_L - target) ^ 2) := fun z => by
      unfold boxInjAvg
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    simp_rw [hb, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [mul_add, hzt_const]; ring
  have hT1 := zt_seqAvg_W_H_sub_empH_sq_le hd hβ hL ha4 hM_lo hM_hi hq2_lo hSpec W_fn P hW_bounds hW_match
  exact hsum_all.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hT1 (by norm_num : (0 : ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left hemp_var (by norm_num : (0 : ℝ) ≤ 3))) le_rfl)

/-- Master `L²` concentration of `W_diff_cut (W_H_push)` around `lam`. -/
theorem seqAvg_W_diff_cut_H_sq_le {d l M_cut : ℕ} (hd : 3 ≤ d)
    {β M C_p c_lam_lo lam : ℝ} (hβ : β₀_Q5 d ≤ β) (hL : L₀_Q5 d β ≤ l + 3)
    (ha4 : 4 ≤ a_loc l + 1) (hM_lo : a_loc l + 1 ≤ M_cut) (hM_hi : M_cut ≤ V d l)
    (hq2_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (M_cut : ℝ)))
    (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo) :
    let r := r_param d l
    let k := k_param d l
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        seqAvg d l β (fun n f =>
          (W_diff_cut (endpL d l n f) (shiftedCut t z) (shiftedCut_injective t z)
            (W_H_push d l β n f) - lam) ^ 2)) ≤
      3 * (2 * ((16 * (d : ℝ) + 6) * C_win d β * (Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (M_cut : ℝ) / (V d l : ℝ)) +
            8 * Real.exp (-((a_loc l + 1 : ℕ) : ℝ))) +
          8 / (k : ℝ) + 4 * ((V d l : ℝ) / (M_cut : ℝ)) * (2 * C_p / Real.sqrt (k : ℝ)) + 4 / (V d l : ℝ)) +
      3 * ((9 + 12 * (2 : ℝ) ^ d) / (k : ℝ) + 12 / (V d l : ℝ)) +
      3 * (lambda_L d l (by omega) β - lam) ^ 2 := by
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega : 1 ≤ d)
  refine zt_seqAvg_W_H_target_sq_le hd hβ hL ha4 hM_lo hM_hi hq2_lo hSpec
    (fun T hT n f => W_diff_cut (endpL d l n f) T hT (W_H_push d l β n f))
    (fun σ e => isEffEdge d l (a_loc l) σ e) ?_ ?_ (seqAvg_empH_eff_sq_le hd hβ1 hSpec)
  · intro T hT n f
    rw [W_diff_cut_W_H_push_eq]
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num), ?_⟩
    calc _ ≤ (1 / (β * (d : ℝ) * (V d l : ℝ))) * ∑ _j : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num) (by positivity)
      _ = (n : ℝ) / (β * (d : ℝ) * (V d l : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  · intro T hT n f hG
    rw [W_diff_cut_W_H_push_eq]
    unfold empH badMFrac cutHitFrac
    rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_add, ← Finset.sum_add_distrib,
      abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
    have hconj := endpL_eq_conj_step_mul_tau f j
    have hG' : G_cut M_cut (postRunL d l n f j.val * (step d l (f j) * (runL d l n f j.val * postRunL d l n f j.val)) *
        (postRunL d l n f j.val)⁻¹) T hT := by rwa [← hconj]
    have htr := (transposition_bell_match (by omega) (postRunL d l n f j.val)
      (runL d l n f j.val * postRunL d l n f j.val) (f j) T hT hG').1
    simpa only [← hconj] using htr

/-- Master `L²` concentration of `W_same_cut (W_H_push)` around `2 * mix`. -/
theorem seqAvg_W_same_cut_H_sq_le {d l M_cut : ℕ} (hd : 3 ≤ d)
    {β M C_p c_lam_lo mix : ℝ} (hβ : β₀_Q5 d ≤ β) (hL : L₀_Q5 d β ≤ l + 3)
    (ha4 : 4 ≤ a_loc l + 1) (hM_lo : a_loc l + 1 ≤ M_cut) (hM_hi : M_cut ≤ V d l)
    (hq2_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (M_cut : ℝ)))
    (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo) :
    let r := r_param d l
    let k := k_param d l
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        seqAvg d l β (fun n f =>
          (W_same_cut (endpL d l n f) (shiftedCut t z) (shiftedCut_injective t z)
            (W_H_push d l β n f) - 2 * mix) ^ 2)) ≤
      3 * (2 * ((16 * (d : ℝ) + 6) * C_win d β * (Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (M_cut : ℝ) / (V d l : ℝ)) +
            8 * Real.exp (-((a_loc l + 1 : ℕ) : ℝ))) +
          8 / (k : ℝ) + 4 * ((V d l : ℝ) / (M_cut : ℝ)) * (2 * C_p / Real.sqrt (k : ℝ)) + 4 / (V d l : ℝ)) +
      3 * ((9 + 12 * (2 : ℝ) ^ d) / (k : ℝ) + 12 / (V d l : ℝ)) +
      3 * (twoMix_L d l (by omega) β - 2 * mix) ^ 2 := by
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega : 1 ≤ d)
  refine zt_seqAvg_W_H_target_sq_le hd hβ hL ha4 hM_lo hM_hi hq2_lo hSpec
    (fun T hT n f => W_same_cut (endpL d l n f) T hT (W_H_push d l β n f))
    (fun σ e => isMixLoc d l (a_loc l) σ e) ?_ ?_ (seqAvg_empH_mix_sq_le hd hβ1 hSpec)
  · intro T hT n f
    rw [W_same_cut_W_H_push_eq]
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num), ?_⟩
    calc _ ≤ (1 / (β * (d : ℝ) * (V d l : ℝ))) * ∑ _j : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num) (by positivity)
      _ = (n : ℝ) / (β * (d : ℝ) * (V d l : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  · intro T hT n f hG
    rw [W_same_cut_W_H_push_eq]
    unfold empH badMFrac cutHitFrac
    rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_add, ← Finset.sum_add_distrib,
      abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
    have hconj := endpL_eq_conj_step_mul_tau f j
    have hG' : G_cut M_cut (postRunL d l n f j.val * (step d l (f j) * (runL d l n f j.val * postRunL d l n f j.val)) *
        (postRunL d l n f j.val)⁻¹) T hT := by rwa [← hconj]
    have htr := (transposition_bell_match (by omega) (postRunL d l n f j.val)
      (runL d l n f j.val * postRunL d l n f j.val) (f j) T hT hG').2
    simpa only [← hconj] using htr

end

end Conjectures.EdgePublic.TothBridgeContactMeasures.ContactWeightsH
