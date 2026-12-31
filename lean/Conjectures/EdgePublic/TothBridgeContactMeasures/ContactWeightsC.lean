import Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgSplit
import Conjectures.EdgePublic.TothBridgeContactMeasures.LocalRates

/-!
# Contact Weight `L²` Concentration for the Static Measure `W_C`

Proves:
1. Generic ball-decoupling variance lemma `avg_emp_local_sq_le` for any `a_loc`-local
   torus-invariant edge predicate, specialized to `isEffEdge`, `isSameLoc`, and `a_loc < len`.
2. Deterministic cut-boundary neighborhood `cutNbhd` of cardinality `≤ k * (a + 1)` and
   exact edge-sum representations of `W_same_cut (W_C)` and `W_diff_cut (W_C)`.
3. `L²` convergence bounds `avg_W_diff_cut_C_sq_le` (`W_diff_cut (W_C) → lam`) and
   `avg_W_same_cut_C_sq_le` (`W_same_cut (W_C) → rho`).
-/

namespace Conjectures.EdgePublic.TothBridgeContactMeasures.ContactWeightsC

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel PoissonInsertion NearestArcPrep NearestArcTail BoxReconnectQ25
open LocalRateAndBoxQ3 CutSegmentQ26 BallDecouplingQ31 WindowGoodEventQ31 WindowParamsQ31
open Conjectures.EdgePublic.TothBridgeContactMeasures.ArcMatrixRewire
open Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgSplit
open Conjectures.EdgePublic.TothBridgeContactMeasures.LocalRates
open scoped Classical

noncomputable section

private lemma sq_sub_three_le (a b c d : ℝ) :
    (a - d) ^ 2 ≤ 3 * (a - b) ^ 2 + 3 * (b - c) ^ 2 + 3 * (c - d) ^ 2 := by
  nlinarith [sq_nonneg (a - b - (b - c)), sq_nonneg (a - b - (c - d)), sq_nonneg (b - c - (c - d))]

/-! ### Section 1: Generic Ball-Decoupling Variance for Local Edge Predicates -/

private lemma walk_eq_filter_edgeBall_of_hopCount {d l R a_h K : ℕ} (e₀ : E d l) (L : List (E d l))
    (hfit : 1 + (a_h + 1) * K < R)
    (hK : ∀ z : X d l, LatticeNashFlows.torusDist d (l + 3) e₀.1 z < R → hopCount L z < K) :
    let σ : Equiv.Perm (X d l) := (L.map (step d l)).prod
    let σB : Equiv.Perm (X d l) := ((L.filter fun e => decide (e ∈ edgeBall d l R e₀.1)).map (step d l)).prod
    ∀ j : ℕ, j ≤ a_h →
      (σ : X d l → X d l)^[j] e₀.1 = (σB : X d l → X d l)^[j] e₀.1 ∧
      (σ : X d l → X d l)^[j] (e₀.1 + eVecT d (l + 3) e₀.2) =
        (σB : X d l → X d l)^[j] (e₀.1 + eVecT d (l + 3) e₀.2) := by
  intro σ σB
  have hwalk : ∀ (v : X d l) (dv : ℕ), LatticeNashFlows.torusDist d (l + 3) e₀.1 v ≤ dv →
      dv + (a_h + 1) * K < R →
      ∀ j : ℕ, j ≤ a_h →
        (σ : X d l → X d l)^[j] v = (σB : X d l → X d l)^[j] v ∧
        LatticeNashFlows.torusDist d (l + 3) e₀.1 ((σ : X d l → X d l)^[j] v) ≤ dv + j * K := by
    intro v dv hdv hdvfit j hj
    induction j with
    | zero => exact ⟨rfl, by simpa using hdv⟩
    | succ j ih =>
      obtain ⟨heq, hdist⟩ := ih (by omega)
      let z := (σ : X d l → X d l)^[j] v
      have hdist_z : LatticeNashFlows.torusDist d (l + 3) e₀.1 z ≤ dv + j * K := hdist
      have hjk_le : (j + 1) * K ≤ (a_h + 1) * K := Nat.mul_le_mul_right K (by omega)
      have hmul : (j + 1) * K = j * K + K := by ring
      have hz_lt : LatticeNashFlows.torusDist d (l + 3) e₀.1 z < R := by omega
      have hz_hop : hopCount L z < K := hK z hz_lt
      have hfit_z : LatticeNashFlows.torusDist d (l + 3) e₀.1 z + hopCount L z < R := by omega
      have hstep_eq : σ z = σB z := prod_eq_filter_edgeBall_of_hopCount e₀ L z hfit_z
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← heq]; exact hstep_eq
      · rw [Function.iterate_succ_apply']
        change LatticeNashFlows.torusDist d (l + 3) e₀.1 (σ z) ≤ dv + (j + 1) * K
        have htri := LatticeNashFlows.torusDist_triangle d (l + 3) e₀.1 z (σ z)
        have hhop : LatticeNashFlows.torusDist d (l + 3) z (σ z) ≤ hopCount L z := torusDist_prod_le_hopCount L z
        omega
  have hu := hwalk e₀.1 0 (by unfold LatticeNashFlows.torusDist LatticeNashFlows.zmodDist; simp) (by omega)
  have hv := hwalk (e₀.1 + eVecT d (l + 3) e₀.2) 1 (torusDist_eVecT_le_one d l e₀.1 e₀.2) hfit
  intro j hj
  exact ⟨(hu j hj).1, (hv j hj).1⟩

/-- Ball-localization error for any `a_h`-local edge predicate `P`. -/
lemma prob_local_ne_ball_le {d l R a_h K : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hfit : 1 + (a_h + 1) * K < R)
    (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (hloc : ∀ (σ σ' : Equiv.Perm (X d l)) (e : E d l),
      (∀ j : ℕ, j ≤ a_h →
        (σ : X d l → X d l)^[j] e.1 = (σ' : X d l → X d l)^[j] e.1 ∧
        (σ : X d l → X d l)^[j] (e.1 + eVecT d (l + 3) e.2) =
          (σ' : X d l → X d l)^[j] (e.1 + eVecT d (l + 3) e.2)) →
      (P σ e ↔ P σ' e))
    (e₀ : E d l) :
    seqAvg d l a (fun n w =>
      if (P (net d l n w) e₀ ↔
          P (((subseqIn (edgeBall d l R e₀.1) n w).map (step d l)).prod) e₀)
      then (0 : ℝ) else 1) ≤
      ((2 * R + 1 : ℕ) : ℝ) ^ d * Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K := by
  let B : Finset (X d l) := Finset.univ.filter fun z : X d l => LatticeNashFlows.torusDist d (l + 3) e₀.1 z ≤ R
  have hpt : ∀ (n : ℕ) (w : Fin n → E d l),
      (if (P (net d l n w) e₀ ↔
          P (((subseqIn (edgeBall d l R e₀.1) n w).map (step d l)).prod) e₀)
       then (0 : ℝ) else 1) ≤
      ∑ z ∈ B, if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0 := by
    intro n w
    by_cases hiff : P (net d l n w) e₀ ↔
        P (((subseqIn (edgeBall d l R e₀.1) n w).map (step d l)).prod) e₀
    · simp only [hiff, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · simp only [hiff, ↓reduceIte]
      have hfail : ¬ ∀ z : X d l, LatticeNashFlows.torusDist d (l + 3) e₀.1 z < R →
          hopCount ((List.finRange n).map w) z < K := by
        intro hall
        have hwalk := walk_eq_filter_edgeBall_of_hopCount (R := R) (a_h := a_h) (K := K)
          e₀ ((List.finRange n).map w) hfit hall
        have heq := hloc _ _ e₀ hwalk
        have hnet : (((List.finRange n).map w).map (step d l)).prod = net d l n w := by
          unfold net; rw [List.map_map]; rfl
        rw [hnet] at heq
        exact hiff heq
      push Not at hfail
      obtain ⟨z, hzR, hzK⟩ := hfail
      have hzB : z ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hzR⟩
      calc (1 : ℝ) = (if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0) := by
            simp only [hzK, ↓reduceIte]
        _ ≤ ∑ y ∈ B, if K ≤ hopCount ((List.finRange n).map w) y then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun y => if K ≤ hopCount ((List.finRange n).map w) y then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hzB
  have hle := seqAvg_le_seqAvg d l ha (B := max 1 (B.card : ℝ)) (le_trans zero_le_one (le_max_left _ _))
    (fun _ _ => by split_ifs <;> simp)
    (fun n w => by
      have hnn : 0 ≤ ∑ z ∈ B, if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      rw [abs_of_nonneg hnn]
      calc ∑ z ∈ B, (if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0)
          ≤ ∑ _z ∈ B, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (B.card : ℝ) := by simp
        _ ≤ max 1 (B.card : ℝ) := le_max_right _ _)
    hpt
  have hsum : seqAvg d l a (fun n w => ∑ z ∈ B, if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0) =
      ∑ z ∈ B, seqAvg d l a (fun n w => if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0) :=
    seqAvg_fin_sum_of_pow d l a B _ zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
      (fun z _ n w => by
        have h1 : |(if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        exact h1.trans (by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          linarith))
  have hcard : (B.card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast card_dist_le d l R e₀.1
  calc seqAvg d l a _
      ≤ ∑ z ∈ B, seqAvg d l a (fun n w => if K ≤ hopCount ((List.finRange n).map w) z then (1 : ℝ) else 0) := by
        rw [← hsum]; exact hle
    _ ≤ ∑ _z ∈ B, Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K :=
        Finset.sum_le_sum fun z _ => prob_hopCount_ge_le ha z K
    _ = (B.card : ℝ) * (Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * R + 1 : ℕ) : ℝ) ^ d * (Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((2 * R + 1 : ℕ) : ℝ) ^ d * Real.exp (2 * (d : ℝ) * a) / (2 : ℝ) ^ K := by ring

/-- Generic `L²` concentration of the edge-empirical average of any `a_loc`-local predicate `P`
whose expectation is uniformly `μ_P` across all torus edges. -/
theorem avg_emp_local_sq_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo μ_P : ℝ}
    (hβ : 0 ≤ β)
    (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo)
    (P : Equiv.Perm (X d l) → E d l → Prop) [∀ σ e, Decidable (P σ e)]
    (hloc : ∀ (σ σ' : Equiv.Perm (X d l)) (e : E d l),
      (∀ j : ℕ, j ≤ a_loc l →
        (σ : X d l → X d l)^[j] e.1 = (σ' : X d l → X d l)^[j] e.1 ∧
        (σ : X d l → X d l)^[j] (e.1 + eVecT d (l + 3) e.2) =
          (σ' : X d l → X d l)^[j] (e.1 + eVecT d (l + 3) e.2)) →
      (P σ e ↔ P σ' e))
    (hmean : ∀ e : E d l, avg d l β (fun σ => if P σ e then (1 : ℝ) else 0) = μ_P) :
    avg d l β (fun σ =>
      ((1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, (if P σ e then (1 : ℝ) else 0) - μ_P) ^ 2) ≤
      (6 + 3 * (2 : ℝ) ^ d) / (k_param d l : ℝ) := by
  let R := R_ball_param l
  let K := K_hop_param l
  let k := k_param d l
  have hd1 : 1 ≤ d := by omega
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hE_card : (Fintype.card (E d l) : ℝ) = (d : ℝ) * (V d l : ℝ) := by
    rw [card_E]; push_cast; ring
  have hE_pos : (0 : ℝ) < (Fintype.card (E d l) : ℝ) := by rw [hE_card]; positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := hSpec.hk_ge16; omega)
  let I_full (e : E d l) (n : ℕ) (w : Fin n → E d l) : ℝ :=
    if P (net d l n w) e then 1 else 0
  let I_ball (e : E d l) (L : List (E d l)) : ℝ :=
    if P ((L.map (step d l)).prod) e then 1 else 0
  let μ_ball (e : E d l) : ℝ :=
    seqAvg d l β (fun n w => I_ball e (subseqIn (edgeBall d l R e.1) n w))
  let X_full (n : ℕ) (w : Fin n → E d l) : ℝ :=
    (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, I_full e n w
  let X_ball (n : ℕ) (w : Fin n → E d l) : ℝ :=
    (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, I_ball e (subseqIn (edgeBall d l R e.1) n w)
  let μ_ball_avg : ℝ := (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, μ_ball e
  have hI_full_01 : ∀ e n w, 0 ≤ I_full e n w ∧ I_full e n w ≤ 1 := fun _ _ _ => by
    dsimp only [I_full]; split_ifs <;> norm_num
  have hI_ball_01 : ∀ e L, 0 ≤ I_ball e L ∧ I_ball e L ≤ 1 := fun _ _ => by
    dsimp only [I_ball]; split_ifs <;> norm_num
  have hX_full_01 : ∀ n w, 0 ≤ X_full n w ∧ X_full n w ≤ 1 := fun n w => by
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => (hI_full_01 e n w).1)
    · calc X_full n w ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ _e : E d l, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => (hI_full_01 e n w).2) (by positivity)
        _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel hE_pos.ne']
  have hX_ball_01 : ∀ n w, 0 ≤ X_ball n w ∧ X_ball n w ≤ 1 := fun n w => by
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => (hI_ball_01 e _).1)
    · calc X_ball n w ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ _e : E d l, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => (hI_ball_01 e _).2) (by positivity)
        _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel hE_pos.ne']
  have hμ_ball_01 : ∀ e, 0 ≤ μ_ball e ∧ μ_ball e ≤ 1 := fun e => by
    constructor
    · exact (seqAvg_const d l β 0).symm.trans_le (seqAvg_le_seqAvg d l hβ (B := 1) zero_le_one (fun _ _ => by norm_num)
        (fun n w => by rw [abs_of_nonneg (hI_ball_01 e _).1]; exact (hI_ball_01 e _).2)
        (fun n w => (hI_ball_01 e _).1))
    · exact (seqAvg_le_seqAvg d l hβ (B := 1) zero_le_one
        (fun n w => by rw [abs_of_nonneg (hI_ball_01 e _).1]; exact (hI_ball_01 e _).2)
        (fun _ _ => by norm_num)
        (fun n w => (hI_ball_01 e _).2)).trans_eq (seqAvg_const d l β 1)
  have hμ_P_01 : 0 ≤ μ_P ∧ μ_P ≤ 1 := by
    have he0 : E d l := (0, ⟨0, hd1⟩)
    rw [← hmean he0]
    exact ⟨avg_nonneg d l hβ fun _ => by split_ifs <;> norm_num,
      (avg_mono d l β hβ _ (fun _ => 1) fun _ => by split_ifs <;> norm_num).trans_eq (avg_const d l β 1)⟩
  have hμ_bavg_01 : 0 ≤ μ_ball_avg ∧ μ_ball_avg ≤ 1 := by
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => (hμ_ball_01 e).1)
    · calc μ_ball_avg ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ _e : E d l, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => (hμ_ball_01 e).2) (by positivity)
        _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel hE_pos.ne']
  -- Edgewise ball error `≤ 1 / k`:
  have herr_e : ∀ e : E d l,
      seqAvg d l β (fun n w => |I_full e n w - I_ball e (subseqIn (edgeBall d l R e.1) n w)|) ≤
        1 / (k : ℝ) := fun e => by
    have hpt : (fun n w => |I_full e n w - I_ball e (subseqIn (edgeBall d l R e.1) n w)|) =
        fun n w => if (P (net d l n w) e ↔ P (((subseqIn (edgeBall d l R e.1) n w).map (step d l)).prod) e)
          then (0 : ℝ) else 1 := by
      funext n w; dsimp only [I_full, I_ball]
      by_cases h1 : P (net d l n w) e <;>
        by_cases h2 : P (((subseqIn (edgeBall d l R e.1) n w).map (step d l)).prod) e <;>
        simp [h1, h2]
    rw [hpt]
    exact (prob_local_ne_ball_le hβ hSpec.hfit P hloc e).trans hSpec.hball_err
  -- Term 1: `seqAvg ((X_full - X_ball)^2) ≤ 1 / k`:
  have hT1 : seqAvg d l β (fun n w => (X_full n w - X_ball n w) ^ 2) ≤ 1 / (k : ℝ) := by
    have hpt1 : ∀ n w, (X_full n w - X_ball n w) ^ 2 ≤
        (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
          |I_full e n w - I_ball e (subseqIn (edgeBall d l R e.1) n w)| := fun n w => by
      have hab : |X_full n w - X_ball n w| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hX_full_01 n w, hX_ball_01 n w]
      have hsq : (X_full n w - X_ball n w) ^ 2 ≤ |X_full n w - X_ball n w| := by
        rw [← sq_abs]; nlinarith [abs_nonneg (X_full n w - X_ball n w)]
      have htri : |X_full n w - X_ball n w| ≤
          (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
            |I_full e n w - I_ball e (subseqIn (edgeBall d l R e.1) n w)| := by
        dsimp only [X_full, X_ball]
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      exact hsq.trans htri
    have hmo := seqAvg_le_seqAvg d l hβ (B := 1) zero_le_one
      (fun n w => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have : |X_full n w - X_ball n w| ≤ 1 := abs_le.mpr ⟨by linarith [hX_full_01 n w, hX_ball_01 n w],
          by linarith [hX_full_01 n w, hX_ball_01 n w]⟩
        nlinarith [sq_abs (X_full n w - X_ball n w), abs_nonneg (X_full n w - X_ball n w)])
      (fun n w => by
        have hnn : 0 ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
            |I_full e n w - I_ball e (subseqIn (edgeBall d l R e.1) n w)| :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        rw [abs_of_nonneg hnn]
        calc _ ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ _e : E d l, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => by
                rw [abs_le]; constructor <;> linarith [hI_full_01 e n w, hI_ball_01 e (subseqIn (edgeBall d l R e.1) n w)]) (by positivity)
          _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel hE_pos.ne'])
      hpt1
    rw [seqAvg_mul_const,
      seqAvg_fin_sum_of_pow d l β (Finset.univ : Finset (E d l)) _ zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
        (fun e _ n w => by
          have hab : |I_full e n w - I_ball e (subseqIn (edgeBall d l R e.1) n w)| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hI_full_01 e n w, hI_ball_01 e (subseqIn (edgeBall d l R e.1) n w)],
              by linarith [hI_full_01 e n w, hI_ball_01 e (subseqIn (edgeBall d l R e.1) n w)]⟩
          rw [abs_abs]; exact hab.trans (by have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith))] at hmo
    calc seqAvg d l β (fun n w => (X_full n w - X_ball n w) ^ 2)
        ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ _e : E d l, (1 / (k : ℝ)) :=
          hmo.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => herr_e e) (by positivity))
      _ = 1 / (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hE_pos.ne', one_mul]
  -- Term 3: `(μ_ball_avg - μ_P)^2 ≤ 1 / k`:
  have hT3 : (μ_ball_avg - μ_P) ^ 2 ≤ 1 / (k : ℝ) := by
    have hme_diff : ∀ e : E d l, |μ_ball e - μ_P| ≤ 1 / (k : ℝ) := fun e => by
      have hμe : μ_P = seqAvg d l β (I_full e) := by
        rw [← hmean e, avg_eq_seqAvg]
      have hsub : μ_ball e - μ_P =
          seqAvg d l β (fun n w => I_ball e (subseqIn (edgeBall d l R e.1) n w) - I_full e n w) := by
        rw [hμe]; unfold μ_ball
        rw [seqAvg_sub d l β (B := 1) zero_le_one
          (fun n w => by rw [abs_of_nonneg (hI_ball_01 e _).1]; exact (hI_ball_01 e _).2)
          (fun n w => by rw [abs_of_nonneg (hI_full_01 e n w).1]; exact (hI_full_01 e n w).2)]
      rw [hsub]
      have hpos := seqAvg_le_seqAvg d l hβ (B := 1) zero_le_one
        (φ := fun n w => I_ball e (subseqIn (edgeBall d l R e.1) n w) - I_full e n w)
        (ψ := fun n w => |I_full e n w - I_ball e (subseqIn (edgeBall d l R e.1) n w)|)
        (fun n w => abs_le.mpr ⟨by linarith [hI_ball_01 e (subseqIn (edgeBall d l R e.1) n w), hI_full_01 e n w],
          by linarith [hI_ball_01 e (subseqIn (edgeBall d l R e.1) n w), hI_full_01 e n w]⟩)
        (fun n w => by
          rw [abs_abs]; exact abs_le.mpr ⟨by linarith [hI_full_01 e n w, hI_ball_01 e (subseqIn (edgeBall d l R e.1) n w)],
            by linarith [hI_full_01 e n w, hI_ball_01 e (subseqIn (edgeBall d l R e.1) n w)]⟩)
        (fun n w => by rw [abs_sub_comm]; exact le_abs_self _)
      have hneg := seqAvg_le_seqAvg d l hβ (B := 1) zero_le_one
        (φ := fun n w => I_full e n w - I_ball e (subseqIn (edgeBall d l R e.1) n w))
        (ψ := fun n w => |I_full e n w - I_ball e (subseqIn (edgeBall d l R e.1) n w)|)
        (fun n w => abs_le.mpr ⟨by linarith [hI_ball_01 e (subseqIn (edgeBall d l R e.1) n w), hI_full_01 e n w],
          by linarith [hI_ball_01 e (subseqIn (edgeBall d l R e.1) n w), hI_full_01 e n w]⟩)
        (fun n w => by
          rw [abs_abs]; exact abs_le.mpr ⟨by linarith [hI_full_01 e n w, hI_ball_01 e (subseqIn (edgeBall d l R e.1) n w)],
            by linarith [hI_full_01 e n w, hI_ball_01 e (subseqIn (edgeBall d l R e.1) n w)]⟩)
        (fun n w => le_abs_self _)
      have hneg_eq : seqAvg d l β (fun n w => I_full e n w - I_ball e (subseqIn (edgeBall d l R e.1) n w)) =
          -seqAvg d l β (fun n w => I_ball e (subseqIn (edgeBall d l R e.1) n w) - I_full e n w) := by
        have hrew : (fun n w => I_full e n w - I_ball e (subseqIn (edgeBall d l R e.1) n w)) =
            fun n w => (-1 : ℝ) * (I_ball e (subseqIn (edgeBall d l R e.1) n w) - I_full e n w) := by
          funext n w; ring
        rw [hrew, seqAvg_mul_const]; ring
      rw [hneg_eq] at hneg
      exact (abs_le.mpr ⟨by linarith, hpos⟩).trans (herr_e e)
    have havg_diff : |μ_ball_avg - μ_P| ≤ 1 / (k : ℝ) := by
      have hrew : μ_ball_avg - μ_P = (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, (μ_ball e - μ_P) := by
        dsimp only [μ_ball_avg]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
          ← mul_assoc, one_div_mul_cancel hE_pos.ne', one_mul]
      rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, |μ_ball e - μ_P| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ _e : E d l, (1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hme_diff e) (by positivity)
        _ = 1 / (k : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hE_pos.ne', one_mul]
    have hab1 : |μ_ball_avg - μ_P| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hμ_bavg_01, hμ_P_01], by linarith [hμ_bavg_01, hμ_P_01]⟩
    calc (μ_ball_avg - μ_P) ^ 2 = |μ_ball_avg - μ_P| ^ 2 := (sq_abs _).symm
      _ ≤ |μ_ball_avg - μ_P| := by nlinarith [abs_nonneg (μ_ball_avg - μ_P)]
      _ ≤ 1 / (k : ℝ) := havg_diff
  -- Term 2: `seqAvg ((X_ball - μ_ball_avg)^2) ≤ 2^d / k` via `seqAvg_disjoint_indep`:
  have hT2 : seqAvg d l β (fun n w => (X_ball n w - μ_ball_avg) ^ 2) ≤ (2 : ℝ) ^ d / (k : ℝ) := by
    let ψ (e : E d l) (L : List (E d l)) : ℝ := I_ball e L - μ_ball e
    have hψ_bd : ∀ e L, |ψ e L| ≤ 1 := fun e L =>
      abs_le.mpr ⟨by linarith [hI_ball_01 e L, hμ_ball_01 e], by linarith [hI_ball_01 e L, hμ_ball_01 e]⟩
    have hψ_zero : ∀ e : E d l, seqAvg d l β (fun n w => ψ e (subseqIn (edgeBall d l R e.1) n w)) = 0 := fun e => by
      dsimp only [ψ]
      rw [seqAvg_sub d l β (B := 1) zero_le_one
        (fun n w => by rw [abs_of_nonneg (hI_ball_01 e _).1]; exact (hI_ball_01 e _).2)
        (fun _ _ => by rw [abs_of_nonneg (hμ_ball_01 e).1]; exact (hμ_ball_01 e).2),
        seqAvg_const]
      dsimp only [μ_ball]; ring
    have hexp : (fun n w => (X_ball n w - μ_ball_avg) ^ 2) =
        fun n w => (1 / (Fintype.card (E d l) : ℝ) ^ 2) *
          ∑ p : E d l × E d l,
            ψ p.1 (subseqIn (edgeBall d l R p.1.1) n w) *
            ψ p.2 (subseqIn (edgeBall d l R p.2.1) n w) := by
      funext n w
      have hdiff : X_ball n w - μ_ball_avg =
          (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, ψ e (subseqIn (edgeBall d l R e.1) n w) := by
        dsimp only [X_ball, μ_ball_avg, ψ]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff, mul_pow, one_div_pow]
      congr 1
      rw [sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    rw [hexp, seqAvg_mul_const,
      seqAvg_fin_sum_of_pow d l β (Finset.univ : Finset (E d l × E d l)) _ zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
        (fun p _ n w => by
          rw [abs_mul]
          have h1 : |ψ p.1 (subseqIn (edgeBall d l R p.1.1) n w)| *
              |ψ p.2 (subseqIn (edgeBall d l R p.2.1) n w)| ≤ 1 := by
            have := mul_le_mul (hψ_bd p.1 (subseqIn (edgeBall d l R p.1.1) n w))
              (hψ_bd p.2 (subseqIn (edgeBall d l R p.2.1) n w)) (abs_nonneg _) zero_le_one
            linarith
          exact h1.trans (by have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith))]
    have hcov_bd : ∀ p : E d l × E d l,
        seqAvg d l β (fun n w => ψ p.1 (subseqIn (edgeBall d l R p.1.1) n w) *
            ψ p.2 (subseqIn (edgeBall d l R p.2.1) n w)) ≤
          if LatticeNashFlows.torusDist d (l + 3) p.1.1 p.2.1 ≤ 2 * R + 2 then (1 : ℝ) else 0 := fun p => by
      by_cases hnear : LatticeNashFlows.torusDist d (l + 3) p.1.1 p.2.1 ≤ 2 * R + 2
      · simp only [hnear, ↓reduceIte]
        exact (seqAvg_le_seqAvg d l hβ (B := 1) zero_le_one
          (fun n w => by
            rw [abs_mul]
            have := mul_le_mul (hψ_bd p.1 (subseqIn (edgeBall d l R p.1.1) n w))
              (hψ_bd p.2 (subseqIn (edgeBall d l R p.2.1) n w)) (abs_nonneg _) zero_le_one; linarith)
          (fun _ _ => by norm_num)
          (fun n w => (le_abs_self _).trans (by
            rw [abs_mul]
            have := mul_le_mul (hψ_bd p.1 (subseqIn (edgeBall d l R p.1.1) n w))
              (hψ_bd p.2 (subseqIn (edgeBall d l R p.2.1) n w)) (abs_nonneg _) zero_le_one; linarith))).trans_eq
          (seqAvg_const d l β 1)
      · simp only [hnear, ↓reduceIte]
        have hdisj : Disjoint (edgeBall d l R p.1.1) (edgeBall d l R p.2.1) :=
          edgeBall_disjoint_of_dist_gt (by omega)
        rw [seqAvg_disjoint_indep hdisj β (ψ p.1) (ψ p.2) zero_le_one (hψ_bd p.1) (hψ_bd p.2),
          hψ_zero p.1, zero_mul]
    have hsum_le : ∑ p : E d l × E d l,
        seqAvg d l β (fun n w => ψ p.1 (subseqIn (edgeBall d l R p.1.1) n w) *
            ψ p.2 (subseqIn (edgeBall d l R p.2.1) n w)) ≤
        (Fintype.card (E d l) : ℝ) * ((d : ℝ) * ((4 * R + 5 : ℕ) : ℝ) ^ d) := by
      calc _ ≤ ∑ p : E d l × E d l, if LatticeNashFlows.torusDist d (l + 3) p.1.1 p.2.1 ≤ 2 * R + 2 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun p _ => hcov_bd p
        _ = ∑ e₁ : E d l, ∑ e₂ : E d l, if LatticeNashFlows.torusDist d (l + 3) e₁.1 e₂.1 ≤ 2 * R + 2 then (1 : ℝ) else 0 :=
            Fintype.sum_prod_type _
        _ ≤ ∑ _e₁ : E d l, ((d : ℝ) * ((4 * R + 5 : ℕ) : ℝ) ^ d) := by
            refine Finset.sum_le_sum fun e₁ _ => ?_
            have hE2 : (∑ e₂ : E d l, if LatticeNashFlows.torusDist d (l + 3) e₁.1 e₂.1 ≤ 2 * R + 2 then (1 : ℝ) else 0) =
                (d : ℝ) * ((Finset.univ.filter fun y : X d l => LatticeNashFlows.torusDist d (l + 3) e₁.1 y ≤ 2 * R + 2).card : ℝ) := by
              rw [Fintype.sum_prod_type]
              have hinner : ∀ y : X d l, (∑ _dir : Fin d, if LatticeNashFlows.torusDist d (l + 3) e₁.1 y ≤ 2 * R + 2 then (1 : ℝ) else 0) =
                  (d : ℝ) * (if LatticeNashFlows.torusDist d (l + 3) e₁.1 y ≤ 2 * R + 2 then (1 : ℝ) else 0) := fun y => by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              simp_rw [hinner, ← Finset.mul_sum]
              congr 1
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [hE2]
            have hcd : ((Finset.univ.filter fun y : X d l => LatticeNashFlows.torusDist d (l + 3) e₁.1 y ≤ 2 * R + 2).card : ℝ) ≤
                ((4 * R + 5 : ℕ) : ℝ) ^ d := by
              have h1 := card_dist_le d l (2 * R + 2) e₁.1
              have h2 : 2 * (2 * R + 2) + 1 = 4 * R + 5 := by omega
              rw [h2] at h1; exact_mod_cast h1
            exact mul_le_mul_of_nonneg_left hcd (by positivity)
        _ = (Fintype.card (E d l) : ℝ) * ((d : ℝ) * ((4 * R + 5 : ℕ) : ℝ) ^ d) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4R5 : ((4 * R + 5 : ℕ) : ℝ) ^ d ≤ (2 : ℝ) ^ d * ((4 * R + 1 : ℕ) : ℝ) ^ d := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have hR8 : 8 ≤ R := hSpec.hR_ge8
      have : 4 * R + 5 ≤ 2 * (4 * R + 1) := by omega
      exact_mod_cast this
    calc (1 / (Fintype.card (E d l) : ℝ) ^ 2) * ∑ p : E d l × E d l, _
        ≤ (1 / (Fintype.card (E d l) : ℝ) ^ 2) *
            ((Fintype.card (E d l) : ℝ) * ((d : ℝ) * ((4 * R + 5 : ℕ) : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((4 * R + 5 : ℕ) : ℝ) ^ d / (V d l : ℝ) := by
          have hd0 : (d : ℝ) ≠ 0 := by positivity
          rw [hE_card]; field_simp [hV_pos.ne', hd0]
      _ ≤ ((2 : ℝ) ^ d * ((4 * R + 1 : ℕ) : ℝ) ^ d) / (V d l : ℝ) :=
          div_le_div_of_nonneg_right h4R5 hV_pos.le
      _ = (2 : ℝ) ^ d * (((4 * R + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ d * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hSpec.hball_ovl (by positivity)
      _ = (2 : ℝ) ^ d / (k : ℝ) := by ring
  -- Combine Terms 1–3 via `(a + b + c)^2 ≤ 3 a^2 + 3 b^2 + 3 c^2`:
  rw [avg_eq_seqAvg]
  have hpt_comb : ∀ n w, (X_full n w - μ_P) ^ 2 ≤
      3 * (X_full n w - X_ball n w) ^ 2 + 3 * (X_ball n w - μ_ball_avg) ^ 2 + 3 * (μ_ball_avg - μ_P) ^ 2 :=
    fun n w => sq_sub_three_le (X_full n w) (X_ball n w) μ_ball_avg μ_P
  have hsq_bd : ∀ n w, |(X_full n w - μ_P) ^ 2| ≤ 1 ∧ |(X_full n w - X_ball n w) ^ 2| ≤ 1 ∧
      |(X_ball n w - μ_ball_avg) ^ 2| ≤ 1 := fun n w => by
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hX_full_01 n w, hμ_P_01]
    · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hX_full_01 n w, hX_ball_01 n w]
    · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hX_ball_01 n w, hμ_bavg_01]
  have hconst_bd : (μ_ball_avg - μ_P) ^ 2 ≤ 1 := by nlinarith [hμ_bavg_01, hμ_P_01]
  have hmo := seqAvg_le_seqAvg d l hβ (B := 9) (by norm_num)
    (fun n w => (hsq_bd n w).1.trans (by norm_num))
    (fun n w => by
      have h1 := (hsq_bd n w).2.1; rw [abs_of_nonneg (sq_nonneg _)] at h1
      have h2 := (hsq_bd n w).2.2; rw [abs_of_nonneg (sq_nonneg _)] at h2
      rw [abs_of_nonneg (by positivity)]; linarith)
    hpt_comb
  have hrhs : seqAvg d l β (fun n w => 3 * (X_full n w - X_ball n w) ^ 2 +
        3 * (X_ball n w - μ_ball_avg) ^ 2 + 3 * (μ_ball_avg - μ_P) ^ 2) =
      3 * seqAvg d l β (fun n w => (X_full n w - X_ball n w) ^ 2) +
      3 * seqAvg d l β (fun n w => (X_ball n w - μ_ball_avg) ^ 2) +
      3 * (μ_ball_avg - μ_P) ^ 2 := by
    rw [seqAvg_add d l β (B := 6) (by norm_num)
      (fun n w => by
        have h1 := (hsq_bd n w).2.1; rw [abs_of_nonneg (sq_nonneg _)] at h1
        have h2 := (hsq_bd n w).2.2; rw [abs_of_nonneg (sq_nonneg _)] at h2
        rw [abs_of_nonneg (by positivity)]; linarith)
      (fun _ _ => by rw [abs_of_nonneg (by positivity)]; linarith),
      seqAvg_add d l β (B := 3) (by norm_num)
      (fun n w => by
        have h1 := (hsq_bd n w).2.1; rw [abs_of_nonneg (sq_nonneg _)] at h1
        rw [abs_of_nonneg (by positivity)]; linarith)
      (fun n w => by
        have h2 := (hsq_bd n w).2.2; rw [abs_of_nonneg (sq_nonneg _)] at h2
        rw [abs_of_nonneg (by positivity)]; linarith),
      seqAvg_mul_const, seqAvg_mul_const, seqAvg_const]
  rw [hrhs] at hmo
  calc seqAvg d l β (fun n w => (X_full n w - μ_P) ^ 2)
      ≤ 3 * (1 / (k : ℝ)) + 3 * ((2 : ℝ) ^ d / (k : ℝ)) + 3 * (1 / (k : ℝ)) := by linarith
    _ = (6 + 3 * (2 : ℝ) ^ d) / (k : ℝ) := by ring

lemma avg_empEff_sq_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo : ℝ}
    (hβ : 0 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo) :
    avg d l β (fun σ =>
      ((1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
        (if isEffEdge d l (a_loc l) σ e then (1 : ℝ) else 0) - lambda_L d l (by omega) β) ^ 2) ≤
      (6 + 3 * (2 : ℝ) ^ d) / (k_param d l : ℝ) := by
  refine avg_emp_local_sq_le hd hβ hSpec (fun σ e => isEffEdge d l (a_loc l) σ e) ?_
    (fun e => avg_isEffEdge_eq_lambda_L (by omega) β e)
  intro σ σ' e hwalk
  unfold isEffEdge; dsimp only
  rw [lt_len_iff_iter_ne σ, lt_len_iff_iter_ne σ, lt_len_iff_iter_ne σ', lt_len_iff_iter_ne σ']
  refine and_congr (forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => by
      rw [(hwalk j hj).1])
    (and_congr (forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => by
      rw [(hwalk j hj).2])
    (forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => by
      rw [(hwalk j hj).1, (hwalk j hj).2]))

lemma avg_empSame_sq_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo : ℝ}
    (hβ : 0 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo) :
    avg d l β (fun σ =>
      ((1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
        (if isSameLoc d l (a_loc l) σ e then (1 : ℝ) else 0) - rho_L d l (by omega) β) ^ 2) ≤
      (6 + 3 * (2 : ℝ) ^ d) / (k_param d l : ℝ) := by
  refine avg_emp_local_sq_le hd hβ hSpec (fun σ e => isSameLoc d l (a_loc l) σ e) ?_
    (fun e => avg_isSameLoc_eq_rho_L (by omega) β e)
  intro σ σ' e hwalk
  unfold isSameLoc; dsimp only
  rw [lt_len_iff_iter_ne σ, lt_len_iff_iter_ne σ, lt_len_iff_iter_ne σ', lt_len_iff_iter_ne σ']
  refine and_congr (forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => by
      rw [(hwalk j hj).1])
    (and_congr (forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => by
      rw [(hwalk j hj).2])
    (or_congr (exists_congr fun j => and_congr_right fun _ => and_congr_right fun hj => by
      rw [(hwalk j hj).1])
    (exists_congr fun j => and_congr_right fun _ => and_congr_right fun hj => by
      rw [(hwalk j hj).2])))

lemma avg_empLong_sq_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo : ℝ}
    (hβ : 0 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo) :
    avg d l β (fun σ =>
      ((1 / (V d l : ℝ)) * ∑ x : X d l,
        (if a_loc l < len d l σ x then (1 : ℝ) else 0) - pLong d l (a_loc l) β) ^ 2) ≤
      (6 + 3 * (2 : ℝ) ^ d) / (k_param d l : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hrew : (fun σ : Equiv.Perm (X d l) =>
      ((1 / (V d l : ℝ)) * ∑ x : X d l,
        (if a_loc l < len d l σ x then (1 : ℝ) else 0) - pLong d l (a_loc l) β) ^ 2) =
      fun σ => ((1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
        (if a_loc l < len d l σ e.1 then (1 : ℝ) else 0) - pLong d l (a_loc l) β) ^ 2 := by
    funext σ
    rw [← WindowGoodEventQ31.avg_edge_fst hd1 (fun x => if a_loc l < len d l σ x then (1 : ℝ) else 0)]
  rw [hrew]
  refine avg_emp_local_sq_le hd hβ hSpec (fun σ e => a_loc l < len d l σ e.1) ?_ ?_
  · intro σ σ' e hwalk
    rw [lt_len_iff_iter_ne σ, lt_len_iff_iter_ne σ']
    exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => by
      rw [(hwalk j hj).1]
  · intro e
    unfold pLong
    rw [← avg_translate d l β e.1 (fun σ => if a_loc l < len d l σ e.1 then (1 : ℝ) else 0)]
    apply congrArg (avg d l β); funext σ
    have h1 := len_conj d l σ (Equiv.addRight e.1) 0
    have h0 : (Equiv.addRight e.1) (0 : X d l) = e.1 := zero_add e.1
    rw [h0] at h1
    simp only [h1]

/-! ### Section 2: Cut-Boundary Neighborhood `cutNbhd` and Exact `W_C` Identities -/

/-- Vertices within `a` backward `σ`-steps of the cut set `range T`. -/
def cutNbhd {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (a : ℕ) : Finset (X d l) :=
  (Finset.univ : Finset (Fin k)).biUnion fun j =>
    (Finset.range (a + 1)).image fun q => ((σ⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[q] (T j)

lemma card_cutNbhd_le {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (a : ℕ) :
    (cutNbhd σ T a).card ≤ k * (a + 1) := by
  unfold cutNbhd
  calc _ ≤ ∑ _j : Fin k, ((Finset.range (a + 1)).image fun q => ((σ⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[q] (T _j)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin k, (Finset.range (a + 1)).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = k * (a + 1) := by simp

lemma mem_cutNbhd_of_iter_eq {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l)
    {a q : ℕ} {x : X d l} {j : Fin k} (hq : q ≤ a) (heq : (σ : X d l → X d l)^[q] x = T j) :
    x ∈ cutNbhd σ T a := by
  unfold cutNbhd
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr (by omega), ?_⟩⟩
  rw [← heq]
  have hinv_iter : ∀ (n : ℕ) (u : X d l), ((σ⁻¹ : Equiv.Perm (X d l)) : X d l → X d l)^[n] ((σ : X d l → X d l)^[n] u) = u := by
    intro n; induction n with
    | zero => intro u; rfl
    | succ m ih =>
      intro u
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      have hs : ((σ⁻¹ : Equiv.Perm (X d l)) : X d l → X d l) (σ ((σ : X d l → X d l)^[m] u)) = (σ : X d l → X d l)^[m] u :=
        σ.symm_apply_apply _
      rw [hs]
      exact ih u
  exact hinv_iter q x

lemma mem_cutNbhd_of_inArc_len_le {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) {a : ℕ} {x : X d l} {j : Fin k}
    (hx : x ∈ inArc σ T hT j) (hlen : len d l σ x ≤ a) :
    x ∈ cutNbhd σ T a := by
  rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
  have hm1 := Finset.mem_Icc.mp hm
  have hle_L : inLen σ T hT j ≤ len d l σ (T ((segPerm σ T hT)⁻¹ j)) := inLen_le_len σ T hT j
  have hlen_step : ∀ u : X d l, len d l σ (σ u) = len d l σ u := fun u => by
    have h := len_conj d l σ σ u
    simpa [mul_inv_cancel_right] using h
  have hlen_iter : ∀ (r : ℕ) (v : X d l), len d l σ ((σ : X d l → X d l)^[r] v) = len d l σ v := by
    intro r; induction r with
    | zero => intro v; rfl
    | succ r ih => intro v; rw [Function.iterate_succ_apply', hlen_step, ih v]
  rw [hlen_iter m] at hlen
  refine mem_cutNbhd_of_iter_eq σ T (q := inLen σ T hT j - m) (j := j) (by omega) ?_
  rw [← Function.iterate_add_apply, show inLen σ T hT j - m + m = inLen σ T hT j by omega]
  exact iterate_inLen_eq σ T hT j

lemma mem_cutNbhd_of_inArc_step_out {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) {a r : ℕ} {x y : X d l} {j : Fin k}
    (hx : x ∈ inArc σ T hT j) (hr1 : 1 ≤ r) (hra : r ≤ a)
    (hstep : (σ : X d l → X d l)^[r] x = y) (hy : y ∉ inArc σ T hT j) :
    x ∈ cutNbhd σ T a := by
  rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
  have hm1 := Finset.mem_Icc.mp hm
  have hgt : inLen σ T hT j < m + r := by
    by_contra hle; push Not at hle
    apply hy
    rw [← hstep, ← Function.iterate_add_apply, Nat.add_comm]
    exact Finset.mem_image.mpr ⟨m + r, Finset.mem_Icc.mpr ⟨by omega, hle⟩, rfl⟩
  refine mem_cutNbhd_of_iter_eq σ T (q := inLen σ T hT j - m) (j := j) (by omega) ?_
  rw [← Function.iterate_add_apply, show inLen σ T hT j - m + m = inLen σ T hT j by omega]
  exact iterate_inLen_eq σ T hT j

lemma mem_biUnion_inArc_of_iter {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) {r : ℕ} {x y : X d l} {j : Fin k}
    (hx : x ∈ inArc σ T hT j) (hstep : (σ : X d l → X d l)^[r] y = x) :
    ∃ j' : Fin k, y ∈ inArc σ T hT j' := by
  have hxU : x ∈ (Finset.univ : Finset (Fin k)).biUnion (inArc σ T hT) :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩
  rw [biUnion_inArc_eq] at hxU
  rcases (Finset.mem_filter.mp hxU).2 with ⟨j0, hj0⟩
  have hcyc : CyclicFourierFejer.cycleFinset σ x = CyclicFourierFejer.cycleFinset σ y :=
    CyclicFourierFejer.cycleFinset_eq_of_mem σ
      ((CyclicFourierFejer.mem_cycleFinset_iff_exists_iterate σ y x).mpr ⟨r, hstep⟩)
  have hyU : y ∈ (Finset.univ : Finset (Fin k)).biUnion (inArc σ T hT) := by
    rw [biUnion_inArc_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j0, hcyc ▸ hj0⟩⟩
  rcases Finset.mem_biUnion.mp hyU with ⟨j', _, hj'⟩
  exact ⟨j', hj'⟩

private lemma sum_W_C_symm {d l : ℕ} (f : X d l → X d l → ℝ) :
    ∑ x : X d l, ∑ y : X d l, W_C d l x y * f x y =
      (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, f e.1 (edgeEnd2 e) := by
  have hE : (Fintype.card (E d l) : ℝ) = (d : ℝ) * (V d l : ℝ) := by rw [card_E]; push_cast; ring
  have htip : ∀ e : E d l, step d l e e.1 = edgeEnd2 e := fun e => by
    unfold step edgeEnd2
    rw [Equiv.swap_apply_left]
    funext i; simp [eVecT]
  unfold W_C
  rw [hE]
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  have hswap : (∑ y : X d l, ∑ x : X d l, ∑ e : E d l,
      (if e.1 = x ∧ step d l e e.1 = y then (1 : ℝ) else 0) * f x y) =
      ∑ e : E d l, ∑ x : X d l, ∑ y : X d l,
        (if e.1 = x ∧ step d l e e.1 = y then f x y else 0) := by
    trans ∑ y : X d l, ∑ e : E d l, ∑ x : X d l,
        (if e.1 = x ∧ step d l e e.1 = y then f x y else 0)
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single e.1]
  · rw [Finset.sum_eq_single (edgeEnd2 e)]
    · rw [htip e]; simp only [and_self, ↓reduceIte]
    · intro y _ hyne; rw [htip e]; exact ite_eq_right_iff.mpr fun h => absurd h.2.symm hyne
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro x _ hxne
    exact Finset.sum_eq_zero fun y _ => ite_eq_right_iff.mpr fun h => absurd h.1.symm hxne
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma W_same_cut_W_C_eq {d l k : ℕ} (_hd1 : 1 ≤ d) (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) :
    W_same_cut σ T hT (W_C d l) =
      (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
        if (∃ j : Fin k, e.1 ∈ inArc σ T hT j ∧ edgeEnd2 e ∈ inArc σ T hT j) then (1 : ℝ) else 0 := by
  have hstep : W_same_cut σ T hT (W_C d l) =
      ∑ x : X d l, ∑ y : X d l, W_C d l x y *
        (if (∃ j : Fin k, x ∈ inArc σ T hT j ∧ y ∈ inArc σ T hT j) then (1 : ℝ) else 0) := by
    unfold W_same_cut
    have hind : ∀ x y : X d l,
        (∑ j : Fin k, if x ∈ inArc σ T hT j ∧ y ∈ inArc σ T hT j then (1 : ℝ) else 0) =
        if (∃ j : Fin k, x ∈ inArc σ T hT j ∧ y ∈ inArc σ T hT j) then (1 : ℝ) else 0 := fun x y => by
      by_cases h : ∃ j : Fin k, x ∈ inArc σ T hT j ∧ y ∈ inArc σ T hT j
      · rcases h with ⟨j0, hj0⟩
        have hex : ∃ j : Fin k, x ∈ inArc σ T hT j ∧ y ∈ inArc σ T hT j := ⟨j0, hj0⟩
        simp only [hex, ↓reduceIte]; rw [Finset.sum_eq_single j0]
        · simp only [hj0.1, hj0.2, and_self, ↓reduceIte]
        · intro j _ hjne
          exact ite_eq_right_iff.mpr fun ⟨hxj, _⟩ =>
            False.elim (Finset.disjoint_left.mp (inArc_disjoint σ T hT hjne) hxj hj0.1)
        · intro hmem; exact absurd (Finset.mem_univ j0) hmem
      · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun j _ => ?_
        exact ite_eq_right_iff.mpr fun hj => False.elim (h ⟨j, hj⟩)
    calc ∑ j : Fin k, ∑ x ∈ inArc σ T hT j, ∑ y ∈ inArc σ T hT j, W_C d l x y
        = ∑ j : Fin k, ∑ x : X d l, ∑ y : X d l,
            W_C d l x y * (if x ∈ inArc σ T hT j ∧ y ∈ inArc σ T hT j then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          symm
          calc ∑ x : X d l, ∑ y : X d l,
                W_C d l x y * (if x ∈ inArc σ T hT j ∧ y ∈ inArc σ T hT j then (1 : ℝ) else 0)
              = ∑ x : X d l, if x ∈ inArc σ T hT j then ∑ y ∈ inArc σ T hT j, W_C d l x y else 0 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : x ∈ inArc σ T hT j
                · simp only [hx, ↓reduceIte]
                  simp only [true_and, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
                  congr 1; ext y; simp
                · simp only [hx, ↓reduceIte]; exact Finset.sum_eq_zero fun y _ => by simp
            _ = ∑ x ∈ Finset.univ.filter (fun x : X d l => x ∈ inArc σ T hT j), ∑ y ∈ inArc σ T hT j, W_C d l x y := by
                rw [Finset.sum_filter]
            _ = ∑ x ∈ inArc σ T hT j, ∑ y ∈ inArc σ T hT j, W_C d l x y := by
                congr 1; ext x; simp
      _ = ∑ x : X d l, ∑ y : X d l, W_C d l x y *
            (∑ j : Fin k, if x ∈ inArc σ T hT j ∧ y ∈ inArc σ T hT j then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
      _ = _ := by simp_rw [hind]
  rw [hstep]
  exact sum_W_C_symm _

lemma W_diff_cut_W_C_eq {d l k : ℕ} (_hd1 : 1 ≤ d) (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) :
    W_diff_cut σ T hT (W_C d l) =
      (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
        if (∃ i j : Fin k, i ≠ j ∧ e.1 ∈ inArc σ T hT i ∧ edgeEnd2 e ∈ inArc σ T hT j) then (1 : ℝ) else 0 := by
  have hstep : W_diff_cut σ T hT (W_C d l) =
      ∑ x : X d l, ∑ y : X d l, W_C d l x y *
        (if (∃ i j : Fin k, i ≠ j ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT j) then (1 : ℝ) else 0) := by
    unfold W_diff_cut
    have hind : ∀ x y : X d l,
        (∑ i : Fin k, ∑ j : Fin k,
          if i ≠ j ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT j then (1 : ℝ) else 0) =
        if (∃ i j : Fin k, i ≠ j ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT j) then (1 : ℝ) else 0 := fun x y => by
      by_cases h : ∃ i j : Fin k, i ≠ j ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT j
      · rcases h with ⟨i0, j0, hne, hxi0, hyj0⟩
        have hex : ∃ i j : Fin k, i ≠ j ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT j := ⟨i0, j0, hne, hxi0, hyj0⟩
        have h0 : i0 ≠ j0 ∧ x ∈ inArc σ T hT i0 ∧ y ∈ inArc σ T hT j0 := ⟨hne, hxi0, hyj0⟩
        simp only [hex, ↓reduceIte]; rw [Finset.sum_eq_single i0]
        · rw [Finset.sum_eq_single j0]
          · exact ite_eq_left_iff.mpr fun h => absurd h0 h
          · intro j _ hjne
            exact ite_eq_right_iff.mpr fun ⟨_, _, hyj⟩ =>
              False.elim (Finset.disjoint_left.mp (inArc_disjoint σ T hT hjne) hyj hyj0)
          · intro hmem; exact absurd (Finset.mem_univ j0) hmem
        · intro i _ hine
          exact Finset.sum_eq_zero fun j _ =>
            ite_eq_right_iff.mpr fun ⟨_, hxi, _⟩ =>
              False.elim (Finset.disjoint_left.mp (inArc_disjoint σ T hT hine) hxi hxi0)
        · intro hmem; exact absurd (Finset.mem_univ i0) hmem
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        exact ite_eq_right_iff.mpr fun hij => False.elim (h ⟨i, j, hij⟩)
    calc ∑ i : Fin k, ∑ j ∈ (Finset.univ : Finset (Fin k)).erase i,
          ∑ x ∈ inArc σ T hT i, ∑ y ∈ inArc σ T hT j, W_C d l x y
        = ∑ i : Fin k, ∑ j : Fin k, ∑ x : X d l, ∑ y : X d l,
            W_C d l x y * (if i ≠ j ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT j then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have herase : (Finset.univ : Finset (Fin k)).erase i = Finset.univ.filter (fun j : Fin k => j ≠ i) := by
            ext j; simp
          rw [herase, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji
            simp only [ne_eq, not_true_eq_false, ↓reduceIte]
            symm
            exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
              simp only [false_and, ↓reduceIte, mul_zero]
          · have hij : i ≠ j := Ne.symm hji
            rw [ite_eq_left_iff.mpr fun h => absurd hji h]
            symm
            calc ∑ x : X d l, ∑ y : X d l,
                  W_C d l x y * (if i ≠ j ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT j then (1 : ℝ) else 0)
                = ∑ x : X d l, if x ∈ inArc σ T hT i then ∑ y ∈ inArc σ T hT j, W_C d l x y else 0 := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  by_cases hx : x ∈ inArc σ T hT i
                  · simp only [hx, ↓reduceIte]
                    have hfilt : Finset.univ.filter (fun y : X d l => y ∈ inArc σ T hT j) = inArc σ T hT j := by
                      ext y; simp
                    conv_rhs => rw [← hfilt, Finset.sum_filter]
                    refine Finset.sum_congr rfl fun y _ => ?_
                    by_cases hy : y ∈ inArc σ T hT j
                    · have h1 : i ≠ j ∧ True ∧ y ∈ inArc σ T hT j := ⟨hij, trivial, hy⟩
                      rw [ite_eq_left_iff.mpr fun hc => absurd h1 hc, mul_one,
                        ite_eq_left_iff.mpr fun hc => absurd hy hc]
                    · rw [ite_eq_right_iff.mpr fun hc => absurd hc.2.2 hy, mul_zero,
                        ite_eq_right_iff.mpr fun hc => absurd hc hy]
                  · simp only [hx, ↓reduceIte]
                    exact Finset.sum_eq_zero fun y _ => by
                      rw [ite_eq_right_iff.mpr fun hc => False.elim hc.2.1, mul_zero]
              _ = ∑ x ∈ Finset.univ.filter (fun x : X d l => x ∈ inArc σ T hT i), ∑ y ∈ inArc σ T hT j, W_C d l x y := by
                  rw [Finset.sum_filter]
              _ = ∑ x ∈ inArc σ T hT i, ∑ y ∈ inArc σ T hT j, W_C d l x y := by
                  congr 1; ext x; simp
      _ = ∑ x : X d l, ∑ y : X d l, W_C d l x y *
            (∑ i : Fin k, ∑ j : Fin k,
              if i ≠ j ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT j then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          have hswap : ∀ i : Fin k,
              (∑ j : Fin k, ∑ x : X d l, ∑ y : X d l,
                W_C d l x y * (if i ≠ j ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT j then (1 : ℝ) else 0)) =
              ∑ x : X d l, ∑ y : X d l, ∑ j : Fin k,
                W_C d l x y * (if i ≠ j ∧ x ∈ inArc σ T hT i ∧ y ∈ inArc σ T hT j then (1 : ℝ) else 0) := fun i => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
          rw [← Finset.sum_comm]
          simp_rw [hswap]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ = _ := by simp_rw [hind]
  rw [hstep]
  exact sum_W_C_symm _

private lemma edge_hit_cutNbhd_frac_le {d l k : ℕ} (hd1 : 1 ≤ d) (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (a : ℕ) :
    (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
      (if e.1 ∈ cutNbhd σ T a ∨ edgeEnd2 e ∈ cutNbhd σ T a then (1 : ℝ) else 0) ≤
      2 * (k : ℝ) * ((a + 1 : ℕ) : ℝ) / (V d l : ℝ) := by
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hpt : ∀ e : E d l,
      (if e.1 ∈ cutNbhd σ T a ∨ edgeEnd2 e ∈ cutNbhd σ T a then (1 : ℝ) else 0) ≤
      (if e.1 ∈ cutNbhd σ T a then (1 : ℝ) else 0) + (if edgeEnd2 e ∈ cutNbhd σ T a then (1 : ℝ) else 0) :=
    fun e => by by_cases h1 : e.1 ∈ cutNbhd σ T a <;> by_cases h2 : edgeEnd2 e ∈ cutNbhd σ T a <;> simp [h1, h2]
  have h1 : (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, (if e.1 ∈ cutNbhd σ T a then (1 : ℝ) else 0) =
      ((cutNbhd σ T a).card : ℝ) / (V d l : ℝ) := by
    rw [WindowGoodEventQ31.avg_edge_fst hd1 (fun x => if x ∈ cutNbhd σ T a then (1 : ℝ) else 0),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
    congr 2; exact congrArg Finset.card (by ext x; simp)
  have h2 : (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, (if edgeEnd2 e ∈ cutNbhd σ T a then (1 : ℝ) else 0) =
      ((cutNbhd σ T a).card : ℝ) / (V d l : ℝ) := by
    rw [WindowGoodEventQ31.avg_edge_snd hd1 (fun x => if x ∈ cutNbhd σ T a then (1 : ℝ) else 0),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
    congr 2; exact congrArg Finset.card (by ext x; simp)
  have hcard : ((cutNbhd σ T a).card : ℝ) ≤ (k : ℝ) * ((a + 1 : ℕ) : ℝ) := by
    exact_mod_cast card_cutNbhd_le σ T a
  calc (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
        (if e.1 ∈ cutNbhd σ T a ∨ edgeEnd2 e ∈ cutNbhd σ T a then (1 : ℝ) else 0)
      ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
          ((if e.1 ∈ cutNbhd σ T a then (1 : ℝ) else 0) + (if edgeEnd2 e ∈ cutNbhd σ T a then (1 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hpt e) (by positivity)
    _ = ((cutNbhd σ T a).card : ℝ) / (V d l : ℝ) + ((cutNbhd σ T a).card : ℝ) / (V d l : ℝ) := by
        rw [Finset.sum_add_distrib, mul_add, h1, h2]
    _ ≤ 2 * (k : ℝ) * ((a + 1 : ℕ) : ℝ) / (V d l : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right hcard hV_pos.le
        have h2eq : 2 * ((k : ℝ) * ((a + 1 : ℕ) : ℝ) / (V d l : ℝ)) = 2 * (k : ℝ) * ((a + 1 : ℕ) : ℝ) / (V d l : ℝ) := by ring
        linarith

/-! ### Section 3: Master `L²` Bounds for `W_diff_cut (W_C)` and `W_same_cut (W_C)` -/

private def empEffC (d l : ℕ) (σ : Equiv.Perm (X d l)) : ℝ :=
  (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, if isEffEdge d l (a_loc l) σ e then (1 : ℝ) else 0

private def empSameC (d l : ℕ) (σ : Equiv.Perm (X d l)) : ℝ :=
  (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, if isSameLoc d l (a_loc l) σ e then (1 : ℝ) else 0

private def empLongC (d l : ℕ) (σ : Equiv.Perm (X d l)) : ℝ :=
  (1 / (V d l : ℝ)) * ∑ x : X d l, if a_loc l < len d l σ x then (1 : ℝ) else 0

private def badEffC {d l k : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) : ℝ :=
  (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
    if isEffEdge d l (a_loc l) σ e ∧
      ((∀ j : Fin k, e.1 ∉ inArc σ T hT j) ∨
       (∀ j : Fin k, edgeEnd2 e ∉ inArc σ T hT j) ∨
       (∃ j : Fin k, e.1 ∈ inArc σ T hT j ∧ edgeEnd2 e ∈ inArc σ T hT j))
    then (1 : ℝ) else 0

private lemma badEffC_avg_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo : ℝ}
    (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo) :
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l (r_param d l) (k_param d l) (fun t =>
        avg d l β (fun σ => badEffC σ (shiftedCut t z) (shiftedCut_injective t z))) ≤
      C_p / Real.sqrt (k_param d l : ℝ) := by
  refine (le_of_eq ?_).trans hSpec.heff_bad
  refine congrArg (fun s : ℝ => (1 / (V d l : ℝ)) * s) (Finset.sum_congr rfl fun z _ => ?_)
  unfold boxInjAvg
  refine congrArg (fun s : ℝ => (1 / (Fintype.card (BoxInj d l (r_param d l) (k_param d l)) : ℝ)) * s)
    (Finset.sum_congr rfl fun t _ => ?_)
  refine congrArg (avg d l β) (funext fun σ => ?_)
  unfold badEffC
  refine congrArg (fun s : ℝ => (1 / (Fintype.card (E d l) : ℝ)) * s)
    (Finset.sum_congr rfl fun e _ => ?_)
  exact if_congr Iff.rfl rfl rfl

private lemma W_diff_cut_C_sub_empEff_sq_le {d l k : ℕ} (hd1 : 1 ≤ d)
    (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) :
    (W_diff_cut σ T hT (W_C d l) - empEffC d l σ) ^ 2 ≤
      badEffC σ T hT + 2 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) := by
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hE_card : (Fintype.card (E d l) : ℝ) = (d : ℝ) * (V d l : ℝ) := by rw [card_E]; push_cast; ring
  have hE_pos : (0 : ℝ) < (Fintype.card (E d l) : ℝ) := by rw [hE_card]; positivity
  have hW01 : 0 ≤ W_diff_cut σ T hT (W_C d l) ∧ W_diff_cut σ T hT (W_C d l) ≤ 1 := by
    rw [W_diff_cut_W_C_eq hd1]
    exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num),
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num) (by positivity)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel hE_pos.ne'])⟩
  have hE01 : 0 ≤ empEffC d l σ ∧ empEffC d l σ ≤ 1 :=
    ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num),
     (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num) (by positivity)).trans_eq
       (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel hE_pos.ne'])⟩
  have hsq : (W_diff_cut σ T hT (W_C d l) - empEffC d l σ) ^ 2 ≤ |W_diff_cut σ T hT (W_C d l) - empEffC d l σ| := by
    have hab : |W_diff_cut σ T hT (W_C d l) - empEffC d l σ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← sq_abs]; nlinarith [abs_nonneg (W_diff_cut σ T hT (W_C d l) - empEffC d l σ)]
  have hab_le : |W_diff_cut σ T hT (W_C d l) - empEffC d l σ| ≤
      badEffC σ T hT + (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
        (if e.1 ∈ cutNbhd σ T (a_loc l) ∨ edgeEnd2 e ∈ cutNbhd σ T (a_loc l) then (1 : ℝ) else 0) := by
    rw [W_diff_cut_W_C_eq hd1]
    unfold empEffC badEffC
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity), ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)) (by positivity)
    have hite_nn : ∀ (Q : Prop) [Decidable Q], (0 : ℝ) ≤ if Q then (1 : ℝ) else 0 := fun _ _ => by split_ifs <;> norm_num
    by_cases hD : ∃ i j : Fin k, i ≠ j ∧ e.1 ∈ inArc σ T hT i ∧ edgeEnd2 e ∈ inArc σ T hT j
    · by_cases hE : isEffEdge d l (a_loc l) σ e
      · rw [ite_eq_left_iff.mpr fun h => absurd hD h, ite_eq_left_iff.mpr fun h => absurd hE h, sub_self, abs_zero]
        exact add_nonneg (hite_nn _) (hite_nn _)
      · rw [ite_eq_left_iff.mpr fun h => absurd hD h, ite_eq_right_iff.mpr fun h => absurd h hE, sub_zero, abs_one]
        rcases hD with ⟨i, j, hij, hxi, hyj⟩
        have hhit : e.1 ∈ cutNbhd σ T (a_loc l) ∨ edgeEnd2 e ∈ cutNbhd σ T (a_loc l) := by
          by_cases hl1 : len d l σ e.1 ≤ a_loc l
          · exact Or.inl (mem_cutNbhd_of_inArc_len_le σ T hT hxi hl1)
          · by_cases hl2 : len d l σ (edgeEnd2 e) ≤ a_loc l
            · exact Or.inr (mem_cutNbhd_of_inArc_len_le σ T hT hyj hl2)
            · push Not at hl1 hl2
              have hnot : ¬ ∀ m : ℕ, 1 ≤ m → m ≤ a_loc l →
                  (σ : X d l → X d l)^[m] e.1 ≠ edgeEnd2 e ∧ (σ : X d l → X d l)^[m] (edgeEnd2 e) ≠ e.1 := by
                intro hall; exact hE ⟨hl1, hl2, hall⟩
              push Not at hnot
              rcases hnot with ⟨m, hm1, hma, hstep⟩
              by_cases hs1 : (σ : X d l → X d l)^[m] e.1 = edgeEnd2 e
              · have hyn : edgeEnd2 e ∉ inArc σ T hT i := fun hyi =>
                  Finset.disjoint_left.mp (inArc_disjoint σ T hT hij) hyi hyj
                exact Or.inl (mem_cutNbhd_of_inArc_step_out σ T hT hxi hm1 hma hs1 hyn)
              · have hs2 : (σ : X d l → X d l)^[m] (edgeEnd2 e) = e.1 := hstep hs1
                have hxn : e.1 ∉ inArc σ T hT j := fun hxj =>
                  Finset.disjoint_left.mp (inArc_disjoint σ T hT hij) hxi hxj
                exact Or.inr (mem_cutNbhd_of_inArc_step_out σ T hT hyj hm1 hma hs2 hxn)
        exact le_add_of_nonneg_of_le (hite_nn _) (le_of_eq (ite_eq_left_iff.mpr fun h => absurd hhit h).symm)
    · by_cases hE : isEffEdge d l (a_loc l) σ e
      · rw [ite_eq_right_iff.mpr fun h => absurd h hD, ite_eq_left_iff.mpr fun h => absurd hE h, zero_sub, abs_neg, abs_one]
        have hbad : isEffEdge d l (a_loc l) σ e ∧
            ((∀ j : Fin k, e.1 ∉ inArc σ T hT j) ∨
             (∀ j : Fin k, edgeEnd2 e ∉ inArc σ T hT j) ∨
             (∃ j : Fin k, e.1 ∈ inArc σ T hT j ∧ edgeEnd2 e ∈ inArc σ T hT j)) := by
          refine ⟨hE, ?_⟩
          by_cases hx : ∃ i : Fin k, e.1 ∈ inArc σ T hT i
          · by_cases hy : ∃ j : Fin k, edgeEnd2 e ∈ inArc σ T hT j
            · rcases hx with ⟨i, hxi⟩; rcases hy with ⟨j, hyj⟩
              by_cases hij : i = j
              · subst hij; exact Or.inr (Or.inr ⟨i, hxi, hyj⟩)
              · exact absurd ⟨i, j, hij, hxi, hyj⟩ hD
            · push Not at hy; exact Or.inr (Or.inl hy)
          · push Not at hx; exact Or.inl hx
        exact le_add_of_le_of_nonneg (le_of_eq (ite_eq_left_iff.mpr fun h => absurd hbad h).symm) (hite_nn _)
      · rw [ite_eq_right_iff.mpr fun h => absurd h hD, ite_eq_right_iff.mpr fun h => absurd h hE, sub_self, abs_zero]
        exact add_nonneg (hite_nn _) (hite_nn _)
  exact (hsq.trans hab_le).trans (add_le_add le_rfl (edge_hit_cutNbhd_frac_le hd1 σ T (a_loc l)))

private lemma zt_avg_add_const_le {d l r k : ℕ} (hr : r ≤ l + 3) (hkr : k ≤ r ^ d)
    (F f1 f2 : X d l → BoxInj d l r k → ℝ) (c : ℝ)
    (h : ∀ z t, F z t ≤ 3 * f1 z t + 3 * f2 z t + c) :
    (1 / (V d l : ℝ)) * ∑ z : X d l, boxInjAvg d l r k (F z) ≤
      3 * ((1 / (V d l : ℝ)) * ∑ z : X d l, boxInjAvg d l r k (f1 z)) +
      3 * ((1 / (V d l : ℝ)) * ∑ z : X d l, boxInjAvg d l r k (f2 z)) + c := by
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hconst_z : (1 / (V d l : ℝ)) * ∑ _z : X d l, c = c := by
    rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]; field_simp [hV_pos.ne']
  have hbc : boxInjAvg d l r k (fun _ => c) = c := boxInjAvg_const hr hkr c
  have h1 : (1 / (V d l : ℝ)) * ∑ z : X d l, boxInjAvg d l r k (F z) ≤
      (1 / (V d l : ℝ)) * ∑ z : X d l, boxInjAvg d l r k (fun t => 3 * f1 z t + 3 * f2 z t + c) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => boxInjAvg_mono fun t => h z t) (by positivity)
  have hpull : ∀ a b : ℝ, (1 / (V d l : ℝ)) * (a * b) = a * ((1 / (V d l : ℝ)) * b) := fun _ _ => by ring
  simp_rw [boxInjAvg_add, boxInjAvg_mul_const, hbc, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, hpull, hconst_z] at h1
  exact h1

/-- Master `W_diff_cut` `L²` error bound for `W_C`. -/
theorem avg_W_diff_cut_C_sq_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo lam : ℝ}
    (hβ : 0 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo) :
    let r := r_param d l
    let k := k_param d l
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l β (fun σ =>
          (W_diff_cut σ (shiftedCut t z) (shiftedCut_injective t z) (W_C d l) - lam) ^ 2)) ≤
      3 * (C_p / Real.sqrt (k : ℝ) + 2 / (k : ℝ)) +
      3 * ((6 + 3 * (2 : ℝ) ^ d) / (k : ℝ)) +
      3 * (lambda_L d l (by omega) β - lam) ^ 2 := by
  intro r k
  have hd1 : 1 ≤ d := by omega
  let c0 : ℝ :=
    3 * (2 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ)) +
    3 * avg d l β (fun σ => (empEffC d l σ - lambda_L d l hd1 β) ^ 2) +
    3 * (lambda_L d l hd1 β - lam) ^ 2
  have havg_zt : ∀ (z : X d l) (t : BoxInj d l r k),
      avg d l β (fun σ => (W_diff_cut σ (shiftedCut t z) (shiftedCut_injective t z) (W_C d l) - lam) ^ 2) ≤
        3 * avg d l β (fun σ => badEffC σ (shiftedCut t z) (shiftedCut_injective t z)) +
        3 * (0 : ℝ) + c0 := fun z t => by
    have hpt : ∀ σ, (W_diff_cut σ (shiftedCut t z) (shiftedCut_injective t z) (W_C d l) - lam) ^ 2 ≤
        3 * badEffC σ (shiftedCut t z) (shiftedCut_injective t z) + 3 * (0 : ℝ) +
        (3 * (2 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ)) +
         3 * (empEffC d l σ - lambda_L d l hd1 β) ^ 2 +
         3 * (lambda_L d l hd1 β - lam) ^ 2) := fun σ => by
      have h1 := W_diff_cut_C_sub_empEff_sq_le hd1 σ (shiftedCut t z) (shiftedCut_injective t z)
      have h2 := sq_sub_three_le (W_diff_cut σ (shiftedCut t z) (shiftedCut_injective t z) (W_C d l))
        (empEffC d l σ) (lambda_L d l hd1 β) lam
      have h3 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
      have hre : 3 * (badEffC σ (shiftedCut t z) (shiftedCut_injective t z) +
            2 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ)) +
            3 * (empEffC d l σ - lambda_L d l hd1 β) ^ 2 + 3 * (lambda_L d l hd1 β - lam) ^ 2 =
          3 * badEffC σ (shiftedCut t z) (shiftedCut_injective t z) + 3 * (0 : ℝ) +
          (3 * (2 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ)) +
           3 * (empEffC d l σ - lambda_L d l hd1 β) ^ 2 +
           3 * (lambda_L d l hd1 β - lam) ^ 2) := by ring
      rw [← hre]
      exact h2.trans (add_le_add (add_le_add h3 le_rfl) le_rfl)
    have hmo := avg_mono d l β hβ _ _ hpt
    simp only [avg_add, avg_mul_const, avg_const] at hmo
    exact hmo
  have hle_all := zt_avg_add_const_le hSpec.hr_le hSpec.hkr
    (fun z t => avg d l β (fun σ => (W_diff_cut σ (shiftedCut t z) (shiftedCut_injective t z) (W_C d l) - lam) ^ 2))
    (fun z t => avg d l β (fun σ => badEffC σ (shiftedCut t z) (shiftedCut_injective t z)))
    (fun _ _ => (0 : ℝ))
    c0 havg_zt
  have hzero : (1 / (V d l : ℝ)) * ∑ _z : X d l, boxInjAvg d l r k (fun _ => (0 : ℝ)) = 0 := by
    simp [boxInjAvg]
  rw [hzero, mul_zero, add_zero] at hle_all
  have hcut2 : 2 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) ≤ 2 / (k : ℝ) := by
    calc 2 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ)
        = 2 * ((k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ)) := by ring
      _ ≤ 2 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hSpec.hcut_ovl (by norm_num)
      _ = 2 / (k : ℝ) := by ring
  have heff_var : avg d l β (fun σ => (empEffC d l σ - lambda_L d l hd1 β) ^ 2) ≤
      (6 + 3 * (2 : ℝ) ^ d) / (k : ℝ) := avg_empEff_sq_le hd hβ hSpec
  have hbad_eb := badEffC_avg_le hd hSpec
  have h1 := mul_le_mul_of_nonneg_left hbad_eb (by norm_num : (0 : ℝ) ≤ 3)
  have h2 := mul_le_mul_of_nonneg_left hcut2 (by norm_num : (0 : ℝ) ≤ 3)
  have h3 := mul_le_mul_of_nonneg_left heff_var (by norm_num : (0 : ℝ) ≤ 3)
  have hc0_le : c0 ≤ 3 * (2 / (k : ℝ)) + 3 * ((6 + 3 * (2 : ℝ) ^ d) / (k : ℝ)) + 3 * (lambda_L d l hd1 β - lam) ^ 2 := by
    exact add_le_add (add_le_add h2 h3) le_rfl
  have hring : 3 * (C_p / Real.sqrt (k : ℝ)) +
      (3 * (2 / (k : ℝ)) + 3 * ((6 + 3 * (2 : ℝ) ^ d) / (k : ℝ)) + 3 * (lambda_L d l hd1 β - lam) ^ 2) =
      3 * (C_p / Real.sqrt (k : ℝ) + 2 / (k : ℝ)) +
      3 * ((6 + 3 * (2 : ℝ) ^ d) / (k : ℝ)) + 3 * (lambda_L d l hd1 β - lam) ^ 2 := by ring
  exact hle_all.trans ((add_le_add h1 hc0_le).trans_eq hring)

private lemma W_same_cut_C_sub_empSame_sq_le {d l k : ℕ} (hd1 : 1 ≤ d) (β : ℝ)
    (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) :
    (W_same_cut σ T hT (W_C d l) - empSameC d l σ) ^ 2 ≤
      badEffC σ T hT + 3 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) +
      |cutMass σ T hT - eta_L d l β| + |eta_L d l β - pLong d l (a_loc l) β| +
      |empLongC d l σ - pLong d l (a_loc l) β| := by
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hE_card : (Fintype.card (E d l) : ℝ) = (d : ℝ) * (V d l : ℝ) := by rw [card_E]; push_cast; ring
  have hE_pos : (0 : ℝ) < (Fintype.card (E d l) : ℝ) := by rw [hE_card]; positivity
  have hlong_uncut :
      (1 / (V d l : ℝ)) * ∑ x : X d l,
        (if a_loc l < len d l σ x ∧ ∀ j : Fin k, x ∉ inArc σ T hT j then (1 : ℝ) else 0) ≤
      (empLongC d l σ - cutMass σ T hT) + (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) := by
    have hcm : cutMass σ T hT =
        (1 / (V d l : ℝ)) * ∑ x : X d l, (if ∃ j : Fin k, x ∈ inArc σ T hT j then (1 : ℝ) else 0) := by
      unfold cutMass segWeight
      rw [← Finset.sum_div, div_eq_mul_inv, mul_comm, ← one_div]
      congr 1
      have hcard_bi : (((Finset.univ : Finset (Fin k)).biUnion (inArc σ T hT)).card : ℝ) =
          ∑ j : Fin k, (inLen σ T hT j : ℝ) := by
        rw [Finset.card_biUnion (fun i _ j _ hij => inArc_disjoint σ T hT hij)]
        push_cast
        exact Finset.sum_congr rfl fun j _ => by rw [card_inArc]
      rw [← hcard_bi, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext x; simp
    have hcut_short : (1 / (V d l : ℝ)) * ∑ x : X d l,
        (if len d l σ x ≤ a_loc l ∧ ∃ j : Fin k, x ∈ inArc σ T hT j then (1 : ℝ) else 0) ≤
        (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) := by
      have hsub : ∑ x : X d l, (if len d l σ x ≤ a_loc l ∧ ∃ j : Fin k, x ∈ inArc σ T hT j then (1 : ℝ) else 0) ≤
          ∑ x : X d l, (if x ∈ cutNbhd σ T (a_loc l) then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun x _ => by
          by_cases h : len d l σ x ≤ a_loc l ∧ ∃ j : Fin k, x ∈ inArc σ T hT j
          · rcases h with ⟨hl, j, hj⟩
            have hnb := mem_cutNbhd_of_inArc_len_le σ T hT hj hl
            rw [ite_eq_left_iff.mpr fun hc => absurd hnb hc]
            split_ifs <;> norm_num
          · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
      have hcard_nb : ∑ x : X d l, (if x ∈ cutNbhd σ T (a_loc l) then (1 : ℝ) else 0) =
          ((cutNbhd σ T (a_loc l)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext x; simp
      have hc : ((cutNbhd σ T (a_loc l)).card : ℝ) ≤ (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) := by
        exact_mod_cast card_cutNbhd_le σ T (a_loc l)
      calc _ ≤ (1 / (V d l : ℝ)) * ((cutNbhd σ T (a_loc l)).card : ℝ) := by
            rw [← hcard_nb]; exact mul_le_mul_of_nonneg_left hsub (by positivity)
        _ ≤ _ := by rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hc hV_pos.le
    have hpt_x : ∀ x : X d l,
        (if a_loc l < len d l σ x ∧ ∀ j : Fin k, x ∉ inArc σ T hT j then (1 : ℝ) else 0) ≤
        (if a_loc l < len d l σ x then (1 : ℝ) else 0) -
        (if ∃ j : Fin k, x ∈ inArc σ T hT j then (1 : ℝ) else 0) +
        (if len d l σ x ≤ a_loc l ∧ ∃ j : Fin k, x ∈ inArc σ T hT j then (1 : ℝ) else 0) := fun x => by
      by_cases hl : a_loc l < len d l σ x
      · have hnl : ¬ len d l σ x ≤ a_loc l := by omega
        by_cases hc : ∃ j : Fin k, x ∈ inArc σ T hT j
        · have hnc : ¬ ∀ j : Fin k, x ∉ inArc σ T hT j := by rcases hc with ⟨j, hj⟩; intro h; exact h j hj
          simp [hl, hnl, hc, hnc]
        · have hall : ∀ j : Fin k, x ∉ inArc σ T hT j := fun j hj => hc ⟨j, hj⟩
          simp [hl, hnl, hall]
      · have hle : len d l σ x ≤ a_loc l := by omega
        by_cases hc : ∃ j : Fin k, x ∈ inArc σ T hT j <;> simp [hl, hle, hc]
    have hsum_x := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (Finset.univ : Finset (X d l))) fun x _ => hpt_x x)
      (by positivity : (0 : ℝ) ≤ 1 / (V d l : ℝ))
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub] at hsum_x
    unfold empLongC; rw [hcm]; linarith
  have hW01 : 0 ≤ W_same_cut σ T hT (W_C d l) ∧ W_same_cut σ T hT (W_C d l) ≤ 1 := by
    rw [W_same_cut_W_C_eq hd1]
    exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num),
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num) (by positivity)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel hE_pos.ne'])⟩
  have hS01 : 0 ≤ empSameC d l σ ∧ empSameC d l σ ≤ 1 :=
    ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num),
     (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num) (by positivity)).trans_eq
       (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel hE_pos.ne'])⟩
  have hsq : (W_same_cut σ T hT (W_C d l) - empSameC d l σ) ^ 2 ≤ |W_same_cut σ T hT (W_C d l) - empSameC d l σ| := by
    have hab : |W_same_cut σ T hT (W_C d l) - empSameC d l σ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← sq_abs]; nlinarith [abs_nonneg (W_same_cut σ T hT (W_C d l) - empSameC d l σ)]
  have hab_le : |W_same_cut σ T hT (W_C d l) - empSameC d l σ| ≤
      badEffC σ T hT +
      (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
        (if e.1 ∈ cutNbhd σ T (a_loc l) ∨ edgeEnd2 e ∈ cutNbhd σ T (a_loc l) then (1 : ℝ) else 0) +
      (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
        (if a_loc l < len d l σ e.1 ∧ ∀ j : Fin k, e.1 ∉ inArc σ T hT j then (1 : ℝ) else 0) := by
    rw [W_same_cut_W_C_eq hd1]
    unfold empSameC badEffC
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity),
      ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)) (by positivity)
    have hite_nn : ∀ (Q : Prop) [Decidable Q], (0 : ℝ) ≤ if Q then (1 : ℝ) else 0 := fun _ _ => by split_ifs <;> norm_num
    by_cases hS : ∃ j : Fin k, e.1 ∈ inArc σ T hT j ∧ edgeEnd2 e ∈ inArc σ T hT j
    · by_cases hL : isSameLoc d l (a_loc l) σ e
      · rw [ite_eq_left_iff.mpr fun h => absurd hS h, ite_eq_left_iff.mpr fun h => absurd hL h, sub_self, abs_zero]
        exact add_nonneg (add_nonneg (hite_nn _) (hite_nn _)) (hite_nn _)
      · rw [ite_eq_left_iff.mpr fun h => absurd hS h, ite_eq_right_iff.mpr fun h => absurd h hL, sub_zero, abs_one]
        rcases hS with ⟨j, hxj, hyj⟩
        by_cases hl1 : len d l σ e.1 ≤ a_loc l
        · have hnb1 : e.1 ∈ cutNbhd σ T (a_loc l) ∨ edgeEnd2 e ∈ cutNbhd σ T (a_loc l) :=
            Or.inl (mem_cutNbhd_of_inArc_len_le σ T hT hxj hl1)
          exact le_add_of_le_of_nonneg
            (le_add_of_nonneg_of_le (hite_nn _) (le_of_eq (ite_eq_left_iff.mpr fun h => absurd hnb1 h).symm))
            (hite_nn _)
        · by_cases hl2 : len d l σ (edgeEnd2 e) ≤ a_loc l
          · have hnb2 : e.1 ∈ cutNbhd σ T (a_loc l) ∨ edgeEnd2 e ∈ cutNbhd σ T (a_loc l) :=
              Or.inr (mem_cutNbhd_of_inArc_len_le σ T hT hyj hl2)
            exact le_add_of_le_of_nonneg
              (le_add_of_nonneg_of_le (hite_nn _) (le_of_eq (ite_eq_left_iff.mpr fun h => absurd hnb2 h).symm))
              (hite_nn _)
          · push Not at hl1 hl2
            have heff : isEffEdge d l (a_loc l) σ e := by
              refine ⟨hl1, hl2, fun m hm1 hma => ⟨fun h1 => hL ⟨hl1, hl2, Or.inl ⟨m, hm1, hma, h1⟩⟩,
                fun h2 => hL ⟨hl1, hl2, Or.inr ⟨m, hm1, hma, h2⟩⟩⟩⟩
            have hbad_e : isEffEdge d l (a_loc l) σ e ∧
                ((∀ j : Fin k, e.1 ∉ inArc σ T hT j) ∨ (∀ j : Fin k, edgeEnd2 e ∉ inArc σ T hT j) ∨
                 (∃ j : Fin k, e.1 ∈ inArc σ T hT j ∧ edgeEnd2 e ∈ inArc σ T hT j)) :=
              ⟨heff, Or.inr (Or.inr ⟨j, hxj, hyj⟩)⟩
            exact le_add_of_le_of_nonneg
              (le_add_of_le_of_nonneg (le_of_eq (ite_eq_left_iff.mpr fun h => absurd hbad_e h).symm) (hite_nn _))
              (hite_nn _)
    · by_cases hL : isSameLoc d l (a_loc l) σ e
      · rw [ite_eq_right_iff.mpr fun h => absurd h hS, ite_eq_left_iff.mpr fun h => absurd hL h, zero_sub, abs_neg, abs_one]
        rcases hL with ⟨hl1, _, hdir⟩
        by_cases hxcut : ∃ j : Fin k, e.1 ∈ inArc σ T hT j
        · rcases hxcut with ⟨j, hxj⟩
          have hy_not_j : edgeEnd2 e ∉ inArc σ T hT j := fun hyj => hS ⟨j, hxj, hyj⟩
          have hhit : e.1 ∈ cutNbhd σ T (a_loc l) ∨ edgeEnd2 e ∈ cutNbhd σ T (a_loc l) := by
            rcases hdir with ⟨m, hm1, hma, hs1⟩ | ⟨m, hm1, hma, hs2⟩
            · exact Or.inl (mem_cutNbhd_of_inArc_step_out σ T hT hxj hm1 hma hs1 hy_not_j)
            · rcases mem_biUnion_inArc_of_iter σ T hT hxj hs2 with ⟨j', hyj'⟩
              have hne : j' ≠ j := fun h => hy_not_j (h ▸ hyj')
              have hx_not_j' : e.1 ∉ inArc σ T hT j' := fun hxj' =>
                Finset.disjoint_left.mp (inArc_disjoint σ T hT hne) hxj' hxj
              exact Or.inr (mem_cutNbhd_of_inArc_step_out σ T hT hyj' hm1 hma hs2 hx_not_j')
          exact le_add_of_le_of_nonneg
            (le_add_of_nonneg_of_le (hite_nn _) (le_of_eq (ite_eq_left_iff.mpr fun h => absurd hhit h).symm))
            (hite_nn _)
        · push Not at hxcut
          have hlu_e : a_loc l < len d l σ e.1 ∧ ∀ j : Fin k, e.1 ∉ inArc σ T hT j := ⟨hl1, hxcut⟩
          exact le_add_of_nonneg_of_le (add_nonneg (hite_nn _) (hite_nn _))
            (le_of_eq (ite_eq_left_iff.mpr fun h => absurd hlu_e h).symm)
      · rw [ite_eq_right_iff.mpr fun h => absurd h hS, ite_eq_right_iff.mpr fun h => absurd h hL, sub_self, abs_zero]
        exact add_nonneg (add_nonneg (hite_nn _) (hite_nn _)) (hite_nn _)
  rw [WindowGoodEventQ31.avg_edge_fst hd1 (fun x => if a_loc l < len d l σ x ∧ ∀ j : Fin k, x ∉ inArc σ T hT j then (1 : ℝ) else 0)] at hab_le
  have hnb := edge_hit_cutNbhd_frac_le hd1 σ T (a_loc l)
  have htri : empLongC d l σ - cutMass σ T hT ≤
      |cutMass σ T hT - eta_L d l β| + |eta_L d l β - pLong d l (a_loc l) β| + |empLongC d l σ - pLong d l (a_loc l) β| := by
    have h1 := le_abs_self (eta_L d l β - cutMass σ T hT); rw [abs_sub_comm] at h1
    have h2 := le_abs_self (pLong d l (a_loc l) β - eta_L d l β); rw [abs_sub_comm] at h2
    have h3 := le_abs_self (empLongC d l σ - pLong d l (a_loc l) β)
    linarith
  have h3k : 2 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) +
      (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) =
      3 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) := by ring
  linarith

private lemma avg_empLong_L1_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo : ℝ}
    (hβ : 0 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo) :
    avg d l β (fun σ => |empLongC d l σ - pLong d l (a_loc l) β|) ≤
      (7 + 3 * (2 : ℝ) ^ d) / (2 * Real.sqrt (k_param d l : ℝ)) := by
  let k := k_param d l
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := hSpec.hk_ge16; omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hpt_amgm : ∀ σ : Equiv.Perm (X d l),
      |empLongC d l σ - pLong d l (a_loc l) β| ≤
        (Real.sqrt (k : ℝ) / 2) * (empLongC d l σ - pLong d l (a_loc l) β) ^ 2 +
        1 / (2 * Real.sqrt (k : ℝ)) := fun σ => by
    set u := empLongC d l σ - pLong d l (a_loc l) β
    have hsq := sq_nonneg (Real.sqrt (k : ℝ) * |u| - 1)
    have hsk2 : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    have hmul : 2 * Real.sqrt (k : ℝ) * |u| ≤ (k : ℝ) * u ^ 2 + 1 := by
      nlinarith [sq_abs u]
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (k : ℝ))
    have hlhs : 2 * Real.sqrt (k : ℝ) * |u| / (2 * Real.sqrt (k : ℝ)) = |u| := by field_simp [hsqrtk_pos.ne']
    have hrhs : ((k : ℝ) * u ^ 2 + 1) / (2 * Real.sqrt (k : ℝ)) =
        (Real.sqrt (k : ℝ) / 2) * u ^ 2 + 1 / (2 * Real.sqrt (k : ℝ)) := by
      field_simp [hsqrtk_pos.ne']; rw [Real.sq_sqrt hk_pos.le]; ring
    linarith
  have hmo := avg_mono d l β hβ _ _ hpt_amgm
  rw [avg_add, avg_mul_const, avg_const] at hmo
  have hvar : avg d l β (fun σ => (empLongC d l σ - pLong d l (a_loc l) β) ^ 2) ≤
      (6 + 3 * (2 : ℝ) ^ d) / (k : ℝ) := avg_empLong_sq_le hd hβ hSpec
  calc avg d l β _
      ≤ (Real.sqrt (k : ℝ) / 2) * ((6 + 3 * (2 : ℝ) ^ d) / (k : ℝ)) + 1 / (2 * Real.sqrt (k : ℝ)) := by
        nlinarith [hmo, hvar, hsqrtk_pos]
    _ = (7 + 3 * (2 : ℝ) ^ d) / (2 * Real.sqrt (k : ℝ)) := by
        field_simp [hsqrtk_pos.ne', hk_pos.ne']; rw [Real.sq_sqrt hk_pos.le]; ring

/-- Master `W_same_cut` `L²` error bound for `W_C`. -/
theorem avg_W_same_cut_C_sq_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo rho : ℝ}
    (hβ : 0 ≤ β) (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo) :
    let r := r_param d l
    let k := k_param d l
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l β (fun σ =>
          (W_same_cut σ (shiftedCut t z) (shiftedCut_injective t z) (W_C d l) - rho) ^ 2)) ≤
      3 * (C_p / Real.sqrt (k : ℝ) + 4 / (k : ℝ) + C_p / Real.sqrt (k : ℝ) +
        |eta_L d l β - pLong d l (a_loc l) β| +
        (7 + 3 * (2 : ℝ) ^ d) / (2 * Real.sqrt (k : ℝ))) +
      3 * ((6 + 3 * (2 : ℝ) ^ d) / (k : ℝ)) +
      3 * (rho_L d l (by omega) β - rho) ^ 2 := by
  intro r k
  have hd1 : 1 ≤ d := by omega
  let c0 : ℝ :=
    3 * (3 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ)) +
    3 * |eta_L d l β - pLong d l (a_loc l) β| +
    3 * avg d l β (fun σ => |empLongC d l σ - pLong d l (a_loc l) β|) +
    3 * avg d l β (fun σ => (empSameC d l σ - rho_L d l hd1 β) ^ 2) +
    3 * (rho_L d l hd1 β - rho) ^ 2
  have havg_zt : ∀ (z : X d l) (t : BoxInj d l r k),
      avg d l β (fun σ => (W_same_cut σ (shiftedCut t z) (shiftedCut_injective t z) (W_C d l) - rho) ^ 2) ≤
        3 * avg d l β (fun σ => badEffC σ (shiftedCut t z) (shiftedCut_injective t z)) +
        3 * avg d l β (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - eta_L d l β|) + c0 := fun z t => by
    have hpt : ∀ σ, (W_same_cut σ (shiftedCut t z) (shiftedCut_injective t z) (W_C d l) - rho) ^ 2 ≤
        3 * badEffC σ (shiftedCut t z) (shiftedCut_injective t z) +
        3 * |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - eta_L d l β| +
        (3 * (3 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ)) +
         3 * |eta_L d l β - pLong d l (a_loc l) β| +
         3 * |empLongC d l σ - pLong d l (a_loc l) β| +
         3 * (empSameC d l σ - rho_L d l hd1 β) ^ 2 +
         3 * (rho_L d l hd1 β - rho) ^ 2) := fun σ => by
      have h1 := W_same_cut_C_sub_empSame_sq_le hd1 β σ (shiftedCut t z) (shiftedCut_injective t z)
      have h2 := sq_sub_three_le (W_same_cut σ (shiftedCut t z) (shiftedCut_injective t z) (W_C d l))
        (empSameC d l σ) (rho_L d l hd1 β) rho
      have h3 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
      have hre : 3 * (badEffC σ (shiftedCut t z) (shiftedCut_injective t z) +
          3 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) +
          |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - eta_L d l β| +
          |eta_L d l β - pLong d l (a_loc l) β| +
          |empLongC d l σ - pLong d l (a_loc l) β|) +
          3 * (empSameC d l σ - rho_L d l hd1 β) ^ 2 + 3 * (rho_L d l hd1 β - rho) ^ 2 =
        3 * badEffC σ (shiftedCut t z) (shiftedCut_injective t z) +
        3 * |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - eta_L d l β| +
        (3 * (3 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ)) +
         3 * |eta_L d l β - pLong d l (a_loc l) β| +
         3 * |empLongC d l σ - pLong d l (a_loc l) β| +
         3 * (empSameC d l σ - rho_L d l hd1 β) ^ 2 +
         3 * (rho_L d l hd1 β - rho) ^ 2) := by ring
      rw [← hre]
      exact h2.trans (add_le_add (add_le_add h3 le_rfl) le_rfl)
    have hmo := avg_mono d l β hβ _ _ hpt
    simp only [avg_add, avg_mul_const, avg_const] at hmo
    exact hmo
  have hle_all := zt_avg_add_const_le hSpec.hr_le hSpec.hkr
    (fun z t => avg d l β (fun σ => (W_same_cut σ (shiftedCut t z) (shiftedCut_injective t z) (W_C d l) - rho) ^ 2))
    (fun z t => avg d l β (fun σ => badEffC σ (shiftedCut t z) (shiftedCut_injective t z)))
    (fun z t => avg d l β (fun σ => |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - eta_L d l β|))
    c0 havg_zt
  have hcut3 : 3 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ) ≤ 4 / (k : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    calc 3 * (k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ)
        = 3 * ((k : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) / (V d l : ℝ)) := by ring
      _ ≤ 3 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hSpec.hcut_ovl (by norm_num)
      _ ≤ 4 / (k : ℝ) := by linarith [show 4 / (k : ℝ) = 4 * (1 / (k : ℝ)) by ring]
  have hempLong_L1 := avg_empLong_L1_le hd hβ hSpec
  have hsame_var : avg d l β (fun σ => (empSameC d l σ - rho_L d l hd1 β) ^ 2) ≤
      (6 + 3 * (2 : ℝ) ^ d) / (k : ℝ) := avg_empSame_sq_le hd hβ hSpec
  have hbad_eb := badEffC_avg_le hd hSpec
  have hmass_eb := hSpec.hmass
  have hc0_le : c0 ≤
      3 * (4 / (k : ℝ)) + 3 * |eta_L d l β - pLong d l (a_loc l) β| +
      3 * ((7 + 3 * (2 : ℝ) ^ d) / (2 * Real.sqrt (k : ℝ))) +
      3 * ((6 + 3 * (2 : ℝ) ^ d) / (k : ℝ)) +
      3 * (rho_L d l hd1 β - rho) ^ 2 := by
    dsimp only [c0]
    exact add_le_add
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hcut3 (by norm_num : (0 : ℝ) ≤ 3)) le_rfl)
        (mul_le_mul_of_nonneg_left hempLong_L1 (by norm_num : (0 : ℝ) ≤ 3)))
        (mul_le_mul_of_nonneg_left hsame_var (by norm_num : (0 : ℝ) ≤ 3))) le_rfl
  refine hle_all.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hbad_eb (by norm_num : (0 : ℝ) ≤ 3)
  have h2 := mul_le_mul_of_nonneg_left hmass_eb (by norm_num : (0 : ℝ) ≤ 3)
  have htot := add_le_add (add_le_add h1 h2) hc0_le
  have hring : 3 * (C_p / Real.sqrt (k : ℝ)) + 3 * (C_p / Real.sqrt (k : ℝ)) +
      (3 * (4 / (k : ℝ)) + 3 * |eta_L d l β - pLong d l (a_loc l) β| +
       3 * ((7 + 3 * (2 : ℝ) ^ d) / (2 * Real.sqrt (k : ℝ))) +
       3 * ((6 + 3 * (2 : ℝ) ^ d) / (k : ℝ)) + 3 * (rho_L d l hd1 β - rho) ^ 2) =
      3 * (C_p / Real.sqrt (k : ℝ) + 4 / (k : ℝ) + C_p / Real.sqrt (k : ℝ) +
        |eta_L d l β - pLong d l (a_loc l) β| +
        (7 + 3 * (2 : ℝ) ^ d) / (2 * Real.sqrt (k : ℝ))) +
      3 * ((6 + 3 * (2 : ℝ) ^ d) / (k : ℝ)) +
      3 * (rho_L d l hd1 β - rho) ^ 2 := by ring
  exact htot.trans_eq hring

end

end Conjectures.EdgePublic.TothBridgeContactMeasures.ContactWeightsC
