import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs

/-
Asymptotic PD(2) split-merge operators (K_split, K_merge, K_plus, K_minus, K_eff, r_eff),
d1-Lipschitz bounds, path observables, piecewise-linear OrderIso time perturbation,
exact Volterra-Fubini de-uniformization connecting ideal to pieceEff,
and countable McShane extension invoking Conjectures.EdgePublic.FerroCoolingRankedLaw.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology MeasureTheory
open scoped Classical ENNReal

/-! ### Asymptotic operators K_split, K_merge, K_plus, K_minus, K_eff, r_eff on Y -/

def K_split (h : Y → ℝ) (x : Y) : ℝ :=
  ∑' i : ℕ, x i ^ 2 * ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut x i t))

def K_merge (h : Y → ℝ) (x : Y) : ℝ :=
  ∑' i : ℕ, ∑' j : ℕ,
    if i = j then 0 else x i * x j * h (RefreshPath.rank (RefreshPath.join x i j))

def K_plus (α : ℝ) (h : Y → ℝ) (x : Y) : ℝ :=
  (2 : ℝ) ^ α * K_split h x + (2 : ℝ) ^ (-α) * K_merge h x

def K_minus (α : ℝ) (h : Y → ℝ) (x : Y) : ℝ :=
  (2 : ℝ) ^ (1 - α) * K_split h x + (2 : ℝ) ^ (α - 1) * K_merge h x

def K_eff (α : ℝ) (h : Y → ℝ) (x : Y) : ℝ :=
  K_plus α h x + K_minus α h x

def r_eff (α : ℝ) (x : Y) : ℝ :=
  (aRate α / 2) * (1 + ∑' i : ℕ, x i ^ 2)

def pd2Payoff (h : Y → ℝ) (x : Y) (i j : ℕ) : ℝ :=
  if i = j then RefreshPath.payoff h x i i else (RefreshPath.payoff h x i j + h x) / 2

lemma aRate_pos (α : ℝ) : 0 < aRate α := by
  unfold aRate
  positivity

lemma aRate_eq_split_sum (α : ℝ) : aRate α = (2 : ℝ) ^ α + (2 : ℝ) ^ (1 - α) := by
  unfold aRate
  have h1 : (2 : ℝ) * (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (1 - α) := by
    rw [show (1 : ℝ) - α = 1 + (-α) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one]
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (α - 1) = (2 : ℝ) ^ α := by
    have h := Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (α - 1)
    rw [Real.rpow_one, show (1 : ℝ) + (α - 1) = α by ring] at h
    exact h.symm
  linarith

lemma aRate_half_eq_merge_sum (α : ℝ) : aRate α / 2 = (2 : ℝ) ^ (-α) + (2 : ℝ) ^ (α - 1) := by
  unfold aRate; ring

lemma state_le_one {x : Y} (hx : RefreshPath.State x) (i : ℕ) : x i ≤ 1 := by
  simpa using RefreshPath.sum_bound hx.2.1 hx.2.2 {i}

lemma state_le_inv_succ {x : Y} (hx : RefreshPath.State x) (i : ℕ) :
    0 ≤ x i ∧ x i ≤ 1 / ((i : ℝ) + 1) := by
  refine ⟨hx.2.1 i, ?_⟩
  have h := (Finset.card_nsmul_le_sum (Finset.range (i + 1)) x (x i)
    (fun j hj => hx.1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).trans
    (RefreshPath.sum_bound hx.2.1 hx.2.2 _)
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_comm] at h
  exact (le_div_iff₀ (by positivity)).mpr h

lemma state_sq_summable {x : Y} (hx : RefreshPath.State x) :
    Summable (fun i : ℕ => x i ^ 2) ∧ ∑' i : ℕ, x i ^ 2 ≤ 1 := by
  have hle : ∀ i : ℕ, ‖x i ^ 2‖ ≤ x i := fun i => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_of_le_one_right (hx.2.1 i) (state_le_one hx i)
  have hs := Summable.of_norm_bounded hx.2.2.summable hle
  refine ⟨hs, ?_⟩
  exact (hs.tsum_le_tsum (fun i => by simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (x i))] using hle i)
    hx.2.2.summable).trans_eq hx.2.2.tsum_eq

lemma state_sq_nonneg {x : Y} : 0 ≤ ∑' i : ℕ, x i ^ 2 :=
  tsum_nonneg fun _ => sq_nonneg _

lemma r_eff_bounds (α : ℝ) {x : Y} (hx : RefreshPath.State x) :
    0 < r_eff α x ∧ r_eff α x ≤ aRate α := by
  unfold r_eff
  have ha := aRate_pos α
  have hsq_nn : 0 ≤ ∑' i : ℕ, x i ^ 2 := state_sq_nonneg
  have hsq_le : ∑' i : ℕ, x i ^ 2 ≤ 1 := (state_sq_summable hx).2
  constructor <;> nlinarith

lemma r_eff_lip_d1 (α : ℝ) {x y : Y} (hx : RefreshPath.State x) (hy : RefreshPath.State y) :
    |r_eff α x - r_eff α y| ≤ aRate α * TothMixing.d1 x y := by
  unfold r_eff
  rw [← mul_sub, show (1 + ∑' i, x i ^ 2) - (1 + ∑' i, y i ^ 2) =
    (∑' i, x i ^ 2) - (∑' i, y i ^ 2) by ring, abs_mul, abs_of_pos (half_pos (aRate_pos α))]
  have hxs := (state_sq_summable hx).1
  have hys := (state_sq_summable hy).1
  have hd := (hx.2.2.summable.sub hy.2.2.summable).abs
  rw [← hxs.tsum_sub hys, ← Real.norm_eq_abs]
  have hle : ‖∑' i, (x i ^ 2 - y i ^ 2)‖ ≤ 2 * TothMixing.d1 x y := by
    refine (norm_tsum_le_tsum_norm (hxs.sub hys).norm).trans ?_
    have hmaj : Summable (fun i => 2 * |x i - y i|) := hd.mul_left 2
    refine ((hxs.sub hys).norm.tsum_le_tsum (fun i => ?_) hmaj).trans_eq ?_
    · rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hx.2.1 i) (hy.2.1 i))]
      exact mul_le_mul_of_nonneg_right (by linarith [state_le_one hx i, state_le_one hy i]) (abs_nonneg _)
    · rw [tsum_mul_left]; rfl
  have := mul_le_mul_of_nonneg_left hle (half_pos (aRate_pos α)).le
  linarith

lemma K_split_term_bound {h : Y → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C) {x : Y} (hx : RefreshPath.State x) (i : ℕ) :
    |∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut x i t))| ≤ C := by
  rw [← Real.norm_eq_abs]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C) fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]
      exact hh _ (RefreshPath.rank_state (RefreshPath.cut_nn hx.2.1 i ⟨ht.1.le, ht.2⟩)
        (RefreshPath.cut_sum hx.2.2 i t))

lemma K_split_summable {h : Y → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C) {x : Y} (hx : RefreshPath.State x) :
    Summable (fun i : ℕ => x i ^ 2 * ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut x i t))) ∧
    |K_split h x| ≤ (∑' i : ℕ, x i ^ 2) * C := by
  have hb : ∀ i : ℕ,
      ‖x i ^ 2 * ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut x i t))‖ ≤ x i ^ 2 * C := by
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (K_split_term_bound hC hh hx i) (sq_nonneg _)
  have hsum := (state_sq_summable hx).1.mul_right C
  have hv := Summable.of_norm_bounded hsum hb
  refine ⟨hv, ?_⟩
  rw [K_split, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hv.norm).trans
    ((hv.norm.tsum_le_tsum hb hsum).trans_eq (tsum_mul_right))

lemma K_merge_inner_summable {h : Y → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C) {x : Y} (hx : RefreshPath.State x) (i : ℕ) :
    Summable (fun j : ℕ => if i = j then 0 else x i * x j * h (RefreshPath.rank (RefreshPath.join x i j))) ∧
    |∑' j : ℕ, if i = j then 0 else x i * x j * h (RefreshPath.rank (RefreshPath.join x i j))| ≤
      x i * (1 - x i) * C := by
  let g (j : ℕ) : ℝ := if i = j then 0 else x i * x j * C
  have hg_sum : HasSum g (x i * (1 - x i) * C) := by
    have h1 := ((hx.2.2.mul_left (x i)).mul_right C).update i 0
    have heq : Function.update (fun j => x i * x j * C) i 0 = g := by
      funext j; by_cases hij : j = i
      · subst hij; simp [g]
      · simp [g, hij, Ne.symm hij]
    rw [heq] at h1
    convert h1 using 1; ring
  have hb : ∀ j : ℕ,
      ‖if i = j then 0 else x i * x j * h (RefreshPath.rank (RefreshPath.join x i j))‖ ≤ g j := by
    intro j
    dsimp only [g]
    split_ifs with hij
    · simp
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hx.2.1 i), abs_of_nonneg (hx.2.1 j)]
      exact mul_le_mul_of_nonneg_left
        (hh _ (RefreshPath.rank_state (RefreshPath.join_nn hx.2.1 i j) (RefreshPath.join_sum hx.2.2 hij)))
        (mul_nonneg (hx.2.1 i) (hx.2.1 j))
  have hv := Summable.of_norm_bounded hg_sum.summable hb
  refine ⟨hv, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hv.norm).trans
    ((hv.norm.tsum_le_tsum hb hg_sum.summable).trans_eq hg_sum.tsum_eq)

lemma K_merge_summable {h : Y → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C) {x : Y} (hx : RefreshPath.State x) :
    Summable (fun i : ℕ => ∑' j : ℕ,
      if i = j then 0 else x i * x j * h (RefreshPath.rank (RefreshPath.join x i j))) ∧
    |K_merge h x| ≤ (1 - ∑' i : ℕ, x i ^ 2) * C := by
  have hmaj : HasSum (fun i : ℕ => x i * (1 - x i) * C) ((1 - ∑' i : ℕ, x i ^ 2) * C) := by
    have h1 := (hx.2.2.sub (state_sq_summable hx).1.hasSum).mul_right C
    refine h1.congr_fun fun i => by ring
  have hb : ∀ i : ℕ,
      ‖∑' j : ℕ, if i = j then 0 else x i * x j * h (RefreshPath.rank (RefreshPath.join x i j))‖ ≤
        x i * (1 - x i) * C := fun i => by
    rw [Real.norm_eq_abs]; exact (K_merge_inner_summable hC hh hx i).2
  have hv := Summable.of_norm_bounded hmaj.summable hb
  refine ⟨hv, ?_⟩
  rw [K_merge, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hv.norm).trans
    ((hv.norm.tsum_le_tsum hb hmaj.summable).trans_eq hmaj.tsum_eq)

lemma K_eff_eq (α : ℝ) (h : Y → ℝ) (x : Y) :
    K_eff α h x = aRate α * K_split h x + (aRate α / 2) * K_merge h x := by
  unfold K_eff K_plus K_minus
  rw [aRate_half_eq_merge_sum, aRate_eq_split_sum]
  ring

lemma K_split_one {x : Y} : K_split (fun _ => 1) x = ∑' i : ℕ, x i ^ 2 := by
  unfold K_split
  refine tsum_congr fun i => by simp

lemma K_merge_one {x : Y} (hx : RefreshPath.State x) :
    K_merge (fun _ => 1) x = 1 - ∑' i : ℕ, x i ^ 2 := by
  unfold K_merge
  have hinner (i : ℕ) :
      (∑' j : ℕ, if i = j then (0 : ℝ) else x i * x j * 1) = x i - x i ^ 2 := by
    have h := (hx.2.2.mul_left (x i)).update i 0
    have heq : Function.update (fun j => x i * x j) i 0 =
        fun j => if i = j then (0 : ℝ) else x i * x j * 1 := by
      funext j; by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [heq] at h
    rw [h.tsum_eq]; ring
  simp_rw [hinner]
  rw [hx.2.2.summable.tsum_sub (state_sq_summable hx).1, hx.2.2.tsum_eq]

lemma K_eff_one (α : ℝ) {x : Y} (hx : RefreshPath.State x) :
    K_eff α (fun _ => 1) x = r_eff α x := by
  rw [K_eff_eq, K_split_one, K_merge_one hx, r_eff]
  ring

lemma K_eff_bound (α : ℝ) {h : Y → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C) {x : Y} (hx : RefreshPath.State x) :
    |K_eff α h x| ≤ r_eff α x * C := by
  rw [K_eff_eq]
  have ha := (aRate_pos α).le
  have h1 := (K_split_summable hC hh hx).2
  have h2 := (K_merge_summable hC hh hx).2
  calc |aRate α * K_split h x + aRate α / 2 * K_merge h x|
      ≤ |aRate α * K_split h x| + |aRate α / 2 * K_merge h x| := abs_add_le _ _
    _ = aRate α * |K_split h x| + (aRate α / 2) * |K_merge h x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (half_pos (aRate_pos α)).le]
    _ ≤ aRate α * ((∑' i, x i ^ 2) * C) + (aRate α / 2) * ((1 - ∑' i, x i ^ 2) * C) := by
        exact add_le_add (mul_le_mul_of_nonneg_left h1 ha)
          (mul_le_mul_of_nonneg_left h2 (half_pos (aRate_pos α)).le)
    _ = r_eff α x * C := by unfold r_eff; ring

lemma K_eff_bound_aRate (α : ℝ) {h : Y → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C) {x : Y} (hx : RefreshPath.State x) :
    |K_eff α h x| ≤ aRate α * C :=
  (K_eff_bound α hC hh hx).trans (mul_le_mul_of_nonneg_right (r_eff_bounds α hx).2 hC)

lemma cut_int_of_lip {h : Y → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hhL : ∀ z w, RefreshPath.State z → RefreshPath.State w → |h z - h w| ≤ L * TothMixing.d1 z w)
    {x : Y} (hx : RefreshPath.State x) (i : ℕ) :
    IntervalIntegrable (fun t => h (RefreshPath.rank (RefreshPath.cut x i t))) volume 0 1 := by
  have hc : ContinuousOn (fun t => h (RefreshPath.rank (RefreshPath.cut x i t))) (Set.Icc 0 1) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let M : ℝ := L * (2 * x i) + 1
    have hM : 0 < M := by have := hx.2.1 i; positivity
    refine ⟨ε / M, div_pos hε hM, fun s hs hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hst_s := RefreshPath.rank_state (RefreshPath.cut_nn hx.2.1 i hs) (RefreshPath.cut_sum hx.2.2 i s)
    have hst_t := RefreshPath.rank_state (RefreshPath.cut_nn hx.2.1 i ht) (RefreshPath.cut_sum hx.2.2 i t)
    have hd1 : TothMixing.d1 (RefreshPath.rank (RefreshPath.cut x i s))
        (RefreshPath.rank (RefreshPath.cut x i t)) ≤ 2 * x i * |s - t| := by
      refine (TothMixing.rank_l1_contr (RefreshPath.cut_nn hx.2.1 i hs)
        (RefreshPath.cut_nn hx.2.1 i ht) (RefreshPath.cut_sum hx.2.2 i s).summable
        (RefreshPath.cut_sum hx.2.2 i t).summable).trans ?_
      have := TothMixing.d1_cut_diff_t hx.2.1 i s t
      linarith
    calc |h (RefreshPath.rank (RefreshPath.cut x i s)) - h (RefreshPath.rank (RefreshPath.cut x i t))|
        ≤ L * (2 * x i * |s - t|) := (hhL _ _ hst_s hst_t).trans (mul_le_mul_of_nonneg_left hd1 hL)
      _ ≤ M * |s - t| := by
          have : L * (2 * x i) ≤ M := by dsimp only [M]; linarith
          nlinarith [abs_nonneg (s - t)]
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  exact hc.intervalIntegrable_of_Icc zero_le_one

lemma K_eff_sub (α : ℝ) {h₁ h₂ : Y → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hh₁ : ∀ z, RefreshPath.State z → |h₁ z| ≤ C₁)
    (hh₂ : ∀ z, RefreshPath.State z → |h₂ z| ≤ C₂) {x : Y} (hx : RefreshPath.State x)
    (hi : ∀ i, IntervalIntegrable (fun t => h₁ (RefreshPath.rank (RefreshPath.cut x i t))) volume 0 1 ∧
      IntervalIntegrable (fun t => h₂ (RefreshPath.rank (RefreshPath.cut x i t))) volume 0 1) :
    K_eff α (fun z => h₁ z - h₂ z) x = K_eff α h₁ x - K_eff α h₂ x := by
  have hsp : K_split (fun z => h₁ z - h₂ z) x = K_split h₁ x - K_split h₂ x := by
    unfold K_split
    have h1 := (K_split_summable hC₁ hh₁ hx).1
    have h2 := (K_split_summable hC₂ hh₂ hx).1
    rw [← h1.tsum_sub h2]
    refine tsum_congr fun i => ?_
    rw [intervalIntegral.integral_sub (hi i).1 (hi i).2, mul_sub]
  have hmg : K_merge (fun z => h₁ z - h₂ z) x = K_merge h₁ x - K_merge h₂ x := by
    unfold K_merge
    have h1 := (K_merge_summable hC₁ hh₁ hx).1
    have h2 := (K_merge_summable hC₂ hh₂ hx).1
    rw [← h1.tsum_sub h2]
    refine tsum_congr fun i => ?_
    rw [← (K_merge_inner_summable hC₁ hh₁ hx i).1.tsum_sub (K_merge_inner_summable hC₂ hh₂ hx i).1]
    refine tsum_congr fun j => ?_
    split_ifs <;> ring
  rw [K_eff_eq, K_eff_eq, K_eff_eq, hsp, hmg]
  ring

lemma K_eff_congr_state (α : ℝ) {h₁ h₂ : Y → ℝ} {x : Y} (hx : RefreshPath.State x)
    (heq : ∀ z, RefreshPath.State z → h₁ z = h₂ z) :
    K_eff α h₁ x = K_eff α h₂ x := by
  have hsp : K_split h₁ x = K_split h₂ x := by
    unfold K_split
    refine tsum_congr fun i => congrArg (x i ^ 2 * ·) ?_
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact heq _ (RefreshPath.rank_state (RefreshPath.cut_nn hx.2.1 i ht) (RefreshPath.cut_sum hx.2.2 i t))
  have hmg : K_merge h₁ x = K_merge h₂ x := by
    unfold K_merge
    refine tsum_congr fun i => tsum_congr fun j => ?_
    split_ifs with hij
    · rfl
    · rw [heq _ (RefreshPath.rank_state (RefreshPath.join_nn hx.2.1 i j) (RefreshPath.join_sum hx.2.2 hij))]
  rw [K_eff_eq, K_eff_eq, hsp, hmg]

lemma aRate_mul_kernel (α : ℝ) {h : Y → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C) {x : Y} (hx : RefreshPath.State x) :
    aRate α * kernel h x = K_eff α h x + (aRate α - r_eff α x) * h x := by
  have hsplit_inner : ∀ i : ℕ,
      (∑' j : ℕ, x i * x j * (if i = j then
          (∫ t in (0 : ℝ)..1, h (sort (RefreshPath.cut x i t))) - h x
        else (h (sort (RefreshPath.join x i j)) - h x) / 2)) =
      (x i ^ 2 * ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut x i t))) +
      (1 / 2) * (∑' j : ℕ, if i = j then 0 else x i * x j * h (RefreshPath.rank (RefreshPath.join x i j))) -
      ((1 / 2) * (x i + x i ^ 2)) * h x := by
    intro i
    have hsort : sort = RefreshPath.rank := rfl
    have hc1 : |h x| ≤ C := hh x hx
    let term1 (j : ℕ) : ℝ :=
      if i = j then x i ^ 2 * ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut x i t)) else 0
    let term2 (j : ℕ) : ℝ :=
      (1 / 2) * (if i = j then 0 else x i * x j * h (RefreshPath.rank (RefreshPath.join x i j)))
    let term3 (j : ℕ) : ℝ :=
      (if i = j then x i ^ 2 else (1 / 2) * (x i * x j)) * h x
    have hs1 : HasSum term1 (x i ^ 2 * ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut x i t))) := by
      have h' := hasSum_ite_eq i (x i ^ 2 * ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut x i t)))
      exact h'.congr_fun fun j => by dsimp only [term1]; by_cases h : i = j <;> simp [h, eq_comm]
    have hs2 : Summable term2 := (K_merge_inner_summable hC hh hx i).1.mul_left (1 / 2)
    have hs3 : HasSum term3 (((1 / 2) * (x i + x i ^ 2)) * h x) := by
      have hA : HasSum (fun j : ℕ => (1 / 2) * (x i * x j) * h x) ((1 / 2) * x i * h x) := by
        have := ((hx.2.2.mul_left (x i)).mul_left (1 / 2)).mul_right (h x)
        convert this using 1; ring
      have hB : HasSum (fun j : ℕ => if j = i then (1 / 2) * x i ^ 2 * h x else 0) ((1 / 2) * x i ^ 2 * h x) :=
        hasSum_ite_eq i _
      have hAB := hA.add hB
      have hval : (1 / 2) * x i * h x + (1 / 2) * x i ^ 2 * h x = (1 / 2) * (x i + x i ^ 2) * h x := by ring
      rw [hval] at hAB
      refine hAB.congr_fun fun j => ?_
      dsimp only [term3]
      by_cases hij : j = i
      · subst hij; simp; ring
      · simp [hij, Ne.symm hij]
    have hfun : (fun j : ℕ => x i * x j * (if i = j then
          (∫ t in (0 : ℝ)..1, h (sort (RefreshPath.cut x i t))) - h x
        else (h (sort (RefreshPath.join x i j)) - h x) / 2)) =
        fun j => (term1 j + term2 j) - term3 j := by
      funext j
      dsimp only [term1, term2, term3]
      rw [hsort]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    rw [hfun, (hs1.summable.add hs2).tsum_sub hs3.summable, hs1.summable.tsum_add hs2,
      hs1.tsum_eq, hs3.tsum_eq]
    dsimp only [term2]
    rw [tsum_mul_left]
  have houter :
      (∑' i : ℕ, ∑' j : ℕ, x i * x j * (if i = j then
          (∫ t in (0 : ℝ)..1, h (sort (RefreshPath.cut x i t))) - h x
        else (h (sort (RefreshPath.join x i j)) - h x) / 2)) =
      K_split h x + (1 / 2) * K_merge h x - ((1 / 2) * (1 + ∑' i, x i ^ 2)) * h x := by
    simp_rw [hsplit_inner]
    have hs1 := (K_split_summable hC hh hx).1
    have hs2 := (K_merge_summable hC hh hx).1.mul_left (1 / 2)
    have hs3 : HasSum (fun i : ℕ => ((1 / 2) * (x i + x i ^ 2)) * h x)
        (((1 / 2) * (1 + ∑' i, x i ^ 2)) * h x) := by
      have := ((hx.2.2.add (state_sq_summable hx).1.hasSum).mul_left (1 / 2)).mul_right (h x)
      exact this
    rw [(hs1.add hs2).tsum_sub hs3.summable, hs1.tsum_add hs2, tsum_mul_left, hs3.tsum_eq]
    rfl
  unfold kernel
  change aRate α * (h x + ∑' i : ℕ, ∑' j : ℕ, x i * x j * (if i = j then
      (∫ t in (0 : ℝ)..1, h (sort (RefreshPath.cut x i t))) - h x
    else (h (sort (RefreshPath.join x i j)) - h x) / 2)) = _
  rw [houter, K_eff_eq, r_eff]
  ring

lemma pd2Kernel_bound {h : Y → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C) {x : Y} (hx : RefreshPath.State x) :
    |kernel h x| ≤ C := by
  have h1 := aRate_mul_kernel 1 hC hh hx
  have ha := aRate_pos 1
  have hr := r_eff_bounds 1 hx
  have hbd : |aRate 1 * kernel h x| ≤ aRate 1 * C := by
    rw [h1]
    calc |K_eff 1 h x + (aRate 1 - r_eff 1 x) * h x|
        ≤ |K_eff 1 h x| + |(aRate 1 - r_eff 1 x) * h x| := abs_add_le _ _
      _ ≤ r_eff 1 x * C + (aRate 1 - r_eff 1 x) * C := by
          refine add_le_add (K_eff_bound 1 hC hh hx) ?_
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.2)]
          exact mul_le_mul_of_nonneg_left (hh x hx) (sub_nonneg.mpr hr.2)
      _ = aRate 1 * C := by ring
  rw [abs_mul, abs_of_pos ha] at hbd
  exact le_of_mul_le_mul_left hbd ha

lemma pd2Kernel_one {x : Y} (hx : RefreshPath.State x) :
    kernel (fun _ => 1) x = 1 := by
  have h1 := aRate_mul_kernel 1 (h := fun _ => (1 : ℝ)) zero_le_one (fun _ _ => by norm_num) hx
  rw [K_eff_one 1 hx, mul_one, add_sub_cancel] at h1
  exact mul_left_cancel₀ (aRate_pos 1).ne' (by rw [h1, mul_one])

lemma pd2Kernel_congr_state {h₁ h₂ : Y → ℝ}
    (heq : ∀ z, RefreshPath.State z → h₁ z = h₂ z)
    {x : Y} (hx : RefreshPath.State x) :
    kernel h₁ x = kernel h₂ x := by
  unfold kernel
  rw [heq x hx]
  congr 1
  refine tsum_congr fun i => tsum_congr fun j => ?_
  congr 1
  split_ifs with hij
  · congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact heq _ (RefreshPath.rank_state (RefreshPath.cut_nn hx.2.1 i ht) (RefreshPath.cut_sum hx.2.2 i t))
  · congr 1; congr 1
    exact heq _ (RefreshPath.rank_state (RefreshPath.join_nn hx.2.1 i j) (RefreshPath.join_sum hx.2.2 hij))

lemma K_split_lip_d1 {h : Y → ℝ} {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C)
    (hhL : ∀ z w, RefreshPath.State z → RefreshPath.State w → |h z - h w| ≤ L * TothMixing.d1 z w)
    {x y : Y} (hx : RefreshPath.State x) (hy : RefreshPath.State y) :
    |K_split h x - K_split h y| ≤ (L + 2 * C) * TothMixing.d1 x y := by
  have hxs := (K_split_summable hC hh hx).1
  have hys := (K_split_summable hC hh hy).1
  have hd := (hx.2.2.summable.sub hy.2.2.summable).abs
  rw [K_split, K_split, ← hxs.tsum_sub hys, ← Real.norm_eq_abs]
  have hmaj : Summable (fun i : ℕ => x i ^ 2 * (L * TothMixing.d1 x y) + 2 * C * |x i - y i|) :=
    ((state_sq_summable hx).1.mul_right _).add (hd.mul_left _)
  refine (norm_tsum_le_tsum_norm (hxs.sub hys).norm).trans ?_
  refine ((hxs.sub hys).norm.tsum_le_tsum (fun i => ?_) hmaj).trans ?_
  · rw [Real.norm_eq_abs]
    let Ix := ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut x i t))
    let Iy := ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut y i t))
    change |x i ^ 2 * Ix - y i ^ 2 * Iy| ≤ _
    rw [show x i ^ 2 * Ix - y i ^ 2 * Iy = x i ^ 2 * (Ix - Iy) + (x i ^ 2 - y i ^ 2) * Iy by ring]
    have hdiff : |Ix - Iy| ≤ L * TothMixing.d1 x y := by
      simpa [RefreshPath.payoff] using TothMixing.payoff_lip_state hL hhL hx hy i i
    have h1 : |x i ^ 2 * (Ix - Iy)| ≤ x i ^ 2 * (L * TothMixing.d1 x y) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hdiff (sq_nonneg _)
    have h2 : |(x i ^ 2 - y i ^ 2) * Iy| ≤ 2 * C * |x i - y i| := by
      rw [abs_mul, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hx.2.1 i) (hy.2.1 i))]
      have hsum2 : x i + y i ≤ 2 := by linarith [state_le_one hx i, state_le_one hy i]
      have hIy : |Iy| ≤ C := K_split_term_bound hC hh hy i
      calc (x i + y i) * |x i - y i| * |Iy|
          ≤ 2 * |x i - y i| * C :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsum2 (abs_nonneg _)) hIy (abs_nonneg _) (by positivity)
        _ = 2 * C * |x i - y i| := by ring
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · rw [Summable.tsum_add ((state_sq_summable hx).1.mul_right _) (hd.mul_left _),
      tsum_mul_right, tsum_mul_left]
    change (∑' i, x i ^ 2) * (L * TothMixing.d1 x y) + 2 * C * TothMixing.d1 x y ≤ _
    have hle1 : (∑' i, x i ^ 2) * (L * TothMixing.d1 x y) ≤ 1 * (L * TothMixing.d1 x y) :=
      mul_le_mul_of_nonneg_right (state_sq_summable hx).2
        (mul_nonneg hL (tsum_nonneg fun _ => abs_nonneg _))
    linarith

lemma K_merge_lip_d1 {h : Y → ℝ} {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C)
    (hhL : ∀ z w, RefreshPath.State z → RefreshPath.State w → |h z - h w| ≤ L * TothMixing.d1 z w)
    {x y : Y} (hx : RefreshPath.State x) (hy : RefreshPath.State y) :
    |K_merge h x - K_merge h y| ≤ (L + 2 * C) * TothMixing.d1 x y := by
  have hox := (K_merge_summable hC hh hx).1
  have hoy := (K_merge_summable hC hh hy).1
  have hd := (hx.2.2.summable.sub hy.2.2.summable).abs
  rw [K_merge, K_merge, ← hox.tsum_sub hoy, ← Real.norm_eq_abs]
  have hmaj_i : Summable (fun i => x i * (L * TothMixing.d1 x y) + C * |x i - y i| +
      C * y i * TothMixing.d1 x y) :=
    ((hx.2.2.summable.mul_right _).add (hd.mul_left _)).add
      ((hy.2.2.summable.mul_left _).mul_right _)
  refine (norm_tsum_le_tsum_norm (hox.sub hoy).norm).trans ?_
  refine ((hox.sub hoy).norm.tsum_le_tsum (fun i => ?_) hmaj_i).trans_eq ?_
  · have hix := (K_merge_inner_summable hC hh hx i).1
    have hiy := (K_merge_inner_summable hC hh hy i).1
    rw [← hix.tsum_sub hiy]
    have h1 := (hx.2.2.summable.mul_left (x i)).mul_right (L * TothMixing.d1 x y)
    have h2 := hx.2.2.summable.mul_left (C * |x i - y i|)
    have h3 := hd.mul_left (C * y i)
    refine (norm_tsum_le_tsum_norm (hix.sub hiy).norm).trans ?_
    refine ((hix.sub hiy).norm.tsum_le_tsum (fun j => ?_) ((h1.add h2).add h3)).trans_eq ?_
    · rw [Real.norm_eq_abs]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, sub_self, abs_zero]
        have : 0 ≤ x j * x j * (L * TothMixing.d1 x y) :=
          mul_nonneg (mul_nonneg (hx.2.1 j) (hx.2.1 j)) (mul_nonneg hL (tsum_nonneg fun _ => abs_nonneg _))
        have : 0 ≤ C * |x j - y j| * x j :=
          mul_nonneg (mul_nonneg hC (abs_nonneg _)) (hx.2.1 j)
        have : 0 ≤ C * y j * |x j - y j| :=
          mul_nonneg (mul_nonneg hC (hy.2.1 j)) (abs_nonneg _)
        linarith
      · simp only [hij, ↓reduceIte]
        set px := h (RefreshPath.rank (RefreshPath.join x i j))
        set py := h (RefreshPath.rank (RefreshPath.join y i j))
        rw [show x i * x j * px - y i * y j * py =
          x i * x j * (px - py) + (x i - y i) * x j * py + y i * (x j - y j) * py by ring]
        have hp : |px - py| ≤ L * TothMixing.d1 x y := by
          simpa [RefreshPath.payoff, hij] using TothMixing.payoff_lip_state hL hhL hx hy i j
        have hb : |py| ≤ C :=
          hh _ (RefreshPath.rank_state (RefreshPath.join_nn hy.2.1 i j) (RefreshPath.join_sum hy.2.2 hij))
        have a1 : |x i * x j * (px - py)| ≤ x i * x j * (L * TothMixing.d1 x y) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hx.2.1 i) (hx.2.1 j))]
          exact mul_le_mul_of_nonneg_left hp (mul_nonneg (hx.2.1 i) (hx.2.1 j))
        have a2 : |(x i - y i) * x j * py| ≤ C * |x i - y i| * x j := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hx.2.1 j)]
          calc |x i - y i| * x j * |py| ≤ |x i - y i| * x j * C :=
                mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (hx.2.1 j))
            _ = C * |x i - y i| * x j := by ring
        have a3 : |y i * (x j - y j) * py| ≤ C * y i * |x j - y j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hy.2.1 i)]
          calc y i * |x j - y j| * |py| ≤ y i * |x j - y j| * C :=
                mul_le_mul_of_nonneg_left hb (mul_nonneg (hy.2.1 i) (abs_nonneg _))
            _ = C * y i * |x j - y j| := by ring
        linarith [abs_add_le (x i * x j * (px - py) + (x i - y i) * x j * py) (y i * (x j - y j) * py),
          abs_add_le (x i * x j * (px - py)) ((x i - y i) * x j * py)]
    · rw [Summable.tsum_add (h1.add h2) h3, Summable.tsum_add h1 h2,
        tsum_mul_right, tsum_mul_left, tsum_mul_left, tsum_mul_left, hx.2.2.tsum_eq]
      simp only [mul_one, TothMixing.d1]
  · have h1 := hx.2.2.summable.mul_right (L * TothMixing.d1 x y)
    have h2 := hd.mul_left C
    have h3 := (hy.2.2.summable.mul_left C).mul_right (TothMixing.d1 x y)
    rw [Summable.tsum_add (h1.add h2) h3, Summable.tsum_add h1 h2,
      tsum_mul_right, tsum_mul_left, tsum_mul_right, tsum_mul_left, hx.2.2.tsum_eq, hy.2.2.tsum_eq]
    simp only [one_mul, mul_one, TothMixing.d1]; ring

lemma K_eff_lip_d1 (α : ℝ) {h : Y → ℝ} {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C)
    (hhL : ∀ z w, RefreshPath.State z → RefreshPath.State w → |h z - h w| ≤ L * TothMixing.d1 z w)
    {x y : Y} (hx : RefreshPath.State x) (hy : RefreshPath.State y) :
    |K_eff α h x - K_eff α h y| ≤ (3 / 2) * aRate α * (L + 2 * C) * TothMixing.d1 x y := by
  rw [K_eff_eq, K_eff_eq]
  have ha := (aRate_pos α).le
  have h1 := K_split_lip_d1 hC hL hh hhL hx hy
  have h2 := K_merge_lip_d1 hC hL hh hhL hx hy
  rw [show (aRate α * K_split h x + aRate α / 2 * K_merge h x) -
      (aRate α * K_split h y + aRate α / 2 * K_merge h y) =
      aRate α * (K_split h x - K_split h y) + (aRate α / 2) * (K_merge h x - K_merge h y) by ring]
  calc |aRate α * (K_split h x - K_split h y) + aRate α / 2 * (K_merge h x - K_merge h y)|
      ≤ aRate α * |K_split h x - K_split h y| + (aRate α / 2) * |K_merge h x - K_merge h y| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (half_pos (aRate_pos α)).le]
    _ ≤ aRate α * ((L + 2 * C) * TothMixing.d1 x y) +
          (aRate α / 2) * ((L + 2 * C) * TothMixing.d1 x y) := by
        exact add_le_add (mul_le_mul_of_nonneg_left h1 ha)
          (mul_le_mul_of_nonneg_left h2 (half_pos (aRate_pos α)).le)
    _ = 3 / 2 * aRate α * (L + 2 * C) * TothMixing.d1 x y := by ring

lemma pd2Kernel_lip_d1 {h : Y → ℝ} {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C)
    (hhL : ∀ z w, RefreshPath.State z → RefreshPath.State w → |h z - h w| ≤ L * TothMixing.d1 z w)
    {x y : Y} (hx : RefreshPath.State x) (hy : RefreshPath.State y) :
    |kernel h x - kernel h y| ≤ (L + 2 * C) * TothMixing.d1 x y := by
  have h1 : |kernel h x - kernel h y| ≤ (L + 2 * C) * TothMixing.d1 x y := by
    -- Express via pd2Payoff and reuse exact same bound as TothMixing.K_lip_state!
    have ha := aRate_pos 1
    have hkx := aRate_mul_kernel 1 hC hh hx
    have hky := aRate_mul_kernel 1 hC hh hy
    -- Wait: K_eff_lip gives 3/2 * (L+2C) + r_eff gives C + (a - r_eff) gives L!
    -- Even tighter: directly bound |pd2Payoff h x i j - pd2Payoff h y i j| ≤ L * d1 x y!
    have hker_eq : ∀ z, RefreshPath.State z →
        kernel h z = ∑' i : ℕ, ∑' j : ℕ, z i * z j * pd2Payoff h z i j := by
      intro z hz
      have hterm (i : ℕ) :
          (∑' j : ℕ, z i * z j * pd2Payoff h z i j) =
          (z i ^ 2 * ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut z i t))) +
          (1 / 2) * (∑' j : ℕ, if i = j then 0 else z i * z j * h (RefreshPath.rank (RefreshPath.join z i j))) +
          (1 / 2) * (z i - z i ^ 2) * h z := by
        let t1 (j : ℕ) := if i = j then z i ^ 2 * ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut z i t)) else 0
        let t2 (j : ℕ) := (1 / 2) * (if i = j then 0 else z i * z j * h (RefreshPath.rank (RefreshPath.join z i j)))
        let t3 (j : ℕ) := (1 / 2) * (if i = j then 0 else z i * z j) * h z
        have hs1 : HasSum t1 (z i ^ 2 * ∫ t in (0 : ℝ)..1, h (RefreshPath.rank (RefreshPath.cut z i t))) :=
          (hasSum_ite_eq i _).congr_fun fun j => by dsimp only [t1]; by_cases h : i = j <;> simp [h, eq_comm]
        have hs2 : Summable t2 := (K_merge_inner_summable hC hh hz i).1.mul_left (1 / 2)
        have hs3 : HasSum t3 ((1 / 2) * (z i - z i ^ 2) * h z) := by
          have hu := ((hz.2.2.mul_left (z i)).update i 0).mul_left (1 / 2) |>.mul_right (h z)
          refine (hu.congr_fun fun j => ?_).trans_eq ?_
          · dsimp only [t3]
            by_cases hij : j = i
            · subst hij; simp
            · simp [hij, Ne.symm hij]
          · ring
        have hfun : (fun j : ℕ => z i * z j * pd2Payoff h z i j) = fun j => t1 j + t2 j + t3 j := by
          funext j; dsimp only [pd2Payoff, RefreshPath.payoff, t1, t2, t3]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, add_zero, mul_zero]; ring
          · simp only [hij, ↓reduceIte, zero_add]; ring
        rw [hfun, (hs1.summable.add hs2).tsum_add hs3.summable, hs1.summable.tsum_add hs2,
          hs1.tsum_eq, hs3.tsum_eq]
        dsimp only [t2]; rw [tsum_mul_left]
      have htot : (∑' i : ℕ, ∑' j : ℕ, z i * z j * pd2Payoff h z i j) =
          K_split h z + (1 / 2) * K_merge h z + (1 / 2) * (1 - ∑' i, z i ^ 2) * h z := by
        simp_rw [hterm]
        have hs1 := (K_split_summable hC hh hz).1
        have hs2 := (K_merge_summable hC hh hz).1.mul_left (1 / 2)
        have hs3 : HasSum (fun i : ℕ => (1 / 2) * (z i - z i ^ 2) * h z)
            ((1 / 2) * (1 - ∑' i, z i ^ 2) * h z) :=
          ((hz.2.2.sub (state_sq_summable hz).1.hasSum).mul_left (1 / 2)).mul_right (h z)
        rw [(hs1.add hs2).tsum_add hs3.summable, hs1.tsum_add hs2, tsum_mul_left, hs3.tsum_eq]
        rfl
      rw [htot]
      have hkz := aRate_mul_kernel 1 hC hh hz
      rw [K_eff_eq, r_eff] at hkz
      have : aRate 1 * kernel h z =
          aRate 1 * (K_split h z + 1 / 2 * K_merge h z + 1 / 2 * (1 - ∑' i, z i ^ 2) * h z) := by
        linarith
      exact mul_left_cancel₀ ha.ne' this
    have hp_bd : ∀ z, RefreshPath.State z → ∀ i j, |pd2Payoff h z i j| ≤ C := by
      intro z hz i j
      unfold pd2Payoff
      split_ifs with hij
      · simpa [RefreshPath.payoff] using K_split_term_bound hC hh hz i
      · have h1 : |RefreshPath.payoff h z i j| ≤ C := by
          simp only [RefreshPath.payoff, hij, ↓reduceIte]
          exact hh _ (RefreshPath.rank_state (RefreshPath.join_nn hz.2.1 i j) (RefreshPath.join_sum hz.2.2 hij))
        have h2 : |h z| ≤ C := hh z hz
        calc |(RefreshPath.payoff h z i j + h z) / 2|
            = |RefreshPath.payoff h z i j + h z| / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          _ ≤ (|RefreshPath.payoff h z i j| + |h z|) / 2 := div_le_div_of_nonneg_right (abs_add_le _ _) two_pos.le
          _ ≤ (C + C) / 2 := div_le_div_of_nonneg_right (add_le_add h1 h2) two_pos.le
          _ = C := by ring
    have hp_lip : ∀ i j, |pd2Payoff h x i j - pd2Payoff h y i j| ≤ L * TothMixing.d1 x y := by
      intro i j
      unfold pd2Payoff
      split_ifs with hij
      · exact TothMixing.payoff_lip_state hL hhL hx hy i i
      · have h1 := TothMixing.payoff_lip_state hL hhL hx hy i j
        have h2 := hhL x y hx hy
        rw [show (RefreshPath.payoff h x i j + h x) / 2 - (RefreshPath.payoff h y i j + h y) / 2 =
            ((RefreshPath.payoff h x i j - RefreshPath.payoff h y i j) + (h x - h y)) / 2 by ring,
          abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h1 h2)) two_pos.le).trans_eq (by ring)
    have hinner_sum : ∀ z, RefreshPath.State z → ∀ i,
        Summable (fun j => z i * z j * pd2Payoff h z i j) ∧
        |∑' j, z i * z j * pd2Payoff h z i j| ≤ z i * C := by
      intro z hz i
      have hb : ∀ j, ‖z i * z j * pd2Payoff h z i j‖ ≤ z i * z j * C := fun j => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hz.2.1 i), abs_of_nonneg (hz.2.1 j)]
        exact mul_le_mul_of_nonneg_left (hp_bd z hz i j) (mul_nonneg (hz.2.1 i) (hz.2.1 j))
      have hsum := (hz.2.2.mul_left (z i)).mul_right C
      have hv := Summable.of_norm_bounded hsum.summable hb
      refine ⟨hv, ?_⟩
      rw [← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hv.norm).trans
        ((hv.norm.tsum_le_tsum hb hsum.summable).trans_eq (by rw [hsum.tsum_eq, mul_one]))
    have hox : Summable (fun i => ∑' j, x i * x j * pd2Payoff h x i j) :=
      Summable.of_norm_bounded (hx.2.2.summable.mul_right C) fun i => by
        rw [Real.norm_eq_abs]; exact (hinner_sum x hx i).2
    have hoy : Summable (fun i => ∑' j, y i * y j * pd2Payoff h y i j) :=
      Summable.of_norm_bounded (hy.2.2.summable.mul_right C) fun i => by
        rw [Real.norm_eq_abs]; exact (hinner_sum y hy i).2
    have hd := (hx.2.2.summable.sub hy.2.2.summable).abs
    have hmaj_i : Summable (fun i => x i * (L * TothMixing.d1 x y) + C * |x i - y i| +
        C * y i * TothMixing.d1 x y) :=
      ((hx.2.2.summable.mul_right _).add (hd.mul_left _)).add ((hy.2.2.summable.mul_left _).mul_right _)
    rw [hker_eq x hx, hker_eq y hy, ← hox.tsum_sub hoy, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (hox.sub hoy).norm).trans ?_
    refine ((hox.sub hoy).norm.tsum_le_tsum (fun i => ?_) hmaj_i).trans_eq ?_
    · have hix := (hinner_sum x hx i).1
      have hiy := (hinner_sum y hy i).1
      have h1 := (hx.2.2.summable.mul_left (x i)).mul_right (L * TothMixing.d1 x y)
      have h2 := hx.2.2.summable.mul_left (C * |x i - y i|)
      have h3 := hd.mul_left (C * y i)
      rw [← hix.tsum_sub hiy]
      refine (norm_tsum_le_tsum_norm (hix.sub hiy).norm).trans ?_
      refine ((hix.sub hiy).norm.tsum_le_tsum (fun j => ?_) ((h1.add h2).add h3)).trans_eq ?_
      · rw [Real.norm_eq_abs, show x i * x j * pd2Payoff h x i j - y i * y j * pd2Payoff h y i j =
          x i * x j * (pd2Payoff h x i j - pd2Payoff h y i j) +
          (x i - y i) * x j * pd2Payoff h y i j + y i * (x j - y j) * pd2Payoff h y i j by ring]
        have a1 : |x i * x j * (pd2Payoff h x i j - pd2Payoff h y i j)| ≤
            x i * x j * (L * TothMixing.d1 x y) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hx.2.1 i) (hx.2.1 j))]
          exact mul_le_mul_of_nonneg_left (hp_lip i j) (mul_nonneg (hx.2.1 i) (hx.2.1 j))
        have a2 : |(x i - y i) * x j * pd2Payoff h y i j| ≤ C * |x i - y i| * x j := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hx.2.1 j)]
          calc |x i - y i| * x j * |pd2Payoff h y i j|
              ≤ |x i - y i| * x j * C := mul_le_mul_of_nonneg_left (hp_bd y hy i j) (mul_nonneg (abs_nonneg _) (hx.2.1 j))
            _ = C * |x i - y i| * x j := by ring
        have a3 : |y i * (x j - y j) * pd2Payoff h y i j| ≤ C * y i * |x j - y j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hy.2.1 i)]
          calc y i * |x j - y j| * |pd2Payoff h y i j|
              ≤ y i * |x j - y j| * C := mul_le_mul_of_nonneg_left (hp_bd y hy i j) (mul_nonneg (hy.2.1 i) (abs_nonneg _))
            _ = C * y i * |x j - y j| := by ring
        linarith [abs_add_le (x i * x j * (pd2Payoff h x i j - pd2Payoff h y i j) +
          (x i - y i) * x j * pd2Payoff h y i j) (y i * (x j - y j) * pd2Payoff h y i j),
          abs_add_le (x i * x j * (pd2Payoff h x i j - pd2Payoff h y i j))
            ((x i - y i) * x j * pd2Payoff h y i j)]
      · rw [Summable.tsum_add (h1.add h2) h3, Summable.tsum_add h1 h2,
          tsum_mul_right, tsum_mul_left, tsum_mul_left, tsum_mul_left, hx.2.2.tsum_eq]
        simp only [mul_one, TothMixing.d1]
    · have h1 := hx.2.2.summable.mul_right (L * TothMixing.d1 x y)
      have h2 := hd.mul_left C
      have h3 := (hy.2.2.summable.mul_left C).mul_right (TothMixing.d1 x y)
      rw [Summable.tsum_add (h1.add h2) h3, Summable.tsum_add h1 h2,
        tsum_mul_right, tsum_mul_left, tsum_mul_right, tsum_mul_left, hx.2.2.tsum_eq, hy.2.2.tsum_eq]
      simp only [one_mul, mul_one, TothMixing.d1]; ring
  exact h1

/-! ### Path observables, sector, piecewise-linear OrderIso, and finite state nets -/

def JL (T : ℝ) (F : (ℝ → Y) → ℝ) : Prop :=
  (∀ p, |F p| ≤ 1) ∧
  (∀ p q (φ : ℝ ≃o ℝ) (u : ℝ), 0 ≤ u → φ 0 = 0 → φ T = T →
    (∀ t ∈ Set.Icc (0 : ℝ) T, |φ t - t| ≤ u ∧ ∀ i, |p t i - q (φ t) i| ≤ u) →
    |F p - F q| ≤ u)

def Obs (G : List Y → ℝ) : Prop :=
  (∀ z, |G z| ≤ 1) ∧
  (∀ n (x y : Fin n → Y) (u : ℝ), 0 ≤ u →
    (∀ i j, |x i j - y i j| ≤ u) → |G (List.ofFn x) - G (List.ofFn y)| ≤ u)

def preF (G : List Y → ℝ) (y : Y) (w : List Y) : ℝ := G (y :: w)
def tailF (G : List Y → ℝ) (w : List Y) : ℝ := G w.tail

def clipState (x : Y) (i : ℕ) : ℝ := min (1 / ((i : ℝ) + 1)) (max 0 (x i))

def useF {n : ℕ} (F : (ℝ → Y) → ℝ) (t : Fin n → ℝ) (z : List Y) : ℝ :=
  F (path n t (z.map clipState))

def sector {n : ℕ} (u T : ℝ) : Set (Fin n → ℝ) :=
  {t | StrictMono t ∧ ∀ i, u < t i ∧ t i < T}

lemma clipState_eq_of_state {x : Y} (hx : RefreshPath.State x) : clipState x = x := by
  funext i
  obtain ⟨h0, h1⟩ := state_le_inv_succ hx i
  unfold clipState
  rw [max_eq_right h0, min_eq_right h1]

lemma clipState_lip (x y : Y) (i : ℕ) : |clipState x i - clipState y i| ≤ |x i - y i| := by
  unfold clipState
  have h1 : |max (0 : ℝ) (x i) - max 0 (y i)| ≤ |x i - y i| := by
    rcases le_total 0 (x i) with hx | hx <;> rcases le_total 0 (y i) with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · simp only [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
      rw [abs_of_nonneg (by linarith)]; linarith
    · simp only [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
      rw [abs_of_nonpos (by linarith)]; linarith
    · simp [max_eq_left hx, max_eq_left hy]
  have h2 : ∀ a b c : ℝ, |min c a - min c b| ≤ |a - b| := fun a b c => by
    rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
    · simp [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.mpr hb),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · simp [min_eq_right ha, min_eq_right hb]
  exact (h2 _ _ _).trans h1

lemma useF_obs {n : ℕ} {T : ℝ} {F : (ℝ → Y) → ℝ} (hF : JL T F) (t : Fin n → ℝ) :
    Obs (useF F t) := by
  refine ⟨fun _ => hF.1 _, fun m x y u hu hxy => ?_⟩
  refine hF.2 _ _ (OrderIso.refl ℝ) u hu rfl rfl fun s _ => ⟨by simpa using hu, fun i => ?_⟩
  change |path n t ((List.ofFn x).map clipState) s i - path n t ((List.ofFn y).map clipState) s i| ≤ u
  unfold path
  set k := (Finset.univ.filter (fun j : Fin n => t j ≤ s)).card
  have hlx : ((List.ofFn x).map clipState).length = m := by simp
  have hly : ((List.ofFn y).map clipState).length = m := by simp
  by_cases hk : k < m
  · rw [List.getElem?_eq_getElem (by omega : k < ((List.ofFn x).map clipState).length),
      List.getElem?_eq_getElem (by omega : k < ((List.ofFn y).map clipState).length)]
    simp only [Option.getD_some, List.getElem_map, List.getElem_ofFn]
    exact (clipState_lip (x ⟨k, hk⟩) (y ⟨k, hk⟩) i).trans (hxy ⟨k, hk⟩ i)
  · rw [List.getElem?_eq_none (by omega : ((List.ofFn x).map clipState).length ≤ k),
      List.getElem?_eq_none (by omega : ((List.ofFn y).map clipState).length ≤ k)]
    simpa using hu

lemma preF_obs {G : List Y → ℝ} (hG : Obs G) (y : Y) : Obs (preF G y) := by
  refine ⟨fun _ => hG.1 _, fun n x x' u hu hx => ?_⟩
  unfold preF
  rw [← List.ofFn_cons, ← List.ofFn_cons]
  refine hG.2 (n + 1) _ _ u hu fun i j => ?_
  cases i using Fin.cases with
  | zero => simpa using hu
  | succ i => simpa using hx i j

lemma tailF_obs {G : List Y → ℝ} (hG : Obs G) : Obs (tailF G) := by
  refine ⟨fun _ => hG.1 _, fun n x y u hu hxy => ?_⟩
  cases n with
  | zero => simpa [tailF] using hu
  | succ n =>
    simp only [tailF, List.ofFn_succ, List.tail_cons]
    exact hG.2 n _ _ u hu (fun i j => hxy i.succ j)

lemma preF_dist {G : List Y → ℝ} (hG : Obs G) {u : ℝ} (hu : 0 ≤ u)
    {y y' : Y} (hy : ∀ i, |y i - y' i| ≤ u) (w : List Y) :
    |preF G y w - preF G y' w| ≤ u := by
  unfold preF
  rw [← List.ofFn_get w, ← List.ofFn_cons, ← List.ofFn_cons]
  refine hG.2 (w.length + 1) _ _ u hu fun i j => ?_
  cases i using Fin.cases with
  | zero => simpa using hy j
  | succ i => simpa using hu

lemma obs_list_dist {G : List Y → ℝ} (hG : Obs G) {p q : List Y} (hlen : p.length = q.length)
    {u : ℝ} (hu : 0 ≤ u) (hpq : ∀ (k : Fin p.length) (i : ℕ), |p.get k i - q.get (k.cast hlen) i| ≤ u) :
    |G p - G q| ≤ u := by
  rw [← List.ofFn_get p, ← List.ofFn_get q]
  have hq : List.ofFn q.get = List.ofFn (fun k : Fin p.length => q.get (k.cast hlen)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp
  rw [hq]
  exact hG.2 p.length _ _ u hu hpq

lemma JL_one (T : ℝ) : JL T (fun _ => 1) := by
  refine ⟨fun _ => by simp, fun _ _ _ _ hu _ _ _ => by simpa using hu⟩

lemma stateNet {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset Y, ∀ x : Y, RefreshPath.State x →
      ∃ y ∈ A, ∀ i, |x i - y i| ≤ ε := by
  have ht : ∀ᶠ i : ℕ in atTop, 1 / ((i : ℝ) + 1) < ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  let cap (i : Fin N) := 1 / ((i.val : ℝ) + 1)
  let lift (v : Fin N → ℝ) : Y := fun i => if h : i < N then v ⟨i, h⟩ else 0
  obtain ⟨s, _, hs, hcov⟩ :=
    (isCompact_Icc (a := (0 : Fin N → ℝ)) (b := cap)).finite_cover_balls hε
  refine ⟨hs.toFinset.image lift, ?_⟩
  intro x hx
  let u : Fin N → ℝ := fun i => x i.val
  have hu : u ∈ Set.Icc 0 cap :=
    ⟨fun i => (state_le_inv_succ hx _).1, fun i => (state_le_inv_succ hx _).2⟩
  obtain ⟨v, hv, hvu⟩ := Set.mem_iUnion₂.mp (hcov hu)
  refine ⟨lift v, Finset.mem_image.mpr ⟨v, hs.mem_toFinset.mpr hv, rfl⟩, ?_⟩
  intro i
  by_cases hi : i < N
  · have h := ((dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hvu) ⟨i, hi⟩).le
    simpa only [Real.dist_eq, lift, dite_eq_left hi, u] using h
  · simp only [lift, dite_eq_right hi, sub_zero, abs_of_nonneg (state_le_inv_succ hx i).1]
    exact (state_le_inv_succ hx i).2.trans (hN i (le_of_not_gt hi)).le

/-! ### Piecewise-linear OrderIso on ℝ -/

def pwlFun : ∀ {m : ℕ}, (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) → ℝ → ℝ
  | 0, a, b, x => x + (b 0 - a 0)
  | m + 1, a, b, x =>
      if x ≤ a (Fin.last m).castSucc then
        pwlFun (fun i => a i.castSucc) (fun i => b i.castSucc) x
      else if x ≤ a (Fin.last (m + 1)) then
        b (Fin.last m).castSucc +
          ((b (Fin.last (m + 1)) - b (Fin.last m).castSucc) /
           (a (Fin.last (m + 1)) - a (Fin.last m).castSucc)) *
            (x - a (Fin.last m).castSucc)
      else x + (b (Fin.last (m + 1)) - a (Fin.last (m + 1)))

lemma pwlFun_apply {m : ℕ} {a b : Fin (m + 1) → ℝ} (ha : StrictMono a) (i : Fin (m + 1)) :
    pwlFun a b (a i) = b i := by
  induction m with
  | zero =>
    rw [Fin.eq_zero i]
    simp [pwlFun]
  | succ m ih =>
    refine Fin.lastCases ?_ ?_ i
    · have hlt : a (Fin.last m).castSucc < a (Fin.last (m + 1)) :=
        ha (by simp [Fin.lt_def])
      unfold pwlFun
      rw [ite_eq_right (not_le.mpr hlt), ite_eq_left le_rfl,
        div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      ring
    · intro j
      have hle : a j.castSucc ≤ a (Fin.last m).castSucc :=
        ha.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
      unfold pwlFun
      rw [ite_eq_left hle]
      exact ih (fun x y hxy => ha (Fin.castSucc_lt_castSucc_iff.mpr hxy)) j

lemma pwlFun_strictMono {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (ha : StrictMono a) (hb : StrictMono b) : StrictMono (pwlFun a b) := by
  induction m with
  | zero =>
    intro x y hxy
    simp only [pwlFun]
    linarith
  | succ m ih =>
    let a' : Fin (m + 1) → ℝ := fun i => a i.castSucc
    let b' : Fin (m + 1) → ℝ := fun i => b i.castSucc
    have ha' : StrictMono a' := fun i j hij => ha (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hb' : StrictMono b' := fun i j hij => hb (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hsm' : StrictMono (pwlFun a' b') := ih ha' hb'
    set a0 := a (Fin.last m).castSucc
    set a1 := a (Fin.last (m + 1))
    set b0 := b (Fin.last m).castSucc
    set b1 := b (Fin.last (m + 1))
    have ha01 : a0 < a1 := ha (by simp [Fin.lt_def])
    have hb01 : b0 < b1 := hb (by simp [Fin.lt_def])
    have hslope : 0 < (b1 - b0) / (a1 - a0) :=
      div_pos (sub_pos.mpr hb01) (sub_pos.mpr ha01)
    have hlast : pwlFun a' b' a0 = b0 := pwlFun_apply ha' (Fin.last m)
    have hle_b0 : ∀ z, z ≤ a0 → pwlFun a b z ≤ b0 := fun z hz => by
      unfold pwlFun
      rw [ite_eq_left hz]
      exact (hsm'.monotone hz).trans_eq hlast
    have hmid_gt : ∀ z, a0 < z → z ≤ a1 → b0 < pwlFun a b z := fun z h1 h2 => by
      unfold pwlFun
      rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2]
      have : 0 < (b1 - b0) / (a1 - a0) * (z - a0) := mul_pos hslope (sub_pos.mpr h1)
      linarith
    have hmid_le : ∀ z, a0 < z → z ≤ a1 → pwlFun a b z ≤ b1 := fun z h1 h2 => by
      unfold pwlFun
      rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2]
      have hmul : (b1 - b0) / (a1 - a0) * (z - a0) ≤ (b1 - b0) / (a1 - a0) * (a1 - a0) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right h2 a0) hslope.le
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ha01.ne')] at hmul
      linarith
    have hhi_gt : ∀ z, a1 < z → b1 < pwlFun a b z := fun z hz => by
      unfold pwlFun
      rw [ite_eq_right (not_le.mpr (ha01.trans hz)), ite_eq_right (not_le.mpr hz)]
      linarith
    intro x y hxy
    by_cases hx0 : x ≤ a0
    · by_cases hy0 : y ≤ a0
      · unfold pwlFun
        rw [ite_eq_left hx0, ite_eq_left hy0]
        exact hsm' hxy
      · have hy0' : a0 < y := lt_of_not_ge hy0
        by_cases hy1 : y ≤ a1
        · exact (hle_b0 x hx0).trans_lt (hmid_gt y hy0' hy1)
        · exact (hle_b0 x hx0).trans_lt (hb01.trans (hhi_gt y (lt_of_not_ge hy1)))
    · have hx0' : a0 < x := lt_of_not_ge hx0
      have hy0' : a0 < y := hx0'.trans hxy
      by_cases hx1 : x ≤ a1
      · by_cases hy1 : y ≤ a1
        · unfold pwlFun
          rw [ite_eq_right (not_le.mpr hx0'), ite_eq_left hx1,
            ite_eq_right (not_le.mpr hy0'), ite_eq_left hy1]
          have : (b1 - b0) / (a1 - a0) * (x - a0) < (b1 - b0) / (a1 - a0) * (y - a0) :=
            mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a0) hslope
          linarith
        · exact (hmid_le x hx0' hx1).trans_lt (hhi_gt y (lt_of_not_ge hy1))
      · have hx1' : a1 < x := lt_of_not_ge hx1
        have hy1' : a1 < y := hx1'.trans hxy
        unfold pwlFun
        rw [ite_eq_right (not_le.mpr hx0'), ite_eq_right (not_le.mpr hx1'),
          ite_eq_right (not_le.mpr hy0'), ite_eq_right (not_le.mpr hy1')]
        linarith

lemma pwlFun_dist {m : ℕ} {a b : Fin (m + 1) → ℝ} (ha : StrictMono a)
    {δ : ℝ} (hδ : ∀ i, |b i - a i| ≤ δ) (x : ℝ) :
    |pwlFun a b x - x| ≤ δ := by
  induction m with
  | zero =>
    simpa [pwlFun] using hδ 0
  | succ m ih =>
    set a0 := a (Fin.last m).castSucc
    set a1 := a (Fin.last (m + 1))
    set b0 := b (Fin.last m).castSucc
    set b1 := b (Fin.last (m + 1))
    have ha01 : a0 < a1 := ha (by simp [Fin.lt_def])
    unfold pwlFun
    split_ifs with h1 h2
    · exact ih (fun i j hij => ha (Fin.castSucc_lt_castSucc_iff.mpr hij)) (fun i => hδ i.castSucc)
    · have hx0 : a0 < x := lt_of_not_ge h1
      set θ := (x - a0) / (a1 - a0)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx0.le) (sub_pos.mpr ha01).le
      have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr ha01)).mpr (sub_le_sub_right h2 a0)
      have hrew : b0 + (b1 - b0) / (a1 - a0) * (x - a0) - x =
          (1 - θ) * (b0 - a0) + θ * (b1 - a1) := by
        dsimp only [θ]
        field_simp [sub_ne_zero.mpr ha01.ne']
        ring
      rw [hrew]
      calc |(1 - θ) * (b0 - a0) + θ * (b1 - a1)|
          ≤ |(1 - θ) * (b0 - a0)| + |θ * (b1 - a1)| := abs_add_le _ _
        _ = (1 - θ) * |b0 - a0| + θ * |b1 - a1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
        _ ≤ (1 - θ) * δ + θ * δ := by
            exact add_le_add (mul_le_mul_of_nonneg_left (hδ (Fin.last m).castSucc) (sub_nonneg.mpr hθ1))
              (mul_le_mul_of_nonneg_left (hδ (Fin.last (m + 1))) hθ0)
        _ = δ := by ring
    · simpa [add_sub_cancel_left] using hδ (Fin.last (m + 1))

lemma pwlFun_inv {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (ha : StrictMono a) (hb : StrictMono b) (x : ℝ) :
    pwlFun b a (pwlFun a b x) = x := by
  induction m with
  | zero =>
    simp [pwlFun]; ring
  | succ m ih =>
    let a' : Fin (m + 1) → ℝ := fun i => a i.castSucc
    let b' : Fin (m + 1) → ℝ := fun i => b i.castSucc
    have ha' : StrictMono a' := fun i j hij => ha (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hb' : StrictMono b' := fun i j hij => hb (Fin.castSucc_lt_castSucc_iff.mpr hij)
    set a0 := a (Fin.last m).castSucc
    set a1 := a (Fin.last (m + 1))
    set b0 := b (Fin.last m).castSucc
    set b1 := b (Fin.last (m + 1))
    have ha01 : a0 < a1 := ha (by simp [Fin.lt_def])
    have hb01 : b0 < b1 := hb (by simp [Fin.lt_def])
    by_cases h1 : x ≤ a0
    · have hy : pwlFun a b x = pwlFun a' b' x := by conv_lhs => unfold pwlFun; rw [ite_eq_left h1]
      have hyle : pwlFun a' b' x ≤ b0 :=
        ((pwlFun_strictMono ha' hb').monotone h1).trans_eq (pwlFun_apply ha' (Fin.last m))
      rw [hy]
      conv_lhs => unfold pwlFun
      rw [ite_eq_left hyle]
      exact ih ha' hb'
    · have hx0 : a0 < x := lt_of_not_ge h1
      by_cases h2 : x ≤ a1
      · set y := b0 + (b1 - b0) / (a1 - a0) * (x - a0)
        have hy : pwlFun a b x = y := by
          conv_lhs => unfold pwlFun; rw [ite_eq_right h1, ite_eq_left h2]
        have hslope : 0 < (b1 - b0) / (a1 - a0) := div_pos (sub_pos.mpr hb01) (sub_pos.mpr ha01)
        have hy0 : b0 < y := by
          have : 0 < (b1 - b0) / (a1 - a0) * (x - a0) := mul_pos hslope (sub_pos.mpr hx0)
          dsimp only [y]; linarith
        have hy1 : y ≤ b1 := by
          have hmul : (b1 - b0) / (a1 - a0) * (x - a0) ≤ (b1 - b0) / (a1 - a0) * (a1 - a0) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right h2 a0) hslope.le
          rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ha01.ne')] at hmul
          dsimp only [y]; linarith
        rw [hy]
        conv_lhs => unfold pwlFun
        rw [ite_eq_right (not_le.mpr hy0), ite_eq_left hy1]
        change a0 + (a1 - a0) / (b1 - b0) * (y - b0) = x
        dsimp only [y]
        field_simp [sub_ne_zero.mpr ha01.ne', sub_ne_zero.mpr hb01.ne']
        ring
      · have hx1 : a1 < x := lt_of_not_ge h2
        have hy : pwlFun a b x = x + (b1 - a1) := by
          unfold pwlFun; rw [ite_eq_right h1, ite_eq_right h2]
        have hy1 : b1 < x + (b1 - a1) := by linarith
        rw [hy]
        unfold pwlFun
        rw [ite_eq_right (not_le.mpr (hb01.trans hy1)), ite_eq_right (not_le.mpr hy1)]
        ring

def pwlIso {m : ℕ} {a b : Fin (m + 1) → ℝ} (ha : StrictMono a) (hb : StrictMono b) : ℝ ≃o ℝ where
  toFun := pwlFun a b
  invFun := pwlFun b a
  left_inv := pwlFun_inv ha hb
  right_inv := pwlFun_inv hb ha
  map_rel_iff' := (pwlFun_strictMono ha hb).le_iff_le

/-! ### Sector geometry, time perturbation, and simplex integration -/

lemma sectorOpen {n : ℕ} (u T : ℝ) : IsOpen (sector (n := n) u T) := by
  have hset : sector (n := n) u T =
      (⋂ i : Fin n, ⋂ j : Fin n, if i < j then {t : Fin n → ℝ | t i < t j} else Set.univ) ∩
      (⋂ i : Fin n, ({t : Fin n → ℝ | u < t i} ∩ {t : Fin n → ℝ | t i < T})) := by
    ext t
    simp only [sector, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, StrictMono]
    constructor
    · rintro ⟨hs, hb⟩
      refine ⟨fun i j => ?_, fun i => hb i⟩
      split_ifs with h
      · exact hs h
      · trivial
    · rintro ⟨hs, hb⟩
      refine ⟨fun i j h => ?_, hb⟩
      simpa [h] using hs i j
  rw [hset]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
    (isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const))
  split_ifs
  · exact isOpen_lt (continuous_apply i) (continuous_apply j)
  · exact isOpen_univ

lemma sectorMeas {n : ℕ} (u T : ℝ) : MeasurableSet (sector (n := n) u T) :=
  (sectorOpen u T).measurableSet

lemma sector_subset_Icc {n : ℕ} (u T : ℝ) :
    sector (n := n) u T ⊆ Set.Icc (fun _ : Fin n => u) (fun _ : Fin n => T) :=
  fun _ ht => ⟨fun i => (ht.2 i).1.le, fun i => (ht.2 i).2.le⟩

lemma sectorVol_lt_top {n : ℕ} (u T : ℝ) : volume (sector (n := n) u T) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (sector_subset_Icc u T)) ?_
  rw [Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

lemma sectorTime {n : ℕ} {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {t s : Fin n → ℝ} (ht : t ∈ sector 0 T) (hs : s ∈ sector 0 T)
    {δ : ℝ} (hδ : 0 ≤ δ) (hts : ∀ i, |t i - s i| ≤ δ) (z : List Y) :
    |useF F t z - useF F s z| ≤ δ := by
  let pad (v : Fin n → ℝ) : Fin (n + 2) → ℝ := Fin.cons 0 (Fin.snoc v T)
  have hpad_sm : ∀ v ∈ sector (n := n) 0 T, StrictMono (pad v) := by
    intro v hv i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j' =>
        simp only [pad, Fin.cons_zero, Fin.cons_succ]
        cases j' using Fin.lastCases with
        | last => simpa [Fin.snoc_last] using hT
        | cast j'' => simpa [Fin.snoc_castSucc] using (hv.2 j'').1
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j' =>
        simp only [pad, Fin.cons_succ]
        have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
        cases i' using Fin.lastCases with
        | last => exact absurd hij' (not_lt.mpr (Fin.le_last _))
        | cast i'' =>
          cases j' using Fin.lastCases with
          | last => simpa [Fin.snoc_castSucc, Fin.snoc_last] using (hv.2 i'').2
          | cast j'' => simpa [Fin.snoc_castSucc] using hv.1 (Fin.castSucc_lt_castSucc_iff.mp hij')
  have hat := hpad_sm t ht
  have has := hpad_sm s hs
  let φ : ℝ ≃o ℝ := pwlIso hat has
  have hφ0 : φ 0 = 0 := by
    have := pwlFun_apply hat (b := pad s) 0
    simpa [φ, pwlIso, pad] using this
  have hφT : φ T = T := by
    have := pwlFun_apply hat (b := pad s) (Fin.last (n + 1))
    simpa [φ, pwlIso, pad] using this
  have hφ_i (i : Fin n) : φ (t i) = s i := by
    have := pwlFun_apply hat (b := pad s) i.castSucc.succ
    simpa [φ, pwlIso, pad] using this
  have hpad_dist (j : Fin (n + 2)) : |pad s j - pad t j| ≤ δ := by
    refine Fin.cases (by simpa [pad] using hδ) (fun j' => ?_) j
    simp only [pad, Fin.cons_succ]
    refine Fin.lastCases (by simpa using hδ) (fun j'' => ?_) j'
    simpa [abs_sub_comm] using hts j''
  have hφ_dist (r : ℝ) : |φ r - r| ≤ δ := pwlFun_dist hat hpad_dist r
  refine hF.2 (path n t (z.map clipState)) (path n s (z.map clipState)) φ δ hδ hφ0 hφT ?_
  intro r _
  refine ⟨hφ_dist r, fun k => ?_⟩
  have hfilt : Finset.univ.filter (fun i : Fin n => s i ≤ φ r) =
      Finset.univ.filter (fun i : Fin n => t i ≤ r) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hφ_i i, φ.le_iff_le]
  have hp : path n s (z.map clipState) (φ r) = path n t (z.map clipState) r := by
    simp only [path, hfilt]
  rw [hp, sub_self, abs_zero]
  exact hδ

lemma sector_integral_zero (u T : ℝ) (f : (Fin 0 → ℝ) → ℝ) :
    (∫ t in sector (n := 0) u T, f t) = f Fin.elim0 := by
  have hsec : sector (n := 0) u T = Set.univ := by
    ext t; simp [sector, StrictMono]
  rw [hsec, Measure.restrict_univ]
  have hconst : f = fun _ => f Fin.elim0 := funext fun t => congrArg f (Subsingleton.elim t Fin.elim0)
  rw [hconst, integral_const, smul_eq_mul, Measure.real]
  have huniv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    have : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
    rw [this, volume_pi, Measure.pi_pi]
    simp
  rw [huniv]
  simp

lemma sector_integral_succ {n : ℕ} {u T : ℝ} (huT : u ≤ T) (f : (Fin (n + 1) → ℝ) → ℝ)
    (hf : IntegrableOn f (sector (n := n + 1) u T)) :
    (∫ t in sector (n := n + 1) u T, f t) =
      ∫ s in u..T, ∫ t' in sector (n := n) s T, f (Fin.cons s t') := by
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hsymm (p : ℝ × (Fin n → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
  have hmem (p : ℝ × (Fin n → ℝ)) :
      e.symm p ∈ sector (n := n + 1) u T ↔ p.1 ∈ Set.Ioo u T ∧ p.2 ∈ sector (n := n) p.1 T := by
    rw [hsymm p]
    simp only [sector, Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨hsm, hb⟩
      refine ⟨hb 0, fun i j hij => hsm (Fin.succ_lt_succ_iff.mpr hij), fun i => ?_⟩
      exact ⟨hsm (Fin.succ_pos i), (hb i.succ).2⟩
    · rintro ⟨h0, hsm, hb⟩
      refine ⟨?_, ?_⟩
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl _)
          | succ j' => simpa using (hb j').1
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact absurd hij (Fin.not_lt_zero _)
          | succ j' => simpa using hsm (Fin.succ_lt_succ_iff.mp hij)
      · intro i
        refine Fin.cases h0 (fun j => ⟨h0.1.trans (hb j).1, (hb j).2⟩) i
  have h1 : (∫ t in sector (n := n + 1) u T, f t) =
      ∫ t, (sector (n := n + 1) u T).indicator f t := (integral_indicator (sectorMeas u T)).symm
  rw [h1]
  have hint_ind : Integrable ((sector (n := n + 1) u T).indicator f) volume :=
    (integrable_indicator_iff (sectorMeas u T)).mpr hf
  have h2 := hmp.symm.integral_comp' ((sector (n := n + 1) u T).indicator f)
  rw [← h2]
  have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      (sector (n := n + 1) u T).indicator f (e.symm p)) (volume.prod volume) :=
    hmp.symm.integrable_comp_of_integrable hint_ind
  rw [integral_prod _ hint_prod]
  have hslice (s : ℝ) :
      (∫ t' : Fin n → ℝ, (sector (n := n + 1) u T).indicator f (e.symm (s, t'))) =
      (Set.Ioo u T).indicator (fun s => ∫ t' in sector (n := n) s T, f (Fin.cons s t')) s := by
    by_cases hs : s ∈ Set.Ioo u T
    · rw [Set.indicator_of_mem hs, ← integral_indicator (sectorMeas s T)]
      refine integral_congr_ae (ae_of_all _ fun t' => ?_)
      dsimp only
      by_cases ht' : t' ∈ sector (n := n) s T
      · rw [Set.indicator_of_mem ht', Set.indicator_of_mem ((hmem (s, t')).mpr ⟨hs, ht'⟩), hsymm]
      · rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem (mt (hmem (s, t')).mp (fun h => ht' h.2))]
    · rw [Set.indicator_of_notMem hs]
      have hz : (fun t' : Fin n → ℝ => (sector (n := n + 1) u T).indicator f (e.symm (s, t'))) =
          fun _ => 0 := funext fun t' =>
        Set.indicator_of_notMem (mt (hmem (s, t')).mp (fun h => hs h.1)) f
      rw [hz, integral_zero]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le huT]

lemma pi_coord_eq_const_null {n : ℕ} (i : Fin n) (c : ℝ) :
    (volume : Measure (Fin n → ℝ)) {t | t i = c} = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hset : {t : Fin (m + 1) → ℝ | t i = c} = e ⁻¹' ({c} ×ˢ Set.univ) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_univ, and_true]
      rfl
    have hm : MeasurableSet ({c} ×ˢ (Set.univ : Set (Fin m → ℝ))) :=
      (measurableSet_singleton c).prod MeasurableSet.univ
    rw [hset, ← Measure.map_apply e.measurable hm, hmp.map_eq, Measure.prod_prod,
      Real.volume_singleton, zero_mul]

lemma pi_coord_eq_coord_null {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (volume : Measure (Fin n → ℝ)) {t | t i = t j} = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hset : {t : Fin (m + 1) → ℝ | t i = t (i.succAbove k)} =
        e ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 = p.2 k} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rfl
    have hm : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = p.2 k} :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
    rw [hset, ← Measure.map_apply e.measurable hm, hmp.map_eq, Measure.prod_apply_symm hm]
    have hz : ∀ y : Fin m → ℝ,
        volume ((fun x : ℝ => (x, y)) ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 = p.2 k}) = 0 := by
      intro y
      have : ((fun x : ℝ => (x, y)) ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 = p.2 k}) = {y k} := by
        ext x; simp
      rw [this, Real.volume_singleton]
    simp

lemma integral_box_eq_factorial_mul_sector {n : ℕ} {T : ℝ} (hT : 0 < T)
    (g : (Fin n → ℝ) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ), g (t ∘ σ) = g t)
    (hcont : ContinuousOn g (sector (n := n) 0 T))
    {C : ℝ} (hC : ∀ t ∈ sector (n := n) 0 T, |g t| ≤ C) :
    (∫ t in box T n, g t) = (n.factorial : ℝ) * ∫ t in sector (n := n) 0 T, g t := by
  let S (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) := {t | (t ∘ σ) ∈ sector (n := n) 0 T}
  let e (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
  have he_app (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ) : e σ t = t ∘ σ := by
    funext i
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hmp (σ : Equiv.Perm (Fin n)) : MeasurePreserving (e σ) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm
  have hS_pre (σ : Equiv.Perm (Fin n)) : S σ = (e σ) ⁻¹' sector (n := n) 0 T := by
    ext t; simp [S, he_app]
  have hS_meas (σ : Equiv.Perm (Fin n)) : MeasurableSet (S σ) := by
    rw [hS_pre]; exact (e σ).measurable (sectorMeas 0 T)
  have hdisj : Set.Pairwise (Set.univ : Set (Equiv.Perm (Fin n))) (Function.onFun Disjoint S) := by
    intro σ _ τ _ hne
    refine Set.disjoint_left.mpr fun t hσ hτ => hne ?_
    ext i
    have hsm1 : StrictMono (t ∘ σ) := hσ.1
    have hsm2 : StrictMono (t ∘ τ) := hτ.1
    have hbij : ∀ a b : Fin n, t (σ a) = t (τ b) → a = b := by
      -- Since t is injective (t ∘ σ is strictly mono) and both t ∘ σ and t ∘ τ are strictly mono
      -- bijections from Fin n onto the same image, they must coincide!
      intro a b hab
      have hcard : ∀ k : Fin n, (Finset.univ.filter (fun x : Fin n => t x < t (σ k))).card = k.val := by
        intro k
        have h1 : (Finset.univ.filter (fun x : Fin n => t x < t (σ k))).card =
            (Finset.univ.filter (fun j : Fin n => t (σ j) < t (σ k))).card := by
          refine Finset.card_bij (fun x _ => σ.symm x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            simpa using hx
          · intro x₁ _ x₂ _ h; exact σ.symm.injective h
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨σ j, by simp [hj], by simp⟩
        rw [h1]
        have h2 : Finset.univ.filter (fun j : Fin n => t (σ j) < t (σ k)) =
            Finset.univ.filter (fun j : Fin n => j < k) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hsm1.lt_iff_lt
        rw [h2]
        have hcard_lt : (Finset.univ.filter (fun j : Fin n => j < k)).card = k.val := by
          rw [← Finset.card_range k.val]
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr hj
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro m hm
            have hmk : m < k.val := Finset.mem_range.mp hm
            exact ⟨⟨m, hmk.trans k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
        exact hcard_lt
      have hcard2 : ∀ k : Fin n, (Finset.univ.filter (fun x : Fin n => t x < t (τ k))).card = k.val := by
        intro k
        have h1 : (Finset.univ.filter (fun x : Fin n => t x < t (τ k))).card =
            (Finset.univ.filter (fun j : Fin n => t (τ j) < t (τ k))).card := by
          refine Finset.card_bij (fun x _ => τ.symm x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            simpa using hx
          · intro x₁ _ x₂ _ h; exact τ.symm.injective h
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨τ j, by simp [hj], by simp⟩
        rw [h1]
        have h2 : Finset.univ.filter (fun j : Fin n => t (τ j) < t (τ k)) =
            Finset.univ.filter (fun j : Fin n => j < k) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hsm2.lt_iff_lt
        rw [h2]
        have hcard_lt : (Finset.univ.filter (fun j : Fin n => j < k)).card = k.val := by
          rw [← Finset.card_range k.val]
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr hj
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro m hm
            have hmk : m < k.val := Finset.mem_range.mp hm
            exact ⟨⟨m, hmk.trans k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
        exact hcard_lt
      have hval : a.val = b.val := by rw [← hcard a, hab, hcard2 b]
      exact Fin.ext hval
    have heq_idx : i = τ.symm (σ i) := hbij i (τ.symm (σ i)) (by simp)
    have hτi : σ i = τ i := by
      have := congrArg τ heq_idx
      simpa using this.symm
    rw [hτi]
  have hsub : (⋃ σ : Equiv.Perm (Fin n), S σ) ⊆ box T n := by
    intro t ht
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp ht
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simpa using (hσ.2 (σ.symm i)).1.le
    · simpa using (hσ.2 (σ.symm i)).2.le
  have hdiff_null : volume (box T n \ ⋃ σ : Equiv.Perm (Fin n), S σ) = 0 := by
    let bad : Set (Fin n → ℝ) :=
      (⋃ i : Fin n, {t | t i = 0}) ∪ (⋃ i : Fin n, {t | t i = T}) ∪
      (⋃ i : Fin n, ⋃ j : Fin n, if i ≠ j then {t | t i = t j} else ∅)
    have hbad_sub : box T n \ ⋃ σ : Equiv.Perm (Fin n), S σ ⊆ bad := by
      intro t ⟨htbox, htn⟩
      by_contra hnbad
      simp only [bad, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hnbad
      obtain ⟨⟨h0, hTne⟩, hij⟩ := hnbad
      have hinj : Function.Injective t := by
        intro i j heq
        by_contra hne
        have hmem := hij i j
        rw [ite_eq_left hne] at hmem
        exact hmem heq
      let σ : Equiv.Perm (Fin n) := Tuple.sort t
      have hmono : Monotone (t ∘ σ) := Tuple.monotone_sort t
      have hsm : StrictMono (t ∘ σ) := hmono.strictMono_of_injective (hinj.comp σ.injective)
      have hmem : t ∈ S σ := ⟨hsm, fun i =>
        ⟨lt_of_le_of_ne (htbox.1 (σ i)) (Ne.symm (h0 (σ i))),
         lt_of_le_of_ne (htbox.2 (σ i)) (hTne (σ i))⟩⟩
      exact htn (Set.mem_iUnion.mpr ⟨σ, hmem⟩)
    refine measure_mono_null hbad_sub ?_
    refine measure_union_null (measure_union_null ?_ ?_) ?_
    · exact measure_iUnion_null fun i => pi_coord_eq_const_null i 0
    · exact measure_iUnion_null fun i => pi_coord_eq_const_null i T
    · refine measure_iUnion_null fun i => measure_iUnion_null fun j => ?_
      split_ifs with h
      · exact pi_coord_eq_coord_null h
      · exact measure_empty
  have hae_eq : box T n =ᵐ[volume] (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), S σ) := by
    have hun : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), S σ) =
        ⋃ σ : Equiv.Perm (Fin n), S σ := by simp
    rw [hun]
    exact ae_eq_set.mpr ⟨hdiff_null,
      measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset measure_empty⟩
  have hint_sec : IntegrableOn g (sector (n := n) 0 T) := by
    refine IntegrableOn.of_bound (sectorVol_lt_top 0 T)
      (hcont.aestronglyMeasurable (sectorMeas 0 T)) C ?_
    rw [ae_restrict_iff' (sectorMeas 0 T)]
    exact ae_of_all _ fun t ht => (Real.norm_eq_abs _).le.trans (hC t ht)
  have hS_int (σ : Equiv.Perm (Fin n)) :
      IntegrableOn g (S σ) ∧ (∫ t in S σ, g t) = ∫ t in sector (n := n) 0 T, g t := by
    have hind : Integrable ((sector (n := n) 0 T).indicator g) volume :=
      (integrable_indicator_iff (sectorMeas 0 T)).mpr hint_sec
    have hcomp : (fun t => (sector (n := n) 0 T).indicator g (e σ t)) = (S σ).indicator g := by
      funext t
      by_cases ht : t ∈ S σ
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show e σ t ∈ sector (n := n) 0 T by rwa [he_app]),
          he_app, hsym]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show e σ t ∉ sector (n := n) 0 T by rwa [he_app])]
    have hint1 : Integrable ((S σ).indicator g) volume := by
      rw [← hcomp]
      exact (hmp σ).integrable_comp_of_integrable hind
    refine ⟨(integrable_indicator_iff (hS_meas σ)).mp hint1, ?_⟩
    rw [← integral_indicator (hS_meas σ), ← hcomp, (hmp σ).integral_comp',
      integral_indicator (sectorMeas 0 T)]
  rw [Measure.restrict_congr_set hae_eq,
    integral_biUnion_finset Finset.univ (fun σ _ => hS_meas σ) (by simpa using hdisj) (fun σ _ => (hS_int σ).1)]
  simp_rw [fun σ => (hS_int σ).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-! ### Iterated PD(2) kernel `ip` and regularity of `ideal` -/

def ip : ℕ → (List Y → ℝ) → Y → ℝ
  | 0, G, x => G [x]
  | n + 1, G, x => kernel (ip n (preF G x)) x

lemma ip_eq_go (n : ℕ) (G : List Y → ℝ) (p : List Y) (x : Y) :
    let go := fun (h : List Y → Y → ℝ) (q : List Y) (z : Y) => kernel (h (q ++ [z])) z
    (go^[n] (fun q z => G (q ++ [z]))) p x = ip n (fun r => G (p ++ r)) x := by
  induction n generalizing p x with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ', Function.comp_apply, ip]
    congr 1
    funext z
    rw [ih (p ++ [x]) z]
    congr 1
    funext r
    simp [preF]

lemma ip_congr_state {n : ℕ} {G₁ G₂ : List Y → ℝ}
    (hG : ∀ z, (∀ y ∈ z, RefreshPath.State y) → G₁ z = G₂ z)
    {x : Y} (hx : RefreshPath.State x) :
    ip n G₁ x = ip n G₂ x := by
  induction n generalizing G₁ G₂ x with
  | zero =>
    exact hG [x] (fun y hy => by rcases List.mem_singleton.mp hy with rfl; exact hx)
  | succ n ih =>
    simp only [ip]
    refine pd2Kernel_congr_state (fun z hz => ih (fun w hw => ?_) hz) hx
    exact hG (x :: w) (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hx
      · exact hw y hmem)

lemma ip_bound {n : ℕ} {G : List Y → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ z, |G z| ≤ C) {x : Y} (hx : RefreshPath.State x) :
    |ip n G x| ≤ C := by
  induction n generalizing G x with
  | zero => exact hG [x]
  | succ n ih =>
    exact pd2Kernel_bound hC (fun z hz => ih (fun w => hG (x :: w)) hz) hx

lemma pd2Kernel_sub {h₁ h₂ : Y → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hh₁ : ∀ z, RefreshPath.State z → |h₁ z| ≤ C₁)
    (hh₂ : ∀ z, RefreshPath.State z → |h₂ z| ≤ C₂) {x : Y} (hx : RefreshPath.State x)
    (hi : ∀ i, IntervalIntegrable (fun t => h₁ (RefreshPath.rank (RefreshPath.cut x i t))) volume 0 1 ∧
      IntervalIntegrable (fun t => h₂ (RefreshPath.rank (RefreshPath.cut x i t))) volume 0 1) :
    kernel (fun z => h₁ z - h₂ z) x = kernel h₁ x - kernel h₂ x := by
  have ha := aRate_pos 1
  have h1 := aRate_mul_kernel 1 hC₁ hh₁ hx
  have h2 := aRate_mul_kernel 1 hC₂ hh₂ hx
  have h3 := aRate_mul_kernel 1 (add_nonneg hC₁ hC₂) (fun z hz =>
    (abs_sub _ _).trans (add_le_add (hh₁ z hz) (hh₂ z hz))) hx
  rw [K_eff_sub 1 hC₁ hC₂ hh₁ hh₂ hx hi] at h3
  exact mul_left_cancel₀ ha.ne' (by linarith)

lemma abs_sub_le_d1 {x y : Y} (hx : RefreshPath.State x) (hy : RefreshPath.State y) (i : ℕ) :
    |x i - y i| ≤ TothMixing.d1 x y :=
  Summable.le_tsum (hx.2.2.summable.sub hy.2.2.summable).abs i (fun _ _ => abs_nonneg _)

lemma d1_nonneg (x y : Y) : 0 ≤ TothMixing.d1 x y :=
  tsum_nonneg fun _ => abs_nonneg _

lemma ip_move_and_lip (n : ℕ) :
    (∀ {G₁ G₂ : List Y → ℝ}, Obs G₁ → Obs G₂ → ∀ {δ : ℝ}, 0 ≤ δ →
      (∀ z, |G₁ z - G₂ z| ≤ δ) → ∀ {x : Y}, RefreshPath.State x →
      |ip n G₁ x - ip n G₂ x| ≤ δ) ∧
    (∀ {G : List Y → ℝ}, Obs G → ∀ {x y : Y}, RefreshPath.State x → RefreshPath.State y →
      |ip n G x - ip n G y| ≤ (3 * (n : ℝ) + 1) * TothMixing.d1 x y) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ _ _ h12 _ _ => h12 _, ?_⟩
    intro G hG x y hx hy
    simp only [ip, Nat.cast_zero, mul_zero, zero_add, one_mul]
    simpa using hG.2 1 (fun _ => x) (fun _ => y) (TothMixing.d1 x y) (d1_nonneg x y)
      (fun _ i => abs_sub_le_d1 hx hy i)
  | succ n ih =>
    obtain ⟨ih_move, ih_lip⟩ := ih
    have hmove : ∀ {G₁ G₂ : List Y → ℝ}, Obs G₁ → Obs G₂ → ∀ {δ : ℝ}, 0 ≤ δ →
        (∀ z, |G₁ z - G₂ z| ≤ δ) → ∀ {x : Y}, RefreshPath.State x →
        |ip (n + 1) G₁ x - ip (n + 1) G₂ x| ≤ δ := by
      intro G₁ G₂ hG₁ hG₂ δ hδ h12 x hx
      simp only [ip]
      have hsub := pd2Kernel_sub (h₁ := ip n (preF G₁ x)) (h₂ := ip n (preF G₂ x))
        zero_le_one zero_le_one
        (fun z hz => ip_bound zero_le_one (fun w => hG₁.1 (x :: w)) hz)
        (fun z hz => ip_bound zero_le_one (fun w => hG₂.1 (x :: w)) hz) hx
        (fun i => ⟨cut_int_of_lip (by positivity) (fun z w hz hw => ih_lip (preF_obs hG₁ x) hz hw) hx i,
          cut_int_of_lip (by positivity) (fun z w hz hw => ih_lip (preF_obs hG₂ x) hz hw) hx i⟩)
      rw [← hsub]
      exact pd2Kernel_bound hδ (fun z hz => ih_move (preF_obs hG₁ x) (preF_obs hG₂ x) hδ
        (fun w => h12 (x :: w)) hz) hx
    refine ⟨hmove, ?_⟩
    intro G hG x y hx hy
    simp only [ip]
    have hd : 0 ≤ TothMixing.d1 x y := d1_nonneg x y
    have h1 : |kernel (ip n (preF G x)) x - kernel (ip n (preF G y)) x| ≤ TothMixing.d1 x y := by
      have hsub := pd2Kernel_sub (h₁ := ip n (preF G x)) (h₂ := ip n (preF G y))
        zero_le_one zero_le_one
        (fun z hz => ip_bound zero_le_one (fun w => hG.1 (x :: w)) hz)
        (fun z hz => ip_bound zero_le_one (fun w => hG.1 (y :: w)) hz) hx
        (fun i => ⟨cut_int_of_lip (by positivity) (fun z w hz hw => ih_lip (preF_obs hG x) hz hw) hx i,
          cut_int_of_lip (by positivity) (fun z w hz hw => ih_lip (preF_obs hG y) hz hw) hx i⟩)
      rw [← hsub]
      exact pd2Kernel_bound hd (fun z hz => ih_move (preF_obs hG x) (preF_obs hG y) hd
        (fun w => preF_dist hG hd (abs_sub_le_d1 hx hy) w) hz) hx
    have h2 := pd2Kernel_lip_d1 zero_le_one (by positivity)
      (fun z hz => ip_bound zero_le_one (fun w => hG.1 (y :: w)) hz)
      (fun z w hz hw => ih_lip (preF_obs hG y) hz hw) hx hy
    calc |kernel (ip n (preF G x)) x - kernel (ip n (preF G y)) y|
        = |(kernel (ip n (preF G x)) x - kernel (ip n (preF G y)) x) +
            (kernel (ip n (preF G y)) x - kernel (ip n (preF G y)) y)| := by ring_nf
      _ ≤ |kernel (ip n (preF G x)) x - kernel (ip n (preF G y)) x| +
            |kernel (ip n (preF G y)) x - kernel (ip n (preF G y)) y| := abs_add_le _ _
      _ ≤ TothMixing.d1 x y + ((3 * (n : ℝ) + 1) + 2 * 1) * TothMixing.d1 x y := by
          exact add_le_add h1 h2
      _ = (3 * ((n + 1 : ℕ) : ℝ) + 1) * TothMixing.d1 x y := by push_cast; ring

lemma ip_move {n : ℕ} {G₁ G₂ : List Y → ℝ} (hG₁ : Obs G₁) (hG₂ : Obs G₂)
    {δ : ℝ} (hδ : 0 ≤ δ) (h12 : ∀ z, |G₁ z - G₂ z| ≤ δ) {x : Y} (hx : RefreshPath.State x) :
    |ip n G₁ x - ip n G₂ x| ≤ δ :=
  (ip_move_and_lip n).1 hG₁ hG₂ hδ h12 hx

lemma ip_lip_d1 {n : ℕ} {G : List Y → ℝ} (hG : Obs G)
    {x y : Y} (hx : RefreshPath.State x) (hy : RefreshPath.State y) :
    |ip n G x - ip n G y| ≤ (3 * (n : ℝ) + 1) * TothMixing.d1 x y :=
  (ip_move_and_lip n).2 hG hx hy

lemma ip_one (n : ℕ) {x : Y} (hx : RefreshPath.State x) :
    ip n (fun _ => 1) x = 1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [ip]
    have hcongr : kernel (ip n (preF (fun _ => (1 : ℝ)) x)) x = kernel (fun _ => 1) x :=
      pd2Kernel_congr_state (fun z hz => ih hz) hx
    rw [hcongr, pd2Kernel_one hx]

lemma path_perm_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ) (z : List Y) :
    path n (t ∘ σ) z = path n t z := by
  funext u
  simp only [path]
  congr 2
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h; exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨σ.symm j, by simp [hj], by simp⟩

lemma ip_useF_cont_sector {n : ℕ} {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {x : Y} (hx : RefreshPath.State x) :
    ContinuousOn (fun t : Fin n → ℝ => ip n (useF F t) x) (sector (n := n) 0 T) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun s hs hdist => ?_⟩
  rw [Real.dist_eq]
  have hts : ∀ i, |t i - s i| ≤ dist s t := fun i => by
    rw [abs_sub_comm]
    exact (dist_le_pi_dist s t i).trans_eq rfl
  have hdiff := ip_move (n := n) (useF_obs hF s) (useF_obs hF t) dist_nonneg
    (fun z => sectorTime hT hF hs ht dist_nonneg (fun i => by rw [abs_sub_comm]; exact hts i) z) hx
  exact hdiff.trans_lt hdist

lemma ideal_eq_sector_tsum (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {x : Y} (hx : RefreshPath.State x) :
    ideal α T F x =
      Real.exp (-aRate α * T) * ∑' n : ℕ, aRate α ^ n *
        ∫ t in sector (n := n) 0 T, ip n (useF F t) x := by
  unfold ideal
  congr 1
  refine tsum_congr fun n => ?_
  have heq : (fun t : Fin n → ℝ =>
      let go := fun (h : List Y → Y → ℝ) (p : List Y) (z : Y) => kernel (h (p ++ [z])) z
      (go^[n] (fun p z => F (path n t (p ++ [z])))) [] x) =
      fun t => ip n (useF F t) x := by
    funext t
    rw [ip_eq_go n (fun z => F (path n t z)) [] x]
    refine ip_congr_state (fun z hz => ?_) hx
    simp only [List.nil_append, useF]
    have hmap : z.map clipState = z := by
      trans (z.map id)
      · exact List.map_congr_left fun y hy => clipState_eq_of_state (hz y hy)
      · exact List.map_id z
    rw [hmap]
  rw [heq]
  have hbox := integral_box_eq_factorial_mul_sector hT (fun t : Fin n → ℝ => ip n (useF F t) x)
    (fun σ t => by unfold useF; simp_rw [path_perm_symm])
    (ip_useF_cont_sector hT hF hx)
    (fun t _ => ip_bound zero_le_one (fun _ => hF.1 _) hx)
  rw [hbox]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfn]

lemma sector_vol_eq (n : ℕ) {T : ℝ} (hT : 0 < T) :
    (volume (sector (n := n) 0 T)).toReal = T ^ n / (n.factorial : ℝ) := by
  have h1 := integral_box_eq_factorial_mul_sector (n := n) hT (fun _ => (1 : ℝ))
    (fun _ _ => rfl) continuousOn_const (C := 1) (fun _ _ => by simp)
  rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    Measure.real, Measure.real] at h1
  have hbox : (volume (box T n)).toReal = T ^ n := by
    unfold box
    rw [Real.volume_Icc_pi]
    simp [hT.le]
  rw [hbox] at h1
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfn]
  linarith

lemma ideal_bound (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {x : Y} (hx : RefreshPath.State x) :
    |ideal α T F x| ≤ 1 := by
  rw [ideal_eq_sector_tsum α hT hF hx]
  have ha := aRate_pos α
  have hterm (n : ℕ) : |aRate α ^ n * ∫ t in sector (n := n) 0 T, ip n (useF F t) x| ≤
      (aRate α * T) ^ n / (n.factorial : ℝ) := by
    rw [abs_mul, abs_of_pos (pow_pos ha n)]
    have hi : |∫ t in sector (n := n) 0 T, ip n (useF F t) x| ≤
        T ^ n / (n.factorial : ℝ) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint : IntegrableOn (fun t : Fin n → ℝ => ip n (useF F t) x) (sector (n := n) 0 T) := by
        refine IntegrableOn.of_bound (sectorVol_lt_top 0 T)
          ((ip_useF_cont_sector hT hF hx).aestronglyMeasurable (sectorMeas 0 T)) 1 ?_
        rw [ae_restrict_iff' (sectorMeas 0 T)]
        exact ae_of_all _ fun t _ => (Real.norm_eq_abs _).le.trans (ip_bound zero_le_one (fun _ => hF.1 _) hx)
      have hle := setIntegral_mono_on hint.norm (integrableOn_const (hs := (sectorVol_lt_top 0 T).ne))
        (sectorMeas 0 T) (fun t _ => (Real.norm_eq_abs _).le.trans (ip_bound zero_le_one (fun _ => hF.1 _) hx))
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, sector_vol_eq n hT] at hle
      exact hle
    calc aRate α ^ n * |∫ t in sector (n := n) 0 T, ip n (useF F t) x|
        ≤ aRate α ^ n * (T ^ n / (n.factorial : ℝ)) := mul_le_mul_of_nonneg_left hi (pow_pos ha n).le
      _ = (aRate α * T) ^ n / (n.factorial : ℝ) := by rw [mul_pow]; ring
  have hsum_exp : HasSum (fun n : ℕ => (aRate α * T) ^ n / (n.factorial : ℝ))
      (Real.exp (aRate α * T)) := by
    simpa [div_eq_mul_inv] using Real.exp_eq_exp_ℝ ▸ (NormedSpace.expSeries_div_hasSum_exp (aRate α * T))
  have hs : Summable (fun n : ℕ => aRate α ^ n * ∫ t in sector (n := n) 0 T, ip n (useF F t) x) :=
    Summable.of_norm_bounded hsum_exp.summable (fun n => by simpa [Real.norm_eq_abs] using hterm n)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hts : |∑' n : ℕ, aRate α ^ n * ∫ t in sector (n := n) 0 T, ip n (useF F t) x| ≤
      Real.exp (aRate α * T) := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
    refine (hs.norm.tsum_le_tsum (fun n => by simpa [Real.norm_eq_abs] using hterm n)
      hsum_exp.summable).trans_eq hsum_exp.tsum_eq
  calc Real.exp (-aRate α * T) * |∑' n : ℕ, aRate α ^ n * ∫ t in sector (n := n) 0 T, ip n (useF F t) x|
      ≤ Real.exp (-aRate α * T) * Real.exp (aRate α * T) :=
        mul_le_mul_of_nonneg_left hts (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

lemma ideal_lip_d1 (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {x y : Y} (hx : RefreshPath.State x) (hy : RefreshPath.State y) :
    |ideal α T F x - ideal α T F y| ≤ (3 * aRate α * T + 1) * TothMixing.d1 x y := by
  rw [ideal_eq_sector_tsum α hT hF hx, ideal_eq_sector_tsum α hT hF hy, ← mul_sub]
  have ha := aRate_pos α
  have hsum_exp : HasSum (fun n : ℕ => (aRate α * T) ^ n / (n.factorial : ℝ))
      (Real.exp (aRate α * T)) := by
    simpa [div_eq_mul_inv] using Real.exp_eq_exp_ℝ ▸ (NormedSpace.expSeries_div_hasSum_exp (aRate α * T))
  have hhint : ∀ z, RefreshPath.State z → ∀ n,
      IntegrableOn (fun t : Fin n → ℝ => ip n (useF F t) z) (sector (n := n) 0 T) := fun z hz n => by
    refine IntegrableOn.of_bound (sectorVol_lt_top 0 T)
      ((ip_useF_cont_sector hT hF hz).aestronglyMeasurable (sectorMeas 0 T)) 1 ?_
    rw [ae_restrict_iff' (sectorMeas 0 T)]
    exact ae_of_all _ fun t _ => (Real.norm_eq_abs _).le.trans (ip_bound zero_le_one (fun _ => hF.1 _) hz)
  have hs_z : ∀ z, RefreshPath.State z →
      Summable (fun n : ℕ => aRate α ^ n * ∫ t in sector (n := n) 0 T, ip n (useF F t) z) := fun z hz => by
    refine Summable.of_norm_bounded hsum_exp.summable fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ha n)]
    have hi : |∫ t in sector (n := n) 0 T, ip n (useF F t) z| ≤ T ^ n / (n.factorial : ℝ) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle := setIntegral_mono_on (hhint z hz n).norm (integrableOn_const (hs := (sectorVol_lt_top 0 T).ne))
        (sectorMeas 0 T) (fun t _ => (Real.norm_eq_abs _).le.trans (ip_bound zero_le_one (fun _ => hF.1 _) hz))
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, sector_vol_eq n hT] at hle
      exact hle
    calc aRate α ^ n * |∫ t in sector (n := n) 0 T, ip n (useF F t) z|
        ≤ aRate α ^ n * (T ^ n / (n.factorial : ℝ)) := mul_le_mul_of_nonneg_left hi (pow_pos ha n).le
      _ = (aRate α * T) ^ n / (n.factorial : ℝ) := by rw [mul_pow]; ring
  rw [← (hs_z x hx).tsum_sub (hs_z y hy)]
  have hterm (n : ℕ) :
      |aRate α ^ n * (∫ t in sector (n := n) 0 T, ip n (useF F t) x) -
       aRate α ^ n * (∫ t in sector (n := n) 0 T, ip n (useF F t) y)| ≤
      (3 * (n : ℝ) + 1) * ((aRate α * T) ^ n / (n.factorial : ℝ)) * TothMixing.d1 x y := by
    rw [← mul_sub, ← integral_sub (hhint x hx n) (hhint y hy n),
      abs_mul, abs_of_pos (pow_pos ha n)]
    have hi : |∫ t in sector (n := n) 0 T, (ip n (useF F t) x - ip n (useF F t) y)| ≤
        ((3 * (n : ℝ) + 1) * TothMixing.d1 x y) * (T ^ n / (n.factorial : ℝ)) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle := setIntegral_mono_on ((hhint x hx n).sub (hhint y hy n)).norm
        (integrableOn_const (hs := (sectorVol_lt_top 0 T).ne)) (sectorMeas 0 T)
        (fun t _ => (Real.norm_eq_abs _).le.trans (ip_lip_d1 (useF_obs hF t) hx hy))
      rw [setIntegral_const, smul_eq_mul, Measure.real, sector_vol_eq n hT] at hle
      simp only [Pi.sub_apply] at hle
      linarith
    calc aRate α ^ n * |∫ t in sector (n := n) 0 T, (ip n (useF F t) x - ip n (useF F t) y)|
        ≤ aRate α ^ n * (((3 * (n : ℝ) + 1) * TothMixing.d1 x y) * (T ^ n / (n.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hi (pow_pos ha n).le
      _ = (3 * (n : ℝ) + 1) * ((aRate α * T) ^ n / (n.factorial : ℝ)) * TothMixing.d1 x y := by
          rw [mul_pow]; ring
  have hsum_n : HasSum (fun n : ℕ => (n : ℝ) * ((aRate α * T) ^ n / (n.factorial : ℝ)))
      ((aRate α * T) * Real.exp (aRate α * T)) := by
    let f (n : ℕ) : ℝ := (n : ℝ) * ((aRate α * T) ^ n / (n.factorial : ℝ))
    have hs1 : HasSum (fun n : ℕ => f (n + 1)) ((aRate α * T) * Real.exp (aRate α * T)) := by
      refine (hsum_exp.mul_left (aRate α * T)).congr_fun fun n => ?_
      dsimp only [f]
      rw [Nat.factorial_succ, pow_succ]
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hn]
    exact (hasSum_nat_add_iff' (f := f) 1).mp (by simpa [f, Finset.sum_range_one] using hs1)
  have hmaj : HasSum
      (fun n : ℕ => (3 * (n : ℝ) + 1) * ((aRate α * T) ^ n / (n.factorial : ℝ)) * TothMixing.d1 x y)
      ((3 * aRate α * T + 1) * Real.exp (aRate α * T) * TothMixing.d1 x y) := by
    have hcomb := ((hsum_n.mul_left 3).add hsum_exp).mul_right (TothMixing.d1 x y)
    refine hcomb.congr_fun (fun n => by ring) |>.trans_eq (by ring)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hts : |∑' n : ℕ, (aRate α ^ n * (∫ t in sector (n := n) 0 T, ip n (useF F t) x) -
        aRate α ^ n * (∫ t in sector (n := n) 0 T, ip n (useF F t) y))| ≤
      (3 * aRate α * T + 1) * Real.exp (aRate α * T) * TothMixing.d1 x y := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm ((hs_z x hx).sub (hs_z y hy)).norm).trans ?_
    refine (((hs_z x hx).sub (hs_z y hy)).norm.tsum_le_tsum
      (fun n => by simpa [Real.norm_eq_abs] using hterm n) hmaj.summable).trans_eq hmaj.tsum_eq
  calc Real.exp (-aRate α * T) * |∑' n : ℕ, _|
      ≤ Real.exp (-aRate α * T) * ((3 * aRate α * T + 1) * Real.exp (aRate α * T) * TothMixing.d1 x y) :=
        mul_le_mul_of_nonneg_left hts (Real.exp_pos _).le
    _ = (Real.exp (-aRate α * T) * Real.exp (aRate α * T)) * ((3 * aRate α * T + 1) * TothMixing.d1 x y) := by
        ring
    _ = (3 * aRate α * T + 1) * TothMixing.d1 x y := by
        rw [← Real.exp_add]; ring_nf; simp

lemma ideal_one (α : ℝ) {T : ℝ} (hT : 0 < T) {x : Y} (hx : RefreshPath.State x) :
    ideal α T (fun _ => 1) x = 1 := by
  rw [ideal_eq_sector_tsum α hT (JL_one T) hx]
  have hterm (n : ℕ) : aRate α ^ n * ∫ t in sector (n := n) 0 T, ip n (useF (fun _ => 1) t) x =
      (aRate α * T) ^ n / (n.factorial : ℝ) := by
    have h1 : (fun t : Fin n → ℝ => ip n (useF (fun _ => 1) t) x) = fun _ => 1 :=
      funext fun t => ip_one n hx
    rw [h1, setIntegral_const, smul_eq_mul, mul_one, Measure.real, sector_vol_eq n hT, mul_pow]
    ring
  simp_rw [hterm]
  have hsum_exp : HasSum (fun n : ℕ => (aRate α * T) ^ n / (n.factorial : ℝ))
      (Real.exp (aRate α * T)) := by
    simpa [div_eq_mul_inv] using Real.exp_eq_exp_ℝ ▸ (NormedSpace.expSeries_div_hasSum_exp (aRate α * T))
  rw [hsum_exp.tsum_eq, ← Real.exp_add]
  ring_nf
  exact Real.exp_zero

/-! ### Non-uniformized effective Duhamel walk `walkEff` and `pieceEff` -/

def holdEff (α : ℝ) (u v : ℝ) (x : Y) : ℝ :=
  Real.exp (-(v - u) * r_eff α x)

def walkEff (α T : ℝ) : ∀ (n : ℕ), (Fin n → ℝ) → ℝ → (List Y → ℝ) → Y → ℝ
  | 0, _, u, G, x => holdEff α u T x * G [x]
  | n + 1, t, u, G, x =>
      holdEff α u (t 0) x * K_eff α (walkEff α T n (fun i => t i.succ) (t 0) (preF G x)) x

def pieceEff (α T : ℝ) (F : (ℝ → Y) → ℝ) (n : ℕ) (x : Y) : ℝ :=
  ∫ t in sector (n := n) 0 T, walkEff α T n t 0 (useF F t) x

def L_eff (α T : ℝ) : ℕ → ℝ
  | 0 => T * aRate α + 1
  | n + 1 => (T * aRate α + 1) * aRate α ^ (n + 1) +
      (3 / 2) * aRate α * (L_eff α T n + 2 * aRate α ^ n)

lemma L_eff_nonneg (α : ℝ) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : 0 ≤ L_eff α T n := by
  have ha := (aRate_pos α).le
  induction n with
  | zero => unfold L_eff; positivity
  | succ n ih => unfold L_eff; positivity

lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  have hexp : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
    linarith [Real.add_one_le_exp (-(b - a))]
  have hmul : Real.exp (-a) * (1 - (b - a)) ≤ Real.exp (-a) * Real.exp (-(b - a)) :=
    mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
  rw [← Real.exp_add] at hmul
  have hsum : -a + -(b - a) = -b := by ring
  rw [hsum] at hmul
  have hea : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  nlinarith

lemma holdEff_pos (α u v : ℝ) (x : Y) : 0 < holdEff α u v x :=
  Real.exp_pos _

lemma holdEff_le_one (α : ℝ) {u v : ℝ} (huv : u ≤ v) {x : Y} (hx : RefreshPath.State x) :
    holdEff α u v x ≤ 1 := by
  unfold holdEff
  exact Real.exp_le_one_iff.mpr (by
    have := (r_eff_bounds α hx).1.le
    have : 0 ≤ v - u := sub_nonneg.mpr huv
    nlinarith)

lemma holdEff_lip_d1 (α : ℝ) {u v : ℝ} (huv : u ≤ v)
    {x y : Y} (hx : RefreshPath.State x) (hy : RefreshPath.State y) :
    |holdEff α u v x - holdEff α u v y| ≤ (v - u) * aRate α * TothMixing.d1 x y := by
  unfold holdEff
  have h1 := abs_exp_neg_sub_le
    (mul_nonneg (sub_nonneg.mpr huv) (r_eff_bounds α hx).1.le)
    (mul_nonneg (sub_nonneg.mpr huv) (r_eff_bounds α hy).1.le)
  rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)] at h1
  calc |Real.exp (-(v - u) * r_eff α x) - Real.exp (-(v - u) * r_eff α y)|
      = |Real.exp (-((v - u) * r_eff α x)) - Real.exp (-((v - u) * r_eff α y))| := by
        simp only [neg_mul]
    _ ≤ (v - u) * |r_eff α x - r_eff α y| := h1
    _ ≤ (v - u) * (aRate α * TothMixing.d1 x y) :=
        mul_le_mul_of_nonneg_left (r_eff_lip_d1 α hx hy) (sub_nonneg.mpr huv)
    _ = (v - u) * aRate α * TothMixing.d1 x y := by ring

lemma holdEff_lip_time (α : ℝ) {u₁ v₁ u₂ v₂ : ℝ} (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂)
    {x : Y} (hx : RefreshPath.State x) :
    |holdEff α u₁ v₁ x - holdEff α u₂ v₂ x| ≤ (|v₁ - v₂| + |u₁ - u₂|) * aRate α := by
  unfold holdEff
  have hle := abs_exp_neg_sub_le
    (mul_nonneg (sub_nonneg.mpr h1) (r_eff_bounds α hx).1.le)
    (mul_nonneg (sub_nonneg.mpr h2) (r_eff_bounds α hx).1.le)
  rw [← sub_mul, abs_mul, abs_of_nonneg (r_eff_bounds α hx).1.le] at hle
  have hsub : |(v₁ - u₁) - (v₂ - u₂)| ≤ |v₁ - v₂| + |u₁ - u₂| := by
    rw [show (v₁ - u₁) - (v₂ - u₂) = (v₁ - v₂) - (u₁ - u₂) by ring]
    exact abs_sub _ _
  calc |Real.exp (-(v₁ - u₁) * r_eff α x) - Real.exp (-(v₂ - u₂) * r_eff α x)|
      = |Real.exp (-((v₁ - u₁) * r_eff α x)) - Real.exp (-((v₂ - u₂) * r_eff α x))| := by
        simp only [neg_mul]
    _ ≤ |(v₁ - u₁) - (v₂ - u₂)| * r_eff α x := hle
    _ ≤ (|v₁ - v₂| + |u₁ - u₂|) * aRate α :=
        mul_le_mul hsub (r_eff_bounds α hx).2 (r_eff_bounds α hx).1.le (by positivity)

lemma walkEff_congr_state (α T : ℝ) {n : ℕ} (t : Fin n → ℝ) (u : ℝ) {G₁ G₂ : List Y → ℝ}
    (hG : ∀ z, (∀ y ∈ z, RefreshPath.State y) → G₁ z = G₂ z)
    {x : Y} (hx : RefreshPath.State x) :
    walkEff α T n t u G₁ x = walkEff α T n t u G₂ x := by
  induction n generalizing u G₁ G₂ x with
  | zero =>
    simp only [walkEff]
    rw [hG [x] (fun y hy => by rcases List.mem_singleton.mp hy with rfl; exact hx)]
  | succ n ih =>
    simp only [walkEff]
    congr 1
    refine K_eff_congr_state α hx fun z hz => ih _ _ (fun w hw => ?_) hz
    exact hG (x :: w) (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hx
      · exact hw y hmem)

lemma walkEff_bound (α : ℝ) {T : ℝ} {n : ℕ} {t : Fin n → ℝ} {u : ℝ}
    (huT : u ≤ T) (ht : t ∈ sector u T) {G : List Y → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ z, |G z| ≤ C) {x : Y} (hx : RefreshPath.State x) :
    |walkEff α T n t u G x| ≤ aRate α ^ n * C := by
  have ha := (aRate_pos α).le
  induction n generalizing u G x with
  | zero =>
    simp only [walkEff, pow_zero, one_mul, abs_mul, abs_of_pos (holdEff_pos α u T x)]
    exact (mul_le_mul_of_nonneg_right (holdEff_le_one α huT hx) (abs_nonneg _)).trans
      (by simpa using hG [x])
  | succ n ih =>
    simp only [walkEff, abs_mul, abs_of_pos (holdEff_pos α u (t 0) x)]
    have hu0 : u ≤ t 0 := (ht.2 0).1.le
    have ht' : (fun i : Fin n => t i.succ) ∈ sector (t 0) T :=
      ⟨fun i j hij => ht.1 (Fin.succ_lt_succ_iff.mpr hij),
       fun i => ⟨ht.1 (Fin.succ_pos i), (ht.2 i.succ).2⟩⟩
    have hK := K_eff_bound_aRate α (mul_nonneg (pow_nonneg ha n) hC)
      (fun z hz => ih (ht.2 0).2.le ht' (fun w => hG (x :: w)) hz) hx
    calc holdEff α u (t 0) x * |K_eff α _ x|
        ≤ 1 * (aRate α * (aRate α ^ n * C)) :=
          mul_le_mul (holdEff_le_one α hu0 hx) hK (abs_nonneg _) zero_le_one
      _ = aRate α ^ (n + 1) * C := by rw [pow_succ']; ring

lemma walkEff_move_and_lip (α : ℝ) {T : ℝ} (n : ℕ) :
    (∀ {t : Fin n → ℝ} {u : ℝ}, 0 ≤ u → u ≤ T → t ∈ sector u T →
      ∀ {G₁ G₂ : List Y → ℝ}, Obs G₁ → Obs G₂ → ∀ {δ : ℝ}, 0 ≤ δ →
      (∀ z, |G₁ z - G₂ z| ≤ δ) → ∀ {x : Y}, RefreshPath.State x →
      |walkEff α T n t u G₁ x - walkEff α T n t u G₂ x| ≤ aRate α ^ n * δ) ∧
    (∀ {t : Fin n → ℝ} {u : ℝ}, 0 ≤ u → u ≤ T → t ∈ sector u T →
      ∀ {G : List Y → ℝ}, Obs G → ∀ {x y : Y}, RefreshPath.State x → RefreshPath.State y →
      |walkEff α T n t u G x - walkEff α T n t u G y| ≤ L_eff α T n * TothMixing.d1 x y) := by
  have ha := (aRate_pos α).le
  induction n with
  | zero =>
    constructor
    · intro t u _ huT _ G₁ G₂ _ _ δ _ h12 x hx
      simp only [walkEff, pow_zero, one_mul, ← mul_sub, abs_mul, abs_of_pos (holdEff_pos α u T x)]
      exact (mul_le_mul_of_nonneg_right (holdEff_le_one α huT hx) (abs_nonneg _)).trans
        (by simpa using h12 [x])
    · intro t u hu0 huT _ G hG x y hx hy
      have hd := d1_nonneg x y
      simp only [walkEff, L_eff]
      rw [show holdEff α u T x * G [x] - holdEff α u T y * G [y] =
        (holdEff α u T x - holdEff α u T y) * G [x] + holdEff α u T y * (G [x] - G [y]) by ring]
      have h1 : |(holdEff α u T x - holdEff α u T y) * G [x]| ≤ T * aRate α * TothMixing.d1 x y := by
        rw [abs_mul]
        have hTu : T - u ≤ T := by linarith
        calc |holdEff α u T x - holdEff α u T y| * |G [x]|
            ≤ ((T - u) * aRate α * TothMixing.d1 x y) * 1 :=
              mul_le_mul (holdEff_lip_d1 α huT hx hy) (hG.1 _) (abs_nonneg _) (by positivity)
          _ ≤ T * aRate α * TothMixing.d1 x y := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTu ha) hd
      have h2 : |holdEff α u T y * (G [x] - G [y])| ≤ TothMixing.d1 x y := by
        rw [abs_mul, abs_of_pos (holdEff_pos α u T y)]
        have hg : |G [x] - G [y]| ≤ TothMixing.d1 x y := by
          simpa using hG.2 1 (fun _ => x) (fun _ => y) (TothMixing.d1 x y) hd
            (fun _ i => abs_sub_le_d1 hx hy i)
        exact (mul_le_mul (holdEff_le_one α huT hy) hg (abs_nonneg _) zero_le_one).trans (by simp)
      calc |(holdEff α u T x - holdEff α u T y) * G [x] + holdEff α u T y * (G [x] - G [y])|
          ≤ |(holdEff α u T x - holdEff α u T y) * G [x]| + |holdEff α u T y * (G [x] - G [y])| :=
            abs_add_le _ _
        _ ≤ T * aRate α * TothMixing.d1 x y + TothMixing.d1 x y := add_le_add h1 h2
        _ = (T * aRate α + 1) * TothMixing.d1 x y := by ring
  | succ n ih =>
    obtain ⟨ih_move, ih_lip⟩ := ih
    have hmove : ∀ {t : Fin (n + 1) → ℝ} {u : ℝ}, 0 ≤ u → u ≤ T → t ∈ sector u T →
        ∀ {G₁ G₂ : List Y → ℝ}, Obs G₁ → Obs G₂ → ∀ {δ : ℝ}, 0 ≤ δ →
        (∀ z, |G₁ z - G₂ z| ≤ δ) → ∀ {x : Y}, RefreshPath.State x →
        |walkEff α T (n + 1) t u G₁ x - walkEff α T (n + 1) t u G₂ x| ≤ aRate α ^ (n + 1) * δ := by
      intro t u hu0 huT ht G₁ G₂ hG₁ hG₂ δ hδ h12 x hx
      simp only [walkEff, ← mul_sub, abs_mul, abs_of_pos (holdEff_pos α u (t 0) x)]
      have hu0' : u ≤ t 0 := (ht.2 0).1.le
      have ht0_nn : 0 ≤ t 0 := hu0.trans hu0'
      have ht0T : t 0 ≤ T := (ht.2 0).2.le
      have ht' : (fun i : Fin n => t i.succ) ∈ sector (t 0) T :=
        ⟨fun i j hij => ht.1 (Fin.succ_lt_succ_iff.mpr hij),
         fun i => ⟨ht.1 (Fin.succ_pos i), (ht.2 i.succ).2⟩⟩
      have hsub := K_eff_sub α (pow_nonneg ha n) (pow_nonneg ha n)
        (fun z hz => by
          have := walkEff_bound α ht0T ht' zero_le_one (G := preF G₁ x) (fun w => hG₁.1 (x :: w)) hz
          simpa using this)
        (fun z hz => by
          have := walkEff_bound α ht0T ht' zero_le_one (G := preF G₂ x) (fun w => hG₂.1 (x :: w)) hz
          simpa using this) hx
        (fun i => ⟨cut_int_of_lip (L_eff_nonneg α (hu0.trans huT) n)
            (fun z w hz hw => ih_lip ht0_nn ht0T ht' (preF_obs hG₁ x) hz hw) hx i,
          cut_int_of_lip (L_eff_nonneg α (hu0.trans huT) n)
            (fun z w hz hw => ih_lip ht0_nn ht0T ht' (preF_obs hG₂ x) hz hw) hx i⟩)
      rw [← hsub]
      have hK := K_eff_bound_aRate α (mul_nonneg (pow_nonneg ha n) hδ)
        (fun z hz => ih_move ht0_nn ht0T ht' (preF_obs hG₁ x) (preF_obs hG₂ x) hδ
          (fun w => h12 (x :: w)) hz) hx
      calc holdEff α u (t 0) x * |K_eff α _ x|
          ≤ 1 * (aRate α * (aRate α ^ n * δ)) :=
            mul_le_mul (holdEff_le_one α hu0' hx) hK (abs_nonneg _) zero_le_one
        _ = aRate α ^ (n + 1) * δ := by rw [pow_succ']; ring
    refine ⟨hmove, ?_⟩
    intro t u hu0 huT ht G hG x y hx hy
    have hd := d1_nonneg x y
    simp only [walkEff, L_eff]
    have ht0u : u ≤ t 0 := (ht.2 0).1.le
    have ht0T : t 0 ≤ T := (ht.2 0).2.le
    have ht0_nn : 0 ≤ t 0 := hu0.trans ht0u
    have ht' : (fun i : Fin n => t i.succ) ∈ sector (t 0) T :=
      ⟨fun i j hij => ht.1 (Fin.succ_lt_succ_iff.mpr hij),
       fun i => ⟨ht.1 (Fin.succ_pos i), (ht.2 i.succ).2⟩⟩
    set fx := walkEff α T n (fun i => t i.succ) (t 0) (preF G x)
    set fy := walkEff α T n (fun i => t i.succ) (t 0) (preF G y)
    rw [show holdEff α u (t 0) x * K_eff α fx x - holdEff α u (t 0) y * K_eff α fy y =
      (holdEff α u (t 0) x - holdEff α u (t 0) y) * K_eff α fx x +
      holdEff α u (t 0) y * (K_eff α fx x - K_eff α fy x) +
      holdEff α u (t 0) y * (K_eff α fy x - K_eff α fy y) by ring]
    have hfx_bd : ∀ z, RefreshPath.State z → |fx z| ≤ aRate α ^ n := fun z hz => by
      have := walkEff_bound α ht0T ht' zero_le_one (G := preF G x) (fun w => hG.1 (x :: w)) hz
      simpa [fx] using this
    have hfy_bd : ∀ z, RefreshPath.State z → |fy z| ≤ aRate α ^ n := fun z hz => by
      have := walkEff_bound α ht0T ht' zero_le_one (G := preF G y) (fun w => hG.1 (y :: w)) hz
      simpa [fy] using this
    have h1 : |(holdEff α u (t 0) x - holdEff α u (t 0) y) * K_eff α fx x| ≤
        T * aRate α * aRate α ^ (n + 1) * TothMixing.d1 x y := by
      rw [abs_mul]
      have htu : t 0 - u ≤ T := by linarith
      have hK := K_eff_bound_aRate α (pow_nonneg ha n) hfx_bd hx
      calc |holdEff α u (t 0) x - holdEff α u (t 0) y| * |K_eff α fx x|
          ≤ ((t 0 - u) * aRate α * TothMixing.d1 x y) * (aRate α * aRate α ^ n) :=
            mul_le_mul (holdEff_lip_d1 α ht0u hx hy) hK (abs_nonneg _) (by positivity)
        _ ≤ (T * aRate α * TothMixing.d1 x y) * (aRate α ^ (n + 1)) := by
            rw [← pow_succ']
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htu ha) hd) (pow_nonneg ha _)
        _ = T * aRate α * aRate α ^ (n + 1) * TothMixing.d1 x y := by ring
    have h2 : |holdEff α u (t 0) y * (K_eff α fx x - K_eff α fy x)| ≤
        aRate α ^ (n + 1) * TothMixing.d1 x y := by
      rw [abs_mul, abs_of_pos (holdEff_pos α u (t 0) y)]
      have hsub := K_eff_sub α (pow_nonneg ha n) (pow_nonneg ha n) hfx_bd hfy_bd hx
        (fun i => ⟨cut_int_of_lip (L_eff_nonneg α (hu0.trans huT) n)
            (fun z w hz hw => ih_lip ht0_nn ht0T ht' (preF_obs hG x) hz hw) hx i,
          cut_int_of_lip (L_eff_nonneg α (hu0.trans huT) n)
            (fun z w hz hw => ih_lip ht0_nn ht0T ht' (preF_obs hG y) hz hw) hx i⟩)
      rw [← hsub]
      have hdiff : ∀ z, RefreshPath.State z → |fx z - fy z| ≤ aRate α ^ n * TothMixing.d1 x y :=
        fun z hz => ih_move ht0_nn ht0T ht' (preF_obs hG x) (preF_obs hG y) hd
          (fun w => preF_dist hG hd (abs_sub_le_d1 hx hy) w) hz
      have hK := K_eff_bound_aRate α (mul_nonneg (pow_nonneg ha n) hd) hdiff hx
      calc holdEff α u (t 0) y * |K_eff α (fun z => fx z - fy z) x|
          ≤ 1 * (aRate α * (aRate α ^ n * TothMixing.d1 x y)) :=
            mul_le_mul (holdEff_le_one α ht0u hy) hK (abs_nonneg _) zero_le_one
        _ = aRate α ^ (n + 1) * TothMixing.d1 x y := by rw [pow_succ']; ring
    have h3 : |holdEff α u (t 0) y * (K_eff α fy x - K_eff α fy y)| ≤
        (3 / 2) * aRate α * (L_eff α T n + 2 * aRate α ^ n) * TothMixing.d1 x y := by
      rw [abs_mul, abs_of_pos (holdEff_pos α u (t 0) y)]
      have hK := K_eff_lip_d1 α (pow_nonneg ha n) (L_eff_nonneg α (hu0.trans huT) n) hfy_bd
        (fun z w hz hw => ih_lip ht0_nn ht0T ht' (preF_obs hG y) hz hw) hx hy
      exact (mul_le_mul (holdEff_le_one α ht0u hy) hK (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul])
    calc |(holdEff α u (t 0) x - holdEff α u (t 0) y) * K_eff α fx x +
            holdEff α u (t 0) y * (K_eff α fx x - K_eff α fy x) +
            holdEff α u (t 0) y * (K_eff α fy x - K_eff α fy y)|
        ≤ |(holdEff α u (t 0) x - holdEff α u (t 0) y) * K_eff α fx x| +
            |holdEff α u (t 0) y * (K_eff α fx x - K_eff α fy x)| +
            |holdEff α u (t 0) y * (K_eff α fy x - K_eff α fy y)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ T * aRate α * aRate α ^ (n + 1) * TothMixing.d1 x y +
            aRate α ^ (n + 1) * TothMixing.d1 x y +
            3 / 2 * aRate α * (L_eff α T n + 2 * aRate α ^ n) * TothMixing.d1 x y := by
          exact add_le_add (add_le_add h1 h2) h3
      _ = _ := by ring

lemma walkEff_move (α : ℝ) {T : ℝ} {n : ℕ} {t : Fin n → ℝ} {u : ℝ}
    (hu0 : 0 ≤ u) (huT : u ≤ T) (ht : t ∈ sector u T) {G₁ G₂ : List Y → ℝ}
    (hG₁ : Obs G₁) (hG₂ : Obs G₂) {δ : ℝ} (hδ : 0 ≤ δ)
    (h12 : ∀ z, |G₁ z - G₂ z| ≤ δ) {x : Y} (hx : RefreshPath.State x) :
    |walkEff α T n t u G₁ x - walkEff α T n t u G₂ x| ≤ aRate α ^ n * δ :=
  (walkEff_move_and_lip α n).1 hu0 huT ht hG₁ hG₂ hδ h12 hx

lemma walkEff_lip_d1 (α : ℝ) {T : ℝ} {n : ℕ} {t : Fin n → ℝ} {u : ℝ}
    (hu0 : 0 ≤ u) (huT : u ≤ T) (ht : t ∈ sector u T) {G : List Y → ℝ} (hG : Obs G)
    {x y : Y} (hx : RefreshPath.State x) (hy : RefreshPath.State y) :
    |walkEff α T n t u G x - walkEff α T n t u G y| ≤ L_eff α T n * TothMixing.d1 x y :=
  (walkEff_move_and_lip α n).2 hu0 huT ht hG hx hy

lemma walkEff_time_lip (α : ℝ) {T : ℝ} {n : ℕ} {t s : Fin n → ℝ} {u₁ u₂ : ℝ}
    (hu₁0 : 0 ≤ u₁) (hu₂0 : 0 ≤ u₂) (hu₁ : u₁ ≤ T) (hu₂ : u₂ ≤ T)
    (ht : t ∈ sector u₁ T) (hs : s ∈ sector u₂ T)
    {δ : ℝ} (hδ : 0 ≤ δ) (hu : |u₁ - u₂| ≤ δ) (hts : ∀ i, |t i - s i| ≤ δ)
    {G : List Y → ℝ} (hG : Obs G) {x : Y} (hx : RefreshPath.State x) :
    |walkEff α T n t u₁ G x - walkEff α T n s u₂ G x| ≤
      2 * ((n : ℝ) + 1) * aRate α ^ (n + 1) * δ := by
  have ha := (aRate_pos α).le
  induction n generalizing u₁ u₂ G x with
  | zero =>
    simp only [walkEff, Nat.cast_zero, zero_add, mul_one, pow_one, ← sub_mul, abs_mul]
    have hh := holdEff_lip_time α hu₁ hu₂ hx
    rw [sub_self, abs_zero, zero_add] at hh
    calc |holdEff α u₁ T x - holdEff α u₂ T x| * |G [x]|
        ≤ (|u₁ - u₂| * aRate α) * 1 := mul_le_mul hh (hG.1 [x]) (abs_nonneg _) (by positivity)
      _ ≤ (δ * aRate α) * 1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu ha) zero_le_one
      _ ≤ 2 * aRate α * δ := by nlinarith
  | succ n ih =>
    simp only [walkEff]
    have ht0u : u₁ ≤ t 0 := (ht.2 0).1.le
    have hs0u : u₂ ≤ s 0 := (hs.2 0).1.le
    have ht0T : t 0 ≤ T := (ht.2 0).2.le
    have hs0T : s 0 ≤ T := (hs.2 0).2.le
    have ht0_nn : 0 ≤ t 0 := hu₁0.trans ht0u
    have hs0_nn : 0 ≤ s 0 := hu₂0.trans hs0u
    have ht' : (fun i : Fin n => t i.succ) ∈ sector (t 0) T :=
      ⟨fun i j hij => ht.1 (Fin.succ_lt_succ_iff.mpr hij),
       fun i => ⟨ht.1 (Fin.succ_pos i), (ht.2 i.succ).2⟩⟩
    have hs' : (fun i : Fin n => s i.succ) ∈ sector (s 0) T :=
      ⟨fun i j hij => hs.1 (Fin.succ_lt_succ_iff.mpr hij),
       fun i => ⟨hs.1 (Fin.succ_pos i), (hs.2 i.succ).2⟩⟩
    set ft := walkEff α T n (fun i => t i.succ) (t 0) (preF G x)
    set fs := walkEff α T n (fun i => s i.succ) (s 0) (preF G x)
    rw [show holdEff α u₁ (t 0) x * K_eff α ft x - holdEff α u₂ (s 0) x * K_eff α fs x =
      (holdEff α u₁ (t 0) x - holdEff α u₂ (s 0) x) * K_eff α ft x +
      holdEff α u₂ (s 0) x * (K_eff α ft x - K_eff α fs x) by ring]
    have hft_bd : ∀ z, RefreshPath.State z → |ft z| ≤ aRate α ^ n := fun z hz => by
      have := walkEff_bound α ht0T ht' zero_le_one (G := preF G x) (fun w => hG.1 (x :: w)) hz
      simpa [ft] using this
    have hfs_bd : ∀ z, RefreshPath.State z → |fs z| ≤ aRate α ^ n := fun z hz => by
      have := walkEff_bound α hs0T hs' zero_le_one (G := preF G x) (fun w => hG.1 (x :: w)) hz
      simpa [fs] using this
    have h1 : |(holdEff α u₁ (t 0) x - holdEff α u₂ (s 0) x) * K_eff α ft x| ≤
        2 * aRate α ^ (n + 2) * δ := by
      rw [abs_mul]
      have hh := (holdEff_lip_time α ht0u hs0u hx).trans
        (mul_le_mul_of_nonneg_right (add_le_add (hts 0) hu) ha)
      have hK := K_eff_bound_aRate α (pow_nonneg ha n) hft_bd hx
      calc |holdEff α u₁ (t 0) x - holdEff α u₂ (s 0) x| * |K_eff α ft x|
          ≤ ((δ + δ) * aRate α) * (aRate α * aRate α ^ n) :=
            mul_le_mul hh hK (abs_nonneg _) (by positivity)
        _ = 2 * aRate α ^ (n + 2) * δ := by rw [pow_succ', pow_succ']; ring
    have h2 : |holdEff α u₂ (s 0) x * (K_eff α ft x - K_eff α fs x)| ≤
        2 * ((n : ℝ) + 1) * aRate α ^ (n + 2) * δ := by
      rw [abs_mul, abs_of_pos (holdEff_pos α u₂ (s 0) x)]
      have hsub := K_eff_sub α (pow_nonneg ha n) (pow_nonneg ha n) hft_bd hfs_bd hx
        (fun i => ⟨cut_int_of_lip (L_eff_nonneg α (hu₁0.trans hu₁) n)
            (fun z w hz hw => walkEff_lip_d1 α ht0_nn ht0T ht' (preF_obs hG x) hz hw) hx i,
          cut_int_of_lip (L_eff_nonneg α (hu₂0.trans hu₂) n)
            (fun z w hz hw => walkEff_lip_d1 α hs0_nn hs0T hs' (preF_obs hG x) hz hw) hx i⟩)
      rw [← hsub]
      have hdiff : ∀ z, RefreshPath.State z →
          |ft z - fs z| ≤ 2 * ((n : ℝ) + 1) * aRate α ^ (n + 1) * δ := fun z hz =>
        ih ht0_nn hs0_nn ht0T hs0T ht' hs' (hts 0) (fun i => hts i.succ) (preF_obs hG x) hz
      have hK := K_eff_bound_aRate α (by positivity) hdiff hx
      calc holdEff α u₂ (s 0) x * |K_eff α (fun z => ft z - fs z) x|
          ≤ 1 * (aRate α * (2 * ((n : ℝ) + 1) * aRate α ^ (n + 1) * δ)) :=
            mul_le_mul (holdEff_le_one α hs0u hx) hK (abs_nonneg _) zero_le_one
        _ = 2 * ((n : ℝ) + 1) * aRate α ^ (n + 2) * δ := by rw [pow_succ']; ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * aRate α ^ (n + 2) * δ + 2 * ((n : ℝ) + 1) * aRate α ^ (n + 2) * δ := by
          exact add_le_add h1 h2
      _ = 2 * (((n + 1 : ℕ) : ℝ) + 1) * aRate α ^ (n + 1 + 1) * δ := by push_cast; ring

lemma walkEff_cont_sector (α : ℝ) {T : ℝ} (hT : 0 < T) {n : ℕ}
    {F : (ℝ → Y) → ℝ} (hF : JL T F) {x : Y} (hx : RefreshPath.State x) :
    ContinuousOn (fun t : Fin n → ℝ => walkEff α T n t 0 (useF F t) x) (sector (n := n) 0 T) := by
  have ha := aRate_pos α
  let M : ℝ := aRate α ^ n + 2 * ((n : ℝ) + 1) * aRate α ^ (n + 1)
  have hM : 0 < M := by positivity
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / M, div_pos hε hM, fun s hs hdist => ?_⟩
  rw [Real.dist_eq]
  have hts : ∀ i, |s i - t i| ≤ dist s t := fun i => (dist_le_pi_dist s t i).trans_eq rfl
  have h1 := walkEff_move α le_rfl hT.le hs (useF_obs hF s) (useF_obs hF t) dist_nonneg
    (fun z => sectorTime hT hF hs ht dist_nonneg hts z) hx
  have h2 := walkEff_time_lip α le_rfl le_rfl hT.le hT.le hs ht dist_nonneg (by simp) hts (useF_obs hF t) hx
  have htot : |walkEff α T n s 0 (useF F s) x - walkEff α T n t 0 (useF F t) x| ≤ M * dist s t := by
    calc |walkEff α T n s 0 (useF F s) x - walkEff α T n t 0 (useF F t) x|
        = |(walkEff α T n s 0 (useF F s) x - walkEff α T n s 0 (useF F t) x) +
            (walkEff α T n s 0 (useF F t) x - walkEff α T n t 0 (useF F t) x)| := by ring_nf
      _ ≤ |walkEff α T n s 0 (useF F s) x - walkEff α T n s 0 (useF F t) x| +
            |walkEff α T n s 0 (useF F t) x - walkEff α T n t 0 (useF F t) x| := abs_add_le _ _
      _ ≤ aRate α ^ n * dist s t + 2 * ((n : ℝ) + 1) * aRate α ^ (n + 1) * dist s t := by
          exact add_le_add h1 h2
      _ = M * dist s t := by dsimp only [M]; ring
  calc |walkEff α T n s 0 (useF F s) x - walkEff α T n t 0 (useF F t) x|
      ≤ M * dist s t := htot
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

lemma pieceEff_bound (α : ℝ) {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (n : ℕ) {x : Y} (hx : RefreshPath.State x) :
    |pieceEff α T F n x| ≤ (aRate α * T) ^ n / (n.factorial : ℝ) := by
  unfold pieceEff
  have ha := (aRate_pos α).le
  have hint : IntegrableOn (fun t : Fin n → ℝ => walkEff α T n t 0 (useF F t) x) (sector (n := n) 0 T) := by
    refine IntegrableOn.of_bound (sectorVol_lt_top 0 T)
      ((walkEff_cont_sector α hT hF hx).aestronglyMeasurable (sectorMeas 0 T)) (aRate α ^ n) ?_
    rw [ae_restrict_iff' (sectorMeas 0 T)]
    exact ae_of_all _ fun t ht => (Real.norm_eq_abs _).le.trans (by
      have := walkEff_bound α hT.le ht zero_le_one (G := useF F t) (fun _ => hF.1 _) hx
      simpa using this)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle := setIntegral_mono_on hint.norm
    (integrableOn_const (C := aRate α ^ n) (hs := (sectorVol_lt_top 0 T).ne))
    (sectorMeas 0 T) (fun t ht => (Real.norm_eq_abs _).le.trans (by
      have := walkEff_bound α hT.le ht zero_le_one (G := useF F t) (fun _ => hF.1 _) hx
      simpa using this))
  rw [setIntegral_const, smul_eq_mul, Measure.real, sector_vol_eq n hT] at hle
  calc (∫ t in sector (n := n) 0 T, ‖walkEff α T n t 0 (useF F t) x‖)
      ≤ T ^ n / (n.factorial : ℝ) * aRate α ^ n := hle
    _ = (aRate α * T) ^ n / (n.factorial : ℝ) := by rw [mul_pow]; ring

end FerroBridge
