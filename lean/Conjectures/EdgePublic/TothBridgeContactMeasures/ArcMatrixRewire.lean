import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
import Conjectures.EdgePublic.TothBridgeContactMeasures.PermMenshov
import Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
import Conjectures.EdgePublic.TothBridgeContactMeasures.ArcCutGeometry

open scoped BigOperators Classical
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open Conjectures.EdgePublic.TothBridgeContactMeasures.PermMenshov
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open Conjectures.EdgePublic.TothBridgeContactMeasures.ArcCutGeometry

namespace Conjectures.EdgePublic.TothBridgeContactMeasures.ArcMatrixRewire

noncomputable section

/-- Generalized arc-pair deviation for a deterministic matrix `W : X d l → X d l → ℝ`. -/
def devMat_val (d l : ℕ) (W : TorusModel.X d l → TorusModel.X d l → ℝ)
    (η₀ w_same w_diff : ℝ) (A B : Finset (TorusModel.X d l)) : ℝ :=
  |(∑ x ∈ A, ∑ y ∈ B, W x y) -
    w_diff / η₀ ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 -
    w_same * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η₀)|

/-- Uniform-over-all-arcs matrix deviation for a permutation `σ`. -/
def arcDevMat (d l : ℕ) (σ : Equiv.Perm (TorusModel.X d l))
    (W : TorusModel.X d l → TorusModel.X d l → ℝ) (η₀ w_same w_diff : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x y : TorusModel.X d l, ∃ n k : ℕ,
    n ≤ TorusModel.len d l σ x ∧ k ≤ TorusModel.len d l σ y ∧
    v = devMat_val d l W η₀ w_same w_diff (arcP d l σ x n) (arcP d l σ y k)}

/-- Diagonal cut-segment weight sum of `W`. -/
def W_same_cut {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (W : TorusModel.X d l → TorusModel.X d l → ℝ) : ℝ :=
  ∑ j : Fin k, ∑ x ∈ CutSegmentQ26.inArc σ T hT j, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y

/-- Off-diagonal cut-segment weight sum of `W`. -/
def W_diff_cut {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (W : TorusModel.X d l → TorusModel.X d l → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
    ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y

section DeterministicMatrixBound

/-- Doubly-centered hollow decomposition of a hollow matrix `M : Fin k → Fin k → ℝ` (`k ≥ 4`). -/
private lemma hollow_doubly_centered_decomp {k : ℕ} (hk : 4 ≤ k) (M : Fin k → Fin k → ℝ)
    (hM_diag : ∀ i, M i i = 0) :
    let W_tot := ∑ i : Fin k, ∑ j : Fin k, M i j
    let μ := W_tot / ((k : ℝ) * ((k : ℝ) - 1))
    let r := fun i : Fin k => ∑ j : Fin k, M i j
    let c := fun j : Fin k => ∑ i : Fin k, M i j
    let α := fun i : Fin k => (((k : ℝ) - 1) * (r i - W_tot / (k : ℝ)) + (c i - W_tot / (k : ℝ))) / ((k : ℝ) * ((k : ℝ) - 2))
    let β := fun i : Fin k => ((r i - W_tot / (k : ℝ)) + ((k : ℝ) - 1) * (c i - W_tot / (k : ℝ))) / ((k : ℝ) * ((k : ℝ) - 2))
    let E := fun i j : Fin k => if i = j then 0 else M i j - μ - α i - β j
    (∑ i : Fin k, α i = 0) ∧
    (∑ j : Fin k, β j = 0) ∧
    (∀ i, E i i = 0) ∧
    (∀ i, ∑ j : Fin k, E i j = 0) ∧
    (∀ j, ∑ i : Fin k, E i j = 0) ∧
    (∀ i j, M i j = if i = j then 0 else μ + α i + β j + E i j) ∧
    (∑ i : Fin k, α i ^ 2 ≤ 8 / (k : ℝ) ^ 2 * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2)) ∧
    (∑ j : Fin k, β j ^ 2 ≤ 8 / (k : ℝ) ^ 2 * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2)) ∧
    (∑ i : Fin k, ∑ j : Fin k, E i j ^ 2 ≤
      4 * ∑ i : Fin k, ∑ j : Fin k, M i j ^ 2 + 8 / (k : ℝ) ^ 2 * W_tot ^ 2 +
      64 / (k : ℝ) * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2)) := by
  intro W_tot μ r c α β E
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk2 : (k : ℝ) - 2 ≠ 0 := by linarith
  have hsum_r : ∑ i : Fin k, r i = W_tot := rfl
  have hsum_c : ∑ j : Fin k, c j = W_tot := Finset.sum_comm
  have hsum_u : ∑ i : Fin k, (r i - W_tot / (k : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk0]; ring
  have hsum_v : ∑ i : Fin k, (c i - W_tot / (k : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk0]; ring
  have hsum_α : ∑ i : Fin k, α i = 0 := by
    dsimp only [α]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_u, hsum_v]
    simp
  have hsum_β : ∑ j : Fin k, β j = 0 := by
    dsimp only [β]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_u, hsum_v]
    simp
  have hE_diag : ∀ i, E i i = 0 := fun i => by simp [E]
  have hE_row : ∀ i, ∑ j : Fin k, E i j = 0 := fun i => by
    have hsplit : ∑ j : Fin k, E i j = ∑ j ∈ Finset.univ.erase i, (M i j - μ - α i - β j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hE_diag i, zero_add]
      refine Finset.sum_congr rfl fun j hj => by
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [E, hne]
    rw [hsplit]
    have hM_er : ∑ j ∈ Finset.univ.erase i, M i j = r i := by
      have := Finset.add_sum_erase (s := Finset.univ) (f := fun j => M i j) (Finset.mem_univ i)
      rw [hM_diag i, zero_add] at this; exact this
    have hβ_er : ∑ j ∈ Finset.univ.erase i, β j = -β i := by
      have := Finset.add_sum_erase (s := Finset.univ) (f := β) (Finset.mem_univ i)
      linarith [hsum_β]
    have hcard_er : ((Finset.univ.erase i).card : ℝ) = (k : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hM_er, hβ_er, hcard_er]
    dsimp only [μ, α, β]
    field_simp [hk0, hk1, hk2]; ring
  have hE_col : ∀ j, ∑ i : Fin k, E i j = 0 := fun j => by
    have hsplit : ∑ i : Fin k, E i j = ∑ i ∈ Finset.univ.erase j, (M i j - μ - α i - β j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hE_diag j, zero_add]
      refine Finset.sum_congr rfl fun i hi => by
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [E, hne]
    rw [hsplit]
    have hM_er : ∑ i ∈ Finset.univ.erase j, M i j = c j := by
      have := Finset.add_sum_erase (s := Finset.univ) (f := fun i => M i j) (Finset.mem_univ j)
      rw [hM_diag j, zero_add] at this; exact this
    have hα_er : ∑ i ∈ Finset.univ.erase j, α i = -α j := by
      have := Finset.add_sum_erase (s := Finset.univ) (f := α) (Finset.mem_univ j)
      linarith [hsum_α]
    have hcard_er : ((Finset.univ.erase j).card : ℝ) = (k : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hM_er, hα_er, hcard_er]
    dsimp only [μ, α, β]
    field_simp [hk0, hk1, hk2]; ring
  have hM_eq : ∀ i j, M i j = if i = j then 0 else μ + α i + β j + E i j := fun i j => by
    by_cases hij : i = j
    · subst hij; simp [hM_diag]
    · simp [E, hij]
  -- Second-moment bounds on `u`, `v`, `α`, `β`, `E`:
  have hu_sq : ∑ i : Fin k, (r i - W_tot / (k : ℝ)) ^ 2 ≤ ∑ i : Fin k, r i ^ 2 := by
    have hexp : ∀ i : Fin k, (r i - W_tot / (k : ℝ)) ^ 2 =
        r i ^ 2 - 2 * (W_tot / (k : ℝ)) * r i + (W_tot / (k : ℝ)) ^ 2 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_r,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : 0 ≤ W_tot ^ 2 / (k : ℝ) := by positivity
    have hid : -2 * (W_tot / (k : ℝ)) * W_tot + (k : ℝ) * (W_tot / (k : ℝ)) ^ 2 = -(W_tot ^ 2 / (k : ℝ)) := by
      field_simp [hk0]; ring
    linarith
  have hv_sq : ∑ i : Fin k, (c i - W_tot / (k : ℝ)) ^ 2 ≤ ∑ i : Fin k, c i ^ 2 := by
    have hexp : ∀ i : Fin k, (c i - W_tot / (k : ℝ)) ^ 2 =
        c i ^ 2 - 2 * (W_tot / (k : ℝ)) * c i + (W_tot / (k : ℝ)) ^ 2 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_c,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : 0 ≤ W_tot ^ 2 / (k : ℝ) := by positivity
    have hid : -2 * (W_tot / (k : ℝ)) * W_tot + (k : ℝ) * (W_tot / (k : ℝ)) ^ 2 = -(W_tot ^ 2 / (k : ℝ)) := by
      field_simp [hk0]; ring
    linarith
  have hα_sq : ∑ i : Fin k, α i ^ 2 ≤ 8 / (k : ℝ) ^ 2 * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) := by
    have hcoeff1 : 2 * ((k : ℝ) - 1) ^ 2 ≤ 8 * ((k : ℝ) - 2) ^ 2 := by nlinarith only [hk4]
    have hcoeff2 : 2 ≤ 8 * ((k : ℝ) - 2) ^ 2 := by nlinarith only [hk4]
    have hden_eq : 8 / (k : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 2)) ^ 2 = 8 * ((k : ℝ) - 2) ^ 2 := by
      field_simp [hk0]
    have hden_pos : 0 < ((k : ℝ) * ((k : ℝ) - 2)) ^ 2 := by positivity
    have hpt : ∀ i : Fin k, α i ^ 2 ≤
        8 / (k : ℝ) ^ 2 * ((r i - W_tot / (k : ℝ)) ^ 2 + (c i - W_tot / (k : ℝ)) ^ 2) := fun i => by
      dsimp only [α]
      set u := r i - W_tot / (k : ℝ)
      set v := c i - W_tot / (k : ℝ)
      have hnum : (((k : ℝ) - 1) * u + v) ^ 2 ≤ 2 * ((k : ℝ) - 1) ^ 2 * u ^ 2 + 2 * v ^ 2 := by
        nlinarith only [sq_nonneg (((k : ℝ) - 1) * u - v)]
      rw [div_pow, div_le_iff₀ hden_pos]
      have hmul : 8 / (k : ℝ) ^ 2 * (u ^ 2 + v ^ 2) * ((k : ℝ) * ((k : ℝ) - 2)) ^ 2 =
          8 * ((k : ℝ) - 2) ^ 2 * (u ^ 2 + v ^ 2) := by rw [← hden_eq]; ring
      rw [hmul]
      nlinarith only [hnum, hcoeff1, hcoeff2, sq_nonneg u, sq_nonneg v]
    calc ∑ i : Fin k, α i ^ 2
        ≤ ∑ i : Fin k, (8 / (k : ℝ) ^ 2 * ((r i - W_tot / (k : ℝ)) ^ 2 + (c i - W_tot / (k : ℝ)) ^ 2)) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = 8 / (k : ℝ) ^ 2 * ((∑ i : Fin k, (r i - W_tot / (k : ℝ)) ^ 2) + ∑ i : Fin k, (c i - W_tot / (k : ℝ)) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 8 / (k : ℝ) ^ 2 * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hu_sq hv_sq) (by positivity)
  have hβ_sq : ∑ j : Fin k, β j ^ 2 ≤ 8 / (k : ℝ) ^ 2 * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) := by
    have hcoeff1 : 2 * ((k : ℝ) - 1) ^ 2 ≤ 8 * ((k : ℝ) - 2) ^ 2 := by nlinarith only [hk4]
    have hcoeff2 : 2 ≤ 8 * ((k : ℝ) - 2) ^ 2 := by nlinarith only [hk4]
    have hden_eq : 8 / (k : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 2)) ^ 2 = 8 * ((k : ℝ) - 2) ^ 2 := by
      field_simp [hk0]
    have hden_pos : 0 < ((k : ℝ) * ((k : ℝ) - 2)) ^ 2 := by positivity
    have hpt : ∀ i : Fin k, β i ^ 2 ≤
        8 / (k : ℝ) ^ 2 * ((r i - W_tot / (k : ℝ)) ^ 2 + (c i - W_tot / (k : ℝ)) ^ 2) := fun i => by
      dsimp only [β]
      set u := r i - W_tot / (k : ℝ)
      set v := c i - W_tot / (k : ℝ)
      have hnum : (u + ((k : ℝ) - 1) * v) ^ 2 ≤ 2 * u ^ 2 + 2 * ((k : ℝ) - 1) ^ 2 * v ^ 2 := by
        nlinarith only [sq_nonneg (u - ((k : ℝ) - 1) * v)]
      rw [div_pow, div_le_iff₀ hden_pos]
      have hmul : 8 / (k : ℝ) ^ 2 * (u ^ 2 + v ^ 2) * ((k : ℝ) * ((k : ℝ) - 2)) ^ 2 =
          8 * ((k : ℝ) - 2) ^ 2 * (u ^ 2 + v ^ 2) := by rw [← hden_eq]; ring
      rw [hmul]
      nlinarith only [hnum, hcoeff1, hcoeff2, sq_nonneg u, sq_nonneg v]
    calc ∑ j : Fin k, β j ^ 2
        ≤ ∑ i : Fin k, (8 / (k : ℝ) ^ 2 * ((r i - W_tot / (k : ℝ)) ^ 2 + (c i - W_tot / (k : ℝ)) ^ 2)) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = 8 / (k : ℝ) ^ 2 * ((∑ i : Fin k, (r i - W_tot / (k : ℝ)) ^ 2) + ∑ i : Fin k, (c i - W_tot / (k : ℝ)) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 8 / (k : ℝ) ^ 2 * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hu_sq hv_sq) (by positivity)
  have hE_sq : ∑ i : Fin k, ∑ j : Fin k, E i j ^ 2 ≤
      4 * ∑ i : Fin k, ∑ j : Fin k, M i j ^ 2 + 8 / (k : ℝ) ^ 2 * W_tot ^ 2 +
      64 / (k : ℝ) * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) := by
    have hpt : ∀ i j : Fin k, E i j ^ 2 ≤ 4 * M i j ^ 2 + 4 * μ ^ 2 + 4 * α i ^ 2 + 4 * β j ^ 2 := fun i j => by
      dsimp only [E]; split_ifs
      · simp only [zero_pow (by norm_num : 2 ≠ 0)]; positivity
      · set a := M i j; set b := μ; set c1 := α i; set d1 := β j
        nlinarith only [sq_nonneg (a + b), sq_nonneg (c1 - d1), sq_nonneg ((a - b) + (c1 + d1))]
    calc ∑ i : Fin k, ∑ j : Fin k, E i j ^ 2
        ≤ ∑ i : Fin k, ∑ j : Fin k, (4 * M i j ^ 2 + 4 * μ ^ 2 + 4 * α i ^ 2 + 4 * β j ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = 4 * (∑ i : Fin k, ∑ j : Fin k, M i j ^ 2) + 4 * (k : ℝ) ^ 2 * μ ^ 2 +
          4 * (k : ℝ) * (∑ i : Fin k, α i ^ 2) + 4 * (k : ℝ) * (∑ j : Fin k, β j ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ 4 * ∑ i : Fin k, ∑ j : Fin k, M i j ^ 2 + 8 / (k : ℝ) ^ 2 * W_tot ^ 2 +
          64 / (k : ℝ) * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) := by
          have hμ_le : 4 * (k : ℝ) ^ 2 * μ ^ 2 ≤ 8 / (k : ℝ) ^ 2 * W_tot ^ 2 := by
            dsimp only [μ]
            rw [div_pow, mul_pow]
            have h1 : 4 * (k : ℝ) ^ 2 * (W_tot ^ 2 / ((k : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2)) =
                4 * W_tot ^ 2 / ((k : ℝ) - 1) ^ 2 := by field_simp [hk0, hk1]
            rw [h1]
            have h2 : (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) - 1) ^ 2 := by nlinarith only [hk4]
            have h3 : 4 / ((k : ℝ) - 1) ^ 2 ≤ 8 / (k : ℝ) ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
            calc 4 * W_tot ^ 2 / ((k : ℝ) - 1) ^ 2 = (4 / ((k : ℝ) - 1) ^ 2) * W_tot ^ 2 := by ring
              _ ≤ (8 / (k : ℝ) ^ 2) * W_tot ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
              _ = 8 / (k : ℝ) ^ 2 * W_tot ^ 2 := by ring
          have hα_mul : 4 * (k : ℝ) * (∑ i : Fin k, α i ^ 2) ≤
              32 / (k : ℝ) * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) := by
            calc _ ≤ 4 * (k : ℝ) * (8 / (k : ℝ) ^ 2 * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2)) :=
                  mul_le_mul_of_nonneg_left hα_sq (by positivity)
              _ = 32 / (k : ℝ) * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) := by field_simp [hk0]; ring
          have hβ_mul : 4 * (k : ℝ) * (∑ j : Fin k, β j ^ 2) ≤
              32 / (k : ℝ) * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) := by
            calc _ ≤ 4 * (k : ℝ) * (8 / (k : ℝ) ^ 2 * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2)) :=
                  mul_le_mul_of_nonneg_left hβ_sq (by positivity)
              _ = 32 / (k : ℝ) * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) := by field_simp [hk0]; ring
          have hsum_αβ : 4 * (k : ℝ) * (∑ i : Fin k, α i ^ 2) + 4 * (k : ℝ) * (∑ j : Fin k, β j ^ 2) ≤
              64 / (k : ℝ) * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) := by
            have := add_le_add hα_mul hβ_mul
            have h32 : 32 / (k : ℝ) * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) +
                32 / (k : ℝ) * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) =
                64 / (k : ℝ) * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) := by ring
            exact this.trans_eq h32
          calc 4 * (∑ i : Fin k, ∑ j : Fin k, M i j ^ 2) + 4 * (k : ℝ) ^ 2 * μ ^ 2 +
                4 * (k : ℝ) * (∑ i : Fin k, α i ^ 2) + 4 * (k : ℝ) * (∑ j : Fin k, β j ^ 2)
              = 4 * (∑ i : Fin k, ∑ j : Fin k, M i j ^ 2) + 4 * (k : ℝ) ^ 2 * μ ^ 2 +
                (4 * (k : ℝ) * (∑ i : Fin k, α i ^ 2) + 4 * (k : ℝ) * (∑ j : Fin k, β j ^ 2)) := by ring
            _ ≤ 4 * (∑ i : Fin k, ∑ j : Fin k, M i j ^ 2) + 8 / (k : ℝ) ^ 2 * W_tot ^ 2 +
                64 / (k : ℝ) * (∑ i : Fin k, r i ^ 2 + ∑ j : Fin k, c j ^ 2) := by
                exact add_le_add (add_le_add le_rfl hμ_le) hsum_αβ
  exact ⟨hsum_α, hsum_β, hE_diag, hE_row, hE_col, hM_eq, hα_sq, hβ_sq, hE_sq⟩

/-- Coarse bound on `devMat_val` when one of the two sets is small. -/
private lemma devMat_val_le_of_card_left {d l : ℕ}
    (W : TorusModel.X d l → TorusModel.X d l → ℝ) {K_cap η₀ w_same w_diff : ℝ}
    (hK : 0 ≤ K_cap) (hη_lo : 1 / 8 ≤ η₀) (hws : |w_same| ≤ K_cap) (hwd : |w_diff| ≤ K_cap)
    (hW_nn : ∀ x y, 0 ≤ W x y) (hW_row : ∀ x, ∑ y : TorusModel.X d l, W x y ≤ K_cap / (TorusModel.V d l : ℝ))
    (A B : Finset (TorusModel.X d l)) :
    devMat_val d l W η₀ w_same w_diff A B ≤ 73 * K_cap * ((A.card : ℝ) / (TorusModel.V d l : ℝ)) := by
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hη_pos : 0 < η₀ := by linarith
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
    simp [TorusModel.X, TorusModel.V, ZMod.card]
  have hB_le : (B.card : ℝ) / (TorusModel.V d l : ℝ) ≤ 1 := by
    rw [div_le_one hV_pos]; exact_mod_cast (Finset.card_le_univ B).trans_eq hcardV
  have hAB_le : ((A ∩ B).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hW_le : |∑ x ∈ A, ∑ y ∈ B, W x y| ≤ K_cap * ((A.card : ℝ) / (TorusModel.V d l : ℝ)) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hW_nn _ _)]
    calc ∑ x ∈ A, ∑ y ∈ B, W x y
        ≤ ∑ x ∈ A, ∑ y : TorusModel.X d l, W x y :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg (fun y => hW_nn x y)
      _ ≤ ∑ _x ∈ A, (K_cap / (TorusModel.V d l : ℝ)) := Finset.sum_le_sum fun x _ => hW_row x
      _ = K_cap * ((A.card : ℝ) / (TorusModel.V d l : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hinv8 : 1 / η₀ ≤ 8 := by rw [div_le_iff₀ hη_pos]; linarith
  have hinv64 : 1 / η₀ ^ 2 ≤ 64 := by
    have : 1 / η₀ ^ 2 = (1 / η₀) ^ 2 := by ring
    rw [this]; nlinarith [div_nonneg zero_le_one hη_pos.le]
  have h2 : |w_diff / η₀ ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2| ≤
      64 * K_cap * ((A.card : ℝ) / (TorusModel.V d l : ℝ)) := by
    have hrew : w_diff / η₀ ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 =
        w_diff * (1 / η₀ ^ 2) * ((A.card : ℝ) / (TorusModel.V d l : ℝ)) * ((B.card : ℝ) / (TorusModel.V d l : ℝ)) := by
      field_simp [hV_pos.ne', hη_pos.ne']
    rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / η₀ ^ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (A.card : ℝ) / (TorusModel.V d l : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (B.card : ℝ) / (TorusModel.V d l : ℝ))]
    calc |w_diff| * (1 / η₀ ^ 2) * ((A.card : ℝ) / (TorusModel.V d l : ℝ)) * ((B.card : ℝ) / (TorusModel.V d l : ℝ))
        ≤ K_cap * 64 * ((A.card : ℝ) / (TorusModel.V d l : ℝ)) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hwd hinv64 (by positivity) hK) (by positivity))
            hB_le (by positivity) (by positivity)
      _ = 64 * K_cap * ((A.card : ℝ) / (TorusModel.V d l : ℝ)) := by ring
  have h3 : |w_same * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η₀)| ≤
      8 * K_cap * ((A.card : ℝ) / (TorusModel.V d l : ℝ)) := by
    have hrew : w_same * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η₀) =
        w_same * (1 / η₀) * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ)) := by ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / η₀),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ))]
    have hfrac : ((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) ≤ (A.card : ℝ) / (TorusModel.V d l : ℝ) :=
      div_le_div_of_nonneg_right hAB_le hV_pos.le
    calc |w_same| * (1 / η₀) * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ))
        ≤ K_cap * 8 * ((A.card : ℝ) / (TorusModel.V d l : ℝ)) :=
          mul_le_mul (mul_le_mul hws hinv8 (by positivity) hK) hfrac (by positivity) (by positivity)
      _ = 8 * K_cap * ((A.card : ℝ) / (TorusModel.V d l : ℝ)) := by ring
  unfold devMat_val
  have ht1 := abs_sub ((∑ x ∈ A, ∑ y ∈ B, W x y) - w_diff / η₀ ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2)
    (w_same * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η₀))
  have ht2 := abs_sub (∑ x ∈ A, ∑ y ∈ B, W x y) (w_diff / η₀ ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2)
  linarith

private lemma devMat_val_le_of_card_right {d l : ℕ}
    (W : TorusModel.X d l → TorusModel.X d l → ℝ) {K_cap η₀ w_same w_diff : ℝ}
    (hK : 0 ≤ K_cap) (hη_lo : 1 / 8 ≤ η₀) (hws : |w_same| ≤ K_cap) (hwd : |w_diff| ≤ K_cap)
    (hW_nn : ∀ x y, 0 ≤ W x y) (hW_col : ∀ y, ∑ x : TorusModel.X d l, W x y ≤ K_cap / (TorusModel.V d l : ℝ))
    (A B : Finset (TorusModel.X d l)) :
    devMat_val d l W η₀ w_same w_diff A B ≤ 73 * K_cap * ((B.card : ℝ) / (TorusModel.V d l : ℝ)) := by
  have hsym : devMat_val d l W η₀ w_same w_diff A B =
      devMat_val d l (fun y x => W x y) η₀ w_same w_diff B A := by
    unfold devMat_val
    rw [Finset.sum_comm, Finset.inter_comm]
    congr 1; ring
  rw [hsym]
  exact devMat_val_le_of_card_left (fun y x => W x y) hK hη_lo hws hwd (fun y x => hW_nn x y) hW_col B A

/-- Trimming bound: replacing `A ⊇ A'`, `B ⊇ B'` changes `devMat_val` by at most
    `73 * K_cap * (|A \ A'|/V + |B \ B'|/V)`. -/
private lemma devMat_val_trim_le {d l : ℕ}
    (W : TorusModel.X d l → TorusModel.X d l → ℝ) {K_cap η₀ w_same w_diff : ℝ}
    (hK : 0 ≤ K_cap) (hη_lo : 1 / 8 ≤ η₀) (hws : |w_same| ≤ K_cap) (hwd : |w_diff| ≤ K_cap)
    (hW_nn : ∀ x y, 0 ≤ W x y)
    (hW_row : ∀ x, ∑ y : TorusModel.X d l, W x y ≤ K_cap / (TorusModel.V d l : ℝ))
    (hW_col : ∀ y, ∑ x : TorusModel.X d l, W x y ≤ K_cap / (TorusModel.V d l : ℝ))
    {A A' B B' : Finset (TorusModel.X d l)} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    devMat_val d l W η₀ w_same w_diff A B ≤
      devMat_val d l W η₀ w_same w_diff A' B' +
      73 * K_cap * (((A \ A').card : ℝ) / (TorusModel.V d l : ℝ) + ((B \ B').card : ℝ) / (TorusModel.V d l : ℝ)) := by
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hη_pos : 0 < η₀ := by linarith
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
    simp [TorusModel.X, TorusModel.V, ZMod.card]
  have hA_part : A = A' ∪ (A \ A') := (Finset.union_sdiff_of_subset hA).symm
  have hB_part : B = B' ∪ (B \ B') := (Finset.union_sdiff_of_subset hB).symm
  have hA_disj : Disjoint A' (A \ A') := Finset.disjoint_sdiff
  have hB_disj : Disjoint B' (B \ B') := Finset.disjoint_sdiff
  have hW_diff : |(∑ x ∈ A, ∑ y ∈ B, W x y) - (∑ x ∈ A', ∑ y ∈ B', W x y)| ≤
      K_cap * (((A \ A').card : ℝ) / (TorusModel.V d l : ℝ) + ((B \ B').card : ℝ) / (TorusModel.V d l : ℝ)) := by
    have hsplit : ∑ x ∈ A, ∑ y ∈ B, W x y =
        (∑ x ∈ A', ∑ y ∈ B', W x y) + (∑ x ∈ A \ A', ∑ y ∈ B, W x y) + (∑ x ∈ A', ∑ y ∈ B \ B', W x y) := by
      have h1 : ∑ x ∈ A, ∑ y ∈ B, W x y = (∑ x ∈ A', ∑ y ∈ B, W x y) + ∑ x ∈ A \ A', ∑ y ∈ B, W x y := by
        rw [← Finset.sum_union hA_disj, Finset.union_sdiff_of_subset hA]
      have h2 : ∑ x ∈ A', ∑ y ∈ B, W x y = (∑ x ∈ A', ∑ y ∈ B', W x y) + ∑ x ∈ A', ∑ y ∈ B \ B', W x y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by
          rw [← Finset.sum_union hB_disj, Finset.union_sdiff_of_subset hB]
      linarith
    rw [hsplit, show (∑ x ∈ A', ∑ y ∈ B', W x y) + (∑ x ∈ A \ A', ∑ y ∈ B, W x y) + (∑ x ∈ A', ∑ y ∈ B \ B', W x y) -
        (∑ x ∈ A', ∑ y ∈ B', W x y) = (∑ x ∈ A \ A', ∑ y ∈ B, W x y) + (∑ x ∈ A', ∑ y ∈ B \ B', W x y) by ring]
    rw [abs_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hW_nn _ _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hW_nn _ _))]
    have h1 : ∑ x ∈ A \ A', ∑ y ∈ B, W x y ≤ K_cap * (((A \ A').card : ℝ) / (TorusModel.V d l : ℝ)) := by
      calc _ ≤ ∑ x ∈ A \ A', ∑ y : TorusModel.X d l, W x y :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg (fun y => hW_nn x y)
        _ ≤ ∑ _x ∈ A \ A', (K_cap / (TorusModel.V d l : ℝ)) := Finset.sum_le_sum fun x _ => hW_row x
        _ = K_cap * (((A \ A').card : ℝ) / (TorusModel.V d l : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ∑ x ∈ A', ∑ y ∈ B \ B', W x y ≤ K_cap * (((B \ B').card : ℝ) / (TorusModel.V d l : ℝ)) := by
      rw [Finset.sum_comm]
      calc _ ≤ ∑ y ∈ B \ B', ∑ x : TorusModel.X d l, W x y :=
            Finset.sum_le_sum fun y _ => Finset.sum_le_univ_sum_of_nonneg (fun x => hW_nn x y)
        _ ≤ ∑ _y ∈ B \ B', (K_cap / (TorusModel.V d l : ℝ)) := Finset.sum_le_sum fun y _ => hW_col y
        _ = K_cap * (((B \ B').card : ℝ) / (TorusModel.V d l : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hcard_A : (A.card : ℝ) = (A'.card : ℝ) + ((A \ A').card : ℝ) := by
    have := Finset.card_union_of_disjoint hA_disj; rw [← hA_part] at this; exact_mod_cast this
  have hcard_B : (B.card : ℝ) = (B'.card : ℝ) + ((B \ B').card : ℝ) := by
    have := Finset.card_union_of_disjoint hB_disj; rw [← hB_part] at this; exact_mod_cast this
  have hA'_le : (A'.card : ℝ) / (TorusModel.V d l : ℝ) ≤ 1 := by
    rw [div_le_one hV_pos]; exact_mod_cast (Finset.card_le_univ A').trans_eq hcardV
  have hB_le : (B.card : ℝ) / (TorusModel.V d l : ℝ) ≤ 1 := by
    rw [div_le_one hV_pos]; exact_mod_cast (Finset.card_le_univ B).trans_eq hcardV
  have hinv8 : 1 / η₀ ≤ 8 := by rw [div_le_iff₀ hη_pos]; linarith
  have hinv64 : 1 / η₀ ^ 2 ≤ 64 := by
    have : 1 / η₀ ^ 2 = (1 / η₀) ^ 2 := by ring
    rw [this]; nlinarith [div_nonneg zero_le_one hη_pos.le]
  have hprod_diff : |w_diff / η₀ ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 -
      w_diff / η₀ ^ 2 * (A'.card : ℝ) * (B'.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2| ≤
      64 * K_cap * (((A \ A').card : ℝ) / (TorusModel.V d l : ℝ) + ((B \ B').card : ℝ) / (TorusModel.V d l : ℝ)) := by
    set F : ℝ := (((A \ A').card : ℝ) / (TorusModel.V d l : ℝ)) * ((B.card : ℝ) / (TorusModel.V d l : ℝ)) +
        ((A'.card : ℝ) / (TorusModel.V d l : ℝ)) * (((B \ B').card : ℝ) / (TorusModel.V d l : ℝ))
    have hrew : w_diff / η₀ ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 -
        w_diff / η₀ ^ 2 * (A'.card : ℝ) * (B'.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 =
        w_diff * (1 / η₀ ^ 2) * F := by
      dsimp only [F]; rw [hcard_A, hcard_B]; field_simp [hV_pos.ne', hη_pos.ne']; ring
    have hF_nn : 0 ≤ F := by
      exact add_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hV_pos.le) (div_nonneg (Nat.cast_nonneg _) hV_pos.le))
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hV_pos.le) (div_nonneg (Nat.cast_nonneg _) hV_pos.le))
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg η₀)), abs_of_nonneg hF_nn]
    have hsum_le : F ≤ ((A \ A').card : ℝ) / (TorusModel.V d l : ℝ) + ((B \ B').card : ℝ) / (TorusModel.V d l : ℝ) := by
      dsimp only [F]
      nlinarith only [hA'_le, hB_le, div_nonneg (Nat.cast_nonneg (A \ A').card) hV_pos.le,
        div_nonneg (Nat.cast_nonneg (B \ B').card) hV_pos.le]
    calc |w_diff| * (1 / η₀ ^ 2) * F
        ≤ (K_cap * 64) * (((A \ A').card : ℝ) / (TorusModel.V d l : ℝ) + ((B \ B').card : ℝ) / (TorusModel.V d l : ℝ)) :=
          mul_le_mul (mul_le_mul hwd hinv64 (div_nonneg zero_le_one (sq_nonneg η₀)) hK) hsum_le hF_nn
            (mul_nonneg hK (by norm_num))
      _ = 64 * K_cap * (((A \ A').card : ℝ) / (TorusModel.V d l : ℝ) + ((B \ B').card : ℝ) / (TorusModel.V d l : ℝ)) := by ring
  have hinter_diff : |w_same * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η₀) -
      w_same * (((A' ∩ B').card : ℝ) / (TorusModel.V d l : ℝ) / η₀)| ≤
      8 * K_cap * (((A \ A').card : ℝ) / (TorusModel.V d l : ℝ) + ((B \ B').card : ℝ) / (TorusModel.V d l : ℝ)) := by
    have hsub : A' ∩ B' ⊆ A ∩ B := Finset.inter_subset_inter hA hB
    have hsdiff_sub : (A ∩ B) \ (A' ∩ B') ⊆ (A \ A') ∪ (B \ B') := fun z hz => by
      rcases Finset.mem_sdiff.mp hz with ⟨hzAB, hzNot⟩
      rcases Finset.mem_inter.mp hzAB with ⟨hzA, hzB⟩
      by_cases h1 : z ∈ A'
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzB, fun h2 => hzNot (Finset.mem_inter.mpr ⟨h1, h2⟩)⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzA, h1⟩)
    have hcard_inter : ((A ∩ B).card : ℝ) - ((A' ∩ B').card : ℝ) ≤ ((A \ A').card : ℝ) + ((B \ B').card : ℝ) := by
      have h1 : (A ∩ B).card = (A' ∩ B').card + ((A ∩ B) \ (A' ∩ B')).card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
      have h2 : ((A ∩ B) \ (A' ∩ B')).card ≤ (A \ A').card + (B \ B').card :=
        (Finset.card_le_card hsdiff_sub).trans (Finset.card_union_le _ _)
      have h1r : ((A ∩ B).card : ℝ) = ((A' ∩ B').card : ℝ) + (((A ∩ B) \ (A' ∩ B')).card : ℝ) := by exact_mod_cast h1
      have h2r : (((A ∩ B) \ (A' ∩ B')).card : ℝ) ≤ ((A \ A').card : ℝ) + ((B \ B').card : ℝ) := by exact_mod_cast h2
      linarith
    have hcard_nn : 0 ≤ ((A ∩ B).card : ℝ) - ((A' ∩ B').card : ℝ) := by
      have : (A' ∩ B').card ≤ (A ∩ B).card := Finset.card_le_card hsub
      have : ((A' ∩ B').card : ℝ) ≤ ((A ∩ B).card : ℝ) := by exact_mod_cast this
      linarith
    have hrew : w_same * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η₀) -
        w_same * (((A' ∩ B').card : ℝ) / (TorusModel.V d l : ℝ) / η₀) =
        w_same * (1 / η₀) * ((((A ∩ B).card : ℝ) - ((A' ∩ B').card : ℝ)) / (TorusModel.V d l : ℝ)) := by ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / η₀),
      abs_of_nonneg (div_nonneg hcard_nn hV_pos.le)]
    have hdiv : (((A ∩ B).card : ℝ) - ((A' ∩ B').card : ℝ)) / (TorusModel.V d l : ℝ) ≤
        ((A \ A').card : ℝ) / (TorusModel.V d l : ℝ) + ((B \ B').card : ℝ) / (TorusModel.V d l : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hcard_inter hV_pos.le
    calc _ ≤ (K_cap * 8) * (((A \ A').card : ℝ) / (TorusModel.V d l : ℝ) + ((B \ B').card : ℝ) / (TorusModel.V d l : ℝ)) :=
          mul_le_mul (mul_le_mul hws hinv8 (by positivity) hK) hdiv (by positivity) (by positivity)
      _ = _ := by ring
  unfold devMat_val
  set x1 := ∑ x ∈ A, ∑ y ∈ B, W x y
  set x2 := w_diff / η₀ ^ 2 * (A.card : ℝ) * (B.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2
  set x3 := w_same * (((A ∩ B).card : ℝ) / (TorusModel.V d l : ℝ) / η₀)
  set y1 := ∑ x ∈ A', ∑ y ∈ B', W x y
  set y2 := w_diff / η₀ ^ 2 * (A'.card : ℝ) * (B'.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2
  set y3 := w_same * (((A' ∩ B').card : ℝ) / (TorusModel.V d l : ℝ) / η₀)
  have htri : |x1 - x2 - x3| ≤ |y1 - y2 - y3| + |(x1 - y1) - (x2 - y2) - (x3 - y3)| := by
    have := abs_add_le (y1 - y2 - y3) ((x1 - y1) - (x2 - y2) - (x3 - y3))
    rwa [show (y1 - y2 - y3) + ((x1 - y1) - (x2 - y2) - (x3 - y3)) = x1 - x2 - x3 by ring] at this
  have htri2 := abs_sub ((x1 - y1) - (x2 - y2)) (x3 - y3)
  have htri3 := abs_sub (x1 - y1) (x2 - y2)
  linarith

/-- Cauchy-Schwarz for 11 real numbers. -/
private lemma sq_sum11_le (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℝ) :
    (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11) ^ 2 ≤
      11 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2 + a7 ^ 2 + a8 ^ 2 + a9 ^ 2 + a10 ^ 2 + a11 ^ 2) := by
  let v : Fin 11 → ℝ := ![a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 11))) (f := v)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hcs
  simpa [v, Fin.sum_univ_succ, add_assoc] using hcs

private def M1_of {k : ℕ} (f : Fin k → ℝ) (π : Equiv.Perm (Fin k)) : ℝ :=
  sSup {v : ℝ | ∃ (x : Fin k) (m : ℕ), m ≤ lenK k π x ∧ v = |∑ r ∈ Finset.range m, f ((π ^ r) x)|}

private def M2_of {k : ℕ} (E : Fin k → Fin k → ℝ) (π : Equiv.Perm (Fin k)) : ℝ :=
  sSup {v : ℝ | ∃ (x y : Fin k) (m₁ m₂ : ℕ), m₁ ≤ lenK k π x ∧ m₂ ≤ lenK k π y ∧
    v = |∑ r₁ ∈ Finset.range m₁, ∑ r₂ ∈ Finset.range m₂, E ((π ^ r₁) x) ((π ^ r₂) y)|}

private lemma M1_of_ge {k : ℕ} (f : Fin k → ℝ) (π : Equiv.Perm (Fin k)) (x : Fin k) (m : ℕ)
    (hm : m ≤ lenK k π x) :
    |∑ r ∈ Finset.range m, f ((π ^ r) x)| ≤ M1_of f π := by
  have hbdd : BddAbove {v : ℝ | ∃ (x : Fin k) (m : ℕ), m ≤ lenK k π x ∧ v = |∑ r ∈ Finset.range m, f ((π ^ r) x)|} := by
    refine ⟨∑ j : Fin k, |f j|, ?_⟩
    rintro v ⟨x₀, m₀, hm₀, rfl⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_image (f := fun j => |f j|) (g := fun r => (π ^ r) x₀) (injOn_pow_range_of_le_lenK π x₀ m₀ hm₀)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
  exact le_csSup hbdd ⟨x, m, hm, rfl⟩

private lemma M1_of_nonneg {k : ℕ} (f : Fin k → ℝ) (π : Equiv.Perm (Fin k)) : 0 ≤ M1_of f π :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hv⟩ => hv ▸ abs_nonneg _

private lemma M2_of_ge {k : ℕ} (E : Fin k → Fin k → ℝ) (π : Equiv.Perm (Fin k))
    (x y : Fin k) (m₁ m₂ : ℕ) (hm₁ : m₁ ≤ lenK k π x) (hm₂ : m₂ ≤ lenK k π y) :
    |∑ r₁ ∈ Finset.range m₁, ∑ r₂ ∈ Finset.range m₂, E ((π ^ r₁) x) ((π ^ r₂) y)| ≤ M2_of E π := by
  have hbdd : BddAbove {v : ℝ | ∃ (x y : Fin k) (m₁ m₂ : ℕ), m₁ ≤ lenK k π x ∧ m₂ ≤ lenK k π y ∧
      v = |∑ r₁ ∈ Finset.range m₁, ∑ r₂ ∈ Finset.range m₂, E ((π ^ r₁) x) ((π ^ r₂) y)|} := by
    refine ⟨∑ i : Fin k, ∑ j : Fin k, |E i j|, ?_⟩
    rintro v ⟨x₀, y₀, a₁, a₂, ha₁, ha₂, rfl⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun r₁ _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hi1 := injOn_pow_range_of_le_lenK π x₀ a₁ ha₁
    have hi2 := injOn_pow_range_of_le_lenK π y₀ a₂ ha₂
    calc ∑ r₁ ∈ Finset.range a₁, ∑ r₂ ∈ Finset.range a₂, |E ((π ^ r₁) x₀) ((π ^ r₂) y₀)|
        = ∑ i ∈ (Finset.range a₁).image (fun r => (π ^ r) x₀),
            ∑ j ∈ (Finset.range a₂).image (fun r => (π ^ r) y₀), |E i j| := by
          rw [Finset.sum_image (f := fun i => ∑ j ∈ (Finset.range a₂).image (fun r => (π ^ r) y₀), |E i j|)
            (g := fun r => (π ^ r) x₀) hi1]
          refine Finset.sum_congr rfl fun r₁ _ =>
            (Finset.sum_image (f := fun j => |E ((π ^ r₁) x₀) j|) (g := fun r => (π ^ r) y₀) hi2).symm
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, |E i j| :=
          (Finset.sum_le_sum fun i _ => Finset.sum_le_univ_sum_of_nonneg (fun j => abs_nonneg (E i j))).trans
            (Finset.sum_le_univ_sum_of_nonneg (fun i => Finset.sum_nonneg fun j _ => abs_nonneg (E i j)))
  exact le_csSup hbdd ⟨x, y, m₁, m₂, hm₁, hm₂, rfl⟩

private lemma M2_of_nonneg {k : ℕ} (E : Fin k → Fin k → ℝ) (π : Equiv.Perm (Fin k)) : 0 ≤ M2_of E π :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hv⟩ => hv ▸ abs_nonneg _

/-- Off-diagonal cut-arc bound factored out of `arcDevMat_pt_le` for fast typechecking. -/
private lemma arcDevMat_off_bound {d l k : ℕ} (hk : 16 ≤ k)
    (σ : Equiv.Perm (TorusModel.X d l)) (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (W : TorusModel.X d l → TorusModel.X d l → ℝ)
    {K_cap η₀ w_diff : ℝ} (hK : 1 ≤ K_cap) (hη_lo : 1 / 8 ≤ η₀) (hwd : |w_diff| ≤ K_cap)
    (α_vec β_vec : Fin k → ℝ) (E_mat : Fin k → Fin k → ℝ)
    (hWd_nn : 0 ≤ W_diff_cut σ T hT W) (hWd_le : W_diff_cut σ T hT W ≤ K_cap)
    (hE_diag : ∀ i, E_mat i i = 0)
    (hM_eq : ∀ i j,
      (if i = j then (0 : ℝ) else ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y) =
        if i = j then 0 else W_diff_cut σ T hT W / ((k : ℝ) * ((k : ℝ) - 1)) + α_vec i + β_vec j + E_mat i j)
    (π : Equiv.Perm (Fin k)) (i₁ i₂ : Fin k) (m₁ m₂ : ℕ)
    (hm₁ : m₁ ≤ lenK k π i₁) (hm₂ : m₂ ≤ lenK k π i₂) :
    let sw : Fin k → ℝ := CutSegmentQ26.segWeight σ T hT
    let cm : ℝ := CutSegmentQ26.cutMass σ T hT
    let Wd : ℝ := W_diff_cut σ T hT W
    let δ_sw : Fin k → ℝ := fun j => sw j - cm / (k : ℝ)
    let M_mat : Fin k → Fin k → ℝ := fun i j =>
      if i = j then 0 else ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y
    let S₁ : Finset (Fin k) := (Finset.range m₁).image (fun r => (π ^ r) i₁)
    let S₂ : Finset (Fin k) := (Finset.range m₂).image (fun r => (π ^ r) i₂)
    let A' : Finset (TorusModel.X d l) := S₁.biUnion (CutSegmentQ26.inArc σ T hT)
    let B' : Finset (TorusModel.X d l) := S₂.biUnion (CutSegmentQ26.inArc σ T hT)
    |(∑ i ∈ S₁, ∑ j ∈ S₂, M_mat i j) -
        w_diff / η₀ ^ 2 * (A'.card : ℝ) * (B'.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2| ≤
      2 * K_cap / (k : ℝ) + |Wd - w_diff| + 72 * K_cap * |cm - η₀| + 72 * K_cap * M1_of δ_sw π +
      2 * (k : ℝ) * M1_of α_vec π + 2 * (k : ℝ) * M1_of β_vec π + M2_of E_mat π := by
  intro sw cm Wd δ_sw M_mat S₁ S₂ A' B'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hη_pos : 0 < η₀ := by linarith
  have hK_nn : 0 ≤ K_cap := by linarith
  have hinv8 : 1 / η₀ ≤ 8 := by rw [div_le_iff₀ hη_pos]; linarith
  have hdisj : ∀ S : Finset (Fin k), Set.PairwiseDisjoint (S : Set (Fin k)) (CutSegmentQ26.inArc σ T hT) :=
    fun _ a _ b _ hab => CutSegmentQ26.inArc_disjoint σ T hT hab
  have hinj1 := injOn_pow_range_of_le_lenK π i₁ m₁ hm₁
  have hinj2 := injOn_pow_range_of_le_lenK π i₂ m₂ hm₂
  have hsum_S1 : ∀ f : Fin k → ℝ, |∑ j ∈ S₁, f j| ≤ M1_of f π := fun f => by
    rw [Finset.sum_image hinj1]; exact M1_of_ge f π i₁ m₁ hm₁
  have hsum_S2 : ∀ f : Fin k → ℝ, |∑ j ∈ S₂, f j| ≤ M1_of f π := fun f => by
    rw [Finset.sum_image hinj2]; exact M1_of_ge f π i₂ m₂ hm₂
  have hsum_S12 : ∀ f : Fin k → ℝ, |∑ j ∈ S₁ ∩ S₂, f j| ≤ 2 * M1_of f π := fun f =>
    abs_sum_inter_cycle_arcs_le π f i₁ i₂ m₁ m₂ hm₁ hm₂
  have hS1_card_le : (S₁.card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S₁).trans_eq (Fintype.card_fin k)
  have hS2_card_le : (S₂.card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S₂).trans_eq (Fintype.card_fin k)
  have hS12_card_le : ((S₁ ∩ S₂).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (S₁ ∩ S₂)).trans_eq (Fintype.card_fin k)
  have hA'_frac : (A'.card : ℝ) / (TorusModel.V d l : ℝ) = ∑ j ∈ S₁, sw j := by
    rw [Finset.card_biUnion (hdisj S₁), Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by rw [CutSegmentQ26.card_inArc]; rfl
  have hB'_frac : (B'.card : ℝ) / (TorusModel.V d l : ℝ) = ∑ j ∈ S₂, sw j := by
    rw [Finset.card_biUnion (hdisj S₂), Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by rw [CutSegmentQ26.card_inArc]; rfl
  let μ_M : ℝ := Wd / ((k : ℝ) * ((k : ℝ) - 1))
  have hoff_exp : ∑ i ∈ S₁, ∑ j ∈ S₂, M_mat i j =
      μ_M * ((S₁.card : ℝ) * (S₂.card : ℝ) - ((S₁ ∩ S₂).card : ℝ)) +
      ((S₂.card : ℝ) * (∑ i ∈ S₁, α_vec i) - ∑ j ∈ S₁ ∩ S₂, α_vec j) +
      ((S₁.card : ℝ) * (∑ j ∈ S₂, β_vec j) - ∑ j ∈ S₁ ∩ S₂, β_vec j) +
      ∑ i ∈ S₁, ∑ j ∈ S₂, E_mat i j := by
    have hrew : ∀ i j : Fin k, M_mat i j =
        (μ_M + α_vec i + β_vec j + E_mat i j) - (if i = j then μ_M + α_vec i + β_vec i else 0) := fun i j => by
      dsimp only [M_mat]; rw [hM_eq i j]; split_ifs with hij
      · subst hij; simp [hE_diag]
      · ring
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ _i ∈ S₁, ∑ _j ∈ S₂, μ_M = μ_M * ((S₁.card : ℝ) * (S₂.card : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ∑ i ∈ S₁, ∑ _j ∈ S₂, α_vec i = (S₂.card : ℝ) * ∑ i ∈ S₁, α_vec i := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h3 : ∑ _i ∈ S₁, ∑ j ∈ S₂, β_vec j = (S₁.card : ℝ) * ∑ j ∈ S₂, β_vec j := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    have hdiag_f : ∀ f : Fin k → ℝ, ∑ i ∈ S₁, ∑ j ∈ S₂, (if i = j then f i else 0) = ∑ j ∈ S₁ ∩ S₂, f j := fun f => by
      trans ∑ i ∈ S₁, (if i ∈ S₂ then f i else 0)
      · refine Finset.sum_congr rfl fun i _ => by simp
      · rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext j; simp [Finset.mem_inter]) fun _ _ => rfl
    have h4 : ∑ i ∈ S₁, ∑ j ∈ S₂, (if i = j then μ_M + α_vec i + β_vec i else 0) =
        μ_M * ((S₁ ∩ S₂).card : ℝ) + (∑ j ∈ S₁ ∩ S₂, α_vec j) + ∑ j ∈ S₁ ∩ S₂, β_vec j := by
      rw [hdiag_f (fun i => μ_M + α_vec i + β_vec i), Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h1, h2, h3, h4]; ring
  rw [hoff_exp]
  set p1 : ℝ := (S₁.card : ℝ) / (k : ℝ)
  set p2 : ℝ := (S₂.card : ℝ) / (k : ℝ)
  set p12 : ℝ := ((S₁ ∩ S₂).card : ℝ) / (k : ℝ)
  set q1 : ℝ := ((A'.card : ℝ) / (TorusModel.V d l : ℝ)) / η₀
  set q2 : ℝ := ((B'.card : ℝ) / (TorusModel.V d l : ℝ)) / η₀
  have hp1_nn : 0 ≤ p1 := by positivity
  have hp2_nn : 0 ≤ p2 := by positivity
  have hp12_nn : 0 ≤ p12 := by positivity
  have hp1_le1 : p1 ≤ 1 := by rw [div_le_one hk_pos]; exact hS1_card_le
  have hp2_le1 : p2 ≤ 1 := by rw [div_le_one hk_pos]; exact hS2_card_le
  have hp12_le1 : p12 ≤ 1 := by rw [div_le_one hk_pos]; exact hS12_card_le
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
    simp [TorusModel.X, TorusModel.V, ZMod.card]
  have hq1_nn : 0 ≤ q1 := by positivity
  have hq1_le8 : q1 ≤ 8 := by
    have hA'1 : (A'.card : ℝ) / (TorusModel.V d l : ℝ) ≤ 1 := by
      rw [div_le_one hV_pos]; exact_mod_cast (Finset.card_le_univ A').trans_eq hcardV
    calc q1 = ((A'.card : ℝ) / (TorusModel.V d l : ℝ)) * (1 / η₀) := by ring
      _ ≤ 1 * 8 := mul_le_mul hA'1 hinv8 (div_nonneg zero_le_one hη_pos.le) zero_le_one
      _ = 8 := one_mul _
  have ht_μ : |μ_M * ((S₁.card : ℝ) * (S₂.card : ℝ) - ((S₁ ∩ S₂).card : ℝ)) - Wd * p1 * p2| ≤
      2 * K_cap / (k : ℝ) := by
    have hid : μ_M * ((S₁.card : ℝ) * (S₂.card : ℝ) - ((S₁ ∩ S₂).card : ℝ)) - Wd * p1 * p2 =
        (Wd / ((k : ℝ) - 1)) * (p1 * p2 - p12) := by
      dsimp only [μ_M, p1, p2, p12]; field_simp [hk_pos.ne', (show (k : ℝ) - 1 ≠ 0 by linarith)]; ring
    rw [hid, abs_mul, abs_of_nonneg (div_nonneg hWd_nn (by linarith))]
    have hdiff1 : |p1 * p2 - p12| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [hp1_nn, hp2_nn, hp12_nn, hp1_le1, hp2_le1, hp12_le1]
    have hden : 1 / ((k : ℝ) - 1) ≤ 2 / (k : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hk_pos]; linarith
    calc (Wd / ((k : ℝ) - 1)) * |p1 * p2 - p12|
        ≤ (Wd / ((k : ℝ) - 1)) * 1 := mul_le_mul_of_nonneg_left hdiff1 (div_nonneg hWd_nn (by linarith))
      _ = Wd * (1 / ((k : ℝ) - 1)) := by ring
      _ ≤ K_cap * (2 / (k : ℝ)) := mul_le_mul hWd_le hden (div_nonneg zero_le_one (by linarith)) hK_nn
      _ = 2 * K_cap / (k : ℝ) := by ring
  have ht_Wd : |Wd * p1 * p2 - w_diff * p1 * p2| ≤ |Wd - w_diff| := by
    rw [show Wd * p1 * p2 - w_diff * p1 * p2 = (Wd - w_diff) * (p1 * p2) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg hp1_nn hp2_nn)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith only [hp1_nn, hp2_nn, hp1_le1, hp2_le1])
  have hpq1 : |p1 - q1| ≤ 8 * |cm - η₀| + 8 * M1_of δ_sw π := by
    have hsw1 : ∑ j ∈ S₁, sw j = cm * p1 + ∑ j ∈ S₁, δ_sw j := by
      dsimp only [δ_sw, p1]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hid : p1 - q1 = -(1 / η₀) * (cm - η₀) * p1 - (1 / η₀) * (∑ j ∈ S₁, δ_sw j) := by
      dsimp only [q1]; rw [hA'_frac, hsw1]; field_simp [hη_pos.ne']; ring
    rw [hid]
    have ha : |-(1 / η₀) * (cm - η₀) * p1| ≤ 8 * |cm - η₀| := by
      rw [show -(1 / η₀) * (cm - η₀) * p1 = -((1 / η₀) * (cm - η₀) * p1) by ring, abs_neg,
        abs_mul, abs_mul, abs_of_nonneg (div_nonneg zero_le_one hη_pos.le), abs_of_nonneg hp1_nn]
      calc (1 / η₀) * |cm - η₀| * p1 ≤ 8 * |cm - η₀| * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hinv8 (abs_nonneg _)) hp1_le1 hp1_nn (mul_nonneg (by norm_num) (abs_nonneg _))
        _ = 8 * |cm - η₀| := mul_one _
    have hb : |(1 / η₀) * (∑ j ∈ S₁, δ_sw j)| ≤ 8 * M1_of δ_sw π := by
      rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one hη_pos.le)]
      exact mul_le_mul hinv8 (hsum_S1 δ_sw) (abs_nonneg _) (by norm_num)
    exact (abs_sub _ _).trans (add_le_add ha hb)
  have hpq2 : |p2 - q2| ≤ 8 * |cm - η₀| + 8 * M1_of δ_sw π := by
    have hsw2 : ∑ j ∈ S₂, sw j = cm * p2 + ∑ j ∈ S₂, δ_sw j := by
      dsimp only [δ_sw, p2]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hid : p2 - q2 = -(1 / η₀) * (cm - η₀) * p2 - (1 / η₀) * (∑ j ∈ S₂, δ_sw j) := by
      dsimp only [q2]; rw [hB'_frac, hsw2]; field_simp [hη_pos.ne']; ring
    rw [hid]
    have ha : |-(1 / η₀) * (cm - η₀) * p2| ≤ 8 * |cm - η₀| := by
      rw [show -(1 / η₀) * (cm - η₀) * p2 = -((1 / η₀) * (cm - η₀) * p2) by ring, abs_neg,
        abs_mul, abs_mul, abs_of_nonneg (div_nonneg zero_le_one hη_pos.le), abs_of_nonneg hp2_nn]
      calc (1 / η₀) * |cm - η₀| * p2 ≤ 8 * |cm - η₀| * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hinv8 (abs_nonneg _)) hp2_le1 hp2_nn (mul_nonneg (by norm_num) (abs_nonneg _))
        _ = 8 * |cm - η₀| := mul_one _
    have hb : |(1 / η₀) * (∑ j ∈ S₂, δ_sw j)| ≤ 8 * M1_of δ_sw π := by
      rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one hη_pos.le)]
      exact mul_le_mul hinv8 (hsum_S2 δ_sw) (abs_nonneg _) (by norm_num)
    exact (abs_sub _ _).trans (add_le_add ha hb)
  have ht_pq : |w_diff * p1 * p2 - w_diff / η₀ ^ 2 * (A'.card : ℝ) * (B'.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2| ≤
      72 * K_cap * |cm - η₀| + 72 * K_cap * M1_of δ_sw π := by
    have hid : w_diff * p1 * p2 - w_diff / η₀ ^ 2 * (A'.card : ℝ) * (B'.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 =
        w_diff * ((p1 - q1) * p2 + q1 * (p2 - q2)) := by
      dsimp only [q1, q2]; field_simp [hV_pos.ne', hη_pos.ne']; ring
    rw [hid, abs_mul]
    have hmid : |(p1 - q1) * p2 + q1 * (p2 - q2)| ≤ 72 * |cm - η₀| + 72 * M1_of δ_sw π := by
      have h1 : |(p1 - q1) * p2| ≤ |p1 - q1| := by
        rw [abs_mul, abs_of_nonneg hp2_nn]; exact mul_le_of_le_one_right (abs_nonneg _) hp2_le1
      have h2 : |q1 * (p2 - q2)| ≤ 8 * |p2 - q2| := by
        rw [abs_mul, abs_of_nonneg hq1_nn]; exact mul_le_mul_of_nonneg_right hq1_le8 (abs_nonneg _)
      exact (abs_add_le _ _).trans (by linarith only [h1, h2, hpq1, hpq2])
    calc |w_diff| * |(p1 - q1) * p2 + q1 * (p2 - q2)|
        ≤ K_cap * (72 * |cm - η₀| + 72 * M1_of δ_sw π) :=
          mul_le_mul hwd hmid (abs_nonneg _) hK_nn
      _ = 72 * K_cap * |cm - η₀| + 72 * K_cap * M1_of δ_sw π := by ring
  have ht_α : |(S₂.card : ℝ) * (∑ i ∈ S₁, α_vec i) - ∑ j ∈ S₁ ∩ S₂, α_vec j| ≤ 2 * (k : ℝ) * M1_of α_vec π := by
    have h1 : |(S₂.card : ℝ) * (∑ i ∈ S₁, α_vec i)| ≤ (k : ℝ) * M1_of α_vec π := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul hS2_card_le (hsum_S1 α_vec) (abs_nonneg _) hk_pos.le
    have h2 : |∑ j ∈ S₁ ∩ S₂, α_vec j| ≤ 2 * M1_of α_vec π := hsum_S12 α_vec
    exact (abs_sub _ _).trans (by nlinarith only [h1, h2, hk16, M1_of_nonneg α_vec π])
  have ht_β : |(S₁.card : ℝ) * (∑ j ∈ S₂, β_vec j) - ∑ j ∈ S₁ ∩ S₂, β_vec j| ≤ 2 * (k : ℝ) * M1_of β_vec π := by
    have h1 : |(S₁.card : ℝ) * (∑ j ∈ S₂, β_vec j)| ≤ (k : ℝ) * M1_of β_vec π := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul hS1_card_le (hsum_S2 β_vec) (abs_nonneg _) hk_pos.le
    have h2 : |∑ j ∈ S₁ ∩ S₂, β_vec j| ≤ 2 * M1_of β_vec π := hsum_S12 β_vec
    exact (abs_sub _ _).trans (by nlinarith only [h1, h2, hk16, M1_of_nonneg β_vec π])
  have ht_E : |∑ i ∈ S₁, ∑ j ∈ S₂, E_mat i j| ≤ M2_of E_mat π := by
    have hrew : ∑ i ∈ S₁, ∑ j ∈ S₂, E_mat i j =
        ∑ r₁ ∈ Finset.range m₁, ∑ r₂ ∈ Finset.range m₂, E_mat ((π ^ r₁) i₁) ((π ^ r₂) i₂) := by
      rw [Finset.sum_image hinj1]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_image hinj2
    rw [hrew]; exact M2_of_ge E_mat π i₁ i₂ m₁ m₂ hm₁ hm₂
  set T0 := μ_M * ((S₁.card : ℝ) * (S₂.card : ℝ) - ((S₁ ∩ S₂).card : ℝ)) - Wd * p1 * p2
  set T1 := Wd * p1 * p2 - w_diff * p1 * p2
  set T2 := w_diff * p1 * p2 - w_diff / η₀ ^ 2 * (A'.card : ℝ) * (B'.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2
  set T3 := (S₂.card : ℝ) * (∑ i ∈ S₁, α_vec i) - ∑ j ∈ S₁ ∩ S₂, α_vec j
  set T4 := (S₁.card : ℝ) * (∑ j ∈ S₂, β_vec j) - ∑ j ∈ S₁ ∩ S₂, β_vec j
  set T5 := ∑ i ∈ S₁, ∑ j ∈ S₂, E_mat i j
  have hsum_eq : μ_M * ((S₁.card : ℝ) * (S₂.card : ℝ) - ((S₁ ∩ S₂).card : ℝ)) + T3 + T4 + T5 -
      w_diff / η₀ ^ 2 * (A'.card : ℝ) * (B'.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 =
      T0 + T1 + T2 + T3 + T4 + T5 := by dsimp only [T0, T1, T2]; ring
  rw [hsum_eq]
  have htr1 := abs_add_le (T0 + T1 + T2 + T3 + T4) T5
  have htr2 := abs_add_le (T0 + T1 + T2 + T3) T4
  have htr3 := abs_add_le (T0 + T1 + T2) T3
  have htr4 := abs_add_le (T0 + T1) T2
  have htr5 := abs_add_le T0 T1
  linarith only [ht_μ, ht_Wd, ht_pq, ht_α, ht_β, ht_E, htr1, htr2, htr3, htr4, htr5]

/-- Pointwise bound on `arcDevMat (σ * liftPerm T τ)` in terms of maximal-arc functionals of `segPerm σ T * τ`. -/
private lemma arcDevMat_pt_le {d l k : ℕ} (hk : 16 ≤ k)
    (σ : Equiv.Perm (TorusModel.X d l)) (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (W : TorusModel.X d l → TorusModel.X d l → ℝ)
    {K_cap η₀ w_same w_diff : ℝ} (hK : 1 ≤ K_cap) (hη_lo : 1 / 8 ≤ η₀)
    (hws : |w_same| ≤ K_cap) (hwd : |w_diff| ≤ K_cap)
    (hW_nn : ∀ x y, 0 ≤ W x y)
    (hW_row : ∀ x, ∑ y : TorusModel.X d l, W x y ≤ K_cap / (TorusModel.V d l : ℝ))
    (hW_col : ∀ y, ∑ x : TorusModel.X d l, W x y ≤ K_cap / (TorusModel.V d l : ℝ))
    (α_vec β_vec : Fin k → ℝ) (E_mat : Fin k → Fin k → ℝ)
    (hWd_nn : 0 ≤ W_diff_cut σ T hT W) (hWd_le : W_diff_cut σ T hT W ≤ K_cap)
    (hE_diag : ∀ i, E_mat i i = 0)
    (hM_eq : ∀ i j,
      (if i = j then (0 : ℝ) else ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y) =
        if i = j then 0 else W_diff_cut σ T hT W / ((k : ℝ) * ((k : ℝ) - 1)) + α_vec i + β_vec j + E_mat i j)
    (τ : Equiv.Perm (Fin k)) :
    let π := CutSegmentQ26.segPerm σ T hT * τ
    let sw : Fin k → ℝ := CutSegmentQ26.segWeight σ T hT
    let cm : ℝ := CutSegmentQ26.cutMass σ T hT
    let mu : ℝ := CutSegmentQ26.maxUncut σ T
    let wsq : ℝ := ∑ j : Fin k, sw j ^ 2
    let D_vec : Fin k → ℝ := fun j => ∑ x ∈ CutSegmentQ26.inArc σ T hT j, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y
    let Ws : ℝ := W_same_cut σ T hT W
    let Wd : ℝ := W_diff_cut σ T hT W
    let δ_sw : Fin k → ℝ := fun j => sw j - cm / (k : ℝ)
    let δ_D : Fin k → ℝ := fun j => D_vec j - Ws / (k : ℝ)
    arcDevMat d l (σ * BoxReconnectQ25.liftPerm T hT τ) W η₀ w_same w_diff ≤
      73 * K_cap * mu +
      292 * K_cap * Real.sqrt wsq +
      2 * K_cap / (k : ℝ) +
      80 * K_cap * |cm - η₀| +
      88 * K_cap * M1_of δ_sw π +
      2 * M1_of δ_D π +
      2 * (k : ℝ) * M1_of α_vec π +
      2 * (k : ℝ) * M1_of β_vec π +
      M2_of E_mat π +
      |Ws - w_same| +
      |Wd - w_diff| := by
  intro π sw cm mu wsq D_vec Ws Wd δ_sw δ_D
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hη_pos : 0 < η₀ := by linarith
  have hK_nn : 0 ≤ K_cap := by linarith
  have hsw_nn : ∀ j, 0 ≤ sw j := fun j => div_nonneg (Nat.cast_nonneg _) hV_pos.le
  have hsw_le_sqrt : ∀ j, sw j ≤ Real.sqrt wsq := fun j => by
    rw [← Real.sqrt_sq (hsw_nn j)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => sw i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have hmu_nn : 0 ≤ mu := div_nonneg (Nat.cast_nonneg _) hV_pos.le
  let M_mat : Fin k → Fin k → ℝ := fun i j =>
    if i = j then 0 else ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y
  set σ_τ := σ * BoxReconnectQ25.liftPerm T hT τ
  have hπ_eq : CutSegmentQ26.segPerm σ_τ T hT = π := segPerm_mul_liftPerm σ T hT τ
  have hmu_eq : CutSegmentQ26.maxUncut σ_τ T = mu := maxUncut_mul_liftPerm σ T hT τ
  have hinArc_eq : ∀ j, CutSegmentQ26.inArc σ_τ T hT j = CutSegmentQ26.inArc σ T hT j :=
    inArc_mul_liftPerm σ T hT τ
  have hRHS_nn : 0 ≤ 73 * K_cap * mu + 292 * K_cap * Real.sqrt wsq + 2 * K_cap / (k : ℝ) +
      80 * K_cap * |cm - η₀| + 88 * K_cap * M1_of δ_sw π + 2 * M1_of δ_D π +
      2 * (k : ℝ) * M1_of α_vec π + 2 * (k : ℝ) * M1_of β_vec π + M2_of E_mat π +
      |Ws - w_same| + |Wd - w_diff| := by
    have h1 := M1_of_nonneg δ_sw π; have h2 := M1_of_nonneg δ_D π; have h3 := M1_of_nonneg α_vec π
    have h4 := M1_of_nonneg β_vec π; have h5 := M2_of_nonneg E_mat π
    have h6 : 0 ≤ Real.sqrt wsq := Real.sqrt_nonneg _
    have h7 : 0 ≤ 2 * K_cap / (k : ℝ) := by positivity
    have h8 : 0 ≤ |cm - η₀| := abs_nonneg _; have h9 : 0 ≤ |Ws - w_same| := abs_nonneg _
    have h10 : 0 ≤ |Wd - w_diff| := abs_nonneg _
    have h11 : 0 ≤ 73 * K_cap * mu := by positivity
    nlinarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hK_nn, hk_pos]
  refine Real.sSup_le ?_ hRHS_nn
  rintro v ⟨x, y, n, m, hn, hm, rfl⟩
  set A := arcP d l σ_τ x n
  set B := arcP d l σ_τ y m
  by_cases hcutA : ∃ j : Fin k, T j ∈ CyclicFourierFejer.cycleFinset σ_τ x
  · by_cases hcutB : ∃ j : Fin k, T j ∈ CyclicFourierFejer.cycleFinset σ_τ y
    · obtain ⟨i₁, m₁, j₁a, j₁b, hm₁, hA'_sub, hA_rem⟩ := cut_arc_sandwich σ_τ T hT x n hn hcutA
      obtain ⟨i₂, m₂, j₂a, j₂b, hm₂, hB'_sub, hB_rem⟩ := cut_arc_sandwich σ_τ T hT y m hm hcutB
      rw [hπ_eq] at hm₁ hm₂ hA'_sub hA_rem hB'_sub hB_rem
      have hinArc_fn : CutSegmentQ26.inArc σ_τ T hT = CutSegmentQ26.inArc σ T hT := funext hinArc_eq
      rw [hinArc_fn] at hA'_sub hA_rem hB'_sub hB_rem
      let S₁ : Finset (Fin k) := (Finset.range m₁).image (fun r => (π ^ r) i₁)
      let S₂ : Finset (Fin k) := (Finset.range m₂).image (fun r => (π ^ r) i₂)
      let A' : Finset (TorusModel.X d l) := S₁.biUnion (CutSegmentQ26.inArc σ T hT)
      let B' : Finset (TorusModel.X d l) := S₂.biUnion (CutSegmentQ26.inArc σ T hT)
      have hA'_sub' : A' ⊆ A := hA'_sub
      have hB'_sub' : B' ⊆ B := hB'_sub
      have hA_rem' : A \ A' ⊆ CutSegmentQ26.inArc σ T hT j₁a ∪ CutSegmentQ26.inArc σ T hT j₁b := hA_rem
      have hB_rem' : B \ B' ⊆ CutSegmentQ26.inArc σ T hT j₂a ∪ CutSegmentQ26.inArc σ T hT j₂b := hB_rem
      have htrim := devMat_val_trim_le W hK_nn hη_lo hws hwd hW_nn hW_row hW_col hA'_sub' hB'_sub'
      have hremA : ((A \ A').card : ℝ) / (TorusModel.V d l : ℝ) ≤ 2 * Real.sqrt wsq := by
        have hc : (A \ A').card ≤ (CutSegmentQ26.inArc σ T hT j₁a).card + (CutSegmentQ26.inArc σ T hT j₁b).card :=
          (Finset.card_le_card hA_rem').trans (Finset.card_union_le _ _)
        have hcr : ((A \ A').card : ℝ) / (TorusModel.V d l : ℝ) ≤ sw j₁a + sw j₁b := by
          have : ((A \ A').card : ℝ) ≤ ((CutSegmentQ26.inArc σ T hT j₁a).card : ℝ) + ((CutSegmentQ26.inArc σ T hT j₁b).card : ℝ) := by
            exact_mod_cast hc
          dsimp only [sw, CutSegmentQ26.segWeight]
          rw [← CutSegmentQ26.card_inArc σ T hT j₁a, ← CutSegmentQ26.card_inArc σ T hT j₁b, ← add_div]
          exact div_le_div_of_nonneg_right this hV_pos.le
        linarith only [hcr, hsw_le_sqrt j₁a, hsw_le_sqrt j₁b]
      have hremB : ((B \ B').card : ℝ) / (TorusModel.V d l : ℝ) ≤ 2 * Real.sqrt wsq := by
        have hc : (B \ B').card ≤ (CutSegmentQ26.inArc σ T hT j₂a).card + (CutSegmentQ26.inArc σ T hT j₂b).card :=
          (Finset.card_le_card hB_rem').trans (Finset.card_union_le _ _)
        have hcr : ((B \ B').card : ℝ) / (TorusModel.V d l : ℝ) ≤ sw j₂a + sw j₂b := by
          have : ((B \ B').card : ℝ) ≤ ((CutSegmentQ26.inArc σ T hT j₂a).card : ℝ) + ((CutSegmentQ26.inArc σ T hT j₂b).card : ℝ) := by
            exact_mod_cast hc
          dsimp only [sw, CutSegmentQ26.segWeight]
          rw [← CutSegmentQ26.card_inArc σ T hT j₂a, ← CutSegmentQ26.card_inArc σ T hT j₂b, ← add_div]
          exact div_le_div_of_nonneg_right this hV_pos.le
        linarith only [hcr, hsw_le_sqrt j₂a, hsw_le_sqrt j₂b]
      have htrim_bound : 73 * K_cap * (((A \ A').card : ℝ) / (TorusModel.V d l : ℝ) + ((B \ B').card : ℝ) / (TorusModel.V d l : ℝ)) ≤
          292 * K_cap * Real.sqrt wsq := by
        calc _ ≤ 73 * K_cap * (2 * Real.sqrt wsq + 2 * Real.sqrt wsq) :=
              mul_le_mul_of_nonneg_left (add_le_add hremA hremB) (by positivity)
          _ = 292 * K_cap * Real.sqrt wsq := by ring
      have hdisj : ∀ S : Finset (Fin k), Set.PairwiseDisjoint (S : Set (Fin k)) (CutSegmentQ26.inArc σ T hT) :=
        fun _ a _ b _ hab => CutSegmentQ26.inArc_disjoint σ T hT hab
      have hsum_S12 : ∀ f : Fin k → ℝ, |∑ j ∈ S₁ ∩ S₂, f j| ≤ 2 * M1_of f π := fun f =>
        abs_sum_inter_cycle_arcs_le π f i₁ i₂ m₁ m₂ hm₁ hm₂
      have hS12_card_le : ((S₁ ∩ S₂).card : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (S₁ ∩ S₂)).trans_eq (Fintype.card_fin k)
      have hAB'_eq : A' ∩ B' = (S₁ ∩ S₂).biUnion (CutSegmentQ26.inArc σ T hT) := by
        ext z; simp only [Finset.mem_inter, A', B', Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩
          have hab : a = b := by
            by_contra hne
            exact Finset.disjoint_left.mp (CutSegmentQ26.inArc_disjoint σ T hT hne) hza hzb
          subst hab; exact ⟨a, ⟨ha, hb⟩, hza⟩
        · rintro ⟨a, ⟨ha, hb⟩, hza⟩; exact ⟨⟨a, ha, hza⟩, ⟨a, hb, hza⟩⟩
      have hAB'_frac : ((A' ∩ B').card : ℝ) / (TorusModel.V d l : ℝ) = ∑ j ∈ S₁ ∩ S₂, sw j := by
        rw [hAB'_eq, Finset.card_biUnion (hdisj (S₁ ∩ S₂)), Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by rw [CutSegmentQ26.card_inArc]; rfl
      have hW_AB' : ∑ x ∈ A', ∑ y ∈ B', W x y =
          (∑ j ∈ S₁ ∩ S₂, D_vec j) + ∑ i ∈ S₁, ∑ j ∈ S₂, M_mat i j := by
        have h1 : ∑ x ∈ A', ∑ y ∈ B', W x y =
            ∑ i ∈ S₁, ∑ j ∈ S₂, ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y := by
          rw [Finset.sum_biUnion (hdisj S₁)]
          refine Finset.sum_congr rfl fun i _ => ?_
          trans ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ j ∈ S₂, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y
          · refine Finset.sum_congr rfl fun x _ => Finset.sum_biUnion (hdisj S₂)
          · exact Finset.sum_comm
        rw [h1]
        have hsplit : ∀ i j : Fin k,
            ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y =
              (if i = j then D_vec i else 0) + M_mat i j := fun i j => by
          dsimp only [D_vec, M_mat]; split_ifs with hij
          · subst hij; simp
          · simp
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        trans ∑ i ∈ S₁, (if i ∈ S₂ then D_vec i else 0)
        · refine Finset.sum_congr rfl fun i _ => by simp
        · rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext j; simp [Finset.mem_inter]) fun _ _ => rfl
      have hinv8 : 1 / η₀ ≤ 8 := by rw [div_le_iff₀ hη_pos]; linarith
      have hdiag_bound : |(∑ j ∈ S₁ ∩ S₂, D_vec j) - w_same * (((A' ∩ B').card : ℝ) / (TorusModel.V d l : ℝ) / η₀)| ≤
          |Ws - w_same| + 8 * K_cap * |cm - η₀| + 16 * K_cap * M1_of δ_sw π + 2 * M1_of δ_D π := by
        have hD_exp : ∑ j ∈ S₁ ∩ S₂, D_vec j = Ws * (((S₁ ∩ S₂).card : ℝ) / (k : ℝ)) + ∑ j ∈ S₁ ∩ S₂, δ_D j := by
          dsimp only [δ_D]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        have hsw_exp : ∑ j ∈ S₁ ∩ S₂, sw j = cm * (((S₁ ∩ S₂).card : ℝ) / (k : ℝ)) + ∑ j ∈ S₁ ∩ S₂, δ_sw j := by
          dsimp only [δ_sw]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hD_exp, hAB'_frac, hsw_exp]
        set p12 : ℝ := ((S₁ ∩ S₂).card : ℝ) / (k : ℝ)
        have hp12_nn : 0 ≤ p12 := by positivity
        have hp12_le1 : p12 ≤ 1 := by rw [div_le_one hk_pos]; exact hS12_card_le
        have hid : Ws * p12 + (∑ j ∈ S₁ ∩ S₂, δ_D j) - w_same * ((cm * p12 + ∑ j ∈ S₁ ∩ S₂, δ_sw j) / η₀) =
            (Ws - w_same) * p12 - w_same * (1 / η₀) * (cm - η₀) * p12 -
            w_same * (1 / η₀) * (∑ j ∈ S₁ ∩ S₂, δ_sw j) + (∑ j ∈ S₁ ∩ S₂, δ_D j) := by
          field_simp [hη_pos.ne']; ring
        rw [hid]
        have h1 : |(Ws - w_same) * p12| ≤ |Ws - w_same| := by
          rw [abs_mul, abs_of_nonneg hp12_nn]; exact mul_le_of_le_one_right (abs_nonneg _) hp12_le1
        have h2 : |w_same * (1 / η₀) * (cm - η₀) * p12| ≤ 8 * K_cap * |cm - η₀| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg zero_le_one hη_pos.le), abs_of_nonneg hp12_nn]
          calc |w_same| * (1 / η₀) * |cm - η₀| * p12
              ≤ K_cap * 8 * |cm - η₀| * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hws hinv8 (div_nonneg zero_le_one hη_pos.le) hK_nn) (abs_nonneg _))
                  hp12_le1 hp12_nn (by positivity)
            _ = 8 * K_cap * |cm - η₀| := by ring
        have h3 : |w_same * (1 / η₀) * (∑ j ∈ S₁ ∩ S₂, δ_sw j)| ≤ 16 * K_cap * M1_of δ_sw π := by
          rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg zero_le_one hη_pos.le)]
          calc |w_same| * (1 / η₀) * |∑ j ∈ S₁ ∩ S₂, δ_sw j|
              ≤ (K_cap * 8) * (2 * M1_of δ_sw π) :=
                mul_le_mul (mul_le_mul hws hinv8 (div_nonneg zero_le_one hη_pos.le) hK_nn) (hsum_S12 δ_sw) (abs_nonneg _) (by positivity)
            _ = 16 * K_cap * M1_of δ_sw π := by ring
        have h4 : |∑ j ∈ S₁ ∩ S₂, δ_D j| ≤ 2 * M1_of δ_D π := hsum_S12 δ_D
        have ht1 := abs_add_le ((Ws - w_same) * p12 - w_same * (1 / η₀) * (cm - η₀) * p12 -
            w_same * (1 / η₀) * (∑ j ∈ S₁ ∩ S₂, δ_sw j)) (∑ j ∈ S₁ ∩ S₂, δ_D j)
        have ht2 := abs_sub ((Ws - w_same) * p12 - w_same * (1 / η₀) * (cm - η₀) * p12)
            (w_same * (1 / η₀) * (∑ j ∈ S₁ ∩ S₂, δ_sw j))
        have ht3 := abs_sub ((Ws - w_same) * p12) (w_same * (1 / η₀) * (cm - η₀) * p12)
        linarith only [h1, h2, h3, h4, ht1, ht2, ht3]
      have hoff_bound := arcDevMat_off_bound hk σ T hT W hK hη_lo hwd α_vec β_vec E_mat hWd_nn hWd_le hE_diag hM_eq π i₁ i₂ m₁ m₂ hm₁ hm₂
      have hdev' : devMat_val d l W η₀ w_same w_diff A' B' ≤
          2 * K_cap / (k : ℝ) + 80 * K_cap * |cm - η₀| + 88 * K_cap * M1_of δ_sw π +
          2 * M1_of δ_D π + 2 * (k : ℝ) * M1_of α_vec π + 2 * (k : ℝ) * M1_of β_vec π +
          M2_of E_mat π + |Ws - w_same| + |Wd - w_diff| := by
        unfold devMat_val
        rw [hW_AB']
        have hrew : (∑ j ∈ S₁ ∩ S₂, D_vec j) + (∑ i ∈ S₁, ∑ j ∈ S₂, M_mat i j) -
            w_diff / η₀ ^ 2 * (A'.card : ℝ) * (B'.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2 -
            w_same * (((A' ∩ B').card : ℝ) / (TorusModel.V d l : ℝ) / η₀) =
            ((∑ j ∈ S₁ ∩ S₂, D_vec j) - w_same * (((A' ∩ B').card : ℝ) / (TorusModel.V d l : ℝ) / η₀)) +
            ((∑ i ∈ S₁, ∑ j ∈ S₂, M_mat i j) - w_diff / η₀ ^ 2 * (A'.card : ℝ) * (B'.card : ℝ) / (TorusModel.V d l : ℝ) ^ 2) := by ring
        rw [hrew]
        exact (abs_add_le _ _).trans (by linarith only [hdiag_bound, hoff_bound])
      have hmu_term_nn : 0 ≤ 73 * K_cap * mu := by positivity
      linarith only [htrim, htrim_bound, hdev', hmu_term_nn]
    · push Not at hcutB
      have hB_mu : (B.card : ℝ) / (TorusModel.V d l : ℝ) ≤ mu := by
        rw [← hmu_eq]; exact card_arcP_le_maxUncut σ_τ T y m hm hcutB
      have hle := (devMat_val_le_of_card_right W hK_nn hη_lo hws hwd hW_nn hW_col A B).trans
        (mul_le_mul_of_nonneg_left hB_mu (by positivity))
      have h1 := M1_of_nonneg δ_sw π; have h2 := M1_of_nonneg δ_D π; have h3 := M1_of_nonneg α_vec π
      have h4 := M1_of_nonneg β_vec π; have h5 := M2_of_nonneg E_mat π
      have h6 : 0 ≤ Real.sqrt wsq := Real.sqrt_nonneg _
      have h7 : 0 ≤ 2 * K_cap / (k : ℝ) := by positivity
      have h8 : 0 ≤ |cm - η₀| := abs_nonneg _; have h9 : 0 ≤ |Ws - w_same| := abs_nonneg _
      have h10 : 0 ≤ |Wd - w_diff| := abs_nonneg _
      nlinarith only [hle, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hK_nn, hk_pos]
  · push Not at hcutA
    have hA_mu : (A.card : ℝ) / (TorusModel.V d l : ℝ) ≤ mu := by
      rw [← hmu_eq]; exact card_arcP_le_maxUncut σ_τ T x n hn hcutA
    have hle := (devMat_val_le_of_card_left W hK_nn hη_lo hws hwd hW_nn hW_row A B).trans
      (mul_le_mul_of_nonneg_left hA_mu (by positivity))
    have h1 := M1_of_nonneg δ_sw π; have h2 := M1_of_nonneg δ_D π; have h3 := M1_of_nonneg α_vec π
    have h4 := M1_of_nonneg β_vec π; have h5 := M2_of_nonneg E_mat π
    have h6 : 0 ≤ Real.sqrt wsq := Real.sqrt_nonneg _
    have h7 : 0 ≤ 2 * K_cap / (k : ℝ) := by positivity
    have h8 : 0 ≤ |cm - η₀| := abs_nonneg _; have h9 : 0 ≤ |Ws - w_same| := abs_nonneg _
    have h10 : 0 ≤ |Wd - w_diff| := abs_nonneg _
    nlinarith only [hle, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hK_nn, hk_pos]

/-- Master deterministic Theorem of Module 3A: for ANY fixed permutation `σ`, cut `T`, and nonnegative
    matrix `W` with row/column sums `≤ K_cap / V`, averaging `(arcDevMat (σ * liftPerm T τ))^2` over
    `τ ~ unifK k` is controlled by `(log k)^4 * (∑ segWeight^2 + 1/k) + maxUncut^2 + (cutMass - η₀)^2 +
    (W_same_cut - w_same)^2 + (W_diff_cut - w_diff)^2`! -/
theorem unifK_arcDevMat_sq_le {d l k : ℕ} (hk : 16 ≤ k)
    (σ : Equiv.Perm (TorusModel.X d l)) (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (W : TorusModel.X d l → TorusModel.X d l → ℝ)
    {K_cap η₀ w_same w_diff : ℝ} (hK : 1 ≤ K_cap) (hη_lo : 1 / 8 ≤ η₀) (hη_hi : η₀ ≤ 1)
    (hws : |w_same| ≤ K_cap) (hwd : |w_diff| ≤ K_cap)
    (hW_nn : ∀ x y, 0 ≤ W x y)
    (hW_row : ∀ x, ∑ y : TorusModel.X d l, W x y ≤ K_cap / (TorusModel.V d l : ℝ))
    (hW_col : ∀ y, ∑ x : TorusModel.X d l, W x y ≤ K_cap / (TorusModel.V d l : ℝ)) :
    unifK k (fun τ => (arcDevMat d l (σ * BoxReconnectQ25.liftPerm T hT τ) W η₀ w_same w_diff) ^ 2) ≤
      (10 ^ 10 : ℝ) * K_cap ^ 2 *
        (((Nat.clog 2 (k + 1) : ℝ) ^ 4) * (∑ j : Fin k, CutSegmentQ26.segWeight σ T hT j ^ 2 + 1 / (k : ℝ)) +
         (CutSegmentQ26.maxUncut σ T) ^ 2 +
         (CutSegmentQ26.cutMass σ T hT - η₀) ^ 2 +
         (W_same_cut σ T hT W - w_same) ^ 2 +
         (W_diff_cut σ T hT W - w_diff) ^ 2) := by
  have _ := hη_hi
  have hk4 : 4 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hK_nn : 0 ≤ K_cap := by linarith
  let sw : Fin k → ℝ := CutSegmentQ26.segWeight σ T hT
  let cm : ℝ := CutSegmentQ26.cutMass σ T hT
  let mu : ℝ := CutSegmentQ26.maxUncut σ T
  let wsq : ℝ := ∑ j : Fin k, sw j ^ 2
  let D_vec : Fin k → ℝ := fun j => ∑ x ∈ CutSegmentQ26.inArc σ T hT j, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y
  let M_mat : Fin k → Fin k → ℝ := fun i j =>
    if i = j then 0 else ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y
  let Ws : ℝ := W_same_cut σ T hT W
  let Wd : ℝ := W_diff_cut σ T hT W
  have hwsq_nn : 0 ≤ wsq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcm_le1 : cm ≤ 1 := by
    have hsum : ∑ j : Fin k, (CutSegmentQ26.inArc σ T hT j).card ≤ TorusModel.V d l := by
      rw [← Finset.card_biUnion (fun a _ b _ hab => CutSegmentQ26.inArc_disjoint σ T hT hab)]
      have hcard : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
        simp [TorusModel.X, TorusModel.V, ZMod.card]
      exact (Finset.card_le_univ _).trans_eq hcard
    have hcm_eq : cm = (∑ j : Fin k, ((CutSegmentQ26.inArc σ T hT j).card : ℝ)) / (TorusModel.V d l : ℝ) := by
      dsimp only [cm, CutSegmentQ26.cutMass, CutSegmentQ26.segWeight]
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by rw [CutSegmentQ26.card_inArc]
    rw [hcm_eq, div_le_one hV_pos]; exact_mod_cast hsum
  have hD_nn : ∀ j, 0 ≤ D_vec j := fun j => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hW_nn _ _
  have hD_le : ∀ j, D_vec j ≤ K_cap * sw j := fun j => by
    calc D_vec j ≤ ∑ x ∈ CutSegmentQ26.inArc σ T hT j, ∑ y : TorusModel.X d l, W x y :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg (fun y => hW_nn x y)
      _ ≤ ∑ _x ∈ CutSegmentQ26.inArc σ T hT j, (K_cap / (TorusModel.V d l : ℝ)) :=
          Finset.sum_le_sum fun x _ => hW_row x
      _ = K_cap * sw j := by
          rw [Finset.sum_const, nsmul_eq_mul, CutSegmentQ26.card_inArc]; dsimp only [sw, CutSegmentQ26.segWeight]; ring
  have hM_nn : ∀ i j, 0 ≤ M_mat i j := fun i j => by
    dsimp only [M_mat]; split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hW_nn _ _
  have hM_diag : ∀ i, M_mat i i = 0 := fun i => by simp [M_mat]
  have hM_tot : ∑ i : Fin k, ∑ j : Fin k, M_mat i j = Wd := by
    dsimp only [Wd, W_diff_cut]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hM_diag i, zero_add]
    refine Finset.sum_congr rfl fun j hj => by
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [M_mat, hne]
  have hD_tot : ∑ j : Fin k, D_vec j = Ws := rfl
  have hr_le : ∀ i, ∑ j : Fin k, M_mat i j ≤ K_cap * sw i := fun i => by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ.erase i : Finset (Fin k)) : Set (Fin k))
        (CutSegmentQ26.inArc σ T hT) := fun a _ b _ hab => CutSegmentQ26.inArc_disjoint σ T hT hab
    calc ∑ j : Fin k, M_mat i j
        = ∑ j ∈ Finset.univ.erase i, ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hM_diag i, zero_add]
          refine Finset.sum_congr rfl fun j hj => by simp [M_mat, (Finset.mem_erase.mp hj).1.symm]
      _ = ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y ∈ (Finset.univ.erase i).biUnion (CutSegmentQ26.inArc σ T hT), W x y := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y : TorusModel.X d l, W x y :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg (fun y => hW_nn x y)
      _ ≤ ∑ _x ∈ CutSegmentQ26.inArc σ T hT i, (K_cap / (TorusModel.V d l : ℝ)) := Finset.sum_le_sum fun x _ => hW_row x
      _ = K_cap * sw i := by
          rw [Finset.sum_const, nsmul_eq_mul, CutSegmentQ26.card_inArc]; dsimp only [sw, CutSegmentQ26.segWeight]; ring
  have hc_le : ∀ j, ∑ i : Fin k, M_mat i j ≤ K_cap * sw j := fun j => by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ.erase j : Finset (Fin k)) : Set (Fin k))
        (CutSegmentQ26.inArc σ T hT) := fun a _ b _ hab => CutSegmentQ26.inArc_disjoint σ T hT hab
    calc ∑ i : Fin k, M_mat i j
        = ∑ i ∈ Finset.univ.erase j, ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hM_diag j, zero_add]
          refine Finset.sum_congr rfl fun i hi => by simp [M_mat, (Finset.mem_erase.mp hi).1]
      _ = ∑ i ∈ Finset.univ.erase j, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, ∑ x ∈ CutSegmentQ26.inArc σ T hT i, W x y :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y ∈ CutSegmentQ26.inArc σ T hT j, ∑ x ∈ (Finset.univ.erase j).biUnion (CutSegmentQ26.inArc σ T hT), W x y := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ y ∈ CutSegmentQ26.inArc σ T hT j, ∑ x : TorusModel.X d l, W x y :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_univ_sum_of_nonneg (fun x => hW_nn x y)
      _ ≤ ∑ _y ∈ CutSegmentQ26.inArc σ T hT j, (K_cap / (TorusModel.V d l : ℝ)) := Finset.sum_le_sum fun y _ => hW_col y
      _ = K_cap * sw j := by
          rw [Finset.sum_const, nsmul_eq_mul, CutSegmentQ26.card_inArc]; dsimp only [sw, CutSegmentQ26.segWeight]; ring
  have hWd_le : Wd ≤ K_cap := by
    calc Wd = ∑ i : Fin k, ∑ j : Fin k, M_mat i j := hM_tot.symm
      _ ≤ ∑ i : Fin k, K_cap * sw i := Finset.sum_le_sum fun i _ => hr_le i
      _ = K_cap * cm := (Finset.mul_sum _ _ _).symm
      _ ≤ K_cap * 1 := mul_le_mul_of_nonneg_left hcm_le1 hK_nn
      _ = K_cap := mul_one _
  have hWd_nn : 0 ≤ Wd := by rw [← hM_tot]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM_nn i j
  obtain ⟨hα0, hβ0, hE_diag, hE_row, hE_col, hM_eq, hα_sq, hβ_sq, hE_sq⟩ :=
    hollow_doubly_centered_decomp hk4 M_mat hM_diag
  let μ_M : ℝ := (∑ i : Fin k, ∑ j : Fin k, M_mat i j) / ((k : ℝ) * ((k : ℝ) - 1))
  let r_vec : Fin k → ℝ := fun i => ∑ j : Fin k, M_mat i j
  let c_vec : Fin k → ℝ := fun j => ∑ i : Fin k, M_mat i j
  let α_vec : Fin k → ℝ := fun i =>
    (((k : ℝ) - 1) * (r_vec i - (∑ a : Fin k, ∑ b : Fin k, M_mat a b) / (k : ℝ)) +
      (c_vec i - (∑ a : Fin k, ∑ b : Fin k, M_mat a b) / (k : ℝ))) / ((k : ℝ) * ((k : ℝ) - 2))
  let β_vec : Fin k → ℝ := fun i =>
    ((r_vec i - (∑ a : Fin k, ∑ b : Fin k, M_mat a b) / (k : ℝ)) +
      ((k : ℝ) - 1) * (c_vec i - (∑ a : Fin k, ∑ b : Fin k, M_mat a b) / (k : ℝ))) / ((k : ℝ) * ((k : ℝ) - 2))
  let E_mat : Fin k → Fin k → ℝ := fun i j => if i = j then 0 else M_mat i j - μ_M - α_vec i - β_vec j
  let δ_sw : Fin k → ℝ := fun j => sw j - cm / (k : ℝ)
  let δ_D : Fin k → ℝ := fun j => D_vec j - Ws / (k : ℝ)
  have hM_eq' : ∀ i j,
      (if i = j then (0 : ℝ) else ∑ x ∈ CutSegmentQ26.inArc σ T hT i, ∑ y ∈ CutSegmentQ26.inArc σ T hT j, W x y) =
        if i = j then 0 else Wd / ((k : ℝ) * ((k : ℝ) - 1)) + α_vec i + β_vec j + E_mat i j := fun i j => by
    have h1 : M_mat i j = if i = j then 0 else μ_M + α_vec i + β_vec j + E_mat i j := hM_eq i j
    have hμ : μ_M = Wd / ((k : ℝ) * ((k : ℝ) - 1)) := by dsimp only [μ_M]; rw [hM_tot]
    rw [← hμ]; exact h1
  have hdev_nn : ∀ τ : Equiv.Perm (Fin k),
      0 ≤ arcDevMat d l (σ * BoxReconnectQ25.liftPerm T hT τ) W η₀ w_same w_diff := fun τ =>
    Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hv⟩ => hv ▸ abs_nonneg _
  have hsq_pt : ∀ τ : Equiv.Perm (Fin k),
      (arcDevMat d l (σ * BoxReconnectQ25.liftPerm T hT τ) W η₀ w_same w_diff) ^ 2 ≤
        11 * ((73 * K_cap * mu) ^ 2 +
          (292 * K_cap * Real.sqrt wsq) ^ 2 +
          (2 * K_cap / (k : ℝ)) ^ 2 +
          (80 * K_cap * |cm - η₀|) ^ 2 +
          (88 * K_cap * M1_of δ_sw (CutSegmentQ26.segPerm σ T hT * τ)) ^ 2 +
          (2 * M1_of δ_D (CutSegmentQ26.segPerm σ T hT * τ)) ^ 2 +
          (2 * (k : ℝ) * M1_of α_vec (CutSegmentQ26.segPerm σ T hT * τ)) ^ 2 +
          (2 * (k : ℝ) * M1_of β_vec (CutSegmentQ26.segPerm σ T hT * τ)) ^ 2 +
          (M2_of E_mat (CutSegmentQ26.segPerm σ T hT * τ)) ^ 2 +
          |Ws - w_same| ^ 2 +
          |Wd - w_diff| ^ 2) := fun τ =>
    (pow_le_pow_left₀ (hdev_nn τ)
      (arcDevMat_pt_le hk σ T hT W hK hη_lo hws hwd hW_nn hW_row hW_col α_vec β_vec E_mat hWd_nn hWd_le hE_diag hM_eq' τ) 2).trans
      (sq_sum11_le _ _ _ _ _ _ _ _ _ _ _)
  have hunif_shift : ∀ g : Equiv.Perm (Fin k) → ℝ,
      unifK k (fun τ => g (CutSegmentQ26.segPerm σ T hT * τ)) = unifK k g := fun g => by
    unfold unifK; congr 1
    exact Fintype.sum_bijective _ (Equiv.mulLeft (CutSegmentQ26.segPerm σ T hT)).bijective _ _ fun _ => rfl
  have havg_le : unifK k (fun τ => (arcDevMat d l (σ * BoxReconnectQ25.liftPerm T hT τ) W η₀ w_same w_diff) ^ 2) ≤
      11 * ((73 * K_cap * mu) ^ 2 +
        (292 * K_cap * Real.sqrt wsq) ^ 2 +
        (2 * K_cap / (k : ℝ)) ^ 2 +
        (80 * K_cap * |cm - η₀|) ^ 2 +
        (88 * K_cap) ^ 2 * unifK k (fun π => (M1_of δ_sw π) ^ 2) +
        4 * unifK k (fun π => (M1_of δ_D π) ^ 2) +
        4 * (k : ℝ) ^ 2 * unifK k (fun π => (M1_of α_vec π) ^ 2) +
        4 * (k : ℝ) ^ 2 * unifK k (fun π => (M1_of β_vec π) ^ 2) +
        unifK k (fun π => (M2_of E_mat π) ^ 2) +
        (Ws - w_same) ^ 2 +
        (Wd - w_diff) ^ 2) := by
    refine (unifK_mono hsq_pt).trans_eq ?_
    simp_rw [sq_abs]
    rw [unifK_smul]
    congr 1
    simp only [unifK_add, unifK_const, mul_pow, unifK_smul]
    rw [hunif_shift (fun π => (M1_of δ_sw π) ^ 2),
      hunif_shift (fun π => (M1_of δ_D π) ^ 2),
      hunif_shift (fun π => (M1_of α_vec π) ^ 2),
      hunif_shift (fun π => (M1_of β_vec π) ^ 2),
      hunif_shift (fun π => (M2_of E_mat π) ^ 2)]
    ring
  set L : ℝ := (Nat.clog 2 (k + 1) : ℝ)
  have hL_ge1 : (1 : ℝ) ≤ L := by
    have hnat : 1 ≤ Nat.clog 2 (k + 1) := by
      have hle : k + 1 ≤ 2 ^ Nat.clog 2 (k + 1) := Nat.le_pow_clog (by norm_num) (k + 1)
      by_contra h0; have : Nat.clog 2 (k + 1) = 0 := by omega
      rw [this] at hle; omega
    dsimp only [L]; exact_mod_cast hnat
  have h1_le_L2 : 1 ≤ L ^ 2 := by nlinarith only [hL_ge1]
  have hL2_le_L4 : L ^ 2 ≤ L ^ 4 := by
    have : L ^ 4 = (L ^ 2) ^ 2 := by ring
    nlinarith only [h1_le_L2, this]
  have h1_le_L4 : 1 ≤ L ^ 4 := h1_le_L2.trans hL2_le_L4
  have hδsw_0 : ∑ j : Fin k, δ_sw j = 0 := by
    dsimp only [δ_sw]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ j : Fin k, sw j = cm := rfl
    rw [this]; field_simp [hk_pos.ne']; ring
  have hδsw_sq : ∑ j : Fin k, δ_sw j ^ 2 ≤ wsq := by
    have hexp : ∀ j : Fin k, δ_sw j ^ 2 = sw j ^ 2 - 2 * (cm / (k : ℝ)) * sw j + (cm / (k : ℝ)) ^ 2 := fun _ => by
      dsimp only [δ_sw]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcm_eq : ∑ j : Fin k, sw j = cm := rfl
    rw [hcm_eq]
    have hid : -2 * (cm / (k : ℝ)) * cm + (k : ℝ) * (cm / (k : ℝ)) ^ 2 = -(cm ^ 2 / (k : ℝ)) := by
      field_simp [hk_pos.ne']; ring
    have hpos : 0 ≤ cm ^ 2 / (k : ℝ) := by positivity
    linarith only [hid, hpos]
  have hδD_0 : ∑ j : Fin k, δ_D j = 0 := by
    dsimp only [δ_D]; rw [Finset.sum_sub_distrib, hD_tot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_pos.ne']; ring
  have hδD_sq : ∑ j : Fin k, δ_D j ^ 2 ≤ K_cap ^ 2 * wsq := by
    have h1 : ∑ j : Fin k, δ_D j ^ 2 ≤ ∑ j : Fin k, D_vec j ^ 2 := by
      have hexp : ∀ j : Fin k, δ_D j ^ 2 = D_vec j ^ 2 - 2 * (Ws / (k : ℝ)) * D_vec j + (Ws / (k : ℝ)) ^ 2 := fun _ => by
        dsimp only [δ_D]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hD_tot,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hid : -2 * (Ws / (k : ℝ)) * Ws + (k : ℝ) * (Ws / (k : ℝ)) ^ 2 = -(Ws ^ 2 / (k : ℝ)) := by
        field_simp [hk_pos.ne']; ring
      have hpos : 0 ≤ Ws ^ 2 / (k : ℝ) := by positivity
      linarith only [hid, hpos]
    refine h1.trans ?_
    calc ∑ j : Fin k, D_vec j ^ 2 ≤ ∑ j : Fin k, (K_cap * sw j) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hD_nn j) (hD_le j) 2
      _ = K_cap ^ 2 * wsq := by simp_rw [mul_pow, ← Finset.mul_sum]; rfl
  have hr_sq : ∑ i : Fin k, r_vec i ^ 2 ≤ K_cap ^ 2 * wsq := by
    calc ∑ i : Fin k, r_vec i ^ 2 ≤ ∑ i : Fin k, (K_cap * sw i) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hM_nn i j) (hr_le i) 2
      _ = K_cap ^ 2 * wsq := by simp_rw [mul_pow, ← Finset.mul_sum]; rfl
  have hc_sq : ∑ j : Fin k, c_vec j ^ 2 ≤ K_cap ^ 2 * wsq := by
    calc ∑ j : Fin k, c_vec j ^ 2 ≤ ∑ j : Fin k, (K_cap * sw j) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hM_nn i j) (hc_le j) 2
      _ = K_cap ^ 2 * wsq := by simp_rw [mul_pow, ← Finset.mul_sum]; rfl
  have hM_sq : ∑ i : Fin k, ∑ j : Fin k, M_mat i j ^ 2 ≤ K_cap ^ 2 * wsq := by
    have hrow_sq : ∀ i : Fin k, ∑ j : Fin k, M_mat i j ^ 2 ≤ r_vec i ^ 2 := fun i => by
      have : ∀ j : Fin k, M_mat i j ^ 2 ≤ r_vec i * M_mat i j := fun j => by
        rw [sq]; exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b => M_mat i b) (fun _ _ => hM_nn i _) (Finset.mem_univ j)) (hM_nn i j)
      exact (Finset.sum_le_sum fun j _ => this j).trans_eq (by rw [← Finset.mul_sum, sq])
    exact (Finset.sum_le_sum fun i _ => hrow_sq i).trans hr_sq
  have hα_sq' : ∑ i : Fin k, α_vec i ^ 2 ≤ 16 / (k : ℝ) ^ 2 * K_cap ^ 2 * wsq := by
    calc ∑ i : Fin k, α_vec i ^ 2 ≤ 8 / (k : ℝ) ^ 2 * (∑ i : Fin k, r_vec i ^ 2 + ∑ j : Fin k, c_vec j ^ 2) := hα_sq
      _ ≤ 8 / (k : ℝ) ^ 2 * (K_cap ^ 2 * wsq + K_cap ^ 2 * wsq) :=
          mul_le_mul_of_nonneg_left (add_le_add hr_sq hc_sq) (by positivity)
      _ = 16 / (k : ℝ) ^ 2 * K_cap ^ 2 * wsq := by ring
  have hβ_sq' : ∑ j : Fin k, β_vec j ^ 2 ≤ 16 / (k : ℝ) ^ 2 * K_cap ^ 2 * wsq := by
    calc ∑ j : Fin k, β_vec j ^ 2 ≤ 8 / (k : ℝ) ^ 2 * (∑ i : Fin k, r_vec i ^ 2 + ∑ j : Fin k, c_vec j ^ 2) := hβ_sq
      _ ≤ 8 / (k : ℝ) ^ 2 * (K_cap ^ 2 * wsq + K_cap ^ 2 * wsq) :=
          mul_le_mul_of_nonneg_left (add_le_add hr_sq hc_sq) (by positivity)
      _ = 16 / (k : ℝ) ^ 2 * K_cap ^ 2 * wsq := by ring
  have hE_sq' : ∑ i : Fin k, ∑ j : Fin k, E_mat i j ^ 2 ≤ 12 * K_cap ^ 2 * (wsq + 1 / (k : ℝ)) := by
    have hWtot_sq : (∑ i : Fin k, ∑ j : Fin k, M_mat i j) ^ 2 ≤ K_cap ^ 2 := by
      rw [hM_tot]; exact pow_le_pow_left₀ hWd_nn hWd_le 2
    have h8k : 8 / (k : ℝ) ^ 2 * (∑ i : Fin k, ∑ j : Fin k, M_mat i j) ^ 2 ≤ 8 * K_cap ^ 2 * (1 / (k : ℝ)) := by
      have hk_inv : 1 / (k : ℝ) ^ 2 ≤ 1 / (k : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk_pos]; nlinarith only [hk16]
      calc 8 / (k : ℝ) ^ 2 * (∑ i : Fin k, ∑ j : Fin k, M_mat i j) ^ 2
          ≤ 8 * (1 / (k : ℝ) ^ 2) * K_cap ^ 2 := by
            rw [show 8 / (k : ℝ) ^ 2 = 8 * (1 / (k : ℝ) ^ 2) by ring]
            exact mul_le_mul_of_nonneg_left hWtot_sq (by positivity)
        _ ≤ 8 * (1 / (k : ℝ)) * K_cap ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_inv (by norm_num)) (sq_nonneg _)
        _ = 8 * K_cap ^ 2 * (1 / (k : ℝ)) := by ring
    have h64k : 64 / (k : ℝ) * (∑ i : Fin k, r_vec i ^ 2 + ∑ j : Fin k, c_vec j ^ 2) ≤ 8 * K_cap ^ 2 * wsq := by
      have h128k : 128 / (k : ℝ) ≤ 8 := by rw [div_le_iff₀ hk_pos]; linarith
      calc _ ≤ 64 / (k : ℝ) * (K_cap ^ 2 * wsq + K_cap ^ 2 * wsq) :=
            mul_le_mul_of_nonneg_left (add_le_add hr_sq hc_sq) (by positivity)
        _ = (128 / (k : ℝ)) * (K_cap ^ 2 * wsq) := by ring
        _ ≤ 8 * (K_cap ^ 2 * wsq) := mul_le_mul_of_nonneg_right h128k (by positivity)
        _ = 8 * K_cap ^ 2 * wsq := by ring
    have hk_nn : 0 ≤ K_cap ^ 2 * (1 / (k : ℝ)) := by positivity
    calc ∑ i : Fin k, ∑ j : Fin k, E_mat i j ^ 2
        ≤ 4 * ∑ i : Fin k, ∑ j : Fin k, M_mat i j ^ 2 +
          8 / (k : ℝ) ^ 2 * (∑ i : Fin k, ∑ j : Fin k, M_mat i j) ^ 2 +
          64 / (k : ℝ) * (∑ i : Fin k, r_vec i ^ 2 + ∑ j : Fin k, c_vec j ^ 2) := hE_sq
      _ ≤ 4 * (K_cap ^ 2 * wsq) + 8 * K_cap ^ 2 * (1 / (k : ℝ)) + 8 * K_cap ^ 2 * wsq := by linarith only [hM_sq, h8k, h64k]
      _ ≤ 12 * K_cap ^ 2 * (wsq + 1 / (k : ℝ)) := by linarith only [hk_nn]
  have hm_sw : unifK k (fun π => (M1_of δ_sw π) ^ 2) ≤ 16 * L ^ 4 * wsq :=
    (PermMenshov.unifK_max_arc_1d_sq_le hk2 δ_sw hδsw_0).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hL2_le_L4 (by norm_num)) hδsw_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hm_D : unifK k (fun π => (M1_of δ_D π) ^ 2) ≤ 16 * L ^ 4 * K_cap ^ 2 * wsq := by
    calc unifK k (fun π => (M1_of δ_D π) ^ 2)
        ≤ 16 * L ^ 2 * ∑ j : Fin k, δ_D j ^ 2 := PermMenshov.unifK_max_arc_1d_sq_le hk2 δ_D hδD_0
      _ ≤ 16 * L ^ 4 * (K_cap ^ 2 * wsq) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL2_le_L4 (by norm_num)) hδD_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 16 * L ^ 4 * K_cap ^ 2 * wsq := by ring
  have hm_α : 4 * (k : ℝ) ^ 2 * unifK k (fun π => (M1_of α_vec π) ^ 2) ≤ 1024 * L ^ 4 * K_cap ^ 2 * wsq := by
    calc 4 * (k : ℝ) ^ 2 * unifK k (fun π => (M1_of α_vec π) ^ 2)
        ≤ 4 * (k : ℝ) ^ 2 * (16 * L ^ 2 * ∑ i : Fin k, α_vec i ^ 2) :=
          mul_le_mul_of_nonneg_left (PermMenshov.unifK_max_arc_1d_sq_le hk2 α_vec hα0) (by positivity)
      _ ≤ 4 * (k : ℝ) ^ 2 * (16 * L ^ 4 * (16 / (k : ℝ) ^ 2 * K_cap ^ 2 * wsq)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hL2_le_L4 (by norm_num)) hα_sq'
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (by positivity)
      _ = 1024 * L ^ 4 * K_cap ^ 2 * wsq := by field_simp [hk_pos.ne']; ring
  have hm_β : 4 * (k : ℝ) ^ 2 * unifK k (fun π => (M1_of β_vec π) ^ 2) ≤ 1024 * L ^ 4 * K_cap ^ 2 * wsq := by
    calc 4 * (k : ℝ) ^ 2 * unifK k (fun π => (M1_of β_vec π) ^ 2)
        ≤ 4 * (k : ℝ) ^ 2 * (16 * L ^ 2 * ∑ j : Fin k, β_vec j ^ 2) :=
          mul_le_mul_of_nonneg_left (PermMenshov.unifK_max_arc_1d_sq_le hk2 β_vec hβ0) (by positivity)
      _ ≤ 4 * (k : ℝ) ^ 2 * (16 * L ^ 4 * (16 / (k : ℝ) ^ 2 * K_cap ^ 2 * wsq)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hL2_le_L4 (by norm_num)) hβ_sq'
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (by positivity)
      _ = 1024 * L ^ 4 * K_cap ^ 2 * wsq := by field_simp [hk_pos.ne']; ring
  have hm_E : unifK k (fun π => (M2_of E_mat π) ^ 2) ≤ 393216 * L ^ 4 * K_cap ^ 2 * (wsq + 1 / (k : ℝ)) := by
    calc unifK k (fun π => (M2_of E_mat π) ^ 2)
        ≤ 32768 * L ^ 4 * ∑ i : Fin k, ∑ j : Fin k, E_mat i j ^ 2 :=
          PermMenshov.unifK_max_arc_2d_sq_le hk4 E_mat hE_diag hE_row hE_col
      _ ≤ 32768 * L ^ 4 * (12 * K_cap ^ 2 * (wsq + 1 / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hE_sq' (by positivity)
      _ = 393216 * L ^ 4 * K_cap ^ 2 * (wsq + 1 / (k : ℝ)) := by ring
  have h1K : 1 ≤ K_cap ^ 2 := by nlinarith only [hK]
  have hwsq_L : (292 * K_cap * Real.sqrt wsq) ^ 2 ≤ 85264 * L ^ 4 * K_cap ^ 2 * wsq := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hwsq_nn]
    have hnn : 0 ≤ 85264 * K_cap ^ 2 * wsq := by positivity
    nlinarith only [h1_le_L4, hnn]
  have hk_L : (2 * K_cap / (k : ℝ)) ^ 2 ≤ 4 * L ^ 4 * K_cap ^ 2 * (1 / (k : ℝ)) := by
    have hk_inv : 1 / (k : ℝ) ^ 2 ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk_pos]; nlinarith only [hk16]
    have h1 : (2 * K_cap / (k : ℝ)) ^ 2 = 4 * K_cap ^ 2 * (1 / (k : ℝ) ^ 2) := by ring
    rw [h1]
    have h2 : 4 * K_cap ^ 2 * (1 / (k : ℝ) ^ 2) ≤ 4 * K_cap ^ 2 * (1 / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hk_inv (by positivity)
    have hnn : 0 ≤ 4 * K_cap ^ 2 * (1 / (k : ℝ)) := by positivity
    have h3 : 4 * K_cap ^ 2 * (1 / (k : ℝ)) ≤ 4 * L ^ 4 * K_cap ^ 2 * (1 / (k : ℝ)) := by
      nlinarith only [h1_le_L4, hnn]
    exact h2.trans h3
  have hsw_term : (88 * K_cap) ^ 2 * unifK k (fun π => (M1_of δ_sw π) ^ 2) ≤
      123904 * L ^ 4 * K_cap ^ 2 * wsq := by
    calc _ ≤ (88 * K_cap) ^ 2 * (16 * L ^ 4 * wsq) := mul_le_mul_of_nonneg_left hm_sw (sq_nonneg _)
      _ = 123904 * L ^ 4 * K_cap ^ 2 * wsq := by ring
  have hD_term : 4 * unifK k (fun π => (M1_of δ_D π) ^ 2) ≤ 64 * L ^ 4 * K_cap ^ 2 * wsq := by
    linarith only [hm_D]
  have hWs_K : (Ws - w_same) ^ 2 ≤ K_cap ^ 2 * (Ws - w_same) ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) h1K
  have hWd_K : (Wd - w_diff) ^ 2 ≤ K_cap ^ 2 * (Wd - w_diff) ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) h1K
  have hL4_wsq_nn : 0 ≤ L ^ 4 * K_cap ^ 2 * wsq := by positivity
  have hL4_k_nn : 0 ≤ L ^ 4 * K_cap ^ 2 * (1 / (k : ℝ)) := by positivity
  have hmu2_nn : 0 ≤ K_cap ^ 2 * mu ^ 2 := by positivity
  have hcm2_nn : 0 ≤ K_cap ^ 2 * (cm - η₀) ^ 2 := by positivity
  have hWs2_nn : 0 ≤ K_cap ^ 2 * (Ws - w_same) ^ 2 := by positivity
  have hWd2_nn : 0 ≤ K_cap ^ 2 * (Wd - w_diff) ^ 2 := by positivity
  have hcm_abs : (80 * K_cap * |cm - η₀|) ^ 2 = 6400 * K_cap ^ 2 * (cm - η₀) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  have hmu_sq : (73 * K_cap * mu) ^ 2 = 5329 * K_cap ^ 2 * mu ^ 2 := by ring
  calc unifK k (fun τ => (arcDevMat d l (σ * BoxReconnectQ25.liftPerm T hT τ) W η₀ w_same w_diff) ^ 2)
      ≤ 11 * (5329 * K_cap ^ 2 * mu ^ 2 +
          85264 * L ^ 4 * K_cap ^ 2 * wsq +
          4 * L ^ 4 * K_cap ^ 2 * (1 / (k : ℝ)) +
          6400 * K_cap ^ 2 * (cm - η₀) ^ 2 +
          123904 * L ^ 4 * K_cap ^ 2 * wsq +
          64 * L ^ 4 * K_cap ^ 2 * wsq +
          1024 * L ^ 4 * K_cap ^ 2 * wsq +
          1024 * L ^ 4 * K_cap ^ 2 * wsq +
          393216 * L ^ 4 * K_cap ^ 2 * (wsq + 1 / (k : ℝ)) +
          K_cap ^ 2 * (Ws - w_same) ^ 2 +
          K_cap ^ 2 * (Wd - w_diff) ^ 2) := by
        refine havg_le.trans ?_
        rw [hcm_abs, hmu_sq]
        linarith only [hwsq_L, hk_L, hsw_term, hD_term, hm_α, hm_β, hm_E, hWs_K, hWd_K]
    _ ≤ (10 ^ 10 : ℝ) * K_cap ^ 2 *
          (L ^ 4 * (wsq + 1 / (k : ℝ)) + mu ^ 2 + (cm - η₀) ^ 2 + (Ws - w_same) ^ 2 + (Wd - w_diff) ^ 2) := by
        linarith only [hL4_wsq_nn, hL4_k_nn, hmu2_nn, hcm2_nn, hWs2_nn, hWd2_nn]

end DeterministicMatrixBound

end

end Conjectures.EdgePublic.TothBridgeContactMeasures.ArcMatrixRewire
