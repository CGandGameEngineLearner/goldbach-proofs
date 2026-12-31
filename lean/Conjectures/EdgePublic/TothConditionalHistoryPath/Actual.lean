import Conjectures.EdgePublic.TothConditionalHistoryPath.FixedFork

namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Finset Usha411

lemma edge_fork {d l n : ℕ} (f : (Fin n → E d l) → ℝ) :
    edgeAvg d l (n+n) (fun e => f (e ∘ Fin.castAdd n) * f (e ∘ Fin.natAdd n)) =
    (edgeAvg d l n f)^2 := by
  unfold edgeAvg
  rw [sum_fork n f f, pow_add, one_div, one_div, mul_inv]
  ring

lemma actual_sq {d l k : ℕ} (hd : 3 ≤ d) (u q : ℝ) (F : List (ℕ → ℝ) → ℝ)
    (n : ℕ) (σ : Equiv.Perm (X d l)) (π : Equiv.Perm (Fin k)) :
    (actual d l F n σ - finitePath k u q F n π)^2 =
      4 * edgeAvg d l (n+n) (fun e => realBoth u q F e σ π) := by
  let c := finitePath k u q F n π
  let f (e : Fin n → E d l) := center (rawSide F e σ) c
  have he : edgeAvg d l n f = (actual d l F n σ-c)/2 := by
    have eq (e : Fin n → E d l) : f e = 1/2 * (rawSide F e σ - c) := by
      unfold f center
      ring
    rw [funext eq, edgeAvg_smul, edgeAvg_sub, edgeAvg_const d l n (by omega), actual_eq]
    ring
  rw [show edgeAvg d l (n+n) (fun e => realBoth u q F e σ π) = (edgeAvg d l n f)^2
      from edge_fork f, he]
  unfold c
  ring

lemma actual_exchange {d l k : ℕ} (hd : 3 ≤ d) (a u q : ℝ) (F : List (ℕ → ℝ) → ℝ)
    (n : ℕ) (T : Fin k → X d l) (hT : Function.Injective T) :
    avg d l a (fun σ => unifK k (fun τ =>
      (actual d l F n (σ * liftPerm T hT τ) -
        finitePath k u q F n (segPerm σ T hT * τ)) ^ 2)) =
    4 * edgeAvg d l (n+n) (fun e => avg d l a (fun σ => unifK k (fun τ =>
      realBoth u q F e (σ * liftPerm T hT τ) (segPerm σ T hT * τ)))) := by
  simp_rw [actual_sq hd]
  unfold edgeAvg
  simp only [avg_mul_const, avg_sum, unifK_smul, unifK_sum]

theorem actual_compare {d l : ℕ} (hd : 3 ≤ d) {a M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hCp : 0 < C_p) (hc : 0 < c_lam_lo)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F)
    (n : ℕ) (hn : (n : ℝ) ≤ Real.sqrt (k_param d l : ℝ) / 8) :
    let r := r_param d l
    let k := k_param d l
    let u := eta_L d l a
    let q := lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a
    boxCutAvg d l r k (fun z t => avg d l a (fun σ => unifK k (fun τ =>
      (actual d l F n (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ) -
        finitePath k u q F n (segPerm σ (shiftedCut t z) (shiftedCut_injective t z) * τ)) ^ 2))) ≤
      (200 * C_p + 200) * (1 + (n:ℝ)) / Real.sqrt (k : ℝ) := by
  intro r k u q
  have hh : ((n+n:ℕ):ℝ) ≤ Real.sqrt (k_param d l : ℝ) / 4 := by
    rw [Nat.cast_add]
    linarith only [hn]
  have h := fixed_fork (j:=n) hd ha0 spec hh F hf
  dsimp only at h
  rw [sub_zero] at h
  simp_rw [actual_exchange hd]
  rw [boxCutAvg_smul]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_div_assoc, Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]


end
end Path765
