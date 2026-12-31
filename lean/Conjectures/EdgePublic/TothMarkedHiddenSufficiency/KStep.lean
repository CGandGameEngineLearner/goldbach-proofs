import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup0

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}

abbrev KTest (k : ℕ) := Perm (Fin k) → ℝ

def eng (F : KTest k) := unifK k (fun π => (F π)^2)

def move (p : ℝ) (F : KTest k) : KTest k :=
  fun π => F π - p * (F π - K_op k F π)

lemma moveH (p : ℝ) (m : ℕ) (F : KTest k) :
    H_m k m (move p F) = move p (H_m k m F) := by
  unfold move
  rw [H_m_sub,H_m_smul,H_m_sub,H_m_comm_K_op]

lemma moveK (p : ℝ) (F : KTest k) :
    K_op k (move p F) = move p (K_op k F) := by
  unfold move
  rw [K_op_sub,K_op_smul,K_op_sub]

lemma move_bound {F : KTest k} (hb : ∀ π, |F π| ≤ 2) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∀ π, |move p F π| ≤ 2 := by
  intro π
  have ha := abs_le.mp (hb π)
  have hq := abs_le.mp (K_op_abs_le k F (by norm_num) hb π)
  apply abs_le.mpr
  unfold move
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left hq.1 hp]
  · nlinarith only [mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left hq.2 hp]

lemma op_mono {F G : KTest k} (h : ∀ π, F π ≤ G π) (π : Perm (Fin k)) :
    K_op k F π ≤ K_op k G π := by
  unfold K_op
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _) (by positivity)

lemma op_sq (hk : 1 ≤ k) (F : KTest k) (π : Perm (Fin k)) :
    K_op k F π ^ 2 ≤ K_op k (fun x => (F x)^2) π := by
  let t := K_op k F π
  have h := op_mono (F:=fun x => 2*t*F x - t^2) (G:=fun x => (F x)^2)
    (fun x => by nlinarith [sq_nonneg (F x - t)]) π
  rw [K_op_sub, K_op_smul, K_op_const hk] at h
  dsimp [t] at h
  linarith

def enD (F : KTest k) := unifK k (fun π => F π * (F π - K_op k F π))

lemma step_loss (hk : 1 ≤ k) (F : KTest k) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    eng (move p F) + p*enD F ≤ eng F := by
  have h (π : Perm (Fin k)) : move p F π ^2 + p*(F π * (F π - K_op k F π)) ≤
      (1 - p/2) * (F π)^2 + p/2 * K_op k (fun x => (F x)^2) π := by
    unfold move
    nlinarith only [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
      (sq_nonneg (F π - K_op k F π)),mul_le_mul_of_nonneg_left (op_sq hk F π) hp]
  have HH := unifK_mono h
  rw [unifK_add,unifK_smul,unifK_add,unifK_smul,unifK_smul,unifK_K_op hk] at HH
  unfold eng enD
  exact HH.trans_eq (by ring)

lemma step_decr (hk : 1 ≤ k) (F : KTest k) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    eng (move p F) ≤ eng F :=
  (le_add_of_nonneg_right (mul_nonneg hp (dirichlet_nonneg k F))).trans (step_loss hk F hp hp')

lemma eng_H (hk : 2 ≤ k) (hm : 1 ≤ m) (hl : m ≤ k) (F : KTest k) :
    eng F - eng (H_m k m F) ≤ 4*(m:ℝ)*enD F := by
  have h (π : Perm (Fin k)) : (F π)^2 - (H_m k m F π)^2 ≤
      2 * (F π * (F π - H_m k m F π)) := by
    nlinarith only [sq_nonneg (F π - H_m k m F π)]
  have HH := unifK_mono h
  rw [unifK_sub,unifK_smul] at HH
  unfold eng enD
  linarith only [HH,(H_m_dirichlet_le hk hm hl F).2]

end
end Mask847
