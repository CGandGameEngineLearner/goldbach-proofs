import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PMix
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.EOp

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783 CyclicFourierFejer

variable {d l r m k p : ℕ}




open Hide801

lemma mix_move (h : ℕ) (p : ℝ) (f : ℕ → KTest k) (π : Perm (Fin k)) :
    mix h (fun i => move p (f i) π) = move p (fun q => mix h (fun i => f i q)) π := by
  simp only [move,K_op,mix_sub,mix_mul,mix_sum]

lemma mix_iter_move (h : ℕ) (p : ℝ) (F : KTest k) (π : Perm (Fin k)) :
    mix h (fun i => (move p)^[i] F π) = (move (p/2))^[h] F π := by
  induction h generalizing π with
  | zero => rfl
  | succ h ih =>
    rw [mix_succ,ih,Function.iterate_succ_apply']
    simp only [Function.iterate_succ_apply',mix_move,ih]
    unfold move
    ring

lemma move_adjoint (p : ℝ) (f g : KTest k) :
    unifK k (fun π => f π * move p g π) = unifK k (fun π => move p f π * g π) := by
  have a (x y z : ℝ) : x * (y - p * (y-z)) = x*y - p * (x*y-x*z) := by ring
  have b (x y z : ℝ) : (x - p * (x-z)) * y = x*y - p * (x*y-z*y) := by ring
  simp only [move,a,b,unifK_sub,unifK_smul,K_op_self_adjoint]

lemma move_iter_adjoint (p : ℝ) (n : ℕ) (f g : KTest k) :
    unifK k (fun π => f π * (move p)^[n] g π) =
      unifK k (fun π => (move p)^[n] f π * g π) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply' (move p) n g,
      Function.iterate_succ_apply (move p) n f]
    rw [move_adjoint,ih]

lemma mix_unifK (h : ℕ) (f : ℕ → KTest k) :
    mix h (fun i => unifK k (f i)) = unifK k (fun π => mix h (fun i => f i π)) := by
  simp only [unifK,mix_sum,mix_mul]

lemma mix_eng (p : ℝ) (F : KTest k) (h : ℕ) :
    mix h (fun i => mix h (fun j => unifK k (fun π => F π * (move p)^[i+j] F π))) =
      eng ((move (p/2))^[h] F) := by
  have ha (i j : ℕ) :
      unifK k (fun π => F π * (move p)^[i+j] F π) =
      unifK k (fun π => (move p)^[i] F π * (move p)^[j] F π) := by
    simp only [Function.iterate_add_apply,move_iter_adjoint]
  simp only [ha,mix_unifK,mix_mul,mix_mul_right,mix_iter_move,eng,sq]

end
end Mask847
