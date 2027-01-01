import Conjectures.EdgePublic.TothCoupledClockSkeleton
import Conjectures.EdgePublic.TothActualBridgeRefreshWindow.Transition
import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.WalkMark
import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.WalkNear

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace HC10
open Path765 Win490 Air495 Usha414
variable {d l n : ℕ} {β η p : ℝ} {f g : Air495.Y → ℝ}

structure Heat (d : ℕ) (β η p : ℝ) : Prop where
  hd : 3 ≤ d
  hb : 0 < β
  he : 0 < η
  he' : η ≤ 1
  hp : 0 < p
  hp' : p ≤ 1
  sp : ∃ M D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ᶠ l in atTop, WindowParamsSpec d l hd β M D c
  hu : Tendsto (fun l => eta_L d l β) atTop (𝓝 η)
  hq : Tendsto (fun l => lambda_ball d l (by have := hd; omega) (R_ball_param l) (a_loc l) β)
    atTop (𝓝 p)
  sm : Mark783.HitSmall d β

def power (η p : ℝ) (f : Y → ℝ) (n : ℕ) := (Path765.kernel η p)^[n] f

theorem power_step (η p : ℝ) (f : Y → ℝ) (n : ℕ) :
    power η p f (n+1) = Path765.kernel η p (power η p f n) :=
  Function.iterate_succ_apply' _ _ _

theorem power_scale (η p : ℝ) (f : Y → ℝ) (a : ℝ) (n : ℕ) :
    power η p (fun y => a * f y) n = fun y => a * power η p f n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power_step, power_step, ih]
    funext x
    have h (i j) : RefreshPath.payoff (fun z => a * power η p f n z) x i j =
        a * RefreshPath.payoff (power η p f n) x i j := by
      unfold RefreshPath.payoff
      split
      · exact intervalIntegral.integral_const_mul _ _
      · rfl
    simp only [Path765.kernel,h,← mul_sub,mul_left_comm (_ * _) a,tsum_mul_left]
    ring

section
open RefreshPath

lemma power_col (H : Heat d β η p) (hf : Col f) (n : ℕ) :
    Col (power η p f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [power_step]
    have hm (i : ℕ) : Measurable (fun x : {x : Air495.Y // State x} => prob η x.val i) := by
      have hi (j : ℕ) : Measurable (fun x : {x : Air495.Y // State x} => x.val j) :=
        (measurable_pi_apply j).comp measurable_subtype_coe
      unfold prob
      exact ((hi i).min (measurable_const.max (measurable_const.sub
        (Finset.measurable_sum _ fun j _ => hi j)))).div_const _
    refine ⟨ih.1.add (measurable_const.mul ?_), ?_⟩
    · exact Measurable.tsum fun i => Measurable.tsum fun j =>
        ((hm i).mul (hm j)).mul ((colPay ih i j).sub ih.1)
    · intro x hx
      rw [kernel_mix H.he H.he' hx p ih.2]
      exact Usha411.prefixMix H.hp.le H.hp' (ih.2 x hx) (pair_bound
        (state_mem (prob_state H.he H.he' hx)) (TothMixing.payoff_bound_state ih.2 hx))

lemma power_gap (H : Heat d β η p) (hf : Col f) (hg : Col g)
    {ε : ℝ} (he : ∀ x, State x → |f x-g x| ≤ ε) (n : ℕ) :
    ∀ x, State x → |power η p f n x - power η p g n x| ≤ ε := by
  induction n with
  | zero => exact he
  | succ n ih =>
    intro x hx
    have hu := power_col H hf n
    have hv := power_col H hg n
    rw [power_step,power_step,kernel_mix H.he H.he' hx p hu.2,kernel_mix H.he H.he' hx p hv.2]
    refine Usha411.prefixMixDiff H.hp.le H.hp' (ih x hx) ?_
    have hh := state_mem (prob_state H.he H.he' hx)
    rw [← pair_sub hh (TothMixing.payoff_bound_state hu.2 hx)
      (TothMixing.payoff_bound_state hv.2 hx)]
    apply pair_bound hh
    intro i j
    by_cases hij : i = j
    · subst j
      rw [payoff_diag,payoff_diag, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      apply colMean _ (colDiag hu hx i) (colDiag hv hx i)
      · exact Filter.Eventually.of_forall fun t => ih _
          (RefreshPath.rank_state (cut_nn hx.2.1 i (clip_mem t)) (cut_sum hx.2.2 i (clip t)))
      · simp [Measure.real]
    · simp only [payoff,ite_eq_right hij]
      exact ih _ (RefreshPath.rank_state (join_nn hx.2.1 i j) (join_sum hx.2.2 hij))
end

def readOut (f : Y → ℝ) : ℕ → List Y → ℝ
  | 0 => fun w => f (w.headD 0)
  | n+1 => tailF (readOut f n)

lemma readObs (hb : bl f) (hm : Measurable f) (n : ℕ) : observable (readOut f n) := by
  induction n with
  | zero =>
    refine ⟨fun _ => hb.1 _, ?_, ?_⟩
    · intro n
      cases n with
      | zero => simp only [readOut,List.ofFn_zero]; exact measurable_const
      | succ n =>
        simp only [readOut,List.ofFn_succ,List.headD_cons]
        exact hm.comp (measurable_pi_apply (0 : Fin (n+1)))
    · intro n x y r hr h
      cases n with
      | zero => simpa using hr
      | succ n =>
        simp only [readOut,List.ofFn_succ,List.headD_cons]
        exact hb.2 _ _ _ (h 0)
  | succ n ih => exact tailObs ih

lemma readLast (f : Y → ℝ) (n : ℕ) (x : Fin (n+1) → Y) :
    readOut f n (List.ofFn x) = f (x (Fin.last n)) := by
  induction n with
  | zero => simp [readOut,List.ofFn_succ]
  | succ n ih => rw [readOut,tailF,List.ofFn_succ,List.tail_cons,ih]; simp

lemma readPow (η p : ℝ) (f : Y → ℝ) (n : ℕ) : ip η p (readOut f n) n [] = power η p f n := by
  have h (k : ℕ) (w : List Y) (hw : w.length + k = n) :
      ip η p (readOut f n) k w = power η p f k := by
    induction k generalizing w with
    | zero =>
      funext x
      change readOut f n (w ++ [x]) = f x
      simp only [Nat.add_zero] at hw
      subst n
      induction w with
      | nil => rfl
      | cons y w ih => simpa only [List.length_cons,readOut,tailF,List.cons_append,List.tail_cons] using ih
    | succ k ih =>
      funext x
      rw [ip_step,power_step,ih (w ++ [x]) (by simp; omega)]
  exact h n [] (by simp)

lemma readActual (d l : ℕ) (f : Y → ℝ) (n : ℕ) (σ : Perm (X d l)) :
    actual d l (readOut f n) n σ = Hide801.walk (Hide801.flat d l) n f σ := by
  rw [actual_eq,Hide801.walk_flat]
  let rev : (Fin n → E d l) ≃ (Fin n → E d l) :=
    ⟨fun e i => e i.rev,fun e i => e i.rev,by intro e;ext i <;> simp,by intro e;ext i <;> simp⟩
  unfold edgeAvg
  congr 1
  rw [← Equiv.sum_comp rev (fun e => f (ranks d l (σ * net d l n e)))]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [rawSide]
  simp only [readLast, Fin.val_last, List.take_of_length_le (show (List.finRange n).length ≤ n by simp)]
  have hr : ((List.finRange n).map (fun i => step d l (e i))).reverse =
      (List.finRange n).map (fun i => step d l (rev e i)) := by
    rw [← List.map_reverse]
    apply List.ext_getElem
    · simp
    · intro k hk₁ hk₂
      have hk : k < n := by simpa using hk₂
      simp only [List.getElem_map,List.getElem_reverse,List.getElem_finRange,List.length_finRange]
      change step _ _ (e _) = step _ _ (e (Fin.rev _))
      congr 2
      ext
      simp [Fin.rev]
      omega
  rw [hr]
  rfl

end HC10
end
