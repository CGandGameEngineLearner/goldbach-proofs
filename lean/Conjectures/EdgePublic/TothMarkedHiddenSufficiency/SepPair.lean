import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SepRoots
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SepSeq
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.HistPairPoint

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783
open History726

variable {d l h i j R K a m n : ℕ} {β M P c : ℝ} {f : (ℕ → ℝ) → ℝ}

def sepObs (hij : i+j=h) (e : Fin h → E d l) (f : (ℕ → ℝ) → ℝ) (σ : Perm (X d l)) :=
  f (ranks d l (σ * leftNet d l hij e)) * f (ranks d l (σ * rightNet d l hij e))

def sepKernel (d l : ℕ) (β : ℝ) (f : (ℕ → ℝ) → ℝ) (m : ℕ) :=
  let k := k_param d l
  let F := fun π : Perm (Fin k) => f (fun i => eta_L d l β * ranksK k π i)
  unifK k (fun π => F π * ((K_op k)^[m] F π))

def sepMean {d : ℕ} (hd : 3 ≤ d) (l h R a : ℕ) (β : ℝ) (f : (ℕ → ℝ) → ℝ) :=
  let p := lambda_ball d l (by omega) R a β
  ∑ m ∈ range (h+1), (Nat.choose h m:ℝ) * p^m * (1-p)^(h-m) * sepKernel d l β f m

private lemma uniform_abs {k : ℕ} (F : Perm (Fin k) → ℝ) (hb : ∀ π, |F π| ≤ 1) :
    |unifK k F| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨(unifK_const k (-1)).symm.le.trans (unifK_mono fun π => (abs_le.mp (hb π)).1),
    (unifK_mono fun π => (abs_le.mp (hb π)).2).trans (unifK_const k 1).le⟩

lemma sep_obs_bd (hij : i+j=h) (e : Fin h → E d l) (hf : bl f) (σ : Perm (X d l)) :
    |sepObs hij e f σ| ≤ 1 := by
  unfold sepObs
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.1 _)).trans (hf.1 _)

lemma sep_kernel_bd (d l : ℕ) (β : ℝ) (hf : bl f) (m : ℕ) : |sepKernel d l β f m| ≤ 1 := by
  let F := fun π : Perm (Fin (k_param d l)) => f (fun i => eta_L d l β * ranksK _ π i)
  refine uniform_abs _ (fun π => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.1 _)).trans
    (K_op_iter_abs_le _ F zero_le_one (fun _ => hf.1 _) m π)

lemma sep_mean_bd (hd : 3 ≤ d) (l h R a : ℕ) (hβ : 0 ≤ β) (hf : bl f) :
    |sepMean hd l h R a β f| ≤ 1 := by
  let p := lambda_ball d l (by omega) R a β
  have hp : 0 ≤ p ∧ p ≤ 1 := lambda_ball_bounds _ _ _ hβ
  have hq := sub_nonneg.mpr hp.2
  have hp' := hp.1
  unfold sepMean
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ range (h+1), p^m * (1-p)^(h-m) * (Nat.choose h m:ℝ) := by
      apply sum_le_sum
      intro m _
      rw [abs_mul, abs_of_nonneg (by change 0 ≤ _ * p^m * (1-p)^(h-m); positivity)]
      exact (mul_le_of_le_one_right (by change 0 ≤ _ * p^m * (1-p)^(h-m); positivity)
        (sep_kernel_bd d l β hf m)).trans_eq (by ring)
    _ = 1 := by rw [← add_pow]; simp

def sepSmall (h k a V : ℕ) := (h:ℝ) * a / V + 4 * (h:ℝ)^2/k

lemma sep_point {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c) (hij : i+j=h)
    {e : Fin h → E d l} (hf : bl f) (hR : 8 ≤ R) (hsep : PairSep d l R h e)
    (hfit : 1 + (a+1)*K < R) (ha : a ≤ a_loc l)
    (hm : ⌊(V d l:ℝ) / scale (k_param d l)⌋₊ ≤ m)
    {z : X d l} {t : BoxInj d l (r_param d l) (k_param d l)} {w : Fin n → E d l}
    (hc : HopClear R K e n w) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    |unifK (k_param d l) (fun τ => sepObs hij e f (σ * liftPerm T hT τ)) -
      sepKernel d l β f (ballEffCount d l R a h e n w)| ≤
      sepSmall h (k_param d l) a (V d l) +
      cost (sepRoot e) a m h 0 2 (eta_L d l β) β σ T hT := by
  intro σ T hT
  have hsc := scale_pos d l
  by_cases hs : Safe (sepRoot e) a σ T
  · have hg := sep_good hsep hfit hc hs
    have hk : 1 ≤ k_param d l := by have := sp.hk_ge16; omega
    have he : 0 ≤ eta_L d l β := le_trans (by norm_num) sp.heta_lo
    have hq := paired_pointwise hij hk hR hsep hg he f hf
    have hw : 0 ≤ size σ T hT := Real.sqrt_nonneg _
    have hv : (∑ i, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) ≤
        (h:ℝ) * (size σ T hT + size σ T hT) := by
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        (sum_le_sum (s:=univ) (g := fun _ : Fin h => size σ T hT + size σ T hT) fun i _ =>
          by exact add_le_add (sep_sat σ T hT (e i).1) (sep_sat σ T hT (edgeEnd2 (e i))))
    refine hq.trans ?_
    have hx : 0 ≤ scale (k_param d l) * (maxUncut σ T + size σ T hT) :=
      mul_nonneg hsc.le (add_nonneg (by unfold maxUncut; positivity) hw)
    unfold cost loss sepSmall
    simp only [sub_self, abs_zero]
    unfold σ T hT size at *
    nlinarith only [hv,hx,pin_nn (sepRoot e) (net d l n w) (shiftedCut t z),
      med_nn (sepRoot e) a m (net d l n w),hw,mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) hw]
  · have hm' := sep_fail (β:=β) (m:=h) hT ha hm hs
    refine (abs_sub _ _).trans ((add_le_add (uniform_abs _ (fun _ => sep_obs_bd hij e hf _))
      (sep_kernel_bd d l β hf _)).trans ?_)
    rw [one_add_one_eq_two]
    exact le_add_of_nonneg_of_le (by unfold sepSmall; positivity) hm'

end
end Hide801
