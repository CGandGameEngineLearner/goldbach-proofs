import Mathlib
import Conjectures.EdgePublic.TothActualBridgeRefreshWindow.Poisson
import Conjectures.EdgePublic.TothActualBridgeRefreshWindow.Time

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31
open LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 Path765 Win490

def msCap (f : Y → ℝ) (x : Y) := if RefreshPath.State x then f x else 0

lemma msCapBdd {f : Y → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ x, RefreshPath.State x → |f x| ≤ C) (x : Y) : |msCap f x| ≤ C := by
  unfold msCap
  split
  · exact hf x ‹_›
  · rwa [abs_zero]

lemma msRank {d l : ℕ} (f : Y → ℝ) (σ : Perm (X d l)) :
    msCap f (ranks d l σ) = f (ranks d l σ) := by
  simp [msCap, rank_state]

lemma msScore {d l : ℕ} (f : Y → ℝ) (w : Z d l) :
    msCap f (score w) = f (score w) := msRank f (perm w)

lemma msEdge {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {f g : Y → ℝ} (hf : ∀ x, RefreshPath.State x → |f x| ≤ 1)
    (hg : ∀ x, RefreshPath.State x → |g x| ≤ 1) :
    (∫ w, |plus (mark d l β) (fun z => f (score z)) w - g (score w)| ∂clocks d l β) ≤
      avg d l β (fun σ => |edgeOp d l f σ - g (ranks d l σ)|) := by
  simpa only [msScore, edgeOp, msRank] using edgeGap (l:=l) hd hb
    (msCapBdd zero_le_one hf) (msCapBdd zero_le_one hg)

theorem plusSeq {d : ℕ} (hd : 3 ≤ d) {β M D c : ℝ} (hb : 0 < β)
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M D c) (hD : 0 < D) (hc : 0 < c)
    {η p : ℝ} (he : 0 ≤ η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : Tendsto (Win490.zr d) atTop (𝓝 0))
    (hu : Tendsto (fun l => eta_L d l β) atTop (𝓝 η))
    (hq : Tendsto (fun l => lambda_ball d l (by omega) (R_ball_param l) (a_loc l) β)
      atTop (𝓝 p))
    {G : List Y → ℝ} (hg : observable G) (n : ℕ) :
    Tendsto (fun l => ∫ w, |plus (mark d l β) (fun z : Z d l => ip η p G n [] (score z)) w -
      ip η p (tailF G) (n+1) [] (score w)| ∂clocks d l β) atTop (𝓝 0) := by
  refine squeeze_zero (fun l => integral_nonneg fun _ => abs_nonneg _) (fun l => ?_)
    (pointSeq hd hb sp hD hc he he' hp hp' hz hu hq hg n)
  exact msEdge hd hb (ip_bound he he' hp hp' hg n [])
    (ip_bound he he' hp hp' (tailObs hg) (n+1) [])

lemma msBalance {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {f g h : Y → ℝ} (hf : ∀ x, RefreshPath.State x → |f x| ≤ 1)
    (hg : ∀ x, RefreshPath.State x → |g x| ≤ 1)
    (hh : ∀ x, RefreshPath.State x → |h x| ≤ 1) :
    (∫ w, g (score w)^2 - f (score w) * h (score w) ∂clocks d l β) =
      avg d l β (fun σ => g (ranks d l σ)^2 - f (ranks d l σ) * h (ranks d l σ)) := by
  let b (x : Y) := g x ^ 2 - f x * h x
  have hbnd : ∀ x, RefreshPath.State x → |b x| ≤ 2 := by
    intro x hx
    refine (abs_sub _ _).trans ?_
    rw [abs_pow, abs_mul]
    have hx1 := pow_le_pow_left₀ (abs_nonneg _) (hg x hx) 2
    have hx2 := mul_le_mul (hf x hx) (hh x hx) (abs_nonneg _) zero_le_one
    linarith
  have hs : Starts d l β := startAvg d l hd hb
  simpa only [msScore, msRank, b] using baseCollect hb hs (msCap b) (scoreAny (msCap b))
    (msCapBdd (by norm_num) hbnd)


section MsMoments

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

lemma msMeanSq {x y : X → ℝ} (hx : Integrable x μ) (hy : Integrable y μ)
    (hx2 : Integrable (fun w => x w ^ 2) μ) (hy2 : Integrable (fun w => y w ^ 2) μ)
    (hxy : Integrable (fun w => x w * y w) μ) :
    (∫ w, |x w - y w| ∂μ)^2 ≤
      (∫ w, x w ^ 2 ∂μ) - 2 * (∫ w, x w * y w ∂μ) + (∫ w, y w ^ 2 ∂μ) := by
  let a := ∫ w, |x w - y w| ∂μ
  have habs : Integrable (fun w => |x w - y w|) μ := (hx.sub hy).abs
  have h1 : Integrable (fun w => x w ^ 2 - 2 * (x w * y w)) μ :=
    hx2.sub (hxy.const_mul 2)
  have h2 : Integrable (fun w => x w ^ 2 - 2 * (x w * y w) + y w ^ 2) μ :=
    h1.add hy2
  have h := integral_mono (habs.const_mul (2*a)) (h2.add (integrable_const (a^2))) (by
    intro w
    simp only [Pi.add_apply]
    nlinarith only [sq_nonneg (|x w - y w| - a), sq_abs (x w - y w)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add h2 (integrable_const _), integral_add h1 hy2,
    integral_sub hx2 (hxy.const_mul 2), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  unfold a at h
  linarith only [h]

omit [IsProbabilityMeasure μ] in
lemma msScalar {a y b x j : ℝ} (ha : |a| ≤ 1) (hy : |y| ≤ 1) (hx : |x| ≤ 1) :
    a^2 - 2 * (x * b) + y^2 ≤ 2 * |a-y| + 2 * |b-j| + 2 * (y^2 - x*j) := by
  have h1 : a^2 - y^2 ≤ 2 * |a-y| := by
    rw [sq_sub_sq]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le a y).trans (by linarith)) (abs_nonneg _)
  have h2 : x * (j - b) ≤ |b - j| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm j b]
    exact mul_le_of_le_one_left (abs_nonneg _) hx
  linarith only [h1,h2]

lemma msSqInt {f : X → ℝ} (hf : Measurable f) (bf : ∀ w, |f w| ≤ 1) :
    Integrable (fun w => f w ^ 2) μ := by
  refine intBdd μ (hf.pow_const 2) (C:=1) fun w => ?_
  rw [abs_pow]
  simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (bf w) 2

lemma msProdInt {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ w, |f w| ≤ 1) (bg : ∀ w, |g w| ≤ 1) :
    Integrable (fun w => f w * g w) μ := by
  refine intBdd μ (hf.mul hg) (C:=1) fun w => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (bg _)).trans (bf _)

lemma msSquareCost {f g h a b : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (ha : Measurable a) (hb : Measurable b)
    (bf : ∀ w, |f w| ≤ 1) (bg : ∀ w, |g w| ≤ 1) (bh : ∀ w, |h w| ≤ 1)
    (ba : ∀ w, |a w| ≤ 1) (bb : ∀ w, |b w| ≤ 1) :
    (∫ w, a w^2 ∂μ) - 2 * (∫ w, f w * b w ∂μ) + (∫ w, g w^2 ∂μ) ≤
      2 * (∫ w, |a w - g w| ∂μ) + 2 * (∫ w, |b w - h w| ∂μ) +
        2 * (∫ w, g w^2 - f w*h w ∂μ) := by
  have i1 : Integrable (fun w => a w^2 - 2 * (f w * b w)) μ :=
    (msSqInt ha ba).sub ((msProdInt hf hb bf bb).const_mul 2)
  have i2 : Integrable (fun w => 2 * |a w - g w|) μ :=
    ((intBdd μ ha ba).sub (intBdd μ hg bg)).abs.const_mul 2
  have i3 : Integrable (fun w => 2 * |b w - h w|) μ :=
    ((intBdd μ hb bb).sub (intBdd μ hh bh)).abs.const_mul 2
  have i4 : Integrable (fun w => 2 * (g w^2 - f w*h w)) μ :=
    ((msSqInt hg bg).sub (msProdInt hf hh bf bh)).const_mul 2
  have i23 : Integrable (fun w => 2 * |a w - g w| + 2 * |b w - h w|) μ := i2.add i3
  have hmono := integral_mono (i1.add (msSqInt hg bg)) (i23.add i4)
    (fun w => msScalar (b := b w) (j := h w) (ba w) (bg w) (bf w))
  simp only [Pi.add_apply] at hmono
  rw [integral_add i1 (msSqInt hg bg), integral_sub (msSqInt ha ba)
      ((msProdInt hf hb bf bb).const_mul 2), integral_add i23 i4, integral_add i2 i3] at hmono
  simpa only [integral_const_mul] using hmono

end MsMoments


lemma msClock {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {f g h : Z d l → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ w, |f w| ≤ 1) (bg : ∀ w, |g w| ≤ 1) (bh : ∀ w, |h w| ≤ 1)
    (sf : ∀ w v, w.Perm v → valid w → f w = f v)
    (sg : ∀ w v, w.Perm v → valid w → g w = g v) :
    (∫ w, |minus (vol d l β) f w - g w| ∂clocks d l β)^2 ≤
      2 * (∫ w, |plus (mark d l β) f w - g w| ∂clocks d l β) +
      2 * (∫ w, |plus (mark d l β) g w - h w| ∂clocks d l β) +
      2 * (∫ w, g w^2 - f w*h w ∂clocks d l β) + 1 / vol d l β := by
  have := markProb d l hd hb
  have := clockProb d l hd hb
  have hv : 0 < vol d l β := volPos hd hb
  have hi : Integrable (minus (vol d l β) f) (clocks d l β) :=
    (lawCnt (mark d l β) hv).1.mono' (minusMeas _ hf).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact minusBdd hv bf w)
  have h1 := msMeanSq hi (intBdd _ hg bg) (clockMinusSqInt d l hd hb hf bf)
    (msSqInt hg bg) (clockMinusMulInt d l hd hb hf hg bf bg)
  rw [clockSq d l hd hb hf bf sf, clockAdj d l hd hb hf hg bf bg sg] at h1
  have h2 := msSquareCost (μ := clocks d l β) hf hg hh (plusMeas (mark d l β) hf)
    (plusMeas (mark d l β) hg) bf bg bh (plusBdd _ hf bf) (plusBdd _ hg bg)
  have h3 : (∫ w, f w^2 ∂clocks d l β) ≤ 1 := by
    have hle : ∀ w, f w^2 ≤ 1 := fun w => by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (bf w) 2
    simpa using integral_mono (msSqInt (μ:=clocks d l β) hf bf) (integrable_const 1) hle
  linarith only [h1, h2, div_le_div_of_nonneg_right h3 hv.le]

lemma msPointBound {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {f g h : Y → ℝ} (hf : ∀ x, RefreshPath.State x → |f x| ≤ 1)
    (hg : ∀ x, RefreshPath.State x → |g x| ≤ 1)
    (hh : ∀ x, RefreshPath.State x → |h x| ≤ 1) :
    (∫ w, |minus (vol d l β) (fun z => f (score z)) w - g (score w)| ∂clocks d l β)^2 ≤
      2 * (∫ w, |plus (mark d l β) (fun z => f (score z)) w - g (score w)| ∂clocks d l β) +
      2 * (∫ w, |plus (mark d l β) (fun z => g (score z)) w - h (score w)| ∂clocks d l β) +
      2 * avg d l β (fun σ => g (ranks d l σ)^2 - f (ranks d l σ)*h (ranks d l σ)) +
      1 / vol d l β := by
  rw [← msBalance hd hb hf hg hh]
  exact msClock hd hb (scoreAny f) (scoreAny g) (scoreAny h)
    (fun w => hf _ (rank_state (perm w))) (fun w => hg _ (rank_state (perm w)))
    (fun w => hh _ (rank_state (perm w)))
    (fun w v h hp => congrArg f (scorePerm w v h hp))
    (fun w v h hp => congrArg g (scorePerm w v h hp))


theorem minusSeq {d : ℕ} (hd : 3 ≤ d) {β M D c : ℝ} (hb : 0 < β)
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M D c) (hD : 0 < D) (hc : 0 < c)
    {η p : ℝ} (he : 0 ≤ η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : Tendsto (Win490.zr d) atTop (𝓝 0))
    (hu : Tendsto (fun l => eta_L d l β) atTop (𝓝 η))
    (hq : Tendsto (fun l => lambda_ball d l (by omega) (R_ball_param l) (a_loc l) β)
      atTop (𝓝 p))
    {G : List Y → ℝ} (hg : observable G) (n : ℕ) :
    Tendsto (fun l => ∫ w, |minus (vol d l β) (fun z : Z d l => ip η p G n [] (score z)) w -
      ip η p (tailF G) (n+1) [] (score w)| ∂clocks d l β) atTop (𝓝 0) := by
  have h1 := plusSeq hd hb sp hD hc he he' hp hp' hz hu hq hg n
  have h2 := plusSeq hd hb sp hD hc he he' hp hp' hz hu hq (tailObs hg) (n+1)
  have h3 := balanceSeq hd (s:=fun _ => β) (Eventually.of_forall fun _ => hb.le)
    sp hD hc he he' hp hp' hz hu hq hg n
  have h4 := (pointVolTop hd hb).const_div_atTop 1
  have ht := ((((h1.const_mul 2).add (h2.const_mul 2)).add (h3.const_mul 2)).add h4).sqrt
  simp only [mul_zero, zero_add, Real.sqrt_zero] at ht
  refine squeeze_zero (fun l => integral_nonneg fun _ => abs_nonneg _) (fun l => ?_) ht
  have hle := msPointBound (l:=l) hd hb (ip_bound he he' hp hp' hg n [])
    (ip_bound he he' hp hp' (tailObs hg) (n+1) [])
    (ip_bound he he' hp hp' (tailObs (tailObs hg)) (n+1+1) [])
  exact le_trans (le_abs_self _) ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hle))




end Air495
end

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31
open LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 Path765 Win490


lemma nsMeanMove {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ z, |f z - g z| ≤ ε) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ε := by
  have hi : Integrable (f - g) μ := intBdd μ (hf.sub hg) h
  by_cases hfi : Integrable f μ
  · have hgi : Integrable g μ := by
      simpa only [sub_sub_cancel] using hfi.sub hi
    rw [← integral_sub hfi hgi]
    exact intPay μ (hf.sub hg) h
  · have hgi : ¬ Integrable g μ := fun hgi =>
      hfi (by simpa only [sub_add_cancel] using hi.add hgi)
    rw [integral_undef hfi, integral_undef hgi, sub_zero, abs_zero]
    exact hε

lemma nsJumpMove {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {f g : Z d l → ℝ} (hf : Measurable f) (hg : Measurable g)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ z, |f z - g z| ≤ ε)
    (w : Z d l) (hc : cnt (vol d l β) w ≤ 2) :
    |(plus (mark d l β) f w + minus (vol d l β) f w) -
      (plus (mark d l β) g w + minus (vol d l β) g w)| ≤ (1+2) * ε := by
  have := markProb d l hd hb
  have ha : |plus (mark d l β) f w - plus (mark d l β) g w| ≤ ε :=
    nsMeanMove (mark d l β)
      (hf.comp (consMeas.comp (measurable_id.prodMk measurable_const)))
      (hg.comp (consMeas.comp (measurable_id.prodMk measurable_const))) hε (fun x => h (x::w))
  have hm : |minus (vol d l β) f w - minus (vol d l β) g w| ≤ 2 * ε := by
    rw [minus, minus, ← sub_div, ← Finset.sum_sub_distrib]
    exact (minusC (volPos hd hb) (f := fun z => f z - g z) h w).trans
      (mul_le_mul_of_nonneg_right hc hε)
  rw [add_sub_add_comm, add_mul, one_mul]
  exact (abs_add_le _ _).trans (add_le_add ha hm)

lemma walkMove {d l : ℕ} (hd : 3 ≤ d) {β T : ℝ} (hb : 0 < β)
    (n : ℕ) (t : Fin n → ℝ) (u : ℝ) {G H : List Y → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ z, |G z - H z| ≤ ε) (w : Z d l) :
    |walk d l β T 2 n t u G w - walk d l β T 2 n t u H w| ≤ (1+2:ℝ)^n * ε := by
  induction n generalizing u G H w with
  | zero =>
    rw [walk, walk, ← mul_sub, abs_mul, pow_zero, one_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (holdBdd hd hb _ _ _)).trans (h _)
  | succ n ih =>
    simp only [walk]
    split
    next hc =>
      rw [← mul_sub, abs_mul, pow_succ', mul_assoc]
      refine (mul_le_of_le_one_left (abs_nonneg _) (holdBdd hd hb _ _ _)).trans ?_
      refine nsJumpMove hd hb (walkMeas hd hb _ _ _ _) (walkMeas hd hb _ _ _ _)
        (by positivity) ?_ w hc
      exact ih (Fin.tail t) (t 0) (G := preF G (score w)) (H := preF H (score w))
        (fun _ => h _)
    next => rw [sub_self, abs_zero]; positivity

lemma nsRestart {d l : ℕ} {β T : ℝ} (G : List Y → ℝ) (n : ℕ) (t : Fin (n+1) → ℝ)
    (u : ℝ) (w : Z d l) :
    walk d l β T 2 (n+1) t u G w =
      walk d l β T 2 (n+1) t u (tailF (preF G (score w))) w := by
  rw [walk, walk]
  rfl


def nsErr (d l : ℕ) (β T η p : ℝ) (G : List Y → ℝ) (n : ℕ) (t : Fin n → ℝ)
    (u b : ℝ) (w : Z d l) : ℝ :=
  |walk d l β T 2 n t u G w - b * ip η p G n [] (score w)|

lemma nsErrInt {d l : ℕ} (hd : 3 ≤ d) {β T η p : ℝ} (hb : 0 < β)
    (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {G : List Y → ℝ} (hg : observable G) (n : ℕ) (t : Fin n → ℝ) (u b : ℝ) :
    Integrable (nsErr d l β T η p G n t u b) (clocks d l β) := by
  have := clockProb d l hd hb
  have hm : Measurable (nsErr d l β T η p G n t u b) :=
    ((walkMeas hd hb n t u G).sub
      (measurable_const.mul (scoreAny (ip η p G n [])))).abs
  refine intBdd _ hm (C:=(1+2:ℝ)^n + |b|) fun w => ?_
  rw [nsErr, abs_abs]
  refine (abs_sub _ _).trans (add_le_add (walkBdd hd hb (by norm_num) n t u hg.1 w) ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (ip_bound he.le he' hp hp' hg n [] _ (rank_state (perm w)))

lemma nsErrMove {d l : ℕ} (hd : 3 ≤ d) {β T η p : ℝ} (hb : 0 < β)
    (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {G : List Y → ℝ} (hg : observable G) (n : ℕ) (t : Fin (n+1) → ℝ) (u b : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (w : Z d l) {y : Y} (hy : ∀ i, |score w i - y i| ≤ ε) :
    nsErr d l β T η p G (n+1) t u b w ≤ ((1+2:ℝ)^(n+1) + |b|) * ε +
      nsErr d l β T η p (tailF (preF G y)) (n+1) t u b w := by
  let F := tailF (preF G y)
  have h1 : |walk d l β T 2 (n+1) t u G w - walk d l β T 2 (n+1) t u F w| ≤
      (1+2:ℝ)^(n+1) * ε := by
    rw [nsRestart G n t u w]
    exact walkMove hd hb _ t u hε (fun z => preDist hg hε hy z.tail) w
  have h2 : |b * ip η p F (n+1) [] (score w) - b * ip η p G (n+1) [] (score w)| ≤
      |b| * ε := by
    rw [abs_sub_comm, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (preRestartMove he he' hp hp' hg hε hy n
      (rank_state (perm w))) (abs_nonneg _)
  unfold nsErr
  rw [add_mul, add_right_comm]
  exact (abs_sub_le _ (b * ip η p F (n+1) [] (score w)) _).trans
    (add_le_add ((abs_sub_le _ (walk d l β T 2 (n+1) t u F w) _).trans
      (add_le_add h1 le_rfl)) h2)

lemma nsErrSum {d l : ℕ} (hd : 3 ≤ d) {β T η p : ℝ} (hb : 0 < β)
    (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {G : List Y → ℝ} (hg : observable G) (n : ℕ) (t : Fin (n+1) → ℝ) (u b : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (A : Finset Y)
    (hn : ∀ σ : Perm (X d l), ∃ y ∈ A, ∀ i, |ranks d l σ i - y i| ≤ ε) :
    (∫ w, nsErr d l β T η p G (n+1) t u b w ∂clocks d l β) ≤
      ((1+2:ℝ)^(n+1) + |b|) * ε +
      ∑ y ∈ A, ∫ w, nsErr d l β T η p (tailF (preF G y)) (n+1) t u b w ∂clocks d l β := by
  have := clockProb d l hd hb
  let R (y : Y) := nsErr d l β T η p (tailF (preF G y)) (n+1) t u b
  let K := ((1+2:ℝ)^(n+1) + |b|) * ε
  have hi (y : Y) (_ : y ∈ A) : Integrable (R y) (clocks d l β) :=
    nsErrInt hd hb he he' hp hp' (tailObs (preObs hg y)) _ t u b
  have hs := integrable_finsetSum A hi
  have hle : (∫ w, nsErr d l β T η p G (n+1) t u b w ∂clocks d l β) ≤
      ∫ w, K + ∑ y ∈ A, R y w ∂clocks d l β := by
    refine integral_mono (nsErrInt hd hb he he' hp hp' hg _ t u b)
      ((integrable_const K).add hs) fun w => ?_
    obtain ⟨y,hy,hry⟩ := hn (perm w)
    refine (nsErrMove (T:=T) hd hb he he' hp hp' hg n t u b hε w hry).trans ?_
    exact add_le_add le_rfl (Finset.single_le_sum (f:=fun z => R z w)
      (fun _ _ => abs_nonneg _) hy)
  rw [integral_add (integrable_const _) hs, integral_finsetSum A hi, integral_const,
    probReal_univ, one_smul] at hle
  exact hle


theorem netStep {d : ℕ} (hd : 3 ≤ d) {β T η p : ℝ} (hb : 0 < β)
    (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {G : List Y → ℝ} (hg : observable G) (n : ℕ) (t : Fin (n+1) → ℝ) (u b : ℝ)
    (h : ∀ y : Y, Tendsto (fun l => ∫ w,
      |walk d l β T 2 (n+1) t u (tailF (preF G y)) w -
       b * ip η p (tailF (preF G y)) (n+1) [] (score w)| ∂clocks d l β) atTop (𝓝 0)) :
    Tendsto (fun l => ∫ w, |walk d l β T 2 (n+1) t u G w -
      b * ip η p G (n+1) [] (score w)| ∂clocks d l β) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun _ =>
    ha.trans_le (integral_nonneg fun _ => abs_nonneg _)), ?_⟩
  intro a ha
  let K := (1+2:ℝ)^(n+1) + |b|
  have hK : 0 < K := by unfold K; positivity
  let ε := a / (2*K)
  have hε : 0 < ε := by unfold ε; positivity
  have heq : K * ε = a / 2 := by unfold ε; field_simp
  obtain ⟨A,hA⟩ := rankNet hε
  let R (y : Y) (l : ℕ) :=
    ∫ w, nsErr d l β T η p (tailF (preF G y)) (n+1) t u b w ∂clocks d l β
  have hlim : Tendsto (fun l => ∑ y ∈ A, R y l) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (f:=R) (a:=fun _ => (0:ℝ)) A (fun y _ => h y)
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos ha))] with l hl
  refine lt_of_le_of_lt (nsErrSum (T:=T) hd hb he he' hp hp' hg n t u b hε.le A (hA d l)) ?_
  change K * ε + ∑ y ∈ A, R y l < a
  rw [heq]
  exact (add_lt_add_right hl (a/2)).trans_eq (add_halves a)





end Air495
end

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31
open LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 Path765 Win490

lemma clockDrift {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β) :
    Tendsto (fun l => ∫ w, |cnt (vol d l β) w - 1| ∂clocks d l β) atTop (𝓝 0) := by
  suffices h : ∀ l, (∫ w, |cnt (vol d l β) w - 1| ∂clocks d l β) ≤
      Real.sqrt (1 / vol d l β) by
    have hz := ((pointVolTop hd hb).const_div_atTop 1).sqrt
    rw [Real.sqrt_zero] at hz
    exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) h hz
  intro l
  let _ := markProb d l hd hb
  let _ := clockProb d l hd hb
  let D := vol d l β
  let μ := clocks d l β
  let f := fun w : Z d l => |cnt D w - 1|
  have hD : 0 < D := volPos hd hb
  let _ := lawProb (mark d l β) hD
  have h : Integrable f μ :=
    (((lawCnt (mark d l β) hD).1).sub (integrable_const 1)).abs
  have h2 : Integrable (fun w => f w ^ 2) μ := by
    simp only [f,sq_abs]
    exact (lawCnt2 (mark d l β) hD).1
  have h2e : (∫ w, f w ^ 2 ∂μ) = 1/D := by
    simp only [f,sq_abs]
    exact (lawCnt2 (mark d l β) hD).2
  let m := ∫ w, f w ∂μ
  have h3 : 0 ≤ ∫ w, f w ^ 2 - (2*m)*f w + m^2 ∂μ :=
    integral_nonneg fun w => by change 0 ≤ f w ^ 2 - (2*m)*f w + m^2; nlinarith [sq_nonneg (f w-m)]
  have h4 : Integrable (fun w => f w ^ 2 - (2*m)*f w) μ := h2.sub (h.const_mul _)
  rw [integral_add h4 (integrable_const (m^2)),
    integral_sub h2 (h.const_mul (2*m)),integral_const_mul,h2e,
    integral_const,probReal_univ,one_smul] at h3
  refine Real.le_sqrt_of_sq_le ?_
  change m^2 ≤ 1/D
  change 0 ≤ 1/D - 2*m*m + m^2 at h3
  nlinarith

lemma cntAbsInt {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β) :
    Integrable (fun w => |cnt (vol d l β) w - 1|) (clocks d l β) := by
  let _ := markProb d l hd hb
  let _ := clockProb d l hd hb
  let _ := lawProb (mark d l β) (volPos (l:=l) hd hb)
  exact ((lawCnt (mark d l β) (volPos (l:=l) hd hb)).1.sub (integrable_const 1)).abs

lemma diffExp {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have one {x y : ℝ} (hx : x ≤ 0) : Real.exp x - Real.exp y ≤ |x-y| := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, sub_add_cancel] at h
    have hc := mul_le_mul_of_nonneg_right (le_abs_self (x-y)) (Real.exp_pos x).le
    nlinarith [mul_le_of_le_one_right (abs_nonneg (x-y)) (Real.exp_le_one_iff.mpr hx)]
  exact abs_sub_le_iff.mpr ⟨one ha,by rw [abs_sub_comm]; exact one hb⟩

lemma holdDiff {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {a b : ℝ} (hab : a ≤ b) (w : Z d l) :
    |hold β a b w - Real.exp (-2*(b-a))| ≤
      (b-a) * |cnt (vol d l β) w - 1| := by
  have h := sub_nonneg.mpr hab
  have hr : 0 ≤ rate β w := add_nonneg zero_le_one (cntNonneg (volPos hd hb) w)
  rw [hold,max_eq_right h]
  refine (diffExp (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) hr)
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h)).trans_eq ?_
  rw [show -(b-a) * rate β w - -2*(b-a) = -((b-a)*(cnt (vol d l β) w-1)) by
      unfold rate; ring,abs_neg,abs_mul,abs_of_nonneg h]

lemma delInt {d l : ℕ} (hd : 3 ≤ d) {β C : ℝ} (hb : 0 < β)
    {f : Z d l → ℝ} (hm : Measurable f) (hf : ∀ w, |f w| ≤ C) :
    Integrable (minus (vol d l β) f) (clocks d l β) := by
  let _ := markProb d l hd hb
  have hv := volPos (l:=l) hd hb
  exact Integrable.mono' ((lawCnt (mark d l β) hv).1.mul_const C)
    (minusMeas _ hm).aestronglyMeasurable (ae_of_all _ fun w =>
      (Real.norm_eq_abs _).trans_le (minusC hv hf w))

end Air495
end

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31
open LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 Path765 Win490

lemma pairA {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {f g : Z d l → ℝ} {C : ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ w, |f w| ≤ C) (bg : ∀ w, |g w| ≤ 1)
    (b : ℝ) (w : Z d l) :
    |plus (mark d l β) f w - b * plus (mark d l β) g w| ≤
      plus (mark d l β) (fun v => |f v - b*g v|) w := by
  let _ := markProb d l hd hb
  have h0 : Measurable (fun a => a :: w) :=
    consMeas.comp (measurable_id.prodMk measurable_const)
  have h1 := intBdd (mark d l β) (hf.comp h0) (fun _ => bf _)
  have h2 := intBdd (mark d l β) (hg.comp h0) (fun _ => bg _)
  simp only [Function.comp_def] at h1 h2
  unfold plus
  rw [← integral_const_mul, ← integral_sub h1 (h2.const_mul b)]
  exact abs_integral_le_integral_abs

lemma pairB {A : Type} {D : ℝ} (hD : 0 < D) (f g : List A → ℝ) (b : ℝ)
    (w : List A) :
    |minus D f w - b * minus D g w| ≤ minus D (fun v => |f v - b*g v|) w := by
  unfold minus
  rw [← mul_div_assoc,← sub_div, abs_div,abs_of_pos hD,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hD.le


lemma sumPay {d l : ℕ} (hd : 3 ≤ d) {β C : ℝ} (hb : 0 < β)
    {f : Z d l → ℝ} (hf : Measurable f) (bf : ∀ w, |f w| ≤ C) :
    (∫ w, plus (mark d l β) f w + minus (vol d l β) f w ∂clocks d l β) ≤
      2 * (∫ w, f w ∂clocks d l β) +
      C * (∫ w, |cnt (vol d l β) w - 1| ∂clocks d l β) := by
  let _ := markProb d l hd hb
  let _ := clockProb d l hd hb
  let μ := clocks d l β
  have hP := intBdd μ (plusMeas (mark d l β) hf) (plusBdd _ hf bf)
  have hB := delInt hd hb hf bf
  have hc : Integrable (cnt (vol d l β)) μ := (lawCnt _ (volPos hd hb)).1
  have hL : Integrable (fun w => cnt (vol d l β) w * f w) μ :=
    Integrable.mono' (hc.mul_const C) (((countMeas _).mul hf).aestronglyMeasurable)
      (ae_of_all _ fun w => by
        have hn : 0 ≤ cnt (vol d l β) w := cntNonneg (volPos hd hb) w
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
        exact mul_le_mul_of_nonneg_left (bf w) hn)
  have hR := (cntAbsInt (l:=l) hd hb).const_mul C
  have h : (∫ w, cnt (vol d l β) w * f w ∂μ) ≤
      (∫ w, f w + C * |cnt (vol d l β) w - 1| ∂μ) := by
    apply integral_mono hL ((intBdd μ hf bf).add hR)
    intro w
    have h1 := (le_abs_self (f w * (cnt (vol d l β) w - 1))).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (bf w) (abs_nonneg _)))
    change cnt (vol d l β) w * f w ≤ f w + C * |cnt (vol d l β) w - 1|
    linarith
  rw [integral_add (intBdd μ hf bf) hR, integral_const_mul] at h
  rw [integral_add hP hB,clockPlus d l hd hb hf bf,clockMinus d l hd hb hf bf]
  unfold μ at h
  linarith


lemma scalarPair {a b p m g : ℝ} (hb : 0 ≤ b) (hp : |a-b*p| ≤ m) :
    |a-b*g| ≤ m + b * |p-g| := by
  rw [show a-b*g = a-b*p+b*(p-g) by ring]
  have h := abs_add_le (a-b*p) (b*(p-g))
  rw [abs_mul,abs_of_nonneg hb] at h
  exact h.trans (add_le_add hp le_rfl)

lemma scalarHold {h e d a b g x : ℝ} (hb : 0 ≤ b) (hg : |g| ≤ 1)
    (he : |e| ≤ 1) (hh : |h| ≤ 1) (hd : 0 ≤ d) (hx : |h-e| ≤ d * |x-1|) :
    |(if x ≤ 2 then h * a else 0) - e * 2 * b * g| ≤
      |a-2*b*g| + (2*b*(d+1)) * |x-1| := by
  have hy : |2*b*g| ≤ 2*b := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*b)]
    exact mul_le_of_le_one_right (by positivity) hg
  have hv : |(h-e)*(2*b*g)| ≤ 2*b * (d * |x-1|) := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul hy hx (abs_nonneg _) (by positivity)
  split
  next =>
    rw [show h*a-e*2*b*g = h*(a-2*b*g)+(h-e)*(2*b*g) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hh
    · rw [← mul_assoc (2*b) d] at hv
      exact hv.trans (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))
  next hz =>
    rw [zero_sub,abs_neg,show e*2*b*g=e*(2*b*g) by ring,abs_mul]
    refine ((mul_le_of_le_one_left (abs_nonneg _) he).trans hy).trans ?_
    refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
    have hx' : 1 ≤ |x-1| := le_trans (by linarith) (le_abs_self _)
    have hy' : 2*b ≤ 2*b*(d+1) := le_mul_of_one_le_right (by positivity) (by linarith)
    exact hy'.trans (le_mul_of_one_le_right (by positivity) hx')

end Air495
end

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31
open LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 Path765 Win490

lemma oneBound {d l : ℕ} (hd : 3 ≤ d) {β C : ℝ} (hb : 0 < β)
    {f g j : Z d l → ℝ} (hf : Measurable f) (hg : Measurable g) (hj : Measurable j)
    (bf : ∀ w, |f w| ≤ C) (bg : ∀ w, |g w| ≤ 1) (bj : ∀ w, |j w| ≤ 1)
    {u a b : ℝ} (hu : u ≤ a) (hb' : 0 ≤ b) :
    (∫ w, |(if cnt (vol d l β) w ≤ 2 then hold β u a w *
        (plus (mark d l β) f w + minus (vol d l β) f w) else 0) -
        Real.exp (-2*(a-u))*2*b*j w| ∂clocks d l β) ≤
      (2*(∫ w, |f w-b*g w| ∂clocks d l β) +
      (C+b)*(∫ w, |cnt (vol d l β) w - 1| ∂clocks d l β)) +
      b*((∫ w, |plus (mark d l β) g w-j w| ∂clocks d l β) +
         (∫ w, |minus (vol d l β) g w-j w| ∂clocks d l β)) +
      (2*b*(a-u+1))*(∫ w, |cnt (vol d l β) w - 1| ∂clocks d l β) := by
  let _ := markProb d l hd hb
  let _ := clockProb d l hd hb
  let μ := clocks d l β
  let P := mark d l β
  let D := vol d l β
  let y (w : Z d l) := |f w-b*g w|
  have hy : Measurable y := (hf.sub (measurable_const.mul hg)).abs
  have by' (w) : |y w| ≤ C+b := by
    unfold y
    rw [abs_abs]
    refine (abs_sub _ _).trans (add_le_add (bf _) ?_)
    rw [abs_mul, abs_of_nonneg hb']
    exact mul_le_of_le_one_right hb' (bg _)
  have hp : Integrable (plus P y) μ := intBdd μ (plusMeas P hy) (plusBdd _ hy by')
  have hm : Integrable (minus D y) μ := delInt hd hb hy by'
  have hl : Integrable (fun w => plus P y w + minus D y w) μ := hp.add hm
  have hw := intBdd μ hj bj
  have ha : Integrable (fun w => |plus P g w-j w|) μ :=
    ((intBdd μ (plusMeas P hg) (plusBdd _ hg bg)).sub hw).abs
  have hk : Integrable (fun w => |minus D g w-j w|) μ := ((delInt hd hb hg bg).sub hw).abs
  have hr : Integrable (fun w => b*(|plus P g w-j w| + |minus D g w-j w|)) μ :=
    (ha.add hk).const_mul b
  have hs : Integrable (fun w => plus P y w + minus D y w +
      b*(|plus P g w-j w| + |minus D g w-j w|)) μ := hl.add hr
  have hz : Integrable (fun w => 2*b*(a-u+1)*|cnt D w - 1|) μ :=
    (cntAbsInt hd hb).const_mul _
  have allI : Integrable (fun w => plus P y w + minus D y w +
      b*(|plus P g w-j w| + |minus D g w-j w|) + 2*b*(a-u+1)*|cnt D w - 1|) μ := hs.add hz
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) allI ?_).trans ?_
  · apply ae_of_all
    intro w
    have hc := scalarHold (a:=plus P f w + minus D f w) hb' (bj w)
      (show |Real.exp (-2*(a-u))| ≤ 1 by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith)
      (holdBdd hd hb u a w) (sub_nonneg.mpr hu) (holdDiff hd hb hu w)
    refine hc.trans (add_le_add ?_ le_rfl)
    rw [show plus P f w + minus D f w - 2*b*j w =
        (plus P f w-b*j w)+(minus D f w-b*j w) by ring]
    have p1 := scalarPair (g:=j w) hb' (pairA hd hb hf hg bf bg b w)
    have p2 := scalarPair (g:=j w) hb' (pairB (volPos (l:=l) hd hb) f g b w)
    exact (abs_add_le _ _).trans ((add_le_add p1 p2).trans_eq (by
      unfold y P D; ring))
  · rw [integral_add hs hz, integral_add hl hr, integral_const_mul,
      integral_add ha hk,integral_const_mul]
    exact add_le_add (add_le_add (sumPay hd hb hy by') le_rfl) le_rfl

end Air495
end

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31
open LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 Path765 Win490

theorem walkSeq {d : ℕ} (hd : 3 ≤ d) {β M D c : ℝ} (hb : 0 < β)
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M D c) (hD : 0 < D) (hc : 0 < c)
    {η p : ℝ} (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : Tendsto (Win490.zr d) atTop (𝓝 0))
    (hu : Tendsto (fun l => eta_L d l β) atTop (𝓝 η))
    (hq : Tendsto (fun l => lambda_ball d l (by omega) (R_ball_param l) (a_loc l) β)
      atTop (𝓝 p))
    {T u : ℝ} (hut : u ≤ T) {G : List Y → ℝ} (hg : observable G) (n : ℕ)
    (t : Fin n → ℝ) (ht : t ∈ sector u T) :
    Tendsto (fun l => ∫ w, |walk d l β T 2 n t u G w -
      Real.exp (-2*(T-u)) * (2:ℝ)^n * ip η p G n [] (score w)| ∂clocks d l β)
      atTop (𝓝 0) := by
  have hDr := clockDrift hd hb
  induction n generalizing G u with
  | zero =>
    have ha := hDr.const_mul (T-u)
    rw [mul_zero] at ha
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ ha
    intro l
    have hi := (cntAbsInt (l:=l) hd hb).const_mul (T-u)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi (ae_of_all _ ?_)
    intro w
    change |walk d l β T 2 0 t u G w - Real.exp (-2*(T-u)) * (2:ℝ)^0 * ip η p G 0 [] (score w)| ≤ _
    rw [walk,pow_zero,mul_one]
    change |hold β u T w * G [score w] - Real.exp (-2*(T-u)) * G [score w]| ≤ _
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg.1 _)).trans (holdDiff hd hb hut w)
  | succ n ih =>
    refine netStep hd hb he he' hp hp' hg n t u _ ?_
    intro y
    have ha := (ht.2 0).1.le
    have hs : Fin.tail t ∈ sector (t 0) T :=
      ⟨fun _ _ h => ht.1 (Fin.succ_lt_succ_iff.mpr h),
        fun i => ⟨ht.1 (Fin.succ_pos i),(ht.2 i.succ).2⟩⟩
    have hG := preObs hg y
    have htail := ih (ht.2 0).2.le hG _ hs
    have hP := plusSeq hd hb sp hD hc he.le he' hp hp' hz hu hq hG n
    have hB := minusSeq hd hb sp hD hc he.le he' hp hp' hz hu hq hG n
    let b := Real.exp (-2*(T-t 0)) * (2:ℝ)^n
    have hb' : 0 ≤ b := by unfold b; positivity
    have hid : Real.exp (-2*(T-u))*(2:ℝ)^(n+1) = Real.exp (-2*(t 0-u))*2*b := by
      unfold b
      rw [show -2*(T-u) = -2*(t 0-u) + -2*(T-t 0) by ring,Real.exp_add,pow_succ]
      ring
    rw [hid]
    have hconv := (((htail.const_mul 2).add
       (hDr.const_mul (((1:ℝ)+2)^n+b))).add ((hP.add hB).const_mul b)).add
        (hDr.const_mul (2*b*(t 0-u+1)))
    simp only [mul_zero,add_zero] at hconv
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ hconv
    intro l
    have hbd (H : List Y → ℝ) (hH : observable H) (m : ℕ) (w : Z d l) :
        |ip η p H m [] (score w)| ≤ 1 :=
      ip_bound he.le he' hp hp' hH m _ _ (rank_state _)
    have h1 := oneBound (l:=l) hd hb
      (walkMeas (T:=T) (C:=2) hd hb n (Fin.tail t) (t 0) (preF G y))
      (scoreAny (ip η p (preF G y) n []))
      (scoreAny (ip η p (tailF (preF G y)) (n+1) []))
      (walkBdd hd hb (by norm_num) _ _ _ hG.1)
      (hbd _ hG n) (hbd _ (tailObs hG) (n+1)) ha hb'
    simp only [walk]
    exact h1

end Air495
end
