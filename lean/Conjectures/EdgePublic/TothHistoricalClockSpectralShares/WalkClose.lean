import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.WalkKernel
import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.WalkDiffuse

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

def dev (β : ℝ) (f g : Perm (X d l) → ℝ) := avg d l β (fun σ => |f σ - g σ|)

lemma dev_nn (hb : 0 ≤ β) (f g : Perm (X d l) → ℝ) : 0 ≤ dev β f g :=
  avg_nonneg d l hb fun _ => abs_nonneg _

lemma dev_tri (hb : 0 ≤ β) (a b c : Perm (X d l) → ℝ) :
    dev β a c ≤ dev β a b + dev β b c := by
  unfold dev
  rw [← avg_add]
  exact avg_mono d l β hb _ _ fun _ => abs_sub_le _ _ _

def rk (d l : ℕ) (f : Y → ℝ) (σ : Perm (X d l)) := f (ranks d l σ)

lemma col_of {f : Y → ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    Col f := ⟨hm.comp measurable_subtype_coe,fun x _ => hb x⟩

lemma adjust (H : Heat d β η p) (hf : Continuous f) (hf' : ∀ x, |f x| ≤ 1)
    (ε : ℝ) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∃ g : Y → ℝ, bl g ∧ Measurable g ∧
      (∀ x, |a * g x| ≤ 1) ∧
      ∀ n x, RefreshPath.State x → |power η p f n x - a * power η p g n x| ≤ ε := by
  obtain ⟨u,L,hL,hm,hb,hl,hc⟩ := cubeApprox f hf 1 hf' ε he
  have ha : 0 < 1 + L := by positivity
  let g (x) := u x / (1+L)
  have eq : (fun x => (1+L)*g x) = u := by funext x; exact mul_div_cancel₀ _ ha.ne'
  refine ⟨1+L,ha,g,⟨?_,?_⟩,hm.div_const _,?_,?_⟩
  · intro x
    unfold g
    rw [abs_div, abs_of_pos ha,div_le_iff₀ ha,one_mul]
    exact (hb _).trans (le_add_of_nonneg_right hL)
  · intro x y r hr
    unfold g
    rw [← sub_div,abs_div,abs_of_pos ha,div_le_iff₀ ha]
    linarith [hl x y r hr,(abs_nonneg _).trans (hr 0)]
  · intro x
    exact (congrArg abs (congrFun eq x)).trans_le (hb _)
  intro n x hx
  rw [← congrFun (power_scale η p g (1+L) n) x,eq]
  exact power_gap H (col_of hf.measurable hf') (col_of hm hb) (fun y hy =>
    hc y (fun i => ⟨hy.2.1 i,RefreshPath.unit (RefreshPath.state_mem hy) i⟩)) n x hx

lemma blDist (H : Heat d β η p) {D : ∀ l, E d l → ℝ} (hp : ∀ l, Hide801.Prob (D l))
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hD : ∀ l e, D l e ≤ b l)
    (n : ℕ) (hf : bl f) (hm : Measurable f) :
    Tendsto (fun l => dev β (Hide801.walk (D l) n f)
      (rk d l (power η p f n))) atTop (𝓝 0) := by
  obtain ⟨M,L,c,hL,hc,sp⟩ := H.sp
  have h₁ := (Hide801.diff_zero H.hd H.hb.le H.sm sp hp hb hD n hf).sqrt
  rw [Real.sqrt_zero] at h₁
  have h₂ := condSeq H.hd (s:=fun _ => β) (Eventually.of_forall fun _ => H.hb.le) sp hL hc
    H.he.le H.he' H.hp.le H.hp' (zZero d H.hd) H.hu H.hq (readObs hf hm n) n
  have hi : Path765.ideal η p (readOut f n) n = power η p f n := readPow η p f n
  simp only [Path765.diff,readActual,hi] at h₂
  have hz := h₁.add h₂
  rw [add_zero] at hz
  refine squeeze_zero (fun _ => dev_nn H.hb.le _ _) (fun l => ?_) hz
  refine (dev_tri H.hb.le _ (Hide801.walk (Hide801.flat d l) n f) _).trans
    (add_le_add ?_ le_rfl)
  have hcs := avg_cs_sq d l H.hb.le
    (fun σ => |Hide801.walk (D l) n f σ - Hide801.walk (Hide801.flat d l) n f σ|) (fun _ => 1)
  simp only [mul_one,sq_abs,one_pow,avg_const] at hcs
  exact Real.le_sqrt_of_sq_le hcs

lemma closeDist (H : Heat d β η p) {D : ∀ l, E d l → ℝ} (hp : ∀ l, Hide801.Prob (D l))
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hD : ∀ l e, D l e ≤ b l)
    (n : ℕ) (hf : Continuous f) (hf' : ∀ x, |f x| ≤ 1) :
    Tendsto (fun l => dev β (Hide801.walk (D l) n f)
      (rk d l (power η p f n))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨a,ha,g,hg,hm,_,hc⟩ := adjust H hf hf' (ε/4) (by positivity)
  have ht := (blDist H hp hb hD n hg hm).const_mul a
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with l hl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (dev_nn H.hb.le _ _)]
  refine lt_of_le_of_lt ?_ (show a * dev β (Hide801.walk (D l) n g)
      (rk d l (power η p g n)) + ε/2 < ε by linarith)
  unfold dev
  rw [← avg_mul_const,← avg_const d l β (ε/2),← avg_add]
  refine avg_mono d l β H.hb.le _ _ fun σ => ?_
  have h₁ : |Hide801.walk (D l) n f σ - a * Hide801.walk (D l) n g σ| ≤ ε/4 := by
    unfold Hide801.walk
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    simp_rw [mul_left_comm a (Hide801.wt _ _),←mul_sub]
    exact Hide801.prob_abs_le (Hide801.prob_wt (fun _ => hp l)) _
      (fun e => hc 0 _ (rank_state _))
  unfold rk
  rw [← abs_of_pos ha,← abs_mul,mul_sub]
  have h₂ := hc n _ (rank_state σ)
  linarith only [h₁,h₂,abs_sub_le (Hide801.walk (D l) n f σ)
    (a*Hide801.walk (D l) n g σ) (power η p f n (ranks d l σ)),
    abs_sub_le (a*Hide801.walk (D l) n g σ) (a*power η p g n (ranks d l σ))
    (power η p f n (ranks d l σ)),abs_sub_comm (power η p f n (ranks d l σ))
    (a*power η p g n (ranks d l σ))]

def balance (d l : ℕ) (β η p : ℝ) (f : Y → ℝ) (n : ℕ) :=
  avg d l β (fun σ => power η p f (n+1) (ranks d l σ)^2 -
    power η p f n (ranks d l σ) * power η p f (n+2) (ranks d l σ))

lemma product_gap {a b u v ε : ℝ} (hb : |b| ≤ 1) (hu : |u| ≤ 1)
    (ha : |a-u| ≤ ε) (hv : |b-v| ≤ ε) : |a*b-u*v| ≤ 2*ε := by
  rw [show a*b-u*v = (a-u)*b + u*(b-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hb).trans ha)
    ((mul_le_of_le_one_left (abs_nonneg _) hu).trans hv)

lemma closeBal (H : Heat d β η p) (n : ℕ) (hf : Continuous f) (hf' : ∀ x, |f x| ≤ 1) :
    Tendsto (fun l => balance d l β η p f n) atTop (𝓝 0) := by
  obtain ⟨M,L,c,hL,hc,sp⟩ := H.sp
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨a,_,g,hg,hm,hb,hu⟩ := adjust H hf hf' (ε/8) (by positivity)
  have ht := balanceSeq H.hd (s:=fun _ => β) (Eventually.of_forall fun _ => H.hb.le)
    sp hL hc H.he.le H.he' H.hp.le H.hp' (zZero d H.hd) H.hu H.hq (readObs hg hm n) n
  have hbal : Tendsto (fun l => balance d l β η p g n) atTop (𝓝 0) := by
    have hr : ∀ m, tailF (readOut g m) = readOut g (m+1) := fun _ => rfl
    simpa only [balance,hr,readPow] using ht
  have ht' := hbal.const_mul (a^2)
  rw [mul_zero] at ht'
  filter_upwards [ht'.eventually (Metric.ball_mem_nhds _ (show 0 < ε/4 by positivity))] with l hl
  rw [Real.dist_eq,sub_zero] at hl
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_sub_le _ (a^2*balance d l β η p g n) (0:ℝ) |>.trans
    (add_le_add (show _ ≤ 4*(ε/8) from ?_) (show _ ≤ ε/4 by rw [sub_zero]; exact hl.le))) (by linarith)
  unfold balance
  rw [← avg_mul_const,← avg_sub]
  refine (avg_abs_le d l H.hb.le _).trans (avg_le_const d l β (4*(ε/8)) H.hb.le _ ?_)
  intro σ
  have h (m) := (power_col H (col_of hf.measurable hf') m).2 _ (rank_state σ)
  have k (m) : |a*power η p g m (ranks d l σ)| ≤ 1 := by
    rw [← congrFun (power_scale η p g a m) _]
    exact (power_col H (col_of (measurable_const.mul hm) hb) m).2 _ (rank_state σ)
  have h₁ := product_gap (h (n+1)) (k (n+1)) (hu (n+1) _ (rank_state σ)) (hu (n+1) _ (rank_state σ))
  have h₂ := product_gap (h (n+2)) (k n) (hu n _ (rank_state σ)) (hu (n+2) _ (rank_state σ))
  convert (abs_sub _ _).trans (add_le_add h₁ h₂) using 1
  · congr 1; ring
  · ring

lemma left_walk (D : E d l → ℝ) (f : Y → ℝ) (n : ℕ) (σ : Perm (X d l)) :
    Hide801.walk D (n+1) f σ = ∑ e, D e * Hide801.walk D n f (step d l e * σ) := by
  induction n generalizing σ with
  | zero =>
    simp only [Hide801.walk_succ,Hide801.walk_zero]
    exact Finset.sum_congr rfl fun e _ => by rw [ranks_mul_comm]
  | succ n ih =>
    rw [Hide801.walk_succ]
    conv_lhs => arg 2; ext e; rw [ih,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Hide801.walk_succ,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc (step _ _ _),mul_left_comm]

end HC10
end
