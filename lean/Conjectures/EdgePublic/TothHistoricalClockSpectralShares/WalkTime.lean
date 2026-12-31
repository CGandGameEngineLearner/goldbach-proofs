import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.WalkRow
import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.WalkContract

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


def line (t : E d l × ℝ → ℝ) (f g : Y → ℝ) (w : Z d l) (a : ℝ) :=
  edgeAv d l (fun e => t (e,a)*(f (score ((e,a)::w)) - g (score w)))

lemma lineMeas {t : E d l × ℝ → ℝ} (ht : Measurable t) (f g : Y → ℝ) :
    Measurable (fun p : Z d l × ℝ => line t f g p.1 p.2) := by
  unfold line edgeAv
  refine (Finset.measurable_fun_sum _ fun e _ => ?_).div_const _
  exact (ht.comp (measurable_const.prodMk measurable_snd)).mul
    (((scoreAny f).comp (consMeas.comp ((measurable_const.prodMk measurable_snd).prodMk
      measurable_fst))).sub ((scoreAny g).comp measurable_fst))

lemma lineTermBound {t : E d l × ℝ → ℝ} {M : ℝ}
    (hb : ∀ z, t z ∈ Set.Icc (0:ℝ) M) (hf : ∀ x, |f x| ≤ 1)
    (hg : ∀ x, |g x| ≤ 1) (w : Z d l) (z : E d l × ℝ) :
    |t z * (f (score (z::w)) - g (score w))| ≤ M*2 := by
  rw [abs_mul,abs_of_nonneg (hb _).1]
  exact mul_le_mul (hb _).2 ((abs_sub _ _).trans ((add_le_add (hf _) (hg _)).trans (by norm_num)))
    (abs_nonneg _) ((hb z).1.trans (hb z).2)

lemma lineBound (hd : 3 ≤ d) {t : E d l × ℝ → ℝ} {M : ℝ}
    (hb : ∀ z, t z ∈ Set.Icc (0:ℝ) M) (hf : ∀ x, |f x| ≤ 1)
    (hg : ∀ x, |g x| ≤ 1) (w : Z d l) (a : ℝ) : |line t f g w a| ≤ M*2 := by
  unfold line edgeAv
  rw [← edgecard,abs_div,abs_of_pos (edgepos hd l),div_le_iff₀ (edgepos hd l),mul_comm (M*2)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun e _ => lineTermBound hb hf hg w (e,a))).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]))

lemma lineEq (hd : 3 ≤ d) (hb : 0 < β) {t : E d l × ℝ → ℝ} (ht : Measurable t)
    {M : ℝ} (htb : ∀ z, t z ∈ Set.Icc (0:ℝ) M) (hf : ∀ x, |f x| ≤ 1)
    (hg : ∀ x, |g x| ≤ 1) (w : Z d l) :
    rate (mark d l β) t (fun z => f (score z)) w -
      (∫ z, t z ∂mark d l β) * g (score w) =
    (∫ a in Set.Ioc 0 β, line t f g w a) / β := by
  have := markProb d l hd hb
  have mt : Measurable (fun z : E d l × ℝ => f (score (z::w))) :=
    (scoreAny f).comp (consMeas.comp (measurable_id.prodMk measurable_const))
  have bt (z) : |t z| ≤ M := (abs_of_nonneg (htb z).1).trans_le (htb z).2
  have hf₁ (z) : |t z * f (score (z::w))| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (bt z)
  have hm : Measurable (fun z => t z * (f (score (z::w)) - g (score w))) := ht.mul (mt.sub (measurable_const (a := g (score w))))
  unfold rate
  rw [← integral_mul_const,←integral_sub (intBdd _ (f:=fun z => t z * f (score (z::w))) (ht.mul mt) hf₁)
    ((intBdd _ ht bt).mul_const _)]
  simp_rw [←mul_sub]
  rw [markAvg d l hd hb _ hm ⟨_,lineTermBound htb hf hg w⟩]
  simp_rw [intervalIntegral.integral_of_le hb.le]
  unfold line edgeAv vol
  simp only [integral_div]
  rw [integral_finsetSum _ (fun i _ => ?_)]
  · ring
  · exact intBdd _ (hm.comp ((measurable_const (a:=i)).prodMk measurable_id))
      (fun a => lineTermBound htb hf hg w (i,a))

lemma lineAvg (hd : 3 ≤ d) (hb : 0 < β) {t : E d l × ℝ → ℝ} (ht : Measurable t)
    {M : ℝ} (htb : ∀ z, t z ∈ Set.Icc (0:ℝ) M) (hf : ∀ x, |f x| ≤ 1)
    (hg : ∀ x, |g x| ≤ 1) (a : ℝ) :
    (∫ w, |line t f g w a| ∂clocks d l β) =
      avg d l β (fun σ => |rowErr (fun e => t (e,a)) f g σ|) := by
  have hm : Measurable (fun w => |line t f g w a|) :=
    ((lineMeas ht f g).comp ((measurable_id (α:=Z d l)).prodMk (measurable_const (a:=a)))).abs
  have b (w) : |(|line t f g w a|)| ≤ M*2 :=
    (abs_abs _).trans_le (lineBound hd htb hf hg w a)
  have hs : Starts d l β := startAvg d l hd hb
  rw [← hs _ hm ⟨_,b⟩]
  refine edgeCollect _ _ hb a _ _ (capInt hm b) ?_
  intro n r j e he hi
  simp only [line,rowErr,rk,he,hi]

lemma timeBound (hd : 3 ≤ d) (hb : 0 < β) {t : E d l × ℝ → ℝ} (ht : Measurable t)
    {M : ℝ} (htb : ∀ z, t z ∈ Set.Icc (0:ℝ) M) (hf : ∀ x, |f x| ≤ 1)
    (hg : ∀ x, |g x| ≤ 1) {ε : ℝ} (t0 : ℝ)
    (he : ∀ a, avg d l β (fun σ => |rowErr (fun e => t (e,a)) f g σ|) < ε) :
    (∫ z, |rate (mark d l β) t (fun u => f (score u)) z
      - t0 * g (score z)| ∂clocks d l β) ≤ ε + |(∫ z, t z ∂mark d l β) - t0| := by
  have := clockProb d l hd hb
  have := markProb d l hd hb
  let m := ∫ z, t z ∂mark d l β
  have ht' (z) : |t z| ≤ M := (abs_of_nonneg (htb z).1).trans_le (htb z).2
  have hR : Measurable (rate (mark d l β) t (fun u => f (score u))) := by
    have hm : Measurable (fun q : (E d l × ℝ) × Z d l => t q.1 * f (score (q.1::q.2))) :=
      (ht.comp measurable_fst).mul ((scoreAny f).comp consMeas)
    exact hm.stronglyMeasurable.integral_prod_left'.measurable
  have hI : Integrable (fun z => |rate (mark d l β) t (fun u => f (score u)) z
      - t0 * g (score z)|) (clocks d l β) := by
    refine intBdd _ (hR.sub (measurable_const.mul (scoreAny g))).abs
      (C:=M+|t0|) fun w => ?_
    rw [abs_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine intPay _ (f:=fun z => t z * f (score (z::w))) (ht.mul ((scoreAny f).comp
        (consMeas.comp (measurable_id.prodMk measurable_const)))) fun z => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (ht' _)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg _)
  have hu : Integrable (fun q : Z d l × ℝ => |line t f g q.1 q.2|)
      ((clocks d l β).prod (volume.restrict (Set.Ioc 0 β))) :=
    intBdd _ (lineMeas ht f g).abs
      (fun q => (abs_abs _).trans_le (lineBound hd htb hf hg q.1 q.2))
  have hJ := hu.integral_prod_left.div_const β
  refine (integral_mono hI (hJ.add (integrable_const |m-t0|)) ?_).trans ?_
  · intro w
    refine (abs_sub_le _ (m * g (score w)) _).trans (add_le_add ?_ ?_)
    · unfold m
      rw [lineEq hd hb ht htb hf hg,abs_div,abs_of_pos hb]
      exact div_le_div_of_nonneg_right abs_integral_le_integral_abs hb.le
    · rw [← sub_mul,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg _)
  · simp only [Pi.add_apply]
    rw [integral_add hJ (integrable_const _), integral_div, integral_integral_swap hu,
      integral_const, probReal_univ, one_smul]
    refine add_le_add ((div_le_iff₀ hb).mpr ?_) le_rfl
    refine (integral_mono hu.integral_prod_right (integrable_const ε) ?_).trans_eq ?_
    · intro a
      exact (lineAvg hd hb ht htb hf hg a).trans_le (he a).le
    · simp [hb.le,mul_comm]

def fn (η p : ℝ) (f : Y → ℝ) (n : ℕ) : Y → ℝ :=
  if n = 0 then f else msCap (power η p f n)

lemma fn_rank (η p : ℝ) (f : Y → ℝ) (n : ℕ) (σ : Perm (X d l)) :
    fn η p f n (ranks d l σ) = power η p f n (ranks d l σ) := by
  unfold fn
  split
  · subst n; rfl
  · rw [msRank]

lemma fn_score (η p : ℝ) (f : Y → ℝ) (n : ℕ) (z : Z d l) :
    fn η p f n (score z) = power η p f n (score z) :=
  fn_rank η p f n (perm z)

lemma fn_bound (H : Heat d β η p) (hf : Continuous f) (hf' : ∀ x, |f x| ≤ 1)
    (n : ℕ) (x : Y) : |fn η p f n x| ≤ 1 := by
  unfold fn
  split
  · exact hf' _
  · exact msCapBdd zero_le_one (power_col H (col_of hf.measurable hf') n).2 _

lemma fn_time (H : Heat d β η p) (hf : Continuous f) (hf' : ∀ x, |f x| ≤ 1)
    (n : ℕ) (t : ∀ l, E d l × ℝ → ℝ) (M t0 : ℝ)
    (ht : ∀ l, Measurable (t l)) (htb : ∀ l z, t l z ∈ Set.Icc (0:ℝ) M)
    (ht0 : Tendsto (fun l => ∫ z, t l z ∂mark d l β) atTop (𝓝 t0)) :
    Tendsto (fun l => ∫ z, |rate (mark d l β) (t l) (fun u => fn η p f n (score u)) z
      - t0 * fn η p f (n+1) (score z)| ∂clocks d l β) atTop (𝓝 0) := by
  have hM : 0 ≤ M := by
    have hd := H.hd
    let e : E d 0 := (0,⟨0,by omega⟩)
    exact (htb 0 (e,0)).1.trans (htb 0 (e,0)).2
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h3 : 0 < ε/3 := by positivity
  filter_upwards [allRows H hM n hf hf' h3,(Metric.tendsto_nhds.mp ht0 (ε/3) h3)]
    with l hl hlt
  rw [Real.dist_eq] at hlt
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  refine lt_of_le_of_lt (timeBound H.hd H.hb (ht l) (htb l)
    (fn_bound H hf hf' n) (fn_bound H hf hf' (n+1)) (ε:=ε/3) t0 ?_) (by linarith)
  intro a
  simpa only [rowErr,rk,fn_rank] using
    hl (fun e => t l (e,a)) (fun e => htb l (e,a))

lemma fn_bal (H : Heat d β η p) (hf : Continuous f) (hf' : ∀ x, |f x| ≤ 1)
    (n : ℕ) : Tendsto (fun l => ∫ z, fn η p f (n+1) (score z)^2 -
       fn η p f n (score z) * fn η p f (n+2) (score z) ∂clocks d l β) atTop (𝓝 0) := by
  have h (m) := (power_col H (col_of hf.measurable hf') m).2
  simp only [fn_score]
  exact (closeBal H n hf hf').congr' (Eventually.of_forall fun _ =>
    (msBalance H.hd H.hb (h n) (h (n+1)) (h (n+2))).symm)

end HC10
end
