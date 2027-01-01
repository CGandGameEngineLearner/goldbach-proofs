import Conjectures.EdgePublic.FerroTrueOrbitDensity.RootSeries
import Conjectures.EdgePublic.FerroTrueOrbitDensity.FourSelect

noncomputable section
namespace FTOD
open Filter
open scoped Topology NNReal ENNReal

def arcBase (x : ℝ) := 1 - x^2 / 9

lemma arc_base_range {x : ℝ} (hx : 0 < x) (hx' : x ≤ 3) : |arcBase x| < 1 := by
  unfold arcBase
  exact abs_lt.mpr ⟨by nlinarith [sq_le_sq₀ hx.le (by norm_num : (0:ℝ) ≤ 3) |>.mpr hx'],
    by nlinarith⟩

private lemma sinh_slope (x : ℝ) :
    Tendsto (fun u : ℝ => u⁻¹ * Real.sinh (u*x/2)) (𝓝[≠] 0) (𝓝 (x/2)) := by
  have hh := hasDerivAt_iff_tendsto_slope_zero.mp
    ((((hasDerivAt_id' (0:ℝ)).mul_const x).div_const 2).sinh)
  simpa only [zero_mul, zero_div, Real.sinh_zero, Real.cosh_zero,
    zero_add, sub_zero, one_mul, smul_eq_mul] using hh

private lemma half_cosh (z : ℝ) : Real.cosh z - 1 = 2 * Real.sinh (z/2)^2 := by
  have he := Real.cosh_two_mul (z/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.cosh_sq] at he
  linarith

theorem arcCoord_tendsto {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (x : ℝ) : Tendsto (fun n => arcCoord (t n) x) atTop (𝓝 (arcBase x)) := by
  have hne : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall fun n => (ht n).ne'⟩
  have h := (((sinh_slope x).div (sinh_slope 3) (by norm_num)).pow 2).comp hne
  have he := h.const_sub 1
  rw [show 1 - (x/2/(3/2))^2 = arcBase x by unfold arcBase; ring] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, Pi.div_apply, arcCoord, half_cosh]
  have hn := ht n
  rw [mul_div_mul_left _ _ (inv_ne_zero hn.ne'), div_pow,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

/-- The limiting series has no constant term. -/
def arcSeries (a : ℕ → ℝ) (y : ℝ) : ℝ := ∑' k, a k * y^(k+1)

lemma arcSeries_analytic {a : ℕ → ℝ} {C : ℝ} (ha : ∀ k, ‖a k‖ ≤ C)
    {y : ℝ} (hy : |y| < 1) : AnalyticAt ℝ (arcSeries a) y := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  have hr : 1 ≤ p.radius := by
    have he := p.le_radius_of_bound C (r := 1) (fun k => by
      simpa only [p, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow,
        mul_one] using ha k)
    simpa only [ENNReal.coe_one] using he
  have hm : y ∈ Metric.eball (0:ℝ) p.radius := by
    refine Metric.mem_eball.mpr (lt_of_lt_of_le ?_ hr)
    rw [edist_dist, dist_zero_right, ENNReal.ofReal_lt_one, Real.norm_eq_abs]
    exact hy
  have he : arcSeries a = fun z => p.sum z * z := by
    funext z
    change (∑' k, a k * z^(k+1)) = FormalMultilinearSeries.ofScalarsSum a z * z
    rw [FormalMultilinearSeries.ofScalars_sum_eq, ← tsum_mul_right]
    exact tsum_congr fun k => by rw [smul_eq_mul, mul_assoc, pow_succ]
  rw [he]
  exact (p.analyticOnNhd y hm).fun_mul analyticAt_id

/-- Continue along the positive field axis to avoid any choice of square root. -/
theorem arcSeries_continue {a : ℕ → ℝ} {C m : ℝ} (ha : ∀ k, ‖a k‖ ≤ C)
    (h : ∀ x : ℝ, 2 < x → x < 3 → arcSeries a (arcBase x) = (3-x)*m) :
    ∀ x : ℝ, 0 < x → x < 3 → arcSeries a (arcBase x) = (3-x)*m := by
  have hf : AnalyticOnNhd ℝ (fun x => arcSeries a (arcBase x)) (Set.Ioo 0 3) := by
    intro x hx
    have hi : AnalyticAt ℝ (fun y : ℝ => y) x := analyticAt_id
    have hb : AnalyticAt ℝ arcBase x :=
      analyticAt_const.fun_sub (hi.fun_pow 2).div_const
    exact (arcSeries_analytic ha (arc_base_range hx.1 hx.2.le)).fun_comp hb
  have hg : AnalyticOnNhd ℝ (fun x => (3-x)*m) (Set.Ioo (0:ℝ) 3) :=
    fun _ _ => (analyticAt_const.fun_sub analyticAt_id).fun_mul analyticAt_const
  have hp : (5/2:ℝ) ∈ Set.Ioo (0:ℝ) 3 := by constructor <;> norm_num
  have he : (fun x => arcSeries a (arcBase x)) =ᶠ[𝓝 (5/2:ℝ)] fun x => (3-x)*m := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (2:ℝ) < 5/2)
      (by norm_num : (5/2:ℝ) < 3)] with x hx
    exact h x hx.1 hx.2
  exact fun _ hx hx' => hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Ioo
    hp he ⟨hx,hx'⟩

lemma arcSeries_tendsto {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {C y : ℝ} {z : ℕ → ℝ}
    (ha : ∀ᶠ n in atTop, ∀ k, ‖a n k‖ ≤ C)
    (hab : Tendsto a atTop (𝓝 b))
    (hz : Tendsto z atTop (𝓝 y)) (hy : |y| < 1) :
    Tendsto (fun n => arcSeries (a n) (z n)) atTop (𝓝 (arcSeries b y)) := by
  obtain ⟨r,hyr,hr⟩ := exists_between hy
  have hr0 : 0 ≤ r := (abs_nonneg y).trans hyr.le
  have hsum := (summable_geometric_of_lt_one hr0 hr).mul_left C
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro k
    exact ((tendsto_pi_nhds.mp hab) k).mul (hz.pow _)
  · filter_upwards [ha, hz.abs.eventually (gt_mem_nhds hyr)] with n hn hnr
    intro k
    rw [norm_mul, norm_pow, Real.norm_eq_abs (z n)]
    refine mul_le_mul (hn k) (le_trans (b := r^(k+1)) ?_ ?_) (by positivity)
      ((norm_nonneg _).trans (hn k))
    · exact pow_le_pow_left₀ (abs_nonneg _) hnr.le (k+1)
    · rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hr.le

end FTOD

end

noncomputable section
namespace FTOD
open Filter
open scoped Topology

namespace ArcLimit
variable {t : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {m : ℝ}

lemma two (h : ArcLimit g m) :
    Tendsto (fun n => g n 3 - g n 2) atTop (𝓝 m) := by
  simpa only [show (3:ℝ) - 2 = 1 by norm_num, one_mul] using h 2 le_rfl (by norm_num)

/-- Convexity bounds the coefficients on a single compact product. -/
lemma bounded (h : ArcLimit g m) (hg : ∀ n, ConvexOn ℝ Set.univ (g n))
    (a : ∀ n, ArcExpansion (t n) (g n)) :
    ∀ᶠ n in atTop, ∀ k, ‖(a n).d k‖ ≤ 3*(m+1) := by
  filter_upwards [h.two.eventually (gt_mem_nhds (show m < m+1 by linarith))] with n hn k
  rw [Real.norm_eq_abs, abs_of_nonneg ((a n).nn k)]
  exact ((a n).bound k).trans ((field_at_zero_le (hg n)).trans
    (mul_le_mul_of_nonneg_left hn.le (by norm_num)))

lemma extract (h : ArcLimit g m) (hg : ∀ n, ConvexOn ℝ Set.univ (g n))
    (a : ∀ n, ArcExpansion (t n) (g n)) :
    ∃ b : ℕ → ℝ, (∀ k, ‖b k‖ ≤ 3*(m+1)) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => (a (φ i)).d) atTop (𝓝 b) := by
  let K := Set.Icc (fun _ : ℕ => (0:ℝ)) (fun _ : ℕ => 3*(m+1))
  have hev : ∀ᶠ n in atTop, (a n).d ∈ K := by
    filter_upwards [h.bounded hg a] with n hn
    exact ⟨(a n).nn,fun k => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hn k)⟩
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨b,hb,φ,hφ,hs⟩ := hK.tendsto_subseq' hev.frequently
  refine ⟨b,fun k => ?_,φ,hφ,hs⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hb.1 k)]
  exact hb.2 k

lemma interior_subseq (h : ArcLimit g m) (hg : ∀ n, ConvexOn ℝ Set.univ (g n))
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (a : ∀ n, ArcExpansion (t n) (g n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x : ℝ, 0 < x → x < 3 →
      Tendsto (fun n => g (φ n) 3 - g (φ n) x) atTop (𝓝 ((3-x)*m)) := by
  obtain ⟨b,hb,φ,hφ,hs⟩ := h.extract hg a
  have hφ' := hφ.tendsto_atTop
  have hlim (x : ℝ) (hx : 0 < x) (hx' : x < 3) :
      Tendsto (fun n => g (φ n) 3 - g (φ n) x) atTop
        (𝓝 (arcSeries b (arcBase x))) := by
    have he := arcSeries_tendsto (hφ'.eventually (h.bounded hg a)) hs
      ((arcCoord_tendsto ht ht0 x).comp hφ') (arc_base_range hx hx'.le)
    exact he.congr' (Eventually.of_forall fun n => ((a (φ n)).expand x hx.le hx'.le).tsum_eq)
  have hi : ∀ x : ℝ, 2 < x → x < 3 → arcSeries b (arcBase x) = (3-x)*m :=
    fun x hx hx' => tendsto_nhds_unique (hlim x (by linarith) hx') ((h x hx.le hx'.le).comp hφ')
  refine ⟨φ,hφ,fun x hx hx' => ?_⟩
  rw [← arcSeries_continue hb hi x hx hx']
  exact hlim x hx hx'

/-- The same analytic limit is forced along every subsequence. -/
theorem interior (h : ArcLimit g m) (hg : ∀ n, ConvexOn ℝ Set.univ (g n))
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (a : ∀ n, ArcExpansion (t n) (g n)) (x : ℝ) (hx : 0 < x) (hx' : x < 3) :
    Tendsto (fun n => g n 3 - g n x) atTop (𝓝 ((3-x)*m)) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro U hU
  by_contra hn
  have hf := frequently_atTop.mp (not_eventually.mp hn)
  choose ψ hψ hu using hf
  have he : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ tendsto_id
  have hh : ArcLimit (g ∘ ψ) m := fun y hy hy' => (h y hy hy').comp he
  obtain ⟨φ,_,hlim⟩ := hh.interior_subseq (fun n => hg (ψ n)) (fun n => ht (ψ n))
    (ht0.comp he) (fun n => a (ψ n))
  obtain ⟨n,hmem⟩ := ((hlim x hx hx').eventually_mem hU).exists
  exact hu (φ n) hmem

/-- Approach the zero field only after taking the interior limits. -/
theorem zero (h : ArcLimit g m) (hg : ∀ n, ConvexOn ℝ Set.univ (g n))
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (a : ∀ n, ArcExpansion (t n) (g n)) :
    Tendsto (fun n => g n 3 - g n 0) atTop (𝓝 (3*m)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hs : Tendsto (fun x : ℝ => (3-x)*m) (𝓝[>] 0) (𝓝 (3*m)) := by
      simpa only [sub_zero, id_eq] using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))).const_sub
          (3:ℝ)).mul_const m
    have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioo (0:ℝ) 3 :=
      Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨x,⟨hx,hx'⟩,hb'⟩ := (hp.and (hs.eventually (lt_mem_nhds hb))).exists
    filter_upwards [(h.interior hg ht ht0 a x hx hx').eventually (lt_mem_nhds hb')] with n hn
    exact hn.trans_le (sub_le_sub_left ((a n).zero_le_field (ht n) hx.le hx'.le) _)
  · intro b hb
    filter_upwards [(h.two.const_mul 3).eventually (gt_mem_nhds hb)] with n hn
    exact (field_at_zero_le (hg n)).trans_lt hn

end ArcLimit
end FTOD

end

noncomputable section
namespace FTOD
open Filter
open scoped Topology

/-- Convert a symmetric two-copy error at the four tested pairs to the
one-sided bounds used in sample selection. -/
theorem FourTable.match_of_abs (a : FourTable) {T : ℝ} {b : ℝ → ℝ} {ε : ℝ}
    (h : ∀ x y : ℝ, (x = 0 ∧ y = 3) ∨ (x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨
      (x = 4 ∧ y = 3) → |Real.log (a.moment x y) / T - (b x + b y)| ≤ ε) :
    a.Match T b ε := by
  constructor
  · linarith only [(abs_le.mp (h 0 3 (by simp))).1]
  · linarith only [(abs_le.mp (h 0 0 (by simp))).2]
  · linarith only [(abs_le.mp (h 2 3 (by simp))).2]
  · linarith only [(abs_le.mp (h 4 3 (by simp))).2]

/-- All estimates refer to the same sequence of sampled finite ensembles. -/
structure FourInput (a : ℕ → FourTable) (t T ε : ℕ → ℝ) (b : ℕ → ℝ → ℝ) : Prop where
  small : ∀ n, 0 < t n
  large : ∀ n, 0 < T n
  vanishes : Tendsto t atTop (𝓝 0)
  diverges : Tendsto T atTop atTop
  error : Tendsto ε atTop (𝓝 0)
  moments : ∀ n, (a n).Match (T n) (b n) (ε n)
  convex : ∀ n i, i ∈ (a n).rows → ConvexOn ℝ Set.univ (fieldRate (T n) ((a n).F i))
  roots : ∀ n i, i ∈ (a n).rows → Nonempty (RootField (t n) (T n) ((a n).F i))

namespace FourInput
variable {a : ℕ → FourTable} {t T ε : ℕ → ℝ} {b : ℕ → ℝ → ℝ} {m : ℝ}

theorem zero_field (h : FourInput a t T ε b) (hb : ThreeFields b m) :
    Tendsto (fun n => b n 0) atTop (𝓝 (-(m^2))) := by
  choose i hi hi' using fun n => (a n).select_sample (h.large n) (h.moments n)
  let g (n : ℕ) := fieldRate (T n) ((a n).F (i n))
  let u (n : ℕ) := 2 * ε n + Real.log 4 / T n
  have hg (n : ℕ) : ConvexOn ℝ Set.univ (g n) := h.convex n (i n) (hi n)
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [u, mul_zero, zero_add] using
      (h.error.const_mul 2).add (h.diverges.const_div_atTop (Real.log 4))
  have hs (n : ℕ) : FourSample (b n) (u n) (g n) := hi' n
  let d (n : ℕ) : ArcExpansion (t n) (g n) :=
    (Classical.choice (h.roots n (i n) (hi n))).series (h.small n) (h.large n)
  exact hb.zero hu hs hg ((hb.arc hu hs hg).zero hg h.small h.vanishes d)

theorem squareFloor (h : FourInput a t T ε b) (hb : ThreeFields b m)
    (s : Scale) (β : ℝ)
    (hj : ∀ᶠ n in atTop,
      -(3 * s.expect β n (fun w => meanSpin (s.block n) w ^ 2)) ≤ b n 0) :
    s.SquareFloor β m :=
  squareFloor_of_zero s β m b (h.zero_field hb) hj

end FourInput
end FTOD

end
