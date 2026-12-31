import Conjectures.EdgePublic.GeoLandauZeroCapCount.Variation
import Conjectures.EdgePublic.GeoLandauZeroCapCount.Bounds
import Conjectures.EdgePublic.GeoLandauZeroCapCount.Jensen

noncomputable section
namespace LC
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace

/- Integrate over centres of balls and switch the two integrals. -/
private lemma band_transfer (D : Y → ℝ) (hi : Integrable D μ) (hp : ∀ y, 0 ≤ D y)
    (s t : Set Y) (hs : MeasurableSet s) (r A B : ℝ)
    (hsub : ∀ y ∈ s, closedBall y r ⊆ t)
    (hm : ∀ y, μ.real (closedBall y r) = A)
    (h : ∀ x, (∫ y in closedBall x r, D y ∂μ) ≤ B) :
    A * (∫ y in s, D y ∂μ) ≤ μ.real t * B := by
  let K : Y → Y → ℝ := fun x y => (closedBall x r).indicator D y
  have hi' : Integrable D (μ.restrict s) := hi.integrableOn
  have hK : Integrable (Function.uncurry K) ((μ.restrict t).prod (μ.restrict s)) := by
    have he : MeasurableSet {p : Y × Y | dist p.2 p.1 ≤ r} :=
      measurableSet_le (continuous_snd.dist continuous_fst).measurable measurable_const
    exact (hi'.comp_snd (μ.restrict t)).indicator he
  calc
    A * (∫ y in s, D y ∂μ) = ∫ y in s, ∫ x in t, K x y ∂μ ∂μ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun hs
      intro y hy
      have he : (fun x => K x y) = (closedBall y r).indicator (fun _ => D y) := by
        funext x
        simp only [K, Set.indicator, mem_closedBall, dist_comm y x]
      change A * D y = ∫ x in t, K x y ∂μ
      rw [he, setIntegral_indicator measurableSet_closedBall,
        inter_eq_right.mpr (hsub y hy), setIntegral_const, hm, smul_eq_mul]
    _ = ∫ x in t, ∫ y in s, K x y ∂μ ∂μ := (integral_integral_swap hK).symm
    _ ≤ ∫ _x in t, B ∂μ := by
      refine integral_mono hK.integral_prod_left (integrable_const _) ?_
      intro x
      change (∫ y in s, (closedBall x r).indicator D y ∂μ) ≤ B
      rw [setIntegral_indicator measurableSet_closedBall]
      apply le_trans _ (h x)
      exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall hp)
        (Eventually.of_forall fun _ hmem => hmem.2)
    _ = μ.real t * B := by rw [setIntegral_const, smul_eq_mul]

lemma step_estimates {N t : ℝ} (hn : 0 < N) (ht : t ∈ Icc (-1:ℝ) 1) :
    let d := (1 + Real.sqrt N * Real.sqrt (1 - t^2)) / N
    0 < d ∧ 1 ≤ N*d ∧ 1 - t^2 ≤ N*d^2 := by
  intro d
  have he : N*d = 1 + Real.sqrt N * Real.sqrt (1 - t^2) := mul_div_cancel₀ _ hn.ne'
  have ht' : 0 ≤ 1 - t^2 := by nlinarith [ht.1, ht.2]
  have hs : 0 ≤ Real.sqrt N * Real.sqrt (1 - t^2) := by positivity
  refine ⟨by unfold d; positivity, by linarith, ?_⟩
  apply le_of_mul_le_mul_left _ hn
  calc
    N * (1 - t^2) = (Real.sqrt N * Real.sqrt (1 - t^2))^2 := by
      rw [mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt ht']
    _ ≤ (N*d)^2 := pow_le_pow_left₀ hs (by linarith) _
    _ = N * (N*d^2) := by ring

/- The tangential component of the axis is small near either pole. -/
private lemma band_expand {N t d : ℝ} (hn : 0 < N) (ht : t ∈ Icc (-1:ℝ) 1)
    (hd : 0 < d) (hnd : 1 ≤ N*d) (hw : 1-t^2 ≤ N*d^2)
    (z y : Y) (hy : dot z y ∈ Icc (t-d) (t-d/2)) :
    closedBall y (1 / Real.sqrt N) ⊆ {x | dot z x ∈ Icc (t-4*d) (t+4*d)} := by
  intro x hx
  have hxy := mem_closedBall.mp hx
  have hsr : 0 < Real.sqrt N := by positivity
  have h2 : dist x y ^ 2 ≤ d := by
    calc
      _ ≤ (1 / Real.sqrt N)^2 := pow_le_pow_left₀ dist_nonneg hxy _
      _ = 1 / N := by rw [div_pow, one_pow, Real.sq_sqrt hn.le]
      _ ≤ d := (div_le_iff₀ hn).mpr (by linarith)
  have hb : ‖z.val - t • y.val‖ ≤ 2 * Real.sqrt N * d := by
    apply le_of_sq_le_sq _ (by positivity)
    have h1 : t * (t - dot z y) ≤ d := by
      have h0 : 0 ≤ t - dot z y := by linarith [hy.2]
      nlinarith only [hy.1, mul_le_mul_of_nonneg_right ht.2 h0]
    have h3 : d ≤ N*d^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hnd hd.le]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      mem_sphere_zero_iff_norm.mp z.property, mem_sphere_zero_iff_norm.mp y.property,
      Real.norm_eq_abs, mul_one, sq_abs, mul_pow, mul_pow, Real.sq_sqrt hn.le]
    unfold dot at h1
    linarith only [hw, h1, h3, hd]
  have hk : |dot z x - dot z y - t*(dot y x - 1)| ≤ 2*d := by
    have hcs := abs_real_inner_le_norm (z.val - t • y.val) (x.val - y.val)
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp y.property, one_pow,
      ← dist_eq_norm x.val y.val] at hcs
    apply hcs.trans
    calc
      _ ≤ 2 * Real.sqrt N * d * (1 / Real.sqrt N) :=
        mul_le_mul hb hxy dist_nonneg (by positivity)
      _ = 2*d := by field_simp
  rw [dot_dist y x, dist_comm y x, abs_le] at hk
  have hU := mul_le_mul_of_nonneg_right ht.2 (sq_nonneg (dist x y))
  have hL := mul_le_mul_of_nonneg_right ht.1 (sq_nonneg (dist x y))
  change dot z x ∈ Icc (t-4*d) (t+4*d)
  constructor <;> nlinarith only [hU, hL, h2, hy.1, hy.2, hk.1, hk.2, hd]

theorem band_bound {n : ℕ} (hn : 1 ≤ n) (D : Y → ℝ) (hi : Integrable D μ)
    (hp : ∀ y, 0 ≤ D y) (C : ℝ) (hc : 0 < C)
    (h : ∀ x, (∫ y in Metric.closedBall x (1/Real.sqrt n), D y ∂μ) ≤ C/n)
    (z : Y) (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    let d := (1+Real.sqrt n * Real.sqrt (1-t^2))/n
    (∫ y in {y | dot z y ∈ Set.Icc (t-d) (t-d/2)}, D y ∂μ) ≤ 100*C*d := by
  intro d
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  obtain ⟨hd,hnd,hw⟩ := step_estimates hn0 ht
  change 0 < d at hd
  let s := {y | dot z y ∈ Icc (t-d) (t-d/2)}
  let T := {y | dot z y ∈ Icc (t-4*d) (t+4*d)}
  have hs : MeasurableSet s := (dot_cont z).measurable measurableSet_Icc
  have hm (y : Y) : μ.real (closedBall y (1 / Real.sqrt n)) = 1/(4*(n:ℝ)) := by
    have hsq : 1 ≤ Real.sqrt n := by
      nlinarith [Real.sq_sqrt hn0.le, Real.sqrt_nonneg (n:ℝ)]
    rw [ball_measure y (r := 1 / Real.sqrt n) (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith)),
      div_pow, Real.sq_sqrt hn0.le]
    ring
  have hT : μ.real T ≤ 4*d := by
    apply (band_le z (t-4*d) (t+4*d) (by linarith)).trans
    linarith
  have hsum := band_transfer D hi hp s T hs _ _ _
    (fun y hy => band_expand hn0 ht hd hnd hw z y hy) hm h
  apply le_of_mul_le_mul_left _ (show 0 < 1/(4*(n:ℝ)) by positivity)
  refine hsum.trans ((mul_le_mul_of_nonneg_right hT (by positivity)).trans ?_)
  field_simp
  nlinarith [mul_pos hc hd]

end LC
end

noncomputable section
namespace LC
open MeasureTheory Set

private lemma q_right {w a : ℝ} (h : w ≤ a) :
    q w a = (1-w)*(1+a) := max_eq_right (by linarith)

private lemma q_left {w a : ℝ} (h : a ≤ w) :
    q w a = (1+w)*(1-a) := max_eq_left (by linarith)

private lemma log_scale {A B p r : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hp : 0 < p) (h : A*p ≤ B*r) :
    (Real.log A - Real.log B)*p ≤ r-p := by
  rw [← Real.log_div hA.ne' hB.ne']
  have he : A/B*p ≤ r := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB, mul_comm r]
    exact h
  linarith only [he, mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos hA hB)) hp.le]

/- Below the threshold, each point of the cap selects the decreasing branch.
   On the remaining terms the increasing branch gives a majorant. -/
private lemma q_step {u v t a : ℝ} (ha : a ∈ Icc (-1:ℝ) 1)
    (hu : u ∈ Ioo (-1:ℝ) 1) (hv : v ∈ Ioo (-1:ℝ) 1) (huv : u ≤ v) (hvt : v ≤ t) :
    ((1/2)*Real.log (q v a) - (1/2)*Real.log (q u a)) * (1-u^2) ≤
      ((1-u)/2 - if t ≤ a then 1 else 0) * (v-u) := by
  have hp : 0 < 1+u := by linarith [hu.1]
  have hn : 0 < 1-u := by linarith [hu.2]
  by_cases h : t ≤ a
  · have h1 : q v a * (1-u) ≤ q u a * (1-v) := by
      rw [q_right (hvt.trans h), q_right (huv.trans (hvt.trans h))]
      exact le_of_eq (by ring)
    have h2 := log_scale (q_pos ha hv) (q_pos ha hu) hn h1
    rw [ite_eq_left h]
    linarith only [mul_le_mul_of_nonneg_right h2 hp.le]
  · have h1 : q v a * (1+u) ≤ q u a * (1+v) := by
      rcases le_total v a with hv'|hv'
      · rw [q_right hv', q_right (huv.trans hv')]
        linarith only [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 1+a by linarith [ha.1])]
      · rw [q_left hv']
        calc
          _ = (1+u)*(1-a)*(1+v) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hv.1])
    have h2 := log_scale (q_pos ha hv) (q_pos ha hu) hp h1
    rw [ite_eq_right h]
    linarith only [mul_le_mul_of_nonneg_right h2 hn.le]

private lemma cap_step {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, a i ∈ Icc (-1:ℝ) 1)
    {u v t : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) (hv : v ∈ Ioo (-1:ℝ) 1)
    (huv : u ≤ v) (hvt : v ≤ t) (c : ℝ) :
    (U a c v - U a c u) * (1-u^2) ≤
      ((n:ℝ)*(1-u)/2 - ((Finset.univ.filter (fun i => t ≤ a i)).card : ℝ)) * (v-u) := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => q_step (ha i) hu hv huv hvt)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_boole, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  unfold q at hs
  unfold U
  linarith only [hs]

private lemma choose_level {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, a i ∈ Icc (-1:ℝ) 1)
    {t d c B C : ℝ} (ht : t ≤ 1) (hd : 0 < d) (hl : -1 < t-2*d) (hc : 0 < C)
    (hi : (∫ w in (t-d)..(t-d/2), B - U a c w) ≤ C*d) :
    ∃ v ∈ Icc (t-d) (t-d/2), B - U a c v ≤ 4*C := by
  have hs : Icc (t-d) (t-d/2) ⊆ Ioo (-1:ℝ) 1 := by
    intro w hw
    constructor <;> linarith [hw.1, hw.2]
  have hab : t-d ≤ t-d/2 := by linarith
  have hf : IntervalIntegrable (fun w => B - U a c w) volume (t-d) (t-d/2) :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (continuousOn_const.sub ((U_cont a ha c).mono hs))
  by_contra! h
  have he : (∫ _w in (t-d)..(t-d/2), 4*C) ≤ ∫ w in (t-d)..(t-d/2), B - U a c w :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const hf (fun w hw => (h w hw).le)
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  linarith only [hi, he, mul_pos hc hd]

private lemma from_step {N k t d v C : ℝ} (ht : t ≤ 1) (hd : 0 < d)
    (hnd : 1 ≤ N*d) (hw : 1-t^2 ≤ N*d^2) (hv : t-d ≤ v) (hc : 0 < C)
    (hstep : -4*C * (1-(t-2*d)^2) ≤ (N*(1-(t-2*d))/2-k)*(v-(t-2*d))) :
    k-N*(1-t)/2 ≤ (100*C+100)*(N*d) := by
  have h4 : 1-(t-2*d)^2 ≤ 5*(N*d)*d := by
    linarith only [hw, mul_le_mul_of_nonneg_right ht hd.le,
      mul_le_mul_of_nonneg_right hnd hd.le, sq_nonneg d]
  have hpos : 0 < N*d := by linarith
  have hx : k-N*(1-(t-2*d))/2 ≤ 20*C*(N*d) := by
    rcases le_total k (N*(1-(t-2*d))/2) with h|h
    · exact (sub_nonpos.mpr h).trans (by positivity)
    apply le_of_mul_le_mul_right _ hd
    have hv' : d ≤ v-(t-2*d) := by linarith
    linarith only [hstep, mul_le_mul_of_nonneg_right hv' (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left h4 hc.le]
  linarith only [hx, hnd, mul_pos hc hpos]

theorem cap_upper {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, a i ∈ Set.Icc (-1:ℝ) 1)
    (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) (c B C : ℝ) (hc : 0 < C)
    (hu : ∀ w ∈ Set.Ioo (-1:ℝ) 1, U a c w ≤ B)
    (hi : let d := (1+Real.sqrt n * Real.sqrt (1-t^2))/n;
          -1 < t-2*d → (∫ w in (t-d)..(t-d/2), B - U a c w) ≤ C*d) :
    ((Finset.univ.filter (fun i => t ≤ a i)).card : ℝ) - (n:ℝ)*(1-t)/2 ≤
      (100*C+100)*(1+Real.sqrt n * Real.sqrt (1-t^2)) := by
  let d := (1+Real.sqrt n * Real.sqrt (1-t^2))/n
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd' : (n:ℝ)*d = 1+Real.sqrt n * Real.sqrt (1-t^2) := mul_div_cancel₀ _ hn0.ne'
  obtain ⟨hd,hnd,hw⟩ := step_estimates hn0 ht
  change 0 < d at hd
  rw [← hd']
  by_cases hl : -1 < t-2*d
  · have h0 : t-2*d ∈ Ioo (-1:ℝ) 1 := ⟨hl, by linarith [ht.2]⟩
    obtain ⟨v,hv,hv'⟩ := choose_level a ha ht.2 hd hl hc (hi hl)
    have hv0 : v ∈ Ioo (-1:ℝ) 1 := by constructor <;> linarith [hv.1, hv.2, ht.2]
    have hs := cap_step (t := t) a ha h0 hv0 (by linarith [hv.1]) (by linarith [hv.2]) c
    apply from_step ht.2 hd hnd hw hv.1 hc
    apply le_trans _ hs
    exact mul_le_mul_of_nonneg_right (by linarith [hu _ h0])
      (by nlinarith [h0.1, h0.2])
  · have hk : ((Finset.univ.filter (fun i => t ≤ a i)).card : ℝ) ≤ (n:ℝ) := by
      have hz := Finset.card_filter_le Finset.univ (fun i => t ≤ a i)
      rw [Finset.card_univ, Fintype.card_fin] at hz
      exact_mod_cast hz
    linarith only [hk, mul_le_mul_of_nonneg_left (le_of_not_gt hl) hn0.le,
      mul_pos hc (mul_pos hn0 hd), mul_pos hn0 hd]

private lemma opposing_caps {n : ℕ} (x : Fin n → Y) (z z' : Y) (t : ℝ)
    (hz : ∀ y, dot z' y = -dot z y) :
    (n:ℝ) ≤ ((Finset.univ.filter (fun i => t ≤ dot z (x i))).card : ℝ) +
      ((Finset.univ.filter (fun i => -t ≤ dot z' (x i))).card : ℝ) := by
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_add_distrib]
  have he : (n:ℝ) = ∑ _i : Fin n, (1:ℝ) := by simp
  conv_lhs => rw [he]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : t ≤ dot z (x i)
  · rw [ite_eq_left hi]
    split <;> norm_num
  · have hi' : -t ≤ dot z' (x i) := by rw [hz]; linarith
    rw [ite_eq_right hi, ite_eq_left hi']
    norm_num

theorem cap_absolute {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Y)
    (c B C : ℝ) (hc : 0 < C)
    (hu : ∀ z : Y, ∀ w ∈ Set.Ioo (-1:ℝ) 1, U (fun i => dot z (x i)) c w ≤ B)
    (hi : ∀ z : Y, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      let d := (1+Real.sqrt n * Real.sqrt (1-t^2))/n;
      -1 < t-2*d → (∫ w in (t-d)..(t-d/2), B - U (fun i => dot z (x i)) c w) ≤ C*d)
    (z : Y) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) Real.pi) :
    |((Finset.univ.filter (fun i => Real.cos r ≤ dot z (x i))).card : ℝ) -
      (n:ℝ)*(1-Real.cos r)/2| ≤ (100*C+100)*(1+Real.sqrt n * Real.sin r) := by
  let z' : Y := ⟨-z.val, mem_sphere_zero_iff_norm.mpr
    ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp z.property))⟩
  have hz (y : Y) : dot z' y = -dot z y := inner_neg_left _ _
  have hcr := Real.cos_mem_Icc r
  have hcr' : -Real.cos r ∈ Icc (-1:ℝ) 1 := by constructor <;> linarith [hcr.1, hcr.2]
  have hs : Real.sqrt (1-(Real.cos r)^2) = Real.sin r := by
    rw [← Real.abs_sin_eq_sqrt_one_sub_cos_sq, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hr)]
  have hi' := cap_upper hn (fun i => dot z' (x i)) (fun _ => dot_range _ _)
    _ hcr' c B C hc (hu z') (hi z' _ hcr')
  have hj := cap_upper hn (fun i => dot z (x i)) (fun _ => dot_range _ _)
    _ hcr c B C hc (hu z) (hi z _ hcr)
  rw [neg_sq, hs] at hi'
  rw [hs] at hj
  exact abs_le.mpr ⟨by linarith only [hi', opposing_caps x z z' (Real.cos r) hz], hj⟩

end LC
end

noncomputable section
namespace LC
open MeasureTheory Set

lemma band_loss {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Y) {M L c : ℝ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hbig : (1+L)^2 ≤ (n:ℝ)) (hc : 0 < c)
    (hu : ∀ y, c * amp x y ≤ M)
    (hl : ∀ z, ∃ y, Real.sqrt n * dist z y ≤ L ∧ 1/2 ≤ c * amp x y)
    (z : Y) (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    let d := (1+Real.sqrt n * Real.sqrt (1-t^2))/n;
    -1 < t-2*d → (∫ w in (t-d)..(t-d/2), Real.log M - U (fun i => dot z (x i)) c w) ≤
      200 * ballConst M (1+L) * d := by
  intro d ha
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < d := by unfold d; positivity
  have hi := (deficit_int x c (Real.log M)).congr (loss_eq hc hu).symm
  have h := band_bound hn _ hi (fun y => le_max_right _ _) _ (ballConst_pos hM (by linarith : 0 < 1+L))
    (local_loss x hM hL hbig hc hu hl) z t ht
  change (∫ y in {y | dot z y ∈ Icc (t-d) (t-d/2)}, loss x c M y ∂μ) ≤
    100 * ballConst M (1+L) * d at h
  rw [integral_congr_ae (ae_restrict_of_ae (loss_eq hc hu)),
    polar_band x c (Real.log M) z (by linarith) (by linarith [ht.2]) (by linarith)] at h
  linarith only [h]

lemma small_count {n : ℕ} (x : Fin n → Y) (z : Y) (r : ℝ) :
    |((Finset.univ.filter (fun i => Real.cos r ≤ dot z (x i))).card : ℝ) -
      (n:ℝ)*(1-Real.cos r)/2| ≤ n := by
  have hk : ((Finset.univ.filter (fun i => Real.cos r ≤ dot z (x i))).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin n))
  have hn := Nat.cast_nonneg (α := ℝ) n
  have h0 := mul_le_mul_of_nonneg_left (Real.cos_le_one r) hn
  have h1 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos r) hn
  rw [abs_le]
  have h2 := Nat.cast_nonneg (α := ℝ) (Finset.univ.filter (fun i => Real.cos r ≤ dot z (x i))).card
  constructor <;> linarith

theorem result : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : Fin n → Y, Good n x →
    ∀ z : Y, ∀ r ∈ Set.Icc (0:ℝ) Real.pi,
      |((Finset.univ.filter (fun i => Real.cos r ≤ dot z (x i))).card : ℝ) -
        (n:ℝ)*(1-Real.cos r)/2| ≤ C*(1+Real.sqrt n*Real.sin r) := by
  obtain ⟨M,L,hM,hL,h⟩ := bounds
  let C := 200 * ballConst M (1+L)
  have hC : 0 < C := mul_pos (by norm_num) (ballConst_pos hM (by linarith))
  let A := max (100*C+100) ((1+L)^2)
  have hA : 0 < A := lt_of_lt_of_le (by positivity : 0 < 100*C+100) (le_max_left _ _)
  refine ⟨A,hA,?_⟩
  intro n hn x hx z r hr
  have hs := Real.sin_nonneg_of_mem_Icc hr
  by_cases hbig : (1+L)^2 ≤ (n:ℝ)
  · obtain ⟨c,p,hc,hp,hp'⟩ := variation x hx
    obtain ⟨hu,hl⟩ := h n hn p (ker n) hp'
    simp_rw [hp] at hu hl
    exact (cap_absolute hn x c (Real.log M) C hC (U_upper hc hu)
      (band_loss hn x hM hL hbig hc hu hl) z r hr).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  apply (small_count x z r).trans
  have e : (n:ℝ) ≤ A := (not_le.mp hbig).le.trans (le_max_right _ _)
  exact e.trans (le_mul_of_one_le_right hA.le (le_add_of_nonneg_right (by positivity)))

end LC
end
