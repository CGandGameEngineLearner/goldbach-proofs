import Conjectures.TriangleLogSaving.Bh03.Series
import Conjectures.TriangleLogSaving.Bh03.Contour

noncomputable section
open Filter
open scoped Topology
namespace BH26

private theorem axis_split {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (ht : analyticOrderAt f z ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ y in 𝓝 z, y ≠ z → f y ≠ 0 ∧
        logDeriv f y = (analyticOrderNatAt f z : ℂ) / (y - z) + g y := by
  obtain ⟨u,hu,hu0,he⟩ := hf.analyticOrderAt_ne_top.mp ht
  let k := analyticOrderNatAt f z
  let p := fun y : ℂ => (y-z)^k
  have eq : f =ᶠ[𝓝 z] p * u := by
    simpa only [smul_eq_mul, p, k, Pi.mul_def] using he
  have hl : AnalyticAt ℂ (logDeriv u) z := hu.deriv.div hu hu0
  refine ⟨logDeriv u, hl, ?_⟩
  filter_upwards [eq, logDeriv_congr_nhds eq, hu.eventually_analyticAt,
    hu.continuousAt.eventually_ne hu0] with y hfy hly huy hny
  intro hy
  have pn : p y ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hy)
  have pd : DifferentiableAt ℂ p y := by unfold p; fun_prop
  refine ⟨hfy.symm ▸ (show (p * u) y ≠ 0 from mul_ne_zero pn hny), ?_⟩
  rw [hly, logDeriv_mul y pn hny pd huy.differentiableAt]
  have hd : HasDerivAt (fun s : ℂ => s - z) 1 y := (hasDerivAt_id' y).sub_const z
  have hp : logDeriv p y = k / (y-z) := by
    rw [show p = (fun s : ℂ => (s-z)^k) from rfl,
      logDeriv_fun_pow hd.differentiableAt, logDeriv_apply, hd.deriv, mul_one_div]
  rw [hp]

private theorem axis_F_order {P : ℕ → Bool} {θ C α : ℝ}
    (hθ : θ < 1/4) (hr : Regular P θ C) (ha : θ < α) :
    analyticOrderAt (F P) (α : ℂ) ≠ ⊤ := by
  have fan : AnalyticOnNhd ℂ (F P) {s : ℂ | θ < s.re} := by
    intro s hs
    exact (hr.2.2.2 s hs).2.1
  have one : (1:ℂ) ∈ {s : ℂ | θ < s.re} := by
    change θ < (1:ℂ).re
    rw [Complex.one_re]
    linarith
  apply fan.analyticOrderAt_ne_top_of_isPreconnected
    (convex_halfSpace_re_gt θ).isPreconnected one ha
  have ne : F P 1 ≠ 0 := by simp [F]
  rw [(fan _ one).analyticOrderAt_eq_zero.mpr ne]
  exact ENat.zero_ne_top

private def axis_exp (w : ℂ) := Complex.exp w - 1

private theorem axis_exp_regular :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 →
        (1 - Complex.exp (-w))⁻¹ = 1 / w + h w := by
  have an : AnalyticAt ℂ axis_exp 0 := analyticAt_cexp.sub analyticAt_const
  have de (w : ℂ) : deriv axis_exp w = Complex.exp w :=
    ((Complex.hasDerivAt_exp w).sub_const 1).deriv
  have ord : analyticOrderAt axis_exp 0 = 1 :=
    an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [axis_exp]) (by simp [de])
  have nt : analyticOrderAt axis_exp 0 ≠ ⊤ := by rw [ord]; exact ENat.one_ne_top
  obtain ⟨h,hh,he⟩ := axis_split an nt
  refine ⟨h,hh,?_⟩
  filter_upwards [he] with w hw
  intro wn
  obtain ⟨ne,eq⟩ := hw wn
  rw [logDeriv_apply, de] at eq
  have one : analyticOrderNatAt axis_exp 0 = 1 := by simp [analyticOrderNatAt, ord]
  rw [one, Nat.cast_one, sub_zero] at eq
  rw [← eq, Complex.exp_neg]
  have ex := Complex.exp_ne_zero w
  unfold axis_exp
  rw [show 1 - (Complex.exp w)⁻¹ = (Complex.exp w - 1) / Complex.exp w by
    rw [sub_div, div_self ex, one_div], inv_div]

private theorem axis_local {P : ℕ → Bool} {θ C α : ℝ}
    (hθ : θ < 1/4) (hr : Regular P θ C) (ha : θ < α) (hz : Z α ≠ 0)
    (hid : ∀ s : ℂ, θ < s.re → α < s.re →
      F P s * Z s * Dir (a P) s = F P s * deriv Z s - deriv (F P) s * Z s) :
    ∃ (m : ℕ) (G : ℂ → ℂ), AnalyticAt ℂ G 0 ∧
    ∀ᶠ w in 𝓝 (0 : ℂ), 0 < w.re →
      G w = Dir (a P) ((α:ℂ)+w) + m * (1 - Complex.exp (-w))⁻¹ := by
  have hf := (hr.2.2.2 (α:ℂ) ha).2.1
  have hza := (hr.2.2.2 (α:ℂ) ha).2.2
  have hzl : AnalyticAt ℂ (logDeriv Z) (α:ℂ) := hza.deriv.div hza hz
  obtain ⟨g,hg,hge⟩ := axis_split hf (axis_F_order hθ hr ha)
  obtain ⟨h,hh,hhe⟩ := axis_exp_regular
  let m := analyticOrderNatAt (F P) (α:ℂ)
  let s := fun w : ℂ => (α:ℂ)+w
  have hs0 : s 0 = (α:ℂ) := add_zero _
  have hs : AnalyticAt ℂ s 0 := analyticAt_const.add analyticAt_id
  have ht : Tendsto s (𝓝 0) (𝓝 (α:ℂ)) := hs0 ▸ hs.continuousAt.tendsto
  let G := fun w : ℂ => (logDeriv Z (s w) - g (s w)) + (m:ℂ)*h w
  refine ⟨m, G, ?_, ?_⟩
  · have hz' : AnalyticAt ℂ (logDeriv Z) (s 0) := hs0.symm ▸ hzl
    have hg' : AnalyticAt ℂ g (s 0) := hs0.symm ▸ hg
    exact ((hz'.sub hg').comp hs).add (analyticAt_const.mul hh)
  filter_upwards [ht.eventually hge, ht.eventually (hza.continuousAt.eventually_ne hz),
    hhe] with w hw hn he
  intro hw0
  have hsw : α < (s w).re := by simp [s, hw0]
  have hsw0 : s w ≠ (α:ℂ) := by
    intro e
    rw [e,Complex.ofReal_re] at hsw
    exact (lt_irrefl _) hsw
  obtain ⟨hfw, hlg⟩ := hw hsw0
  have hwne : w ≠ 0 := by intro e; exact hsw0 (e ▸ hs0)
  have deq : Dir (a P) (s w) = logDeriv Z (s w) - logDeriv (F P) (s w) := by
    apply mul_left_cancel₀ (mul_ne_zero hfw hn)
    rw [hid (s w) (ha.trans hsw) hsw, logDeriv_apply, logDeriv_apply]
    field_simp
  change (logDeriv Z (s w) - g (s w)) + (m:ℂ)*h w =
    Dir (a P) (s w) + m * (1 - Complex.exp (-w))⁻¹
  rw [deq, hlg, show s w - (α:ℂ) = w by simp [s], he hwne]
  unfold m
  ring

private def axisFreq : ℕ ⊕ ℕ → ℝ := Sum.elim (fun n : ℕ => Real.log n) (fun k : ℕ => (k:ℝ))

private def axisCoeff (P : ℕ → Bool) (α : ℝ) (m : ℕ) : ℕ ⊕ ℕ → ℂ :=
  Sum.elim (fun n => (↑(a P n * wt α n) : ℂ)) (fun _ => (m:ℂ))

private theorem axis_abs {P : ℕ → Bool} {α B : ℝ} (edge : Edge P α)
    (m : ℕ) (hB : 0 < B) :
    Summable (fun i => ‖axisCoeff P α m i‖ * Real.exp (-B * axisFreq i)) := by
  apply Summable.sum
  · have hab := (edge.right (α+B) (lt_add_of_pos_right _ hB)).2.2.1
    refine hab.congr (fun n => ?_)
    change |a P n| * wt (α+B) n =
      ‖(↑(a P n * wt α n) : ℂ)‖ * Real.exp (-B * Real.log n)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos
      (show 0 < wt α n from Real.exp_pos _), mul_assoc]
    unfold wt
    rw [← Real.exp_add, neg_add, add_mul]
  · have hlt : Real.exp (-B) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hB)
    have h := (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left ‖(m:ℂ)‖
    refine h.congr (fun k => ?_)
    change ‖(m:ℂ)‖ * Real.exp (-B) ^ k = ‖(m:ℂ)‖ * Real.exp (-B * k)
    rw [mul_comm (-B), Real.exp_nat_mul]

private theorem axis_tsum {f : ℕ ⊕ ℕ → ℂ} (sf : Summable f) :
    (∑' i, f i) = (∑' n : ℕ, f (.inl n)) + (∑' n : ℕ, f (.inr n)) :=
  Summable.tsum_sum (f := f) (sf.comp_injective Sum.inl_injective)
    (sf.comp_injective Sum.inr_injective)

private theorem axis_left (P : ℕ → Bool) (α : ℝ) (w : ℂ) :
    Dir (a P) ((α:ℂ)+w) =
      ∑' n : ℕ, (↑(a P n * wt α n) : ℂ) * Complex.exp (-w * (Real.log n : ℂ)) := by
  rw [dir_eq_exp (a_zero P)]
  apply tsum_congr
  intro n
  rw [wt, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    mul_assoc, ← Complex.exp_add, neg_add, add_mul]

private theorem axis_right (m : ℕ) {w : ℂ} (hw : 0 < w.re) :
    (m:ℂ) * (1 - Complex.exp (-w))⁻¹ =
      ∑' k : ℕ, (m:ℂ) * Complex.exp (-w * (↑(k:ℝ) : ℂ)) := by
  have hn : ‖Complex.exp (-w)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hw
  have hi := ((hasSum_geometric_of_norm_lt_one hn).mul_left (m:ℂ)).tsum_eq
  refine hi.symm.trans (tsum_congr ?_)
  intro k
  rw [Complex.ofReal_natCast, mul_comm (-w), Complex.exp_nat_mul]

private theorem axis_dsum {P : ℕ → Bool} {α : ℝ} (edge : Edge P α)
    (m : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Dir (a P) ((α:ℂ)+w) + m * (1 - Complex.exp (-w))⁻¹ =
      ∑' i, axisCoeff P α m i * Complex.exp (-w * (axisFreq i : ℂ)) := by
  let f := fun i => axisCoeff P α m i * Complex.exp (-w * (axisFreq i : ℂ))
  have sf : Summable f := by
    refine Summable.of_norm_bounded (axis_abs edge m hw) (fun i => ?_)
    unfold f
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact (congrArg₂ (· + ·) (axis_left P α w) (axis_right m hw)).trans (axis_tsum sf).symm

private theorem axis_weight (n : ℕ) {u : ℝ} (hu : 0 < u) :
    Real.exp (-(Real.log n-u)^2 / (4*(1/16:ℝ)*u)) = W u 0 n ^ 2 := by
  rw [W, sub_zero, sq (Real.exp _), ← Real.exp_add]
  congr 1
  field_simp
  ring

private theorem axis_sign {P : ℕ → Bool} {α u : ℝ} (m : ℕ) (hu : 0 < u)
    (sf : Summable (fun i => axisCoeff P α m i *
      (Real.exp (-(axisFreq i-u)^2 / (4*(1/16:ℝ)*u)) : ℂ))) :
    signedMass P α u ≤ ‖∑' i, axisCoeff P α m i *
      (Real.exp (-(axisFreq i-u)^2 / (4*(1/16:ℝ)*u)) : ℂ)‖ := by
  let f := fun i => axisCoeff P α m i *
    (Real.exp (-(axisFreq i-u)^2 / (4*(1/16:ℝ)*u)) : ℂ)
  have sf' : Summable f := sf
  have sl : Summable (fun n => f (.inl n)) := sf'.comp_injective Sum.inl_injective
  have sr : Summable (fun n => f (.inr n)) := sf'.comp_injective Sum.inr_injective
  refine le_trans ?_ (Complex.re_le_norm (∑' i, f i))
  rw [axis_tsum sf', Complex.add_re, Complex.re_tsum sl, Complex.re_tsum sr]
  have he : signedMass P α u = ∑' n : ℕ, (f (.inl n)).re := by
    apply tsum_congr
    intro n
    change a P n * wt α n * (W u 0 n)^2 = ((↑(a P n * wt α n) : ℂ) *
      (Real.exp (-(Real.log n-u)^2 / (4*(1/16:ℝ)*u)) : ℂ)).re
    rw [axis_weight n hu, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [he]
  apply le_add_of_nonneg_right
  apply tsum_nonneg
  intro k
  change 0 ≤ ((m:ℂ) * (Real.exp (-((k:ℝ)-u)^2 / (4*(1/16:ℝ)*u)) : ℂ)).re
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

private theorem axis_rect {P : ℕ → Bool} {α : ℝ} (edge : Edge P α)
    {m : ℕ} {G : ℂ → ℂ} (hg : AnalyticAt ℂ G 0)
    (he : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < w.re →
      G w = Dir (a P) ((α:ℂ)+w) + m * (1 - Complex.exp (-w))⁻¹) :
    ∃ d B K : ℝ, 0 < d ∧ 0 < B ∧ 0 < K ∧ (1/16:ℝ) * d^2 < d ∧
      B + (1/16:ℝ) * B^2 < (1/16:ℝ) * d^2 ∧
      (∑' i, ‖axisCoeff P α m i‖ * Real.exp (-B * axisFreq i)) ≤ K ∧
      (∀ u : ℝ, 0 ≤ u → ∀ w : ℂ, -d ≤ w.re → w.re ≤ B → |w.im| ≤ d →
        AnalyticAt ℂ G w ∧ ‖G w‖ ≤ K * (1+u)) ∧
      (∀ y : ℝ, |y| ≤ d →
        G ((B:ℂ) + y * Complex.I) =
        ∑' i, axisCoeff P α m i *
          Complex.exp (-((B:ℂ) + y * Complex.I) * (axisFreq i : ℂ))) := by
  have hb : ∀ᶠ w in 𝓝 (0:ℂ), ‖G w‖ < ‖G 0‖ + 1 :=
    hg.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r,hr,hin⟩ := Metric.eventually_nhds_iff.mp
    (hg.eventually_analyticAt.and (hb.and he))
  let d : ℝ := min 1 (r/3)
  let B : ℝ := d^2/64
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdr : d ≤ r/3 := min_le_right _ _
  have hB : 0 < B := by unfold B; positivity
  have hBd : B ≤ d := by unfold B; nlinarith
  let K : ℝ := max (‖G 0‖ + 1) (∑' i, ‖axisCoeff P α m i‖ * Real.exp (-B * axisFreq i))
  have hkg : ‖G 0‖ + 1 ≤ K := le_max_left _ _
  have hk : 0 < K := lt_of_lt_of_le (by positivity) hkg
  have hm (w : ℂ) (hw₁ : -d ≤ w.re) (hw₂ : w.re ≤ B) (hw₃ : |w.im| ≤ d) :
      dist w 0 < r := by
    rw [dist_zero_right]
    have hwr : |w.re| ≤ d := abs_le.mpr ⟨hw₁, hw₂.trans hBd⟩
    exact (Complex.norm_le_abs_re_add_abs_im w).trans_lt (by linarith)
  refine ⟨d,B,K,hd,hB,hk,?_,?_,le_max_right _ _,?_,?_⟩
  · nlinarith
  · have hble : B^2 ≤ B := by nlinarith
    have heq : d^2 = 64*B := by unfold B; ring
    linarith
  · intro u hu w hw₁ hw₂ hw₃
    obtain ⟨han, hgn, _⟩ := hin (hm w hw₁ hw₂ hw₃)
    refine ⟨han, (hgn.le.trans hkg).trans ?_⟩
    exact le_mul_of_one_le_right hk.le (le_add_of_nonneg_right hu)
  · intro y hy
    let w : ℂ := (B:ℂ) + y * Complex.I
    have wr : w.re = B := by simp [w]
    have wi : w.im = y := by simp [w]
    have hw : 0 < w.re := wr.symm ▸ hB
    have hzr := hin (hm w (le_trans (neg_nonpos.mpr hd.le) hw.le) wr.le (wi.symm ▸ hy))
    exact (hzr.2.2 hw).trans (axis_dsum edge m hw)

theorem axis_small {P : ℕ → Bool} {θ C α : ℝ}
    (hθ : θ < 1/4) (hr : Regular P θ C) (edge : Edge P α) (hα : 2*θ < α) :
    ExpSmall (signedMass P α) := by
  have ha : θ < α := by linarith only [hr.1, hα]
  obtain ⟨m, G, hg, he⟩ :=
    axis_local hθ hr ha (Z_real_nonzero hθ hr ha edge.le_one) (FZ_dirichlet hθ hr edge)
  obtain ⟨d, B, K, hd, hB, hK, hdc, hBd, hb, hreg, hs⟩ := axis_rect edge hg he
  obtain ⟨κ,hκ,hu⟩ := gauss_shift (by norm_num : (0:ℝ) < 1/16) hd hB hd hK hdc hBd
  refine ⟨κ,hκ,?_⟩
  filter_upwards [hu, eventually_gt_atTop (0:ℝ)] with u hu' hu0
  obtain ⟨hsm,hdec⟩ := hu' (axisCoeff P α m) axisFreq G
    (axis_abs edge m hB) hb (hreg u hu0.le) hs
  exact (axis_sign m hu0 hsm).trans hdec

end BH26
