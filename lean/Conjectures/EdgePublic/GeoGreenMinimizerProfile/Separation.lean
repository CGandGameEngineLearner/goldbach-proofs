import Conjectures.EdgePublic.GeoGreenMinimizerProfile.UpperCover

/- Replacing each distance by its maximum with half the natural length preserves the uniform bound up to a fixed factor. -/
noncomputable section
namespace GM
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

def soft (n : ℕ) (z y : Y) := max (dist z y) (1/(2*Real.sqrt n))
lemma soft_p (hn : 1 ≤ n) (z y : Y) : 0 < soft n z y :=
  lt_of_lt_of_le (by have := rootp hn; positivity) (le_max_right _ _)
lemma soft_est (hn : 1 ≤ n) (z y : Y) {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1)
    (he : 2*(n:ℝ)*(1-w) = 1) : Real.log (soft n z y) - (1-w) ≤ term w z y := by
  have hq : 1-w ≤ q w (dot z y) := by
    rcases le_total (dot z y) w with h|h
    · exact le_max_of_le_left (by nlinarith)
    exact le_max_of_le_right (by nlinarith)
  have hp := rootp hn
  rcases le_total (dist z y) (1/(2*Real.sqrt n)) with h|h
  · rw [soft,max_eq_right h]
    have ht : (1/(2*Real.sqrt n))^2 ≤ q w (dot z y) := by
      refine le_trans ?_ hq
      rw [div_pow,mul_pow,Real.sq_sqrt (np hn).le,div_le_iff₀ (by have := np hn; positivity)]
      linarith
    have hu := Real.log_le_log (by positivity) ht
    rw [Real.log_pow] at hu
    push_cast at hu
    unfold term
    linarith
  rw [soft,max_eq_left h]
  exact factor_lower _ _ (dist_pos.mp (lt_of_lt_of_le (by positivity) h)) ⟨hw,hw1.le⟩

lemma soft_bound (hn : 1 ≤ n) {M : ℝ} (hu : ∀ y, F x y ≤ M) (z : Y) :
    A n * ∏ i, soft n z (x i) ≤ Real.exp 1 * M := by
  let w := 1-1/(2*(n:ℝ))
  have hn0 := np hn
  have hw : 0 ≤ w := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [rn hn]))
  have hw1 : w < 1 := sub_lt_self _ (by positivity)
  have he : 2*(n:ℝ)*(1-w) = 1 := by unfold w; field_simp; ring
  have hh := U_upper (x := x) (Ap n) hu z w ⟨by linarith,hw1⟩
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => soft_est hn z (x i) hw hw1 he
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hm : 0 < M := by
    obtain ⟨t,ht⟩ := (Fae x).exists
    exact ht.trans_le (hu t)
  have h1 : 0 < ∏ i, soft n z (x i) := Finset.prod_pos fun _ _ => soft_p hn _ _
  rw [← Real.log_le_log_iff (mul_pos (Ap n) h1) (mul_pos (Real.exp_pos _) hm),
    Real.log_mul (Ap n).ne' h1.ne',Real.log_prod (fun _ _ => (soft_p hn _ _).ne'),
    Real.log_mul (Real.exp_pos _).ne' hm.ne',Real.log_exp]
  unfold term q at hs
  unfold U at hh
  linarith only [hs,hh,he]

lemma prod_comparison {ι : Type} [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∈ s)
    {f g : ι → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (h : ∀ k ∈ s, k ≠ i → f k ≤ g k)
    {c : ℝ} (hc : 0 ≤ c) (hi' : f i ≤ c*g i) : ∏ k ∈ s, f k ≤ c * ∏ k ∈ s, g k := by
  rw [← Finset.mul_prod_erase s f hi,← Finset.mul_prod_erase s g hi,← mul_assoc]
  exact mul_le_mul hi' (Finset.prod_le_prod₀ (fun k _ => hf k)
    fun k hk => h k (Finset.mem_of_mem_erase hk) (Finset.mem_erase.mp hk).1)
    (Finset.prod_nonneg fun k _ => hf k) (mul_nonneg hc (hg _))

lemma linear (hn : 1 ≤ n) {M : ℝ} (hu : ∀ y, F x y ≤ M) (z : Y) (i : Fin n) :
    F x z ≤ 2*Real.exp 1*M*scaled n z (x i) := by
  have hr := rootp hn
  have h : dist z (x i) ≤ 2*scaled n z (x i)*soft n z (x i) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ (1/(2*Real.sqrt n))) (by
      have := scaled_nn n z (x i); positivity))
    unfold scaled
    field_simp
    exact le_rfl
  have hh := prod_comparison Finset.univ i (Finset.mem_univ _) (f := fun k => dist z (x k)) (fun _ => dist_nonneg)
    (fun k => (soft_p hn z (x k)).le) (fun _ _ _ => le_max_left _ _)
    (mul_nonneg (by norm_num) (scaled_nn n z (x i))) h
  have he := mul_le_mul_of_nonneg_left hh (Ap n).le
  unfold F amp
  linarith only [he,mul_le_mul_of_nonneg_right (soft_bound hn hu z) (scaled_nn n z (x i))]

def anti (z : Y) : Y := ⟨-z.val,by
  rw [mem_sphere_zero_iff_norm,norm_neg]
  exact mem_sphere_zero_iff_norm.mp z.property⟩
lemma antipodal (z : Y) : dist z (anti z) = 2 := by
  have h : dot z (anti z) = -1 := by
    change inner ℝ z.val (-z.val) = _
    rw [inner_neg_right,show inner ℝ z.val z.val = 1 from dot_self z]
  rw [dot_dist] at h
  nlinarith [dist_nonneg (x := z) (y := anti z)]
lemma diam (z y : Y) : dist z y ≤ 2 := by nlinarith [(dot_range z y).1,dot_dist z y]

def replace (x : Fin n → Y) (i j k : Fin n) := if k = i ∨ k = j then anti (x i) else x k

lemma changed (hn : 1 ≤ n) {M : ℝ} (hu : ∀ y, F x y ≤ M) (i j : Fin n) (hne : i ≠ j)
    (y : Y) : F (replace x i j) y ≤ 16*n*(Real.exp 1*M) := by
  have hr := rootp hn
  let f k := dist y (replace x i j k)
  let g k := soft n y (x k)
  have h (k) : f k ≤ 4*Real.sqrt n*g k := by
    apply (diam _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ (1/(2*Real.sqrt n))) (by positivity))
    field_simp
    norm_num
  have hj := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩
  have hh := prod_comparison _ j hj (f := f) (g := g) (fun _ => dist_nonneg)
    (fun _ => (soft_p hn _ _).le) (fun k hk hkj => by
      simp only [f,replace,Finset.mem_erase.mp hk |>.1,hkj,or_self,↓reduceIte]
      exact le_max_left _ _) (by positivity) (h j)
  have ht : (∏ k, f k) ≤ (4*Real.sqrt n)^2 * ∏ k, g k := by
    rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ g (Finset.mem_univ i)]
    exact (mul_le_mul (h i) hh (Finset.prod_nonneg fun _ _ => dist_nonneg)
      (mul_nonneg (by positivity) (soft_p hn _ _).le)).trans_eq (by ring)
  rw [mul_pow,Real.sq_sqrt (np hn).le] at ht
  change A n * ∏ k, f k ≤ _
  refine (mul_le_mul_of_nonneg_left ht (Ap n).le).trans ?_
  have hu' : A n * ∏ k, g k ≤ Real.exp 1*M := soft_bound hn hu y
  linarith only [mul_le_mul_of_nonneg_left hu' (np hn).le]

lemma ratio (x : Fin n → Y) (i j : Fin n) (hne : i ≠ j) (y : Y) :
    F (replace x i j) y * scaled n y (x i) * scaled n y (x j) =
      (n:ℝ) * F x y * dist y (anti (x i))^2 := by
  let s := Finset.univ.erase i
  have hj : j ∈ s := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩
  have he : (∏ k ∈ s.erase j, dist y (replace x i j k)) = ∏ k ∈ s.erase j, dist y (x k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have h1 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have h2 := (Finset.mem_erase.mp hk).1
    simp [replace,h1,h2]
  unfold F amp scaled
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase s _ hj,
    he,← Finset.mul_prod_erase _ (fun k => dist y (x k)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase s (fun k => dist y (x k)) hj]
  simp only [replace, true_or, or_true, ↓reduceIte]
  linear_combination A n * (∏ k ∈ s.erase j, dist y (x k)) * dist y (anti (x i))^2 *
    dist y (x i)*dist y (x j) * Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)

end GM
end

/- An integer power majorizes the fractional moment by concavity. Its holomorphic linear term has zero circle mean. -/
noncomputable section
namespace GM
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

lemma pow_dev (z : ℂ) (hz : ‖z‖ ≤ 1) (m : ℕ) :
    ‖(1+z)^m-1‖ ≤ 3^m*‖z‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (1+z)^(m+1)-1 = ((1+z)^m-1)*(1+z)+z by ring]
    have h : ‖1+z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,pow_succ]
    have h1 : (1:ℝ) ≤ 3^m := one_le_pow₀ (by norm_num)
    nlinarith only [mul_le_mul ih h (norm_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right h1 (norm_nonneg z)]

lemma unit_cost {m : ℕ} (hp : 0 < p) (hm : p ≤ 2*(m:ℝ)) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖1+z‖^p ≤ 1 + (3^m:ℝ)^2 * ‖z‖^2 + (2*(p/(2*m))) * ((1+z)^m-1).re := by
  let w := (1+z)^m-1
  let l := p/(2*m)
  have hm0 : 0 < (m:ℝ) := by linarith
  have hl : 0 < l := by unfold l; positivity
  have hl1 : l ≤ 1 := (div_le_one (by positivity)).mpr hm
  have h1 : ‖1+z‖^p = (‖(1+z)^m‖^2)^l := by
    rw [norm_pow,← Real.rpow_natCast_mul (pow_nonneg (norm_nonneg _) m),← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    unfold l
    push_cast
    field_simp
  have h2 : ‖(1+z)^m‖^2 = 1 + (2*w.re + ‖w‖^2) := by
    rw [show (1+z)^m = 1+w by unfold w; ring,← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply]
    simp
    ring
  have ht : -1 ≤ 2*w.re + ‖w‖^2 := by linarith [sq_nonneg ‖(1+z)^m‖]
  have hd := pow_le_pow_left₀ (norm_nonneg w) (pow_dev z hz m) 2
  rw [mul_pow] at hd
  rw [h1,h2]
  refine (rpow_one_add_le_one_add_mul_self ht hl.le hl1).trans ?_
  change _ ≤ 1 + _ + 2*l*w.re
  nlinarith only [hd,mul_le_of_le_one_left (sq_nonneg ‖w‖) hl1]

lemma mix_cost_i (p : ℝ) (hp : 0 < p) (a b : ℂ) :
    Integrable (fun t => ‖mix a b t‖ ^ p) ν := by
  apply Integrable.of_bound ((measurable_const.add (em.mul measurable_const)).norm.pow_const
    p).aestronglyMeasurable ((‖a‖+‖b‖)^p)
  refine .of_forall fun t => ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) ((norm_add_le _ _).trans
    (by simp only [Pi.mul_apply,norm_mul,en,one_mul]; exact le_rfl)) hp.le

lemma avg_dev {m : ℕ} (hp : 0 < p) (hm : p ≤ 2*(m:ℝ)) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∫ t, ‖mix 1 z t‖^p ∂ν) ≤ 1 + (3^m:ℝ)^2 * ‖z‖^2 := by
  let f (u : ℂ) := (1+u*z)^m-1
  have hd : Differentiable ℂ f := by unfold f; fun_prop
  have hi : Integrable (fun t => f (e t)) ν := by
    apply Integrable.of_bound (hd.continuous.measurable.comp em).aestronglyMeasurable (3^m*‖z‖)
    refine .of_forall fun t => ?_
    have ht : ‖e t*z‖ = ‖z‖ := by rw [norm_mul,en,one_mul]
    exact (pow_dev _ (ht.trans_le hz) m).trans_eq (by rw [ht])
  have he : (∫ t, (f (e t)).re ∂ν) = 0 := by
    change (∫ t, Complex.reCLM (f (e t)) ∂ν) = _
    rw [Complex.reCLM.integral_comp_comm hi, av f, hd.diffContOnCl.circleAverage]
    simp [f]
  have hr : Integrable (fun t => (f (e t)).re) ν := hi.re
  let c := 2*(p/(2*m))
  have h : (∫ t, ‖mix 1 z t‖^p ∂ν) ≤
      ∫ t, 1+(3^m:ℝ)^2*‖z‖^2 + c*(f (e t)).re ∂ν := by
    apply integral_mono (mix_cost_i p hp 1 z) ((integrable_const _).add (hr.const_mul c))
    intro t
    have ht : ‖e t*z‖ = ‖z‖ := by rw [norm_mul,en,one_mul]
    have hh := unit_cost hp hm _ (ht.trans_le hz)
    rw [ht] at hh
    exact hh
  rw [integral_add (integrable_const _) (hr.const_mul c),integral_const_mul,he] at h
  simpa using h

lemma taylor {m : ℕ} (hp : 0 < p) (hm : p ≤ 2*(m:ℝ)) {a b : ℂ} {r : ℝ}
    (hr : r ≤ 1) (ha : 0 < ‖a‖) (hb : ‖b‖ ≤ r*‖a‖) :
    (∫ t, ‖mix a b t‖^p ∂ν) ≤ ‖a‖^p + (3^m:ℝ)^2 * r^2 * ‖a‖^p := by
  have h : ‖b/a‖ ≤ r := by rw [norm_div,div_le_iff₀ ha]; exact hb
  have eq (t : ℝ) : mix a b t = mix 1 (b/a) t * a := by
    have ha' := norm_pos_iff.mp ha
    unfold mix
    field_simp
  simp_rw [eq,norm_mul,Real.mul_rpow (norm_nonneg _) ha.le]
  rw [integral_mul_const]
  have ht := (avg_dev hp hm (b/a) (h.trans hr)).trans (show _ ≤ 1 + (3^m:ℝ)^2*r^2 by
    gcongr)
  exact (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg ha.le p)).trans_eq (by ring)

end GM
end

/- Average the variational inequality over the phase of a perturbation. -/
noncomputable section
namespace GM
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

lemma phase_bound (hp : 0 < p) (hx : Min p x) {g : Y → ℂ} (hg : Chart n g) (gb : BddM g)
    {L U : Y → ℝ} (hi : Integrable L μ) (hj : Integrable U μ)
    (hl : ∀ᵐ y ∂μ, Real.exp (L y) ≤ max (F x y) ‖g y‖)
    (hu : ∀ᵐ y ∂μ, (∫ t, ‖mix (waveF x y) (g y) t‖^p ∂ν) ≤ dens p x y + U y) :
    p*B p x*(∫ y, L y ∂μ) ≤ ∫ y, U y ∂μ := by
  let f := waveF x
  have fm := (bmwave x).1
  obtain ⟨M,hM⟩ := (bmwave x).2
  obtain ⟨N,hN⟩ := gb.2
  have hb (y) : ‖f y‖ + ‖g y‖ ≤ M + N := add_le_add (hM _) (hN _)
  have hfg : ∀ᵐ y ∂μ, 0 < max ‖f y‖ ‖g y‖ :=
    (Fae x).mono fun y hy => lt_max_of_lt_left (by unfold f; rw [waveF_norm]; exact hy)
  let A (y : Y) (t : ℝ) := Real.log ‖mix (f y) (g y) t‖
  let P (y : Y) (t : ℝ) := ‖mix (f y) (g y) t‖^p
  have hA : Integrable (Function.uncurry A) (μ.prod ν) := by
    have hr := phase_prod fm gb.1 (measurable_const (a := (0:ℝ))) hb
      (fun y => (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hb y)) hfg hi (by
        filter_upwards [hl,hfg] with y hy hy'
        rw [max_eq_left hy'.le]
        apply (Real.le_log_iff_exp_le hy').mpr
        change _ ≤ max ‖waveF x y‖ _
        rw [waveF_norm]; exact hy)
    simp only [max_eq_left (norm_nonneg _)] at hr
    exact hr
  have hP : Integrable (Function.uncurry P) (μ.prod ν) := by
    have hm : Measurable (fun r : Y × ℝ => mix (f r.1) (g r.1) r.2) :=
      (fm.comp measurable_fst).add ((em.comp measurable_snd).mul (gb.1.comp measurable_fst))
    apply Integrable.of_bound (hm.norm.pow_const p).aestronglyMeasurable ((M+N)^p)
    refine .of_forall fun r => ?_
    change ‖‖mix (f r.1) (g r.1) r.2‖^p‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) ((norm_add_le _ _).trans (by
      rw [norm_mul,en,one_mul]; exact hb _)) hp.le
  have h1 : (∫ y, L y ∂μ) ≤ ∫ y, ∫ t, A y t ∂ν ∂μ := by
    refine integral_mono_ae hi hA.integral_prod_left ?_
    filter_upwards [hl,hfg] with y hy hy'
    rw [show (∫ t, A y t ∂ν) = _ from (mixlog _ _ hy').2.2]
    apply (Real.le_log_iff_exp_le hy').mpr
    unfold f
    rw [waveF_norm]
    exact hy
  have h2 : (∫ y, ∫ t, P y t ∂ν ∂μ) ≤ B p x + ∫ y, U y ∂μ :=
    (integral_mono_ae hP.integral_prod_left ((ci (dc hp x)).add hj) hu).trans_eq
      (integral_add (ci (dc hp x)) hj)
  have h3 : (∫ t, B p x + p*B p x*(∫ y, A y t ∂μ) ∂ν) ≤ ∫ t, ∫ y, P y t ∂μ ∂ν := by
    refine integral_mono_ae ((integrable_const _).add (hA.integral_prod_right.const_mul _))
      hP.integral_prod_right ?_
    filter_upwards [phase_ae fm gb.1 hfg] with t ht
    exact variation hp hx ((waveF_chart x).add (hg.smul (e t))) ht
  rw [integral_integral_swap hA] at h1
  rw [integral_integral_swap hP] at h2
  have ha : Integrable (fun t => ∫ y, A y t ∂μ) ν := hA.integral_prod_right
  rw [integral_add (integrable_const _) (ha.const_mul _),integral_const_mul,
    integral_const, probReal_univ,one_smul] at h3
  linarith only [mul_le_mul_of_nonneg_left h1 (mul_pos hp (bp hp x)).le,h2,h3]

end GM
end

/- The squared rational weights have elementary radial integrals. Two scales separate the region of linear vanishing from the far field. -/
noncomputable section
namespace GM
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

def rad (t r : ℝ) := (t^2 / (t^2+r^2))^2
lemma rad_nn (t r : ℝ) : 0 ≤ rad t r := sq_nonneg _
lemma rad_i (n : ℕ) (z : Y) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y => rad t (scaled n z y)) μ := by
  apply ci
  unfold rad scaled
  fun_prop (disch := intro; positivity)

lemma rad_mass (hn : 1 ≤ n) (z : Y) {t : ℝ} (ht : 0 < t) :
    (∫ y, rad t (scaled n z y) ∂μ) ≤ t^2/(n:ℝ) := by
  have hn0 := np hn
  let d (u : ℝ) := t^2 + 2*(n:ℝ)*(1-u)
  let f (u : ℝ) := (t^2/d u)^2
  have hd u (hu : u ∈ Icc (-1:ℝ) 1) : 0 < d u :=
    (sq_pos_of_pos ht).trans_le (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hu.2)))
  have hf : ContinuousOn f (Icc (-1:ℝ) 1) := by
    have hc : Continuous d := by unfold d; fun_prop
    exact (continuousOn_const.div hc.continuousOn fun u hu => (hd u hu).ne').pow 2
  have eq (y : Y) : rad t (scaled n z y) = f (dot z y) := by rw [rad,scaled_sq]
  simp_rw [eq]
  rw [radial z hf]
  let g (u : ℝ) := (t^4/(2*n))/d u
  have hF (u) (hu : u ∈ uIcc (-1:ℝ) 1) : HasDerivAt g (f u) u := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
    have h0 := hd u hu
    have h : HasDerivAt d (2*(n:ℝ)*(-1)) u :=
      (((hasDerivAt_id' u).const_sub 1).const_mul (2*(n:ℝ))).const_add _
    unfold g f
    convert (hasDerivAt_const u (t^4/(2*(n:ℝ)))).div h h0.ne' using 1
    field_simp
    ring
  have hi : IntervalIntegrable f volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi]
  have h0 : 0 ≤ g (-1) := div_nonneg (by positivity) (hd _ ⟨le_rfl,by norm_num⟩).le
  have h1 : g 1 = t^2/(2*n) := by
    simp only [g,d,sub_self,mul_zero,add_zero]
    field_simp
  rw [show t^2/(2*n) = t^2/(n:ℝ)/2 by ring] at h1
  linarith [show 0 < t^2/(n:ℝ) by positivity]

def TC (m : ℕ) := (3^m:ℝ)^2
def EC (p : ℝ) (m : ℕ) (V : ℝ) := 300*TC m*(5*V)^p

lemma rad_far {t u r : ℝ} (ht : 0 < t) (hu : 0 < u) (hr : u ≤ r) :
    (8*t^2/r^2)^2 ≤ 300*(t/u)^4 * rad u r := by
  have hr0 := hu.trans_le hr
  have h : 8*t^2/r^2 ≤ 16*(t/u)^2*(u^2/(u^2+r^2)) := by
    field_simp
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  rw [mul_pow, mul_pow,← pow_mul, rad]
  norm_num
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    (sq_nonneg _)

lemma tcp (m : ℕ) : 1 ≤ TC m := one_le_pow₀ (one_le_pow₀ (by norm_num))
lemma ecp {V : ℝ} (hv : 0 < V) (p : ℝ) (m : ℕ) : 0 < EC p m V := by
  have ht : 0 < TC m := zero_lt_one.trans_le (tcp _)
  unfold EC
  positivity

lemma far_err (hp : 0 < p) {m : ℕ} {V t u r X a : ℝ} (hv : 0 < V)
    (ht : 0 < t) (hu : 0 < u) (hr : u ≤ r) (ha : 0 ≤ a) (ha' : a ≤ 5*V*X) (hx : 0 ≤ X) :
    TC m * (8*t^2/r^2)^2 * a^p ≤ EC p m V * (X^p*(t/u)^4*rad u r) := by
  have ht' : 0 < TC m := zero_lt_one.trans_le (tcp _)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (rad_far ht hu hr) ht'.le)
    (Real.rpow_le_rpow ha ha' hp.le) (by positivity)
    (mul_nonneg ht'.le (mul_nonneg (by positivity) (rad_nn _ _)))).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hx]
  unfold EC
  ring

lemma near_err (_hp : 0 < p) {m : ℕ} {V t r s : ℝ} (hv : 0 < V)
    (ht : 0 < t) (hr : 0 ≤ r) (hrs : r ≤ 4*t) (hs : t ≤ s) :
    (5*V*s)^p ≤ EC p m V*(s^p*rad t r) := by
  have h1 : 1/17 ≤ t^2/(t^2+r^2) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have h2 : 1 ≤ 300*TC m*rad t r := by
    have h3 : (1/17)^2 ≤ rad t r := pow_le_pow_left₀ (by norm_num) h1 _
    nlinarith [mul_le_mul (tcp m) h3 (by norm_num) (zero_le_one.trans (tcp m))]
  have hs0 := ht.trans_le hs
  rw [Real.mul_rpow (by positivity) hs0.le]
  unfold EC
  linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (5*V)^p * s^p by positivity)]

def errFun (p s t r : ℝ) := s^p*rad t r + s^4*rad s r
lemma sep_cost {m : ℕ} (hp : 0 < p) (hm : p ≤ 2*(m:ℝ)) {V s t r : ℝ} (hv : 0 < V)
    (hs : 0 < s) (hs1 : s ≤ 1) (ht : t = s^2) (hr : 0 ≤ r)
    {a b : ℂ} (ha : 0 < ‖a‖) (h1 : ‖a‖ ≤ V) (h2 : ‖a‖ ≤ V*r) (h3 : ‖b‖ ≤ V*t^2)
    (h4 : 4*t ≤ r → ‖b‖*r^2 ≤ 8*t^2*‖a‖) :
    (∫ θ, ‖mix a b θ‖ ^ p ∂ν) ≤ ‖a‖ ^ p + EC p m V*errFun p s t r := by
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ s := by nlinarith
  have hE := ecp hv p m
  have hL : EC p m V*(s^p*rad t r) ≤ EC p m V*errFun p s t r :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (rad_nn _ _))) hE.le
  rcases le_total r (4*t) with hh|hh
  · have hi : (∫ θ, ‖mix a b θ‖ ^ p ∂ν) ≤ (5*V*s)^p := by
      have he (θ) : ‖mix a b θ‖ ≤ 5*V*s := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,en,one_mul]
        nlinarith [mul_le_mul_of_nonneg_left hh hv.le,
          mul_le_mul_of_nonneg_left (show t^2 ≤ s by nlinarith) hv.le]
      simpa only [integral_const,probReal_univ,one_smul] using
        (integral_mono (mix_cost_i p hp a b) (integrable_const ((5*V*s)^p)) fun θ =>
          Real.rpow_le_rpow (norm_nonneg _) (he θ) hp.le)
    exact hi.trans (((near_err hp hv ht0 hr hh ht1).trans hL).trans
      (le_add_of_nonneg_left (by positivity)))
  have hr0 : 0 < r := by linarith
  have h5 : ‖b‖ ≤ 8*t^2/r^2*‖a‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact h4 hh
  have h6 : 8*t^2/r^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  refine (taylor hp hm h6 ha h5).trans (add_le_add_right ?_ _)
  rcases le_total r s with hrs|hrs
  · have h := far_err (m := m) hp hv ht0 ht0 (by linarith : t ≤ r) ha.le
      (show ‖a‖ ≤ 5*V*s by nlinarith) hs.le
    rw [div_self ht0.ne',one_pow,mul_one] at h
    exact h.trans hL
  have h := far_err (m := m) hp hv ht0 hs hrs ha.le
    (show ‖a‖ ≤ 5*V*1 by linarith) zero_le_one
  rw [Real.one_rpow,one_mul,show t/s = s by rw [ht]; field_simp] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (rad_nn _ _))) hE.le)
end GM
end

/- Replace two nearby factors by factors at the antipode. Randomizing this perturbation gains mean log on a cap while its excess moment has smaller order. -/
noncomputable section
namespace GM
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

def pairWave (x : Fin n → Y) (i j : Fin n) (t : ℝ) (y : Y) :=
  ((t^2/(n:ℝ) : ℝ) : ℂ) * waveF (replace x i j) y
lemma pert_norm (x : Fin n → Y) (i j : Fin n) (t : ℝ) (y : Y) :
    ‖pairWave x i j t y‖ = t^2/(n:ℝ)*F (replace x i j) y := by
  rw [pairWave,norm_mul,waveF_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
lemma pert_ratio (hn : 1 ≤ n) (x : Fin n → Y) (i j : Fin n) (hne : i ≠ j) (t : ℝ) (y : Y) :
    ‖pairWave x i j t y‖ * scaled n y (x i) * scaled n y (x j) =
      t^2 * F x y * dist y (anti (x i))^2 := by
  rw [pert_norm,mul_assoc,mul_assoc,← mul_assoc (F _ _),ratio x i j hne]
  have := np hn
  field_simp

lemma pert_far (hn : 1 ≤ n) (x : Fin n → Y) (i j : Fin n) (hne : i ≠ j) {t : ℝ}
    (hd : scaled n (x i) (x j) ≤ t/4) (y : Y) (hy : 4*t ≤ scaled n y (x i)) :
    ‖pairWave x i j t y‖ * scaled n y (x i)^2 ≤ 8*t^2 * F x y := by
  have h1 : scaled n y (x i) ≤ 2*scaled n y (x j) := by
    linarith [st n y (x j) (x i),sc n (x i) (x j),scaled_nn n y (x i)]
  have h2 : dist y (anti (x i)) ^ 2 ≤ 4 := by nlinarith [diam y (anti (x i)),dist_nonneg (x:=y) (y:=anti (x i))]
  linarith only [mul_le_mul_of_nonneg_left h1
    (mul_nonneg (norm_nonneg (pairWave x i j t y)) (scaled_nn n y (x i))),
    pert_ratio hn x i j hne t y, mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg t) (Fnn x y))]

lemma pert_near (hn : 1 ≤ n) (x : Fin n → Y) (i j : Fin n) (hne : i ≠ j) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hd : scaled n (x i) (x j) ≤ t/4)
    (y : Y) (hy : scaled n (x i) y ≤ t/4) :
    3*F x y ≤ ‖pairWave x i j t y‖ := by
  rw [sc] at hy
  have h1 : scaled n y (x j) ≤ t/2 := by linarith [st n y (x i) (x j)]
  have h2 : dist y (x i) ≤ 1 := by
    have hs : 1 ≤ Real.sqrt n := by nlinarith [Real.sq_sqrt (np hn).le,rootp hn,rn hn]
    unfold scaled at hy
    nlinarith [dist_nonneg (x:=y) (y:=x i)]
  have h3 : 1 ≤ dist y (anti (x i)) := by
    linarith [antipodal (x i),dist_triangle (x i) y (anti (x i)),dist_comm y (x i)]
  have h4 := mul_le_mul hy h1 (scaled_nn _ _ _) (by positivity)
  have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (pairWave x i j t y))
  have h6 := mul_le_mul_of_nonneg_left (show 1 ≤ dist y (anti (x i))^2 by nlinarith)
    (mul_nonneg (sq_nonneg t) (Fnn x y))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  linarith only [h5,h6,pert_ratio hn x i j hne t y, mul_nonneg (sq_nonneg t) (Fnn x y)]

lemma err_mass (hn : 1 ≤ n) (z : Y) {s t : ℝ} (hs : 0 < s) (ht : t = s^2) (p : ℝ) :
    Integrable (fun y => errFun p s t (scaled n z y)) μ ∧
    (∫ y, errFun p s t (scaled n z y) ∂μ) ≤ (s^p + s^2)*(t^2/n) := by
  have ht0 : 0 < t := ht.symm ▸ sq_pos_of_pos hs
  have hi := (rad_i n z ht0).const_mul (s^p)
  have hj := (rad_i n z hs).const_mul (s^4)
  refine ⟨hi.add hj,?_⟩
  unfold errFun
  rw [integral_add hi hj,integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (rad_mass hn z ht0) (by positivity : 0 ≤ s^p))
    (mul_le_mul_of_nonneg_left (rad_mass hn z hs) (by positivity : 0 ≤ s^4))).trans_eq ?_
  rw [ht]
  ring

def V (M : ℝ) := 16*(Real.exp 1*M)
lemma Vp {M : ℝ} (hM : 1 ≤ M) : 0 < V M := by
  have : 0 < M := by linarith
  unfold V
  positivity

lemma pert_cost (hp : 0 < p) (hn : 1 ≤ n) {M : ℝ} (hM : 1 ≤ M) (hu : ∀ y, F x y ≤ M)
    {m : ℕ} (hm : p ≤ 2*(m:ℝ)) (i j : Fin n) (hne : i ≠ j)
    {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (ht : t = s^2)
    (hd : scaled n (x i) (x j) ≤ t/4) (y : Y) (hy : 0 < F x y) :
    (∫ θ, ‖mix (waveF x y) (pairWave x i j t y) θ‖ ^ p ∂ν) ≤
      dens p x y + EC p m (V M) * errFun p s t (scaled n (x i) y) := by
  have hn0 := np hn
  rw [sc n (x i) y, dens,← waveF_norm]
  refine sep_cost hp hm (Vp hM) hs hs' ht (scaled_nn _ _ _) (by rwa [waveF_norm])
    ?_ ?_ ?_ ?_
  · rw [waveF_norm,V]
    nlinarith [hu y,Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)]
  · rw [waveF_norm,V]
    exact (linear hn hu y i).trans (mul_le_mul_of_nonneg_right (by
      have : 0 < M := by linarith
      linarith [mul_pos (Real.exp_pos 1) this]) (scaled_nn _ _ _))
  · rw [pert_norm,V]
    refine (mul_le_mul_of_nonneg_left (changed hn hu i j hne y)
      (div_nonneg (sq_nonneg t) hn0.le)).trans_eq ?_
    field_simp
  · rw [waveF_norm]
    exact pert_far hn x i j hne hd y

lemma no_pair (hp : 0 < p) (hn : 1 ≤ n) (hx : Min p x)
    {M : ℝ} (hM : 1 ≤ M) (hu : ∀ y, F x y ≤ M)
    {m : ℕ} (hm : p ≤ 2*(m:ℝ))
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (he : EC p m (V M)*(s^p+s^2) < p/64)
    (i j : Fin n) (hne : i ≠ j) : s^2/4 ≤ scaled n (x i) (x j) := by
  by_contra! hd
  have hn0 := np hn
  let t := s^2
  have ht : 0 < t := sq_pos_of_pos hs
  have ht' : t ≤ 1 := pow_le_one₀ hs.le hs'
  let C := cap n (x i) (t/4)
  let L (y : Y) := Real.log (F x y) + C.indicator (fun _ => (1:ℝ)) y
  have hi := (integrable_const (1:ℝ) (μ := μ)).indicator (cap_m n (x i) (t/4))
  have hl : Integrable L μ := (log_F_int x).add hi
  have heq : (∫ y, L y ∂μ) = (t^2/n)/64 := by
    unfold L C
    rw [integral_add (log_F_int x) hi,log_F_mean,zero_add,integral_indicator (cap_m _ _ _),
      setIntegral_const,smul_eq_mul,cap_vol hn _ (by positivity) (by nlinarith [rn hn])]
    ring
  have hg : Chart n (pairWave x i j t) := (waveF_chart _).smul _
  have hgb : BddM (pairWave x i j t) := bmconst (bmwave _) _
  have hlog : ∀ᵐ y ∂μ, Real.exp (L y) ≤ max (F x y) ‖pairWave x i j t y‖ := by
    filter_upwards [Fae x] with y hy
    unfold L
    by_cases h : y ∈ C
    · rw [indicator_of_mem h, Real.exp_add,Real.exp_log hy,mul_comm]
      exact le_max_of_le_right ((mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hy.le).trans
        (pert_near hn x i j hne ht ht' hd.le y ((cap_mem hn _ _ _).mp h)))
    rw [indicator_of_notMem h, add_zero,Real.exp_log hy]
    exact le_max_left _ _
  have hE := ecp (Vp hM) p m
  obtain ⟨hi',hu'⟩ := err_mass hn (x i) hs (show t = s^2 from rfl) p
  have h := phase_bound hp hx hg hgb hl (hi'.const_mul (EC p m (V M))) hlog
    ((Fae x).mono fun y hy => pert_cost hp hn hM hu hm i j hne hs hs' rfl hd.le y hy)
  rw [heq,integral_const_mul] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left hu' hE.le)
  have hp' : 0 < t^2/(n:ℝ) := by positivity
  linarith only [hh, mul_lt_mul_of_pos_right he hp',
    mul_le_mul_of_nonneg_right (B_one hp x) (mul_pos hp hp').le]

theorem separation (hp : 0 < p) {M : ℝ} (hM : 1 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ {n : ℕ} (x : Fin n → Y), IsMin p n x →
      (∀ z, F x z ≤ M) → ∀ i j, i ≠ j → c ≤ scaled n (x i) (x j) := by
  obtain ⟨m,hm⟩ := exists_nat_gt p
  have h : Continuous (fun s : ℝ => EC p m (V M)*(s^p+s^2)) :=
    continuous_const.mul ((continuous_id.rpow_const (fun _ => Or.inr hp.le)).add (continuous_id.pow 2))
  have he : EC p m (V M)*((0:ℝ)^p+0^2) < p/64 := by
    rw [Real.zero_rpow hp.ne', zero_pow (by decide : 2 ≠ 0)]
    linarith
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), EC p m (V M)*(s^p+s^2) < p/64 :=
    h.continuousAt.continuousWithinAt.eventually (gt_mem_nhds he)
  obtain ⟨s,hs,hs',he'⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).and ht)).exists
  change 0 < s at hs
  change s < 1 at hs'
  refine ⟨s^2/4,by positivity,by nlinarith,?_⟩
  intro n x hx hu
  exact no_pair hp hx.1 hx.2 hM hu (by linarith : p ≤ 2*(m:ℝ)) hs hs'.le he'
end GM
end
