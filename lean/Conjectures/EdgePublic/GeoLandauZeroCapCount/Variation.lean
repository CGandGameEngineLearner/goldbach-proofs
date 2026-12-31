import Conjectures.EdgePublic.GeoLandauZeroCapCount.Spinor

noncomputable section

namespace LC

open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate Real

namespace Var

open Polynomial

/- Every linear factor, including one at infinity, produces a chord. -/
private lemma linear_factor (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ (c : ℝ) (x : Y), ∀ y : Y,
      ‖a * (lift y).1 + b * (lift y).2‖ = c * dist y x := by
  let r := Real.sqrt (‖b‖ ^ 2 + ‖a‖ ^ 2)
  have hr : 0 < r := by
    unfold r
    apply Real.sqrt_pos.mpr
    rcases hab with h|h <;> positivity
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hunit : ‖-b / (r : ℂ)‖ ^ 2 + ‖a / (r : ℂ)‖ ^ 2 = 1 := by
    rw [norm_div, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, div_pow, div_pow, ← add_div]
    exact (div_eq_iff (by positivity : r ^ 2 ≠ 0)).mpr
      (by rw [one_mul]; exact (Real.sq_sqrt (by positivity)).symm)
  obtain ⟨x,hx⟩ := lin_exists (-b / (r : ℂ), a / (r : ℂ)) hunit
  refine ⟨r/2,x,fun y => ?_⟩
  have e : a * (lift y).1 + b * (lift y).2 =
      (r : ℂ) * lin (lift y) (-b / (r : ℂ), a / (r : ℂ)) := by
    simp only [lin]
    field_simp
    ring
  rw [e, norm_mul, hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  ring

private lemma factor_step {n : ℕ} (p : ℂ[X]) (hp : p.natDegree ≤ n + 1) :
    ∃ (a b : ℂ) (q : ℂ[X]), (a ≠ 0 ∨ b ≠ 0) ∧ q.natDegree ≤ n ∧
      p = (C a * X + C b) * q := by
  by_cases h : p.natDegree ≤ n
  · exact ⟨0,1,p,Or.inr one_ne_zero,h,by simp⟩
  have hd : p.degree ≠ 0 := by
    simpa only [Nat.cast_zero] using (degree_ne_of_natDegree_ne (p := p) (n := 0) (by omega))
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p hd
  refine ⟨1,-a,p /ₘ (X - C a),Or.inl one_ne_zero,?_,?_⟩
  · rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]
    omega
  · rw [map_one,one_mul,map_neg,← sub_eq_add_neg]
    exact (mul_divByMonic_eq_iff_isRoot.mpr ha).symm

private lemma factor_poly {n : ℕ} (p : ℂ[X]) (hp : p.natDegree ≤ n) :
    ∃ (c : ℝ) (v : Fin n → Y), ∀ y : Y, (lift y).2 ≠ 0 →
      ‖(lift y).2 ^ n * p.eval ((lift y).1 / (lift y).2)‖ = c * amp v y := by
  induction n generalizing p with
  | zero =>
    refine ⟨‖p.coeff 0‖, Fin.elim0, fun y _ => ?_⟩
    rw [eq_C_of_natDegree_le_zero hp, eval_C, pow_zero, one_mul]
    simp [amp]
  | succ n ih =>
    obtain ⟨a,b,q,hab,hq,e⟩ := factor_step p hp
    obtain ⟨d,x,hx⟩ := linear_factor a b hab
    obtain ⟨c,v,hv⟩ := ih q hq
    refine ⟨d*c,Fin.cons x v, fun y hy => ?_⟩
    have e' : (lift y).2 ^ (n+1) * p.eval ((lift y).1 / (lift y).2) =
        (a * (lift y).1 + b * (lift y).2) *
          ((lift y).2 ^ n * q.eval ((lift y).1 / (lift y).2)) := by
      rw [e, eval_mul, eval_add, eval_mul, eval_C, eval_X, eval_C, pow_succ]
      field_simp
    rw [e', norm_mul, hx, hv y hy]
    simp only [amp, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

private lemma affine_chart : ∀ᵐ y ∂μ, (lift y).2 ≠ 0 := by
  obtain ⟨x,hx⟩ := lin_exists (1,0) (by simp)
  filter_upwards [μ.ae_ne x] with y hy
  intro h
  have e := hx y
  simp only [lin, h, mul_zero, zero_mul, sub_zero, norm_zero] at e
  linarith [dist_pos.mpr hy]

private lemma deg_one (a b : ℂ) : (C a * X + C b).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le (natDegree_C_mul_le _ _ |>.trans (by simp)) (by simp)

private lemma wave_chart {n : ℕ} (x : Fin n → Y) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ y : Y, (lift y).2 ≠ 0 →
      wave x y = (lift y).2 ^ n * p.eval ((lift y).1 / (lift y).2) := by
  let f (i : Fin n) := C (lift (x i)).2 * X + C (-(lift (x i)).1)
  refine ⟨∏ i, f i, ?_, fun y hy => ?_⟩
  · refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun _ _ => deg_one _ _
      _ = _ := by simp
  · have e : (lift y).2 ^ n = ∏ _i : Fin n, (lift y).2 := by simp
    rw [wave, e, eval_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [f, eval_add, eval_C, eval_mul, eval_X, lin]
    field_simp
    ring

private lemma kernel_chart (n : ℕ) (z : Y) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ y : Y, (lift y).2 ≠ 0 →
      ker n y z = (lift y).2 ^ n * p.eval ((lift y).1 / (lift y).2) := by
  let f := C (conj (lift z).1) * X + C (conj (lift z).2)
  refine ⟨C ((n : ℂ) + 1) * f ^ n, ?_, fun y hy => ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left n (deg_one _ _)).trans_eq (mul_one _)
  · have e : (lift y).1 * conj (lift z).1 + (lift y).2 * conj (lift z).2 =
        (lift y).2 * f.eval ((lift y).1 / (lift y).2) := by
      simp only [f, eval_add, eval_C, eval_mul, eval_X]
      field_simp
    rw [ker, e, mul_pow, eval_mul, eval_C, eval_pow]
    ring

lemma factor {n : ℕ} (x : Fin n → Y) (z : Y) (a b : ℂ) :
    ∃ (c : ℝ) (v : Fin n → Y), ∀ᵐ y ∂μ,
      ‖a * wave x y + b * ker n y z‖ = c * amp v y := by
  obtain ⟨f,hf,ef⟩ := wave_chart x
  obtain ⟨g,hg,eg⟩ := kernel_chart n z
  obtain ⟨c,v,hv⟩ := factor_poly (C a * f + C b * g)
    (natDegree_add_le_of_degree_le ((natDegree_C_mul_le a f).trans hf)
      ((natDegree_C_mul_le b g).trans hg))
  refine ⟨c,v,?_⟩
  filter_upwards [affine_chart] with y hy
  rw [← hv y hy, ef y hy, eg y hy, eval_add, eval_mul, eval_mul, eval_C, eval_C]
  congr 1
  ring

/- The quartic problem is unchanged by optimizing the overall scale.
At that scale the variational inequality becomes an integral of a
pointwise quartic, without denominators. -/
def moment {n : ℕ} (x : Fin n → Y) (k : ℕ) := ∫ y, amp x y ^ k ∂μ

private lemma int_amp {n : ℕ} (x : Fin n → Y) (k : ℕ) :
    Integrable (fun y => amp x y ^ k) μ :=
  ((amp_cont x).pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma moment_pos {n : ℕ} (x : Fin n → Y) (k : ℕ) : 0 < moment x k := by
  have hpos : ∀ᵐ y ∂μ, 0 < amp x y ^ k := by
    have h : ∀ᵐ y ∂μ, ∀ i, y ≠ x i := ae_all_iff.mpr fun i => μ.ae_ne (x i)
    filter_upwards [h] with y hy
    exact pow_pos (Finset.prod_pos fun i _ => dist_pos.mpr (hy i)) k
  have hn := hpos.mono fun y hy => le_of_lt hy
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (int_amp x k)).mp h.symm
  obtain ⟨y,hy,he⟩ := (hpos.and hz).exists
  exact hy.ne' he

def cost (a : ℂ) : ℝ := (‖a‖^2)^2 - 2 * ‖a‖^2

private lemma cost_formula {n : ℕ} (x : Fin n → Y) (a : ℝ) (f : Y → ℂ)
    (h : ∀ᵐ y ∂μ, ‖f y‖ = a * amp x y) :
    (∫ y, cost (f y) ∂μ) = a ^ 4 * moment x 4 - 2 * a ^ 2 * moment x 2 := by
  calc
    _ = ∫ y, a ^ 4 * amp x y ^ 4 - 2 * a ^ 2 * amp x y ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [h] with y hy
      rw [cost,hy]
      ring
    _ = _ := by
      rw [integral_sub ((int_amp x 4).const_mul _) ((int_amp x 2).const_mul _),
        integral_const_mul,integral_const_mul]
      rfl

private lemma optimal_cost {n : ℕ} (x : Fin n → Y) (hx : Good n x)
    (v : Fin n → Y) (a : ℝ) :
    -(moment x 2 ^ 2 / moment x 4) ≤ a ^ 4 * moment v 4 - 2 * a ^ 2 * moment v 2 := by
  have hx2 := moment_pos x 2
  have hx4 := moment_pos x 4
  have hv2 := moment_pos v 2
  have hv4 := moment_pos v 4
  have h : moment x 4 / moment x 2 ^ 2 ≤ moment v 4 / moment v 2 ^ 2 := hx v
  calc
    _ ≤ -(moment v 2 ^ 2 / moment v 4) := by
      rw [neg_le_neg_iff, div_le_div_iff₀ hv4 hx4]
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
      simpa only [mul_comm] using h
    _ ≤ _ := by
      rw [← neg_div, div_le_iff₀ hv4]
      nlinarith only [sq_nonneg (a ^ 2 * moment v 4 - moment v 2)]

lemma minimizing_wave {n : ℕ} (x : Fin n → Y) (hx : Good n x) :
    ∃ (c : ℝ) (p : Y → ℂ), 0 < c ∧ (∀ y, ‖p y‖ = c * amp x y) ∧ BddM p ∧
      (∀ z, (∫ y, ker n z y * p y ∂μ) = p z) ∧
      ∀ z b, (∫ y, cost (p y) ∂μ) ≤ ∫ y, cost (p y + b * ker n y z) ∂μ := by
  have h2 := moment_pos x 2
  have h4 := moment_pos x 4
  let c := Real.sqrt (moment x 2 / moment x 4)
  let d := c * 2^n
  let p (y : Y) := (d : ℂ) * wave x y
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  have hp (y : Y) : ‖p y‖ = c * amp x y := by
    unfold p
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd, wave_norm]
    unfold d
    field_simp
  refine ⟨c,p,hc,hp,?_,?_,?_⟩
  · obtain ⟨hm,M,hM⟩ := wave_bdd x
    exact ⟨measurable_const.mul hm, ‖(d:ℂ)‖ * M, fun y =>
      (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _))⟩
  · intro z
    simp only [p,mul_left_comm (ker n z _) (d : ℂ), integral_const_mul, reproduce]
  · intro z b
    obtain ⟨a,v,he⟩ := factor x z d b
    rw [cost_formula x c p (Eventually.of_forall hp),
      cost_formula v a (fun y => p y + b * ker n y z) he]
    refine le_trans (le_of_eq ?_) (optimal_cost x hx v a)
    have hc2 : c^2 = moment x 2 / moment x 4 := Real.sq_sqrt (by positivity)
    rw [show c^4 = (c^2)^2 by ring, hc2]
    field_simp
    ring

private lemma pair_int {G : Type} [NormedAddCommGroup G] {p k : Y → ℂ}
    (hp : BddM p) (hk : BddM k)
    (F : ℂ → ℂ → G) (hf : Continuous fun v : ℂ × ℂ => F v.1 v.2) :
    Integrable (fun y => F (p y) (k y)) μ := by
  obtain ⟨mp,A,hA⟩ := hp
  obtain ⟨mk,B,hB⟩ := hk
  obtain ⟨D,hD⟩ := ((isCompact_closedBall (0 : ℂ) A).prod
    (isCompact_closedBall (0 : ℂ) B)).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound (hf.comp_aestronglyMeasurable
    ((mp.prodMk mk).aestronglyMeasurable)) D (Eventually.of_forall fun y => ?_)
  exact hD (p y,k y) ⟨mem_closedBall_zero_iff.mpr (hA y),mem_closedBall_zero_iff.mpr (hB y)⟩

private lemma right_limit (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ t, 0 < t → 0 ≤ t * f t) : 0 ≤ f 0 := by
  apply ge_of_tendsto (hf.continuousWithinAt (x := 0) (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact nonneg_of_mul_nonneg_right (h t ht) ht

private lemma quartic (a b c d : ℝ)
    (h : ∀ t : ℝ, 0 ≤ 4*t*a + 2*t^2*b + 4*t^3*c + t^4*d) :
    a = 0 ∧ 0 ≤ b := by
  have ha := right_limit (fun t => 4*a + 2*t*b + 4*t^2*c + t^3*d)
    (by fun_prop) (fun t _ => by linarith only [h t])
  have ha' := right_limit (fun t => -4*a + 2*t*b - 4*t^2*c + t^3*d)
    (by fun_prop) (fun t _ => by linarith only [h (-t)])
  have ea : a = 0 := by linarith only [ha,ha']
  have hb := right_limit (fun t => 2*b + 4*t*c + t^2*d) (by fun_prop) (by
    intro t ht
    apply nonneg_of_mul_nonneg_right _ ht
    have ht' := h t
    rw [ea] at ht'
    linarith only [ht'])
  exact ⟨ea,by linarith only [hb]⟩

def L (p k : ℂ) := (k*p).re * (‖p‖^2-1)
def Q (p k : ℂ) := (‖p‖^2-1) * ‖k‖^2 + 2*(k*p).re^2
def T (p k : ℂ) := (k*p).re * ‖k‖^2
def W (_p k : ℂ) := ‖k‖^4

private lemma cost_expansion (p k : ℂ) (t : ℝ) :
    cost (p + (t : ℂ) * conj k) = cost p +
      (4*t*L p k + 2*t^2*Q p k + 4*t^3*T p k + t^4*W p k) := by
  have h : ‖p + (t : ℂ) * conj k‖^2 = ‖p‖^2 + 2*t*(k*p).re + t^2*‖k‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  unfold cost L Q T W
  rw [h]
  ring

private lemma int_plus {f g : Y → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun y => f y + g y) μ := hf.add hg

private lemma variation_pair {p k : Y → ℂ} (hp : BddM p) (hk : BddM k)
    (h : ∀ t : ℝ, (∫ y, cost (p y) ∂μ) ≤ ∫ y, cost (p y + (t:ℂ) * conj (k y)) ∂μ) :
    (∫ y, L (p y) (k y) ∂μ) = 0 ∧ 0 ≤ ∫ y, Q (p y) (k y) ∂μ := by
  refine quartic _ _ (∫ y, T (p y) (k y) ∂μ) (∫ y, W (p y) (k y) ∂μ) ?_
  intro t
  have i₀ := pair_int hp hk (fun a _ => cost a) (by unfold cost; fun_prop)
  have i₁ := (pair_int hp hk L (by unfold L; fun_prop)).const_mul (4*t)
  have i₂ := (pair_int hp hk Q (by unfold Q; fun_prop)).const_mul (2*t^2)
  have i₃ := (pair_int hp hk T (by unfold T; fun_prop)).const_mul (4*t^3)
  have i₄ := (pair_int hp hk W (by unfold W; fun_prop)).const_mul (t^4)
  have ht := h t
  simp_rw [cost_expansion] at ht
  rw [integral_add i₀ (int_plus (int_plus (int_plus i₁ i₂) i₃) i₄),
    integral_add (int_plus (int_plus i₁ i₂) i₃) i₄, integral_add (int_plus i₁ i₂) i₃,
    integral_add i₁ i₂] at ht
  simp only [integral_const_mul] at ht
  linarith only [ht]

def rot (z : ℂ) := -Complex.I * z

private lemma rot_re (p k : ℂ) : (rot k*p).re = (k*p).im := by
  rw [rot,mul_assoc]
  simp

private lemma rot_norm (k : ℂ) : ‖rot k‖ = ‖k‖ := by
  simp [rot]

private lemma equation {p k : Y → ℂ} (hp : BddM p) (hk : BddM k)
    (h₁ : (∫ y, L (p y) (k y) ∂μ) = 0)
    (h₂ : (∫ y, L (p y) (rot (k y)) ∂μ) = 0) :
    (∫ y, k y * p y * (‖p y‖ : ℂ)^2 ∂μ) = ∫ y, k y * p y ∂μ := by
  have ia := pair_int hp hk (fun a b => b*a*(‖a‖ : ℂ)^2) (by fun_prop)
  have ib := pair_int hp hk (fun a b => b*a) (by fun_prop)
  let f (y : Y) := k y*p y*(‖p y‖ : ℂ)^2 - k y*p y
  have hi : Integrable f μ := ia.sub ib
  rw [← sub_eq_zero, ← integral_sub ia ib]
  change (∫ y, f y ∂μ) = 0
  apply Complex.ext
  · change RCLike.re (∫ y, f y ∂μ) = (0 : ℝ)
    rw [← integral_re hi, ← h₁]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (f y).re = _
    unfold f L
    rw [← Complex.ofReal_pow, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  · change RCLike.im (∫ y, f y ∂μ) = (0 : ℝ)
    rw [← integral_im hi, ← h₂]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (f y).im = L (p y) (rot (k y))
    unfold f L
    rw [rot_re, ← Complex.ofReal_pow, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring

private lemma quad_sum (p k : ℂ) :
    Q p k + Q p (rot k) = 4*(‖k‖^2*‖p‖^2) - 2*‖k‖^2 := by
  have h := Complex.sq_norm_sub_sq_re (k*p)
  rw [norm_mul,mul_pow] at h
  unfold Q
  rw [rot_norm,rot_re]
  linarith only [h]

private lemma stability {p k : Y → ℂ} (hp : BddM p) (hk : BddM k)
    (h₁ : 0 ≤ ∫ y, Q (p y) (k y) ∂μ)
    (h₂ : 0 ≤ ∫ y, Q (p y) (rot (k y)) ∂μ) :
    (∫ y, ‖k y‖^2 ∂μ) ≤ 2 * ∫ y, ‖k y‖^2 * ‖p y‖^2 ∂μ := by
  have i₁ := pair_int hp hk Q (by unfold Q; fun_prop)
  have i₂ := pair_int hp hk (fun a b => Q a (rot b)) (by unfold Q rot; fun_prop)
  have i₃ := pair_int hp hk (fun a b => 4*(‖b‖^2*‖a‖^2)) (by fun_prop)
  have i₄ := pair_int hp hk (fun _ b => 2*‖b‖^2) (by fun_prop)
  have h := add_nonneg h₁ h₂
  rw [← integral_add i₁ i₂] at h
  simp_rw [quad_sum] at h
  rw [integral_sub i₃ i₄, integral_const_mul, integral_const_mul] at h
  linarith only [h]

lemma stationary {p k : Y → ℂ} (hp : BddM p) (hk : BddM k)
    (h : ∀ b : ℂ, (∫ y, cost (p y) ∂μ) ≤ ∫ y, cost (p y + b * conj (k y)) ∂μ) :
    ((∫ y, k y * p y * (‖p y‖ : ℂ)^2 ∂μ) = ∫ y, k y * p y ∂μ) ∧
      (∫ y, ‖k y‖^2 ∂μ) ≤ 2 * ∫ y, ‖k y‖^2 * ‖p y‖^2 ∂μ := by
  have hkr : BddM (fun y => rot (k y)) := by
    obtain ⟨hm,M,hM⟩ := hk
    exact ⟨measurable_const.mul hm,M,fun y => (rot_norm _).trans_le (hM y)⟩
  obtain ⟨h₁,h₂⟩ := variation_pair hp hk (fun t => h t)
  obtain ⟨h₃,h₄⟩ := variation_pair hp hkr (by
    intro t
    simpa only [rot, map_mul, mul_assoc] using h ((t:ℂ) * conj (-Complex.I)))
  exact ⟨equation hp hk h₁ h₃, stability hp hk h₂ h₄⟩

end Var

theorem variation {n : ℕ} (x : Fin n → Y) (hx : Good n x) :
    ∃ (c : ℝ) (p : Y → ℂ), 0 < c ∧ (∀ y, ‖p y‖ = c * amp x y) ∧ State n p (ker n) := by
  obtain ⟨c,p,hc,he,hp,hr,hm⟩ := Var.minimizing_wave x hx
  have hs (z : Y) := Var.stationary hp (ker_bdd n z) (by
    intro b
    simpa only [ker_sym n z] using hm z b)
  refine ⟨c,p,hc,he,hp,?_,ker_meas n,ker_sym n,ker_norm n,hr,
    fun z => (hs z).1.trans (hr z), fun z => (hs z).2⟩
  simp_rw [he]
  exact continuous_const.mul (amp_cont x)

end LC
end
