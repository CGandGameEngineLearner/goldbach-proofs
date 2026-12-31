import Conjectures.EdgePublic.GeoGreenMinimizerProfile.PeakNet

/- Spherical bands give a local mean value bound for all positive powers. -/
noncomputable section
namespace GM
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

def Ux (x : Fin n → Y) (z : Y) := U (fun i => dot z (x i)) (A n)
def strip (z : Y) (a b : ℝ) := {y | dot z y ∈ Icc a b}
lemma strip_m (z : Y) (a b : ℝ) : MeasurableSet (strip z a b) :=
  (dot_cont z).measurable measurableSet_Icc
lemma strip_log (x : Fin n → Y) (z : Y) {a b : ℝ} (ha : -1 < a) (hb : b < 1) (hab : a ≤ b) :
    (∫ y in strip z a b, Real.log (F x y) ∂μ) = (∫ w in a..b, Ux x z w) / 2 := by
  have h := polar_band x (A n) 0 z ha.le hb.le hab
  have he : deficit x (A n) 0 =ᵐ[μ] fun y => -Real.log (F x y) := by
    filter_upwards [away x] with y hy
    rw [deficit, zero_sub,log_F x y hy]
  rw [integral_congr_ae (ae_restrict_of_ae he), integral_neg] at h
  simp only [zero_sub,intervalIntegral.integral_neg,neg_div] at h
  exact neg_injective h

lemma ui (x : Fin n → Y) (z : Y) {a b : ℝ} (ha : -1 < a) (hb : b < 1) (hab : a ≤ b) :
    IntervalIntegrable (Ux x z) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (U_cont _ (fun i => dot_range z (x i)) (A n)).mono (Icc_subset_Ioo ha hb)

lemma strip_low (x : Fin n → Y) (z : Y) {a b c : ℝ} (ha : -1 < a) (hb : b < 1) (hab : a ≤ b)
    (h : ∀ w ∈ Icc a b, c ≤ Ux x z w) :
    (b-a)/2*c ≤ ∫ y in strip z a b, Real.log (F x y) ∂μ := by
  have e := intervalIntegral.integral_mono_on hab intervalIntegrable_const (ui x z ha hb hab) h
  rw [intervalIntegral.integral_const, smul_eq_mul] at e
  rw [strip_log x z ha hb hab]
  linarith
lemma strip_high (x : Fin n → Y) (z : Y) {a b c : ℝ} (ha : -1 < a) (hb : b < 1) (hab : a ≤ b)
    (h : ∀ w ∈ Icc a b, Ux x z w ≤ c) :
    (∫ y in strip z a b, Real.log (F x y) ∂μ) ≤ (b-a)/2*c := by
  have e := intervalIntegral.integral_mono_on hab (ui x z ha hb hab) intervalIntegrable_const h
  rw [intervalIntegral.integral_const, smul_eq_mul] at e
  rw [strip_log x z ha hb hab]
  linarith

lemma nonzero {z : Y} (h : 0 < F x z) (i : Fin n) : z ≠ x i := by
  intro he
  have he' : amp x z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (dist_eq_zero.mpr he)
  simp [F,he'] at h

lemma umin {z : Y} (h : 0 < F x z) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    Real.log (F x z) - n*(1-w) ≤ Ux x z w := by
  have s := Finset.sum_le_sum (s := Finset.univ) fun i _ => factor_lower z (x i) (nonzero h i) hw
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  rw [log_F x z (nonzero h)]
  unfold Ux U
  unfold q at s
  linarith only [s]

def J (k : ℝ) (n : ℕ) (f : Y → ℝ) (z : Y) := ∫ y, weight k n z y * f y ∂μ
lemma jc (k : ℝ) (n : ℕ) {f : Y → ℝ} (hf : Continuous f) : Continuous (J k n f) := by
  have hc : Continuous (Function.uncurry (fun z y : Y => weight k n z y * f y)) := by
    unfold Function.uncurry weight scaled
    fun_prop
  change Continuous (fun z => ∫ y, weight k n z y * f y ∂μ)
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ)

def dens (p : ℝ) (x : Fin n → Y) (z : Y) := F x z ^ p
lemma dn (p : ℝ) (x : Fin n → Y) (z : Y) : 0 ≤ dens p x z := Real.rpow_nonneg (Fnn _ _) _
lemma dc (hp : 0 < p) (x : Fin n → Y) : Continuous (dens p x) := Fpc hp x
lemma Jp (hp : 0 < p) (x : Fin n → Y) (k : ℝ) (z : Y) : 0 < J k n (dens p x) z := by
  have hh : ∀ᵐ y ∂μ, 0 < weight k n z y * dens p x y :=
    (Fae x).mono fun y hy => mul_pos (weight_pos _ _ _ _) (Real.rpow_pos_of_pos hy _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae (hh.mono fun _ hy => hy.le)) fun e => ?_
  have h := (integral_eq_zero_iff_of_nonneg_ae (hh.mono fun _ hy => hy.le)
    (ci ((weight_cont k n z).mul (dc hp x)))).mp e.symm
  obtain ⟨_,hy,he⟩ := (hh.and h).exists
  exact hy.ne' he

lemma strip_jensen (hp : 0 < p) (x : Fin n → Y) (z : Y) {a b c : ℝ}
    (ha : -1 < a) (hb : b < 1) (hab : a ≤ b) (h : ∀ w ∈ Icc a b, c ≤ Ux x z w) :
    (b-a)/2*Real.exp (p*c) ≤ ∫ y in strip z a b, dens p x y ∂μ := by
  have hi := (log_F_int x).integrableOn (s := strip z a b)
  let d := Real.exp (p*c)
  have hh : (∫ y in strip z a b, d*(1 + p*(Real.log (F x y) - c)) ∂μ) ≤
      ∫ y in strip z a b, dens p x y ∂μ := by
    refine integral_mono_ae (((integrable_const 1).add
      ((hi.sub (integrable_const c)).const_mul p)).const_mul d) (ci (dc hp x)).integrableOn ?_
    filter_upwards [ae_restrict_of_ae (Fae x)] with y hy
    change d*(1+p*(Real.log (F x y)-c)) ≤ F x y ^ p
    rw [Real.rpow_def_of_pos hy, show Real.log (F x y)*p = p*c+p*(Real.log (F x y)-c) by ring,
      Real.exp_add, add_comm 1]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
  have hi' : Integrable (fun y => Real.log (F x y) - c) (μ.restrict (strip z a b)) := hi.sub (integrable_const _)
  rw [integral_const_mul,integral_add (integrable_const _) (hi'.const_mul p),
    integral_const_mul,integral_sub hi (integrable_const c),setIntegral_const,setIntegral_const,
    strip,band_measure z ha.le hb.le hab,smul_eq_mul,smul_eq_mul,mul_one] at hh
  have he := strip_low x z ha hb hab h
  unfold d at hh
  unfold strip at *
  nlinarith only [hh, mul_nonneg (Real.exp_pos (p*c)).le (mul_nonneg hp.le (sub_nonneg.mpr he))]

def MV (p k : ℝ) := 8 * Real.exp (p + 1/k)
lemma mvp (p k : ℝ) : 0 < MV p k := by unfold MV; positivity

lemma mean_value (hp : 0 < p) (hn : 1 ≤ n) (x : Fin n → Y) (z : Y) {k : ℝ} (hk : 0 < k) :
    dens p x z ≤ MV p k*n*J k n (dens p x) z := by
  have hn0 := np hn
  by_cases hz : 0 < F x z
  · let a := 1-1/(2*(n:ℝ))
    let b := 1-1/(4*(n:ℝ))
    have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [rn hn]))
    have hb : b < 1 := sub_lt_self _ (by positivity)
    have he : b-a = 1/(4*(n:ℝ)) := by unfold b a; field_simp; ring
    have hab : a ≤ b := sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ 1/(4*(n:ℝ))))
    have hs := strip_jensen hp x z (by linarith : -1 < a) hb hab
      (c := Real.log (F x z)-1) (by
        intro w hw
        apply le_trans _ (umin hz (show w ∈ Icc (0:ℝ) 1 from ⟨ha.trans hw.1,hw.2.trans hb.le⟩))
        have he' : (n:ℝ)*(1-a) = 1/2 := by unfold a; field_simp; ring
        nlinarith [mul_le_mul_of_nonneg_left hw.1 hn0.le])
    have ht : Real.exp (-(1/k)) * (∫ y in strip z a b, dens p x y ∂μ) ≤ J k n (dens p x) z := by
      rw [← integral_const_mul]
      have hi := ci ((weight_cont k n z).mul (dc hp x))
      refine (setIntegral_mono_on ((ci (dc hp x)).const_mul _).integrableOn hi.integrableOn
        (strip_m z a b) ?_).trans (setIntegral_le_integral hi
          (.of_forall fun y => mul_nonneg (weight_pos _ _ _ _).le (dn _ _ _)))
      intro y hy
      have hh : a ≤ dot z y := hy.1
      have h1 : scaled n z y ≤ 1 := by
        have he' : 2*(n:ℝ)*(1-a) = 1 := by unfold a; field_simp; ring
        nlinarith [scaled_sq n z y,mul_le_mul_of_nonneg_left hh hn0.le]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (dn _ _ _)
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_le_neg h1) hk.le
    rw [he] at hs
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hs (Real.exp_pos (-(1/k))).le).trans ht)
      (mul_pos (mvp p k) hn0).le)
    rw [dens,Real.rpow_def_of_pos hz,MV]
    rw [show Real.exp (Real.log (F x z)*p) =
        Real.exp (p + 1/k) * Real.exp (-(1/k)) * Real.exp (p*(Real.log (F x z)-1)) by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
    field_simp
    ring
  rw [dens,le_antisymm (le_of_not_gt hz) (Fnn x z), Real.zero_rpow hp.ne']
  exact (mul_pos (mul_pos (mvp _ _) hn0) (Jp hp x k z)).le

end GM
end

/- The envelope D is a positive weighted moment raised to the reciprocal power. Swapping two integrations compares the moments at different length scales. -/
noncomputable section
namespace GM
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

def D (p : ℝ) (x : Fin n → Y) (y : Y) :=
  (MV p p⁻¹ * n * J p⁻¹ n (dens p x) y) ^ p⁻¹
lemma Dp (hp : 0 < p) (hn : 1 ≤ n) (x : Fin n → Y) (y : Y) : 0 < D p x y :=
  Real.rpow_pos_of_pos (mul_pos (mul_pos (mvp _ _) (np hn)) (Jp hp x _ y)) _
lemma Dpow (hp : 0 < p) (hn : 1 ≤ n) (x : Fin n → Y) (y : Y) :
    D p x y ^ p = MV p p⁻¹ * n * J p⁻¹ n (dens p x) y :=
  Real.rpow_inv_rpow (mul_pos (mul_pos (mvp _ _) (np hn)) (Jp hp x _ y)).le hp.ne'
lemma Dc (hp : 0 < p) (x : Fin n → Y) : Continuous (D p x) :=
  (continuous_const.mul (jc p⁻¹ n (dc hp x))).rpow_const fun _ => Or.inr (by positivity)
lemma FD (hp : 0 < p) (hn : 1 ≤ n) (x : Fin n → Y) (y : Y) : F x y ≤ D p x y := by
  rw [← Real.rpow_le_rpow_iff (Fnn _ _) (Dp hp hn x y).le hp,Dpow hp hn]
  exact mean_value hp hn x y (by positivity)
lemma Dl (hp : 0 < p) (hn : 1 ≤ n) (x : Fin n → Y) (y z : Y) :
    D p x y ≤ Real.exp (scaled n y z) * D p x z := by
  rw [← Real.rpow_le_rpow_iff (Dp hp hn x y).le (mul_pos (Real.exp_pos _) (Dp hp hn x z)).le hp,
    Real.mul_rpow (Real.exp_pos _).le (Dp hp hn x z).le,← Real.exp_mul,Dpow hp hn,Dpow hp hn,
    mul_left_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (mvp _ _) (np hn)).le
  unfold J
  rw [← integral_const_mul]
  refine integral_mono (ci ((weight_cont _ _ _).mul (dc hp x)))
    ((ci ((weight_cont _ _ _).mul (dc hp x))).const_mul _) fun t => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (dn _ _ _)
  rw [weight,weight,← Real.exp_add,Real.exp_le_exp, div_inv_eq_mul,div_inv_eq_mul]
  nlinarith [st n z y t,sc n z y]

lemma JJ (a b : ℝ) (n : ℕ) {f : Y → ℝ} (hf : Continuous f) (z : Y) :
    J a n (J b n f) z = ∫ y, J b n (weight a n z) y * f y ∂μ := by
  have h : Continuous (fun v : Y × Y => weight a n z v.1 * (weight b n v.1 v.2 * f v.2)) := by
    unfold weight scaled
    fun_prop
  unfold J
  simp_rw [← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap (f := fun t y => weight a n z t * (weight b n t y * f y)) (finite_double h)]
  congr 1
  ext y
  congr 1
  ext t
  rw [show weight b n t y = weight b n y t by rw [weight,weight,sc]]
  ring

lemma Jupper (hn : 1 ≤ n) {a b : ℝ} (hb : 0 < b) (ha : 2*b ≤ a) (z y : Y) :
    J b n (weight a n z) y ≤ (2*b)^2 / (n:ℝ) * weight a n z y := by
  have ha0 : 0 < a := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_mass (by positivity : 0 < 2*b) hn y)
    (weight_pos a n z y).le)
  rw [← integral_mul_const]
  refine integral_mono (ci ((weight_cont _ _ _).mul (weight_cont _ _ _)))
    ((ci (weight_cont _ _ _)).mul_const _) fun t => ?_
  change weight b n y t * weight a n z t ≤ _
  unfold weight
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h := st n z t y
  rw [sc n t y] at h
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hb.le,
    mul_le_mul_of_nonneg_right ha (scaled_nn n y t)]

lemma Jlower (hn : 1 ≤ n) {a b : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hb' : b^2 ≤ (n:ℝ)) (z y : Y) :
    b^2/(4*n)*Real.exp (-2) * weight a n z y ≤ J b n (weight a n z) y := by
  have ha0 : 0 < a := by linarith
  rw [mul_assoc]
  refine cap_lower hn y hb.le (by linarith [np hn])
    (ci ((weight_cont _ _ _).mul (weight_cont _ _ _)))
    (.of_forall fun _ => mul_nonneg (weight_pos _ _ _ _).le (weight_pos _ _ _ _).le)
    (.of_forall fun t ht => ?_)
  change Real.exp (-2)*weight a n z y ≤ weight b n y t*weight a n z t
  unfold weight
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h1 : -1 ≤ -scaled n y t / b := (le_div_iff₀ hb).mpr (by linarith)
  have h2 : -1 + -scaled n z y / a ≤ -scaled n z t / a := by
    field_simp
    linarith [st n z y t]
  linarith

lemma Jcompare (hn : 1 ≤ n) {a b : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hb' : b^2 ≤ (n:ℝ)) {f : Y → ℝ} (hf : Continuous f) (hf' : ∀ y, 0 ≤ f y)
    (z : Y) (hz : ∀ y, J b n f y ≤ J b n f z) :
    J a n f z ≤ 4*Real.exp 2*(a/b)^2 * J b n f z := by
  have ha0 : 0 < a := by linarith
  have hn0 := np hn
  let c := b^2/(4*n)*Real.exp (-2)
  have h1 : c*J a n f z ≤ J a n (J b n f) z := by
    rw [JJ a b n hf]
    conv_lhs => rw [J,← integral_const_mul]
    refine integral_mono ((ci ((weight_cont _ _ _).mul hf)).const_mul c)
      (ci ((jc _ _ (weight_cont _ _ _)).mul hf)) fun y => ?_
    change c * (weight a n z y * f y) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Jlower hn hb ha hb' _ _) (hf' y)
  have h2 : J a n (J b n f) z ≤ a^2/(n:ℝ)*J b n f z := by
    have h0 : 0 ≤ J b n f z := integral_nonneg fun y =>
      mul_nonneg (weight_pos _ _ _ _).le (hf' y)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_mass ha0 hn z) h0)
    rw [← integral_mul_const]
    exact integral_mono (ci ((weight_cont _ _ _).mul (jc _ _ hf)))
      ((ci (weight_cont _ _ _)).mul_const _) fun y =>
        mul_le_mul_of_nonneg_left (hz y) (weight_pos _ _ _ _).le
  apply le_of_mul_le_mul_left _ (show 0 < c by unfold c; positivity)
  apply (h1.trans h2).trans_eq
  unfold c
  rw [Real.exp_neg]
  field_simp

def ringC (p q : ℝ) := MV p p⁻¹ * (2*p⁻¹)^2 * (4*Real.exp 2*(2/q)^2)

lemma Ring (hp : 0 < p) (hn : 1 ≤ n) {a k q : ℝ} (hk : 0 < k)
    (h0 : 2*p⁻¹ ≤ k) (ha : k ≤ a) (he : a/k = 2/q) (hk' : k^2 ≤ (n:ℝ))
    (z : Y) (hz : ∀ y, J k n (dens p x) y ≤ J k n (dens p x) z) :
    J a n (fun y => D p x y ^ p) z ≤ ringC p q * J k n (dens p x) z := by
  have hn0 := np hn
  have hf := dc hp x
  let c := MV p p⁻¹ * n
  have hcp := mul_pos (mvp p p⁻¹) hn0
  have eq : J a n (fun y => D p x y ^ p) z = c * J a n (J p⁻¹ n (dens p x)) z := by
    unfold J c
    rw [← integral_const_mul]
    congr 1
    ext y
    dsimp only
    rw [Dpow hp hn, mul_left_comm]
    rfl
  have h : J a n (J p⁻¹ n (dens p x)) z ≤ (2*p⁻¹)^2/(n:ℝ) * J a n (dens p x) z := by
    rw [JJ _ _ _ hf]
    conv_rhs => rw [J,← integral_const_mul]
    refine integral_mono (ci ((jc _ _ (weight_cont _ _ _)).mul hf))
      ((ci ((weight_cont _ _ _).mul hf)).const_mul _) fun y => ?_
    change J _ _ _ _ * dens p x y ≤ _ * (weight _ _ _ _ * dens p x y)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Jupper hn (by positivity) (h0.trans ha) _ _) (dn _ _ _)
  rw [eq]
  have hh := Jcompare hn hk ha hk' hf (dn p x) z hz
  rw [he] at hh
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
    hcp.le).trans_eq ?_
  unfold ringC
  field_simp
end GM
end

/- Project the attenuated section back to degree n. Gaussian kernel decay controls the commutator by the local envelope. -/
noncomputable section
namespace GM
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

open GM.Frame
lemma mul_i {f g : Y → ℂ} (hf : BddM f) (hg : BddM g) :
    Integrable (fun y => f y*g y) μ := by
  obtain ⟨a,A,ha⟩ := hf
  obtain ⟨b,B,hb⟩ := hg
  refine Integrable.of_bound (a.mul b).aestronglyMeasurable (A*B) (.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul (ha _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha y))

lemma bmadd {f g : Y → ℂ} (hf : BddM f) (hg : BddM g) : BddM (fun y => f y+g y) := by
  obtain ⟨a,A,ha⟩ := hf
  obtain ⟨b,B,hb⟩ := hg
  exact ⟨a.add b,A+B,fun y => (norm_add_le _ _).trans (add_le_add (ha y) (hb y))⟩
lemma bmconst {f : Y → ℂ} (hf : BddM f) (c : ℂ) : BddM (fun y => c*f y) := by
  obtain ⟨a,A,ha⟩ := hf
  exact ⟨measurable_const.mul a,‖c‖*A,fun y => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ha y) (norm_nonneg _)⟩

lemma bmwave (x : Fin n → Y) : BddM (waveF x) := bmconst (wave_bdd x) _
open Polynomial in
lemma mon_chart (i : Ix n) : Chart n (mon i) := by
    refine ⟨C (scale i : ℂ)*X^i.val,(natDegree_C_mul_le _ _).trans (by
      rw [natDegree_X_pow]; exact Nat.le_of_lt_succ i.isLt),fun y hy => ?_⟩
    rw [mon,eval_mul,eval_C,eval_pow,eval_X,div_pow]
    conv_rhs => lhs; rw [← Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt),pow_add]
    field_simp

def proj (n : ℕ) (g : Y → ℂ) (z : Y) := ∫ y, ker n z y * g y ∂μ
lemma proj_ok {g : Y → ℂ} (hg : BddM g) (n : ℕ) : Chart n (proj n g) ∧ BddM (proj n g) := by
  classical
  let a (i : Ix n) := ∫ y, conj (mon i y)*g y ∂μ
  have eq : proj n g = fun z => ∑ i : Ix n, a i * mon i z := by
    funext z
    have e (y : Y) : ker n z y*g y = ∑ i : Ix n, (conj (mon i y)*g y)*mon i z := by
      rw [ker_expand,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hi (i : Ix n) : BddM (fun y => conj (mon i y)) := by
      obtain ⟨h,M,hM⟩ := mon_bdd i
      exact ⟨Complex.continuous_conj.measurable.comp h,M,fun y => by simpa using hM y⟩
    unfold proj a
    simp_rw [e]
    rw [integral_finsetSum _ (fun i _ => (mul_i (hi i) hg).mul_const (mon i z))]
    simp_rw [integral_mul_const]
  rw [eq]
  generalize (Finset.univ : Finset (Ix n)) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨Chart.zero,measurable_const,0,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨((mon_chart i).smul _).add ih.1,bmadd (bmconst (mon_bdd i) _) ih.2⟩

lemma rep (x : Fin n → Y) (y : Y) : proj n (waveF x) y = waveF x y := by
  unfold proj waveF
  simp_rw [mul_left_comm (ker n y _) (((A n * 2^n : ℝ) : ℂ)),integral_const_mul,reproduce]

lemma exp_difference {a b u : ℝ} (h : |a-b| ≤ u) :
    |Real.exp a - Real.exp b| ≤ u * Real.exp u * Real.exp a := by
  have hu := (abs_nonneg (a-b)).trans h
  have aux (s t : ℝ) (hst : s - t ≤ u) :
      Real.exp s - Real.exp t ≤ u * Real.exp s := by
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t-s)) (Real.exp_pos s).le
    rw [← Real.exp_add, sub_add_cancel] at he
    linarith [mul_le_mul_of_nonneg_right hst (Real.exp_pos s).le]
  rw [mul_assoc, abs_le]
  constructor
  · have hba : b-a ≤ u := by linarith [(abs_le.mp h).1]
    have he : Real.exp b ≤ Real.exp u * Real.exp a := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    linarith [(aux b a hba).trans (mul_le_mul_of_nonneg_left he hu)]
  · exact (aux a b (abs_le.mp h).2).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos a).le
        (Real.one_le_exp hu)) hu)

def H := 8 * Real.exp 36
lemma Hp : 0 < H := by unfold H; positivity

lemma comm_aux {k t : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ t) :
    t/k * Real.exp (t/k) * Real.exp (-t^2/8) * Real.exp t ≤
      Real.exp 36/k * Real.exp (-t^2/16) := by
  have hk0 : 0 < k := by linarith
  have he : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  calc
    _ ≤ Real.exp t/k * Real.exp (t/k) * Real.exp (-t^2/8) * Real.exp t := by gcongr
    _ ≤ _ := by
      field_simp
      rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      have h1 : t/k ≤ t := (div_le_iff₀ hk0).mpr (by nlinarith)
      nlinarith [sq_nonneg (t-24)]

def cut (k : ℝ) (n : ℕ) (z y : Y) := 1 - weight k n z y/4
def chopped (k : ℝ) (x : Fin n → Y) (z y : Y) := (cut k n z y : ℂ) * waveF x y

lemma chopped_bm (k : ℝ) (x : Fin n → Y) (z : Y) : BddM (chopped k x z) := by
  have hc : Continuous (cut k n z) := continuous_const.sub ((weight_cont k n z).div_const _)
  obtain ⟨M,hM⟩ := bounded (hc.abs.mul (Fc x))
  refine ⟨(Complex.continuous_ofReal.comp hc).measurable.mul (bmwave x).1,M,fun y => ?_⟩
  rw [chopped,norm_mul,waveF_norm,Complex.norm_real,Real.norm_eq_abs]
  exact hM y

lemma cut_diff {k : ℝ} (hk : 1 ≤ k) (n : ℕ) (z y t : Y) :
    |cut k n z t - cut k n z y| ≤
      scaled n y t/k * Real.exp (scaled n y t/k) * weight k n z y := by
  have hk0 : 0 < k := by linarith
  have hd : |-scaled n z y/k - -scaled n z t/k| ≤ scaled n y t/k := by
    rw [← sub_div, abs_div, abs_of_pos hk0]
    apply div_le_div_of_nonneg_right _ hk0.le
    rw [abs_le]
    constructor <;> linarith [st n z y t, st n z t y,sc n y t]
  have h : |weight k n z y - weight k n z t| ≤ scaled n y t/k * Real.exp (scaled n y t/k) * weight k n z y := exp_difference hd
  unfold cut
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,abs_nonneg (weight k n z y-weight k n z t)]

lemma comm_row (hp : 0 < p) (hn : 1 ≤ n) {k : ℝ} (hk : 1 ≤ k)
    (x : Fin n → Y) (z y t : Y) :
    ‖ker n y t * chopped k x z t - (cut k n z y : ℂ) * (ker n y t * waveF x t)‖ ≤
      gauss n y t * (Real.exp 36/k * weight k n z y * D p x y) := by
  have hw := weight_pos k n z y
  have hD := Dp hp hn x y
  have h0 : 0 < k := by linarith
  rw [chopped, show ker n y t * ((cut k n z t : ℂ) * waveF x t) -
      (cut k n z y : ℂ) * (ker n y t * waveF x t) =
      (((cut k n z t - cut k n z y : ℝ) : ℂ) * ker n y t) * waveF x t by push_cast; ring,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,waveF_norm]
  have ht0 := scaled_nn n y t
  have ht := (FD hp hn x t).trans (Dl hp hn x t y)
  rw [sc n t y] at ht
  refine (mul_le_mul (mul_le_mul (cut_diff hk n z y t) (decay n y t) (norm_nonneg _)
    ((abs_nonneg _).trans (cut_diff hk n z y t))) ht (Fnn _ _) (by positivity)).trans ?_
  have hd := mul_le_mul_of_nonneg_right (comm_aux hk (scaled_nn n y t))
    (show 0 ≤ ((n:ℝ)+1)*weight k n z y*D p x y by positivity)
  unfold gauss
  linarith only [hd]

lemma comm (hp : 0 < p) (hn : 1 ≤ n) {k : ℝ} (hk : 1 ≤ k)
    (x : Fin n → Y) (z y : Y) :
    ‖proj n (chopped k x z) y - chopped k x z y‖ ≤ H/k * weight k n z y * D p x y := by
  have hw := weight_pos k n z y
  have hD := Dp hp hn x y
  have h0 : 0 < k := by linarith
  have he : chopped k x z y = (cut k n z y : ℂ)*proj n (waveF x) y := by rw [rep]; rfl
  rw [he, proj,proj,← integral_const_mul,← integral_sub
    (mul_i (ker_bdd n y) (chopped_bm k x z)) ((mul_i (ker_bdd n y) (bmwave x)).const_mul _)]
  refine (norm_integral_le_of_norm_le ((ci (gauss_cont n y)).mul_const _)
    (.of_forall (comm_row hp hn hk x z y))).trans ?_
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (gauss_mass hn y) (by positivity)).trans_eq
    (by unfold H; ring)
end GM
end

/- A small sum of peaks compensates for possible zeros of the projected section. Its cost is controlled by a fractional power of the weight. -/
noncomputable section
namespace GM
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

def gam (p : ℝ) := min p 1
lemma gp (hp : 0 < p) : 0 < gam p := lt_min hp zero_lt_one
lemma gl (p : ℝ) : gam p ≤ 1 := min_le_right _ _

lemma add_cost (hp : 0 < p) {a d t u : ℝ} (ha : 0 ≤ a) (hd : a ≤ d)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (he : u ≤ a + t*d) :
    u ^ p ≤ a ^ p + 2 ^ p * t ^ gam p * d ^ p := by
  have hd0 := ha.trans hd
  refine (Real.rpow_le_rpow hu he hp.le).trans ?_
  rcases le_total p 1 with h|h
  · refine (Real.rpow_add_le_add_rpow ha (mul_nonneg ht hd0) hp.le h).trans ?_
    rw [Real.mul_rpow ht hd0, gam, min_eq_left h, mul_assoc]
    exact add_le_add_right (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (by norm_num) hp.le)) _
  have h1 := (convexOn_rpow h).2 (show a ∈ Ici (0:ℝ) from ha)
    (show a+d ∈ Ici (0:ℝ) from add_nonneg ha hd0) (sub_nonneg.mpr ht') ht (by ring)
  simp only [smul_eq_mul] at h1
  rw [show (1-t)*a+t*(a+d) = a+t*d by ring] at h1
  have h2 := Real.rpow_le_rpow (add_nonneg ha hd0) (show a+d ≤ 2*d by linarith) hp.le
  rw [Real.mul_rpow (by norm_num) hd0] at h2
  rw [gam,min_eq_right h,Real.rpow_one]
  nlinarith only [h1,mul_le_mul_of_nonneg_left h2 ht,mul_nonneg ht (Real.rpow_nonneg ha p)]

lemma cut_cost (hp : 0 < p) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    (1-w/4)^p ≤ 1 - gam p/4*w := by
  have h := Real.rpow_le_rpow_of_exponent_ge (show 0 < 1-w/4 by linarith) (by linarith)
    (show gam p ≤ p from min_le_left _ _)
  refine h.trans ?_
  rw [sub_eq_add_neg]
  linarith [rpow_one_add_le_one_add_mul_self (show -1 ≤ -(w/4) by linarith) (gp hp).le (gl p)]

def G := H + Z*(4*H)
lemma Gp : 0 < G := add_pos Hp (mul_pos Zp (by linarith [Hp]))
def bump (p k : ℝ) (x : Fin n → Y) (z y : Y) := 4*H/k * weight (2*k) n z y * D p x y

lemma w2 (n : ℕ) (k : ℝ) (z y : Y) : weight k n z y = weight (2*k) n z y ^ 2 := by
  rw [weight,weight,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma bump_lip (hp : 0 < p) (hn : 1 ≤ n) {k : ℝ} (hk : 1 ≤ k) (x : Fin n → Y) (z y t : Y) :
    bump p k x z y ≤ Real.exp (2*scaled n y t) * bump p k x z t := by
  have hk0 : 0 < k := by linarith
  have hw : weight (2*k) n z y ≤ Real.exp (scaled n y t) * weight (2*k) n z t := by
    rw [weight,weight,← Real.exp_add,Real.exp_le_exp]
    field_simp
    nlinarith [st n z y t,scaled_nn n y t]
  have h := mul_le_mul hw (Dl hp hn x y t) (Dp hp hn x y).le
    (mul_pos (Real.exp_pos _) (weight_pos _ _ _ _)).le
  unfold bump
  rw [two_mul (scaled n y t),Real.exp_add]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*H/k by have := Hp; positivity)
  linarith only [hh]

lemma log_floor {w f d a t : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hf : 0 < f)
    (h : (1-w^2/4)*f ≤ t + a*w^2*d) :
    f*Real.exp (-w) ≤ max t (4*a*w*d) := by
  have e : Real.exp (-w) ≤ 1-w/2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp w) (show 0 ≤ 1-w/2 by linarith)]
  rcases le_total f (4*a*w*d) with h1|h1
  · exact le_max_of_le_right ((mul_le_of_le_one_right hf.le (Real.exp_le_one_iff.mpr (by linarith))).trans h1)
  apply le_max_of_le_left
  refine (mul_le_mul_of_nonneg_left e hf.le).trans ?_
  nlinarith only [h,mul_le_mul_of_nonneg_right h1 hw.le,
    mul_le_mul_of_nonneg_right (show w^2 ≤ w by nlinarith) hf.le]

lemma test (hp : 0 < p) (hn : 1 ≤ n) {k : ℝ} (hk : 1 ≤ k) (x : Fin n → Y) (z : Y) :
    ∃ S : Y → ℂ, Chart n S ∧ BddM S ∧ (∀ᵐ y ∂μ, 0 < ‖S y‖) ∧
      -(∫ y, weight (2*k) n z y ∂μ) ≤ (∫ y, Real.log ‖S y‖ ∂μ) ∧
      ∀ y, ‖S y‖ ≤ cut k n z y * F x y + (G/k * weight (2*k) n z y)*D p x y := by
  let T := proj n (chopped k x z)
  have hk0 : 0 < k := by linarith
  have hk2 : 0 < 2*k := by positivity
  have ht := proj_ok (chopped_bm k x z) n
  have hB y : 0 < bump p k x z y :=
    mul_pos (mul_pos (div_pos (by linarith [Hp]) hk0) (weight_pos _ _ _ _)) (Dp hp hn x y)
  have hC y : ‖chopped k x z y‖ = cut k n z y * F x y := by
    rw [chopped,norm_mul,Complex.norm_real,Real.norm_eq_abs,waveF_norm,
      abs_of_nonneg (show 0 ≤ cut k n z y by unfold cut; linarith [wle hk0 n z y])]
  let L y := Real.log (F x y) - weight (2*k) n z y
  have hi : Integrable L μ := (log_F_int x).sub (ci (weight_cont _ _ _))
  have hl : Measurable L := (Fc x).measurable.log.sub (weight_cont _ _ _).measurable
  have he : ∀ᵐ y ∂μ, Real.exp (L y) ≤ max ‖T y‖ (bump p k x z y) := by
    filter_upwards [Fae x] with y hy
    have h := norm_sub_norm_le (chopped k x z y) (T y)
    rw [norm_sub_rev] at h
    have h := h.trans (comm hp hn hk x z y)
    rw [hC,cut,w2 n k] at h
    unfold L bump
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hy,show 4*H/k = 4*(H/k) by ring]
    exact log_floor (weight_pos _ _ _ _) (wle hk2 _ _ _) hy (by linarith only [h])
  obtain ⟨S,hs,bs,ps,hs',hs''⟩ := peak_net hn _ hB (bump_lip hp hn hk x z) T ht.1 ht.2 L hi hl he
  unfold L at hs'
  rw [integral_sub (log_F_int x) (ci (weight_cont _ _ _)),log_F_mean,zero_sub] at hs'
  refine ⟨S,hs,bs,ps,hs',fun y => (hs'' y).trans ?_⟩
  have hh := (norm_sub_norm_le (T y) (chopped k x z y)).trans (comm hp hn hk x z y)
  rw [hC,w2 n k] at hh
  have hw := wle hk2 n z y
  have hw0 := weight_pos (2*k) n z y
  have hh' := mul_le_mul_of_nonneg_right (show weight (2*k) n z y^2 ≤ weight (2*k) n z y by
    nlinarith) (mul_nonneg (div_pos Hp hk0).le (Dp hp hn x y).le)
  unfold G bump
  simp only [div_eq_mul_inv] at hh hh' ⊢
  linarith only [hh,hh']

def err (p k : ℝ) := 2^p * (G/k)^gam p
lemma cost_est (hp : 0 < p) (hn : 1 ≤ n) {k : ℝ} (hk : 1 ≤ k) (hG : G ≤ k)
    (x : Fin n → Y) (z y : Y) {u : ℝ} (hu : 0 ≤ u)
    (he : u ≤ cut k n z y * F x y + (G/k * weight (2*k) n z y)*D p x y) :
    u^p ≤ dens p x y - gam p/4*(weight k n z y*dens p x y) +
      err p k*(weight (2*k/gam p) n z y*D p x y^p) := by
  have hk0 : 0 < k := by linarith
  have h0 := weight_pos k n z y
  have h1 := wle hk0 n z y
  have hw := weight_pos (2*k) n z y
  have hG' := div_pos Gp hk0
  have hcn : 0 ≤ cut k n z y := by unfold cut; linarith
  have hc1 : cut k n z y ≤ 1 := by unfold cut; linarith
  have h := add_cost hp (mul_nonneg hcn (Fnn x y))
    ((mul_le_of_le_one_left (Fnn _ _) hc1).trans (FD hp hn x y))
    (mul_pos hG' hw).le ((mul_le_of_le_one_right hG'.le (wle (by positivity) n z y)).trans
      ((div_le_one hk0).mpr hG)) hu he
  have heq : weight (2*k) n z y ^ gam p = weight (2*k/gam p) n z y := by
    have := gp hp
    rw [weight,weight,← Real.exp_mul]
    congr 1
    field_simp
  rw [Real.mul_rpow hcn (Fnn _ _),Real.mul_rpow hG'.le hw.le,heq] at h
  have hh : cut k n z y ^ p ≤ 1-gam p/4*weight k n z y := cut_cost hp h0.le h1
  have hs := mul_le_mul_of_nonneg_right hh (dn p x y)
  unfold err dens at *
  linarith only [h,hs]

end GM
end

/- Choose the length scale independently of the degree and absorb the error at the maximum of the weighted moment. -/
noncomputable section
namespace GM
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

lemma pick (hp : 0 < p) : ∃ k : ℝ, 1 ≤ k ∧ 2*p⁻¹ ≤ k ∧ G ≤ k ∧
    err p k * ringC p (gam p) ≤ gam p/8 := by
  have hq := gp hp
  have hg := Gp
  have hr : 0 < ringC p (gam p) := by unfold ringC MV; positivity
  let s := gam p/8/(2^p * ringC p (gam p))
  have hs : 0 < s := by unfold s; positivity
  let k := max (max 1 (2*p⁻¹)) (max G (G/s^((gam p)⁻¹)))
  have a : 1 ≤ k := le_max_of_le_left (le_max_left _ _)
  have b : 2*p⁻¹ ≤ k := le_max_of_le_left (le_max_right _ _)
  have c : G ≤ k := le_max_of_le_right (le_max_left _ _)
  have d : G/s^((gam p)⁻¹) ≤ k := le_max_of_le_right (le_max_right _ _)
  have hk := hg.trans_le c
  refine ⟨k,a,b,c,?_⟩
  unfold err
  rw [mul_right_comm, mul_comm (2^p * _), ← le_div_iff₀ (by positivity : 0 < 2^p * ringC p (gam p))]
  change (G/k) ^ gam p ≤ s
  rw [← Real.le_rpow_inv_iff_of_pos (by positivity) hs.le hq,div_le_iff₀ hk,mul_comm]
  exact (div_le_iff₀ (by positivity)).mp d

lemma test_bound (hp : 0 < p) (hn : 1 ≤ n) (hx : Min p x)
    {k : ℝ} (hk : 1 ≤ k) (h0 : 2*p⁻¹ ≤ k) (hG : G ≤ k) (hk' : k^2 ≤ (n:ℝ))
    (hs : err p k * ringC p (gam p) ≤ gam p/8)
    (z : Y) (hz : ∀ y, J k n (dens p x) y ≤ J k n (dens p x) z) :
    gam p/8 * J k n (dens p x) z ≤ p * Z^p * ((2*k)^2 / (n:ℝ)) := by
  have hk0 : 0 < k := by linarith
  have hq := gp hp
  have hn0 := np hn
  let a := 2*k/gam p
  have ha : k ≤ a := (le_div_iff₀ hq).mpr (by nlinarith [gl p])
  have hr := Ring hp hn hk0 h0 ha (show a/k = 2/gam p by unfold a; field_simp) hk' z hz
  obtain ⟨S,hS,hb,hzS,hl,hu⟩ := test hp hn hk x z
  have hlo : B p x - p * Z^p * ((2*k)^2/(n:ℝ)) ≤ ∫ y, ‖S y‖^p ∂μ := by
    refine le_trans ?_ (variation hp hx hS hzS)
    have h := (neg_le_neg (weight_mass (show 0 < 2*k by positivity) hn z)).trans hl
    have h1 := mul_le_mul_of_nonneg_left h (mul_pos hp (bp hp x)).le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (B_bound hp hn hx) hp.le)
      (show 0 ≤ (2*k)^2/(n:ℝ) by positivity)
    linarith only [h1,h2]
  have hD : Continuous (fun y => D p x y ^ p) := (Dc hp x).rpow_const (fun _ => Or.inr hp.le)
  have hi := ci (dc hp x)
  have hi1 : Integrable (fun y => weight k n z y*dens p x y) μ :=
    ci ((weight_cont _ _ _).mul (dc hp x))
  have hi2 : Integrable (fun y => weight a n z y*D p x y^p) μ :=
    ci ((weight_cont _ _ _).mul hD)
  have hi3 : Integrable (fun y => dens p x y - gam p/4*(weight k n z y*dens p x y)) μ :=
    hi.sub (hi1.const_mul _)
  have ht : (∫ y, ‖S y‖^p ∂μ) ≤ ∫ y, dens p x y - gam p/4*(weight k n z y*dens p x y) +
      err p k*(weight a n z y*D p x y^p) ∂μ :=
    integral_mono (cost_int hp hb) (hi3.add (hi2.const_mul _))
      fun y => cost_est hp hn hk hG x z y (norm_nonneg _) (hu y)
  rw [integral_add hi3 (hi2.const_mul _),integral_sub hi (hi1.const_mul _),
    integral_const_mul,integral_const_mul] at ht
  change _ ≤ B p x - gam p/4*J k n (dens p x) z +
    err p k * J a n (fun y => D p x y ^ p) z at ht
  have he : 0 ≤ err p k := by have := Gp; unfold err; positivity
  linarith only [hlo,ht,mul_le_mul_of_nonneg_left hr he,
    mul_le_mul_of_nonneg_right hs (Jp hp x k z).le]

def IsMin (p : ℝ) (n : ℕ) (x : Fin n → Y) := 1 ≤ n ∧ Min p x

theorem uniform (hp : 0 < p) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ {n : ℕ} (x : Fin n → Y), IsMin p n x → ∀ z, F x z ≤ M := by
  obtain ⟨k,hk,h0,hG,hs⟩ := pick hp
  have hk0 : 0 < k := by linarith
  have hq := gp hp
  let C := max (k^2 * Z^p) (p * Z^p * (2*k)^2 / (gam p/8))
  have hC : 0 < C := lt_max_of_lt_left (by have := Zp; positivity)
  refine ⟨max 1 ((MV p k*C)^p⁻¹), le_max_left _ _, ?_⟩
  intro n x h y
  obtain ⟨hn,hx⟩ := h
  have hn0 := np hn
  have hv := mvp p k
  apply le_max_of_le_right
  rw [Real.le_rpow_inv_iff_of_pos (Fnn _ _) (by positivity) hp]
  apply (mean_value hp hn x y hk0).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hv.le
  rcases le_total (n:ℝ) (k^2) with hn'|hn'
  · have hh : J k n (dens p x) y ≤ B p x := by
      exact integral_mono (ci ((weight_cont _ _ _).mul (dc hp x))) (ci (dc hp x))
        fun t => mul_le_of_le_one_left (dn _ _ _) (wle hk0 n y t)
    exact le_max_of_le_left (mul_le_mul hn' (hh.trans (B_bound hp hn hx)) (Jp hp x k y).le
      (sq_nonneg _))
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set Y).Nonempty from ⟨north,mem_univ _⟩) (jc k n (dc hp x)).continuousOn
  have ht := test_bound hp hn hx hk h0 hG hn' hs z (fun t => hz (mem_univ t))
  refine (mul_le_mul_of_nonneg_left (hz (mem_univ y)) hn0.le).trans (le_max_of_le_right ?_)
  rw [le_div_iff₀ (by positivity : 0 < gam p/8)]
  field_simp at ht
  linarith only [ht]

end GM
end

/- A single coherent section tests the mean log on any band in a unit cap in scaled distance. -/
noncomputable section
namespace GM
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

def lossC (p M : ℝ) := 2^p * Real.exp (2*gam p) * M^p * (gam p)⁻¹^2
lemma lossCp (hp : 0 < p) {M : ℝ} (hM : 1 ≤ M) : 0 < lossC p M := by
  have := gp hp
  have hm : 0 < M := by linarith
  unfold lossC
  positivity

lemma peak_cost (hp : 0 < p) (hn : 1 ≤ n) {M : ℝ} (hM : 1 ≤ M)
    (hu : ∀ y, F x y ≤ M) (z : Y) (t : ℝ) :
    (∫ y, ‖mix (waveF x y) (peak n z y) t‖ ^ p ∂μ) ≤ B p x + lossC p M/n := by
  have hq := gp hp
  have hm : 0 < M := by linarith
  let c := 2^p * Real.exp (2*gam p) * M^p
  have hc : 0 < c := by unfold c; positivity
  have hb : BddM (peak n z) := ⟨peak_meas _ _,1,fun y => (peak_le n z y).trans
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (scaled n z y)]))⟩
  have hi := cost_int hp (bmadd (bmwave x) (bmconst hb (e t)))
  have hw := ci (weight_cont (gam p)⁻¹ n z)
  calc
    _ ≤ ∫ y, dens p x y + c * weight (gam p)⁻¹ n z y ∂μ := by
      refine integral_mono hi ((ci (dc hp x)).add (hw.const_mul _)) fun y => ?_
      let r := scaled n z y
      have he : ‖mix (waveF x y) (peak n z y) t‖ ≤ F x y + Real.exp (-r^2/8)*M := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,en,one_mul,waveF_norm]
        exact add_le_add_right ((peak_le _ _ _).trans
          (le_mul_of_one_le_right (Real.exp_pos _).le hM)) _
      have hh := add_cost hp (Fnn x y) (hu y) (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r] : -r^2/8 ≤ 0)) (norm_nonneg _) he
      have hv : Real.exp (-r^2/8)^gam p ≤ Real.exp (2*gam p)*weight (gam p)⁻¹ n z y := by
        rw [← Real.exp_mul,weight,← Real.exp_add,Real.exp_le_exp,div_inv_eq_mul]
        change -r^2/8 * gam p ≤ 2*gam p + -r*gam p
        nlinarith only [mul_nonneg (sq_nonneg (r-4)) hq.le]
      refine hh.trans (add_le_add_right ?_ _)
      unfold c
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (2:ℝ)^p))
        (by positivity : 0 ≤ M^p)).trans_eq (by ring)
    _ ≤ _ := by
      rw [integral_add (ci (dc hp x)) (hw.const_mul _),integral_const_mul]
      exact add_le_add_right ((mul_le_mul_of_nonneg_left (weight_mass (by positivity) hn z) hc.le).trans_eq
        (by unfold lossC c; ring)) _

lemma gain (hp : 0 < p) (hn : 1 ≤ n) (hx : Min p x) {M : ℝ} (hM : 1 ≤ M)
    (hu : ∀ y, F x y ≤ M) (z : Y) (L : Y → ℝ) (hi : Integrable L μ)
    (hl : ∀ᵐ y ∂μ, Real.exp (L y) ≤ max (F x y) ‖peak n z y‖) :
    p * (∫ y, L y ∂μ) ≤ lossC p M/n := by
  have hfg := (Fae x).mono fun y hy => lt_of_lt_of_le hy (le_max_left (F x y) ‖peak n z y‖)
  simp_rw [← waveF_norm] at hl hfg
  have hb : ∀ y, ‖waveF x y‖ + ‖peak n z y‖ ≤ M+1 := fun y => by
    rw [waveF_norm]
    exact add_le_add (hu y) ((peak_le _ _ _).trans
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (scaled n z y)])))
  obtain ⟨t,ht,_,he⟩ := select_phase (bmwave x).1 (peak_meas n z) (measurable_const (a := (0:ℝ)))
    hb (fun _ => by linarith) hfg hi (by
      filter_upwards [hl,hfg] with y hy hy'
      rw [max_eq_left hy'.le]
      exact (Real.le_log_iff_exp_le hy').mpr hy)
  simp only [max_eq_left (norm_nonneg _)] at he
  have h := (variation hp hx ((waveF_chart x).add ((peak_chart n z).smul (e t))) ht).trans
    (peak_cost hp hn hM hu z t)
  have hp' := lossCp hp hM
  by_cases h0 : 0 ≤ ∫ y, L y ∂μ
  · have hh := mul_le_mul (show p ≤ p*B p x from le_mul_of_one_le_right hp.le (B_one hp x))
      he h0 (mul_pos hp (bp hp x)).le
    unfold mix at hh
    linarith only [hh,h]
  exact (mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_ge h0)).trans (by positivity)

lemma log_band (hp : 0 < p) (hn : 1 ≤ n) (hx : Min p x) {M : ℝ} (hM : 1 ≤ M)
    (hu : ∀ y, F x y ≤ M) (z : Y) {a b : ℝ} (ha : -1 < a) (hb : b < 1) (hab : a ≤ b)
    (hr : 2*(n:ℝ)*(1-a) ≤ 1) :
    (b-a)/2*Real.log (1/2) - lossC p M/n/p ≤ ∫ y in strip z a b, Real.log (F x y) ∂μ := by
  let s := strip z a b
  have hm := strip_m z a b
  let f y := Real.log (F x y)
  let g y := Real.log (1/2)-f y
  have hi : Integrable g μ := (integrable_const _).sub (log_F_int x)
  have h := gain hp hn hx hM hu z (fun y => f y + s.indicator g y)
    ((log_F_int x).add (hi.indicator hm)) (by
      filter_upwards [Fae x] with y hy
      by_cases hs : y ∈ s
      · have he : a ≤ dot z y := hs.1
        have hd : scaled n z y ≤ 1 := by
          nlinarith [scaled_sq n z y, mul_le_mul_of_nonneg_left he (np hn).le]
        rw [indicator_of_mem hs, show g y = Real.log (1/2)-f y from rfl, add_sub_cancel,
          Real.exp_log (by norm_num : (0:ℝ) < 1/2)]
        exact le_max_of_le_right (peak_near hn hd)
      rw [indicator_of_notMem hs, add_zero, show f y = Real.log (F x y) from rfl,Real.exp_log hy]
      exact le_max_left _ _)
  rw [integral_add (log_F_int x) (hi.indicator hm),log_F_mean,zero_add,integral_indicator hm] at h
  unfold g f at h
  rw [integral_sub (integrable_const _) (log_F_int x).integrableOn,setIntegral_const,smul_eq_mul,
      strip,band_measure z ha.le hb.le hab] at h
  unfold strip
  linarith [(le_div_iff₀ hp).mpr (show ((b-a)/2*Real.log (1/2) -
    ∫ y in {y | dot z y ∈ Icc a b}, Real.log (F x y) ∂μ)*p ≤ lossC p M/n by linarith)]

end GM
end

/- In a region without roots the latitude mean has an exact drift. Away from the roots the preceding band estimate bounds the log from below. -/
noncomputable section
namespace GM
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

def term (w : ℝ) (z y : Y) := 1/2*Real.log (q w (dot z y))
lemma term_eq {z y : Y} {w : ℝ} (hw : -1 < w) (hd : dot z y ≤ w) (hp : z ≠ y) :
    term w z y = Real.log (dist z y) + 1/2*Real.log ((1+w)/2) := by
  have he : q w (dot z y) = (1+w)/2 * dist z y ^ 2 := by
    rw [q,max_eq_left (by linarith),dot_dist]; ring
  rw [term,he,Real.log_mul (by linarith) (by have := dist_pos.mpr hp; positivity),Real.log_pow]
  push_cast
  ring
lemma fpos {z : Y} (h : ∀ i, z ≠ x i) : 0 < F x z :=
  mul_pos (Ap _) (Finset.prod_pos fun i _ => dist_pos.mpr (h i))
lemma outer_eq {z : Y} {w : ℝ} (hw : -1 < w) (hw' : w < 1) (hd : ∀ i, dot z (x i) ≤ w) :
    Ux x z w = Real.log (F x z) + n*(1/2*Real.log ((1+w)/2)) := by
  have h (i) : z ≠ x i := fun he => by have hh := hd i; rw [← he,dot_self] at hh; linarith
  rw [log_F x z h]
  change Real.log (A n) + ∑ i, term w z (x i) = _
  simp_rw [fun i => term_eq hw (hd i) (h i), Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def lowC (p M r : ℝ) := Real.log (1/2) - 8*lossC p M/(p*r^2)

lemma use_band (hp : 0 < p) (hn : 1 ≤ n) (hx : Min p x) {M : ℝ} (hM : 1 ≤ M)
    (hu : ∀ y, F x y ≤ M) (z : Y) {r c : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hc : ∀ w : ℝ, 0 ≤ w → w < 1 → 2*(n:ℝ)*(1-w) ≤ r^2 → Ux x z w ≤ c) :
    lowC p M r ≤ c := by
  have hn0 := np hn
  let a := 1-r^2/(2*n)
  let b := 1-r^2/(4*n)
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith [rn hn]))
  have hb : b < 1 := sub_lt_self _ (by positivity)
  have he : b-a = r^2/(4*n) := by unfold b a; field_simp; ring
  have hab : a ≤ b := sub_nonneg.mp (by rw [he]; positivity)
  have he' : 2*(n:ℝ)*(1-a) = r^2 := by unfold a; field_simp; ring
  have ha' : -1 < a := by linarith
  have h := (log_band hp hn hx hM hu z ha' hb hab (by nlinarith)).trans
    (strip_high x z ha' hb hab (c := c) fun w hw =>
      hc w (ha.trans hw.1) (hw.2.trans_lt hb) (by nlinarith [hw.1]))
  rw [he] at h
  unfold lowC
  field_simp at h ⊢
  linarith

lemma distant (hp : 0 < p) (hn : 1 ≤ n) (hx : Min p x) {M : ℝ} (hM : 1 ≤ M)
    (hu : ∀ y, F x y ≤ M) (z : Y) (hd : ∀ i, 1 ≤ scaled n z (x i)) :
    lowC p M 1 ≤ Real.log (F x z) := by
  refine use_band hp hn hx hM hu z zero_lt_one le_rfl ?_
  intro w hw hw' h
  have hd' i : dot z (x i) ≤ w := by
    have hs : 1 ≤ scaled n z (x i)^2 := by nlinarith [hd i]
    rw [scaled_sq] at hs
    nlinarith [np hn]
  rw [outer_eq (by linarith) hw' hd']
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (np hn).le
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos (by linarith) (by linarith))))

def coverC (p M : ℝ) := 2 + 64*|Real.log M - lowC p M 1|

lemma covering (hp : 0 < p) (hn : 1 ≤ n) (hx : Min p x) {M : ℝ} (hM : 1 ≤ M)
    (hu : ∀ y, F x y ≤ M) (z : Y) (i : Fin n)
    (hi : ∀ j, scaled n z (x i) ≤ scaled n z (x j)) :
    scaled n z (x i) ≤ coverC p M := by
  let d := scaled n z (x i)
  unfold coverC
  change d ≤ _
  by_cases hd : d ≤ 2
  · exact hd.trans (le_add_of_nonneg_right (by positivity))
  have hd0 : 2 < d := lt_of_not_ge hd
  have hn0 := np hn
  have hd2 : d^2 ≤ 4*(n:ℝ) := by
    unfold d
    rw [scaled_sq]
    nlinarith [(dot_range z (x i)).1]
  let a := 1-d^2/(8*n)
  let b := 1-d^2/(16*n)
  have ha : -1 < a := by
    have : d^2/(8*n) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    unfold a
    linarith
  have dp : 0 < d := by linarith
  have hb : b < 1 := sub_lt_self _ (by positivity)
  have hab : a < b := by
    have : 0 < d := by linarith
    unfold a b
    field_simp
    nlinarith
  have he : 2*(n:ℝ)*(1-a) = d^2/4 := by unfold a; field_simp; ring
  have he' : 2*(n:ℝ)*(1-b) = d^2/8 := by unfold b; field_simp; ring
  have hfar y (hy : y ∈ strip z a b) (j : Fin n) : 1 ≤ scaled n y (x j) := by
    have h1 : scaled n z y ^ 2 ≤ d^2/4 := by
      rw [scaled_sq]
      nlinarith [show a ≤ dot z y from hy.1]
    have h2 : scaled n z y ≤ d/2 := by nlinarith
    linarith [st n z y (x j),show d ≤ scaled n z (x j) from hi j]
  have hl : (b-a)/2*lowC p M 1 ≤ ∫ y in strip z a b, Real.log (F x y) ∂μ := by
    rw [← band_measure z ha.le hb.le hab.le, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) (log_F_int x).integrableOn
      (strip_m z a b) fun y hy => distant hp hn hx hM hu y (hfar y hy)
  have hh : (b-a)/2*lowC p M 1 ≤ (b-a)/2*(Real.log M - d^2/64) := by
    refine hl.trans (strip_high x z ha hb hab.le ?_)
    intro w hw
    have h1 : -1 < w := ha.trans_le hw.1
    have h2 : w < 1 := hw.2.trans_lt hb
    have h3 j : dot z (x j) ≤ w := by
      have h4 : d^2 ≤ scaled n z (x j)^2 := by
        exact pow_le_pow_left₀ (by linarith) (hi j) _
      rw [scaled_sq n z (x j)] at h4
      nlinarith [hw.1,sq_nonneg d]
    rw [outer_eq h1 h2 h3]
    have hf := fpos (x := x) (z := z) (fun j e => by
      have ht := h3 j; rw [← e,dot_self] at ht; linarith)
    have h4 := Real.log_le_log hf (hu z)
    have h5 := Real.log_le_sub_one_of_pos (show 0 < (1+w)/2 by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h5 hn0.le,hw.2]
  have h := le_of_mul_le_mul_left hh (show 0 < (b-a)/2 by linarith)
  nlinarith [le_abs_self (Real.log M - lowC p M 1)]

end GM
end
