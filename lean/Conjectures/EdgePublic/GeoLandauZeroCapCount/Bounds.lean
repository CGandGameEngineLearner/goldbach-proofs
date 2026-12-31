import Conjectures.EdgePublic.GeoLandauZeroCapCount.Spinor

noncomputable section
namespace LC
open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate Real

namespace Localization

variable {n : ℕ} {p : Y → ℂ} {K : Y → Y → ℂ}

def scaled (n : ℕ) (x y : Y) := Real.sqrt n * dist x y
def weight (n : ℕ) (x y : Y) := Real.exp (-scaled n x y / 4096)
def gauss (n : ℕ) (x y : Y) := ((n : ℝ) + 1) * Real.exp (-scaled n x y ^ 2 / 16)

lemma scaled_nn (n : ℕ) (x y : Y) : 0 ≤ scaled n x y := by
  unfold scaled
  positivity

lemma scaled_sq (n : ℕ) (x y : Y) : scaled n x y ^ 2 = 2 * (n : ℝ) * (1 - dot x y) := by
  rw [scaled, mul_pow, Real.sq_sqrt (by positivity), dot_dist]
  ring

lemma weight_pos (n : ℕ) (x y : Y) : 0 < weight n x y := Real.exp_pos _

lemma gauss_pos (n : ℕ) (x y : Y) : 0 < gauss n x y := by
  unfold gauss
  positivity

lemma weight_cont (n : ℕ) (x : Y) : Continuous (weight n x) := by
  unfold weight scaled
  fun_prop

lemma gauss_cont (n : ℕ) (x : Y) : Continuous (gauss n x) := by
  unfold gauss scaled
  fun_prop

lemma finite_double {f : Y × Y → ℝ} (h : Continuous f) : Integrable f (μ.prod μ) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma gauss_mass (hn : 1 ≤ n) (x : Y) : (∫ y, gauss n x y ∂μ) ≤ 8 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let f := fun z : ℝ => ((n : ℝ) + 1) * Real.exp (-(2 * (n:ℝ) * (1-z)) / 16)
  have hf : Continuous f := by unfold f; fun_prop
  have eq : gauss n x = fun y => f (dot x y) := by
    funext y
    rw [gauss, scaled_sq]
  rw [eq, radial x hf.continuousOn]
  let F := fun z : ℝ =>
    (8 * ((n : ℝ)+1) / n) * Real.exp (-(2 * (n:ℝ) * (1-z)) / 16)
  have hF (z : ℝ) (_ : z ∈ uIcc (-1:ℝ) 1) : HasDerivAt F (f z) z := by
    have d := (((((hasDerivAt_id' z).const_sub 1).const_mul (2 * (n:ℝ))).neg.div_const
      16).exp.const_mul (8 * ((n : ℝ)+1) / n))
    unfold F f
    convert d using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf.intervalIntegrable _ _)]
  have h0 : 0 ≤ F (-1) := by unfold F; positivity
  have h1 : F 1 ≤ 16 := by
    simp only [F, sub_self, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [div_le_iff₀ hn0]
    linarith
  linarith

lemma weight_mass (hn : 1 ≤ n) (x : Y) :
    (∫ y, weight n x y ∂μ) ≤ 4096^2 / (n:ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.succ_le_iff.mp hn
  let u := fun z : ℝ => Real.sqrt (2 * (n:ℝ) * (1 - z))
  let f := fun z : ℝ => Real.exp (-u z / 4096)
  have hf : Continuous f := by unfold f u; fun_prop
  have eq : weight n x = fun y => f (dot x y) := by
    funext y
    unfold f u
    rw [← scaled_sq, Real.sqrt_sq (scaled_nn _ _ _)]
    rfl
  rw [eq, radial x hf.continuousOn]
  let F := fun z : ℝ => (4096 / (n : ℝ)) * ((u z + 4096) * f z)
  have hF : Continuous F := by unfold F f u; fun_prop
  have hd (z : ℝ) (hz : z ∈ Ioo (-1:ℝ) 1) : HasDerivAt F (f z) z := by
    have hz0 : 0 < 2 * (n:ℝ) * (1-z) :=
      mul_pos (by positivity) (sub_pos.mpr hz.2)
    have hu0 : 0 < u z := Real.sqrt_pos.mpr hz0
    have du : HasDerivAt u (2 * (n:ℝ) * (-1) / (2 * u z)) z :=
      (((hasDerivAt_id' z).const_sub 1).const_mul (2 * (n:ℝ))).sqrt hz0.ne'
    have d := ((du.add_const 4096).mul (du.neg.div_const 4096).exp).const_mul
      (4096 / (n : ℝ))
    unfold F f
    convert d using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    hF.continuousOn hd (hf.intervalIntegrable _ _)]
  have h0 : 0 ≤ F (-1) := by unfold F f u; positivity
  have h1 : F 1 = 4096^2 / (n:ℝ) := by
    simp only [F, f, u, sub_self, mul_zero, Real.sqrt_zero, zero_add, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    ring
  linarith [show 0 ≤ 4096^2 / (n:ℝ) by positivity]

lemma kernel_mass (h : State n p K) (x : Y) :
    (∫ y, ‖K x y‖^2 ∂μ) = (n : ℝ) + 1 := by
  let f := fun z : ℝ => ((n:ℝ)+1)^2 * ((1+z)/2)^n
  have hf : Continuous f := by unfold f; fun_prop
  simp_rw [h.nk]
  change (∫ y, f (dot x y) ∂μ) = _
  rw [radial x hf.continuousOn]
  let F := fun z : ℝ => 2 * ((n:ℝ)+1) * ((1+z)/2)^(n+1)
  have hd (z : ℝ) (_ : z ∈ uIcc (-1:ℝ) 1) : HasDerivAt F (f z) z := by
    have d := ((((hasDerivAt_id' z).const_add 1).div_const 2).pow (n+1)).const_mul
      (2 * ((n:ℝ)+1))
    unfold F f
    convert d using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable _ _)]
  norm_num [F]

lemma decay (h : State n p K) (x y : Y) :
    ‖K x y‖ ≤ ((n:ℝ)+1) * Real.exp (-scaled n x y ^ 2 / 8) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h.nk, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hp : 0 ≤ (1 + dot x y)/2 := by linarith [(dot_range x y).1]
  have hb : (1 + dot x y)/2 ≤ Real.exp (-(1 - dot x y)/2) := by
    linarith [Real.add_one_le_exp (-(1 - dot x y)/2)]
  refine (pow_le_pow_left₀ hp hb n).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, scaled_sq]
  congr 1
  push_cast
  ring

lemma norm_le (h : State n p K) (x y : Y) : ‖K x y‖ ≤ (n:ℝ)+1 := by
  refine (decay h x y).trans ?_
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff]
  linarith [sq_nonneg (scaled n x y)]

lemma decay_weight (h : State n p K) (x y : Y) :
    ‖K x y‖ ≤ 4 * ((n:ℝ)+1) * weight n x y := by
  refine (decay h x y).trans ?_
  have he : Real.exp (-scaled n x y ^ 2 / 8) ≤ Real.exp 1 * weight n x y := by
    rw [weight, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [sq_nonneg (scaled n x y - 1), scaled_nn n x y]
  rw [mul_comm 4 ((n:ℝ)+1), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three])
      (weight_pos _ _ _).le)) (by positivity)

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

lemma absorb {t : ℝ} (_ht : 0 ≤ t) :
    t / 4096 * Real.exp (t / 4096) * Real.exp (-t^2 / 8) ≤
      (1/64) * Real.exp (-t^2 / 16) := by
  have hl : t / 4096 ≤ (1/256) * Real.exp (t / 16) := by
    linarith [Real.add_one_le_exp (t/16)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
    (Real.exp_pos (t / 4096)).le) (Real.exp_pos (-t^2 / 8)).le).trans ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have he : Real.exp (t/16 + (t/4096 + -t^2/8)) ≤ Real.exp 1 * Real.exp (-t^2/16) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [sq_nonneg (t-1)]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1/256)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three]) (Real.exp_pos _).le

lemma comm_bound (h : State n p K) (z x y : Y) :
    |weight n z x - weight n z y| * ‖K x y‖ ≤
      1/64 * gauss n x y * weight n z x := by
  have hδ : |-scaled n z x / 4096 - -scaled n z y / 4096| ≤ scaled n x y / 4096 := by
    have hxy := mul_le_mul_of_nonneg_left (dist_triangle z x y) (Real.sqrt_nonneg (n:ℝ))
    have hyx := mul_le_mul_of_nonneg_left (dist_triangle z y x) (Real.sqrt_nonneg (n:ℝ))
    rw [dist_comm y x] at hyx
    unfold scaled
    rw [abs_le]
    constructor <;> linarith
  have he : |weight n z x - weight n z y| ≤
      scaled n x y / 4096 * Real.exp (scaled n x y / 4096) * weight n z x :=
    exp_difference hδ
  refine (mul_le_mul he (decay h x y) (norm_nonneg _) ((abs_nonneg _).trans he)).trans ?_
  calc
    _ = (scaled n x y / 4096 * Real.exp (scaled n x y / 4096) *
          Real.exp (-scaled n x y ^ 2 / 8)) * (((n:ℝ)+1) * weight n z x) := by ring
    _ ≤ (1/64 * Real.exp (-scaled n x y ^ 2 / 16)) * (((n:ℝ)+1) * weight n z x) :=
      mul_le_mul_of_nonneg_right (absorb (scaled_nn _ _ _))
        (mul_nonneg (by positivity) (weight_pos _ _ _).le)
    _ = _ := by unfold gauss; ring

def density (n : ℕ) (p : Y → ℂ) (z x : Y) := weight n z x * ‖p x‖ ^ 4

def pairing (p : Y → ℂ) (K : Y → Y → ℂ) (r : Y × Y) :=
  K r.1 r.2 * p r.2 * conj (p r.1) * (‖p r.1‖ : ℂ)^2

lemma pairing_norm (x y : Y) :
    ‖pairing p K (x,y)‖ = ‖K x y‖ * ‖p y‖ * ‖p x‖ ^ 3 := by
  simp only [pairing, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  ring

lemma pointwise (h : State n p K) (z x y : Y) :
    ‖(weight n z x : ℂ) * pairing p K (x,y) - (weight n z y : ℂ) * pairing p K (x,y)‖ ≤
      1/64 * (gauss n x y * density n p z x + gauss n y x * density n p z y) := by
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    pairing_norm, ← mul_assoc, ← mul_assoc]
  have gx := gauss_pos n x y
  have gy := gauss_pos n y x
  have wx := weight_pos n z x
  have wy := weight_pos n z y
  unfold density
  rcases le_total ‖p y‖ ‖p x‖ with hle | hle
  · calc
      _ ≤ 1/64 * gauss n x y * weight n z x * ‖p x‖ * ‖p x‖^3 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (comm_bound h z x y) hle (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        linarith [show 0 ≤ gauss n y x * (weight n z y * ‖p y‖ ^ 4) by positivity]
  · have hb := comm_bound h z y x
    rw [abs_sub_comm, h.sym x y, Complex.norm_conj] at hb
    calc
      _ ≤ 1/64 * gauss n y x * weight n z y * ‖p y‖ * ‖p y‖^3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
          (pow_le_pow_left₀ (norm_nonneg _) hle 3) (by positivity) (by positivity)
      _ ≤ _ := by
        linarith [show 0 ≤ gauss n x y * (weight n z x * ‖p x‖ ^ 4) by positivity]

lemma pairing_integrable (h : State n p K) {W : Y × Y → ℝ} (hW : Continuous W) :
    Integrable (fun r => (W r : ℂ) * pairing p K r) (μ.prod μ) := by
  have mp₁ : Measurable fun r : Y × Y => p r.1 := h.bp.1.comp measurable_fst
  have mp₂ : Measurable fun r : Y × Y => p r.2 := h.bp.1.comp measurable_snd
  have mQ : Measurable (pairing p K) :=
    ((h.mkK.mul mp₂).mul (Complex.continuous_conj.measurable.comp mp₁)).mul
      ((Complex.continuous_ofReal.measurable.comp mp₁.norm).pow_const (2:ℕ))
  have hQ : Continuous (fun r : Y × Y => |W r| *
      (((n:ℝ)+1) * ‖p r.2‖ * ‖p r.1‖^3)) :=
    hW.abs.mul ((continuous_const.mul (h.cp.comp continuous_snd)).mul
      ((h.cp.comp continuous_fst).pow 3))
  refine Integrable.mono' (finite_double hQ)
    (((Complex.continuous_ofReal.measurable.comp hW.measurable).mul mQ).aestronglyMeasurable)
    (Eventually.of_forall ?_)
  rintro ⟨x,y⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, pairing_norm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_le h x y) (norm_nonneg _)) (by positivity))
    (abs_nonneg _)

lemma pairing_row (h : State n p K) (x : Y) :
    (∫ y, pairing p K (x,y) ∂μ) = (‖p x‖ : ℂ)^4 := by
  simp only [pairing]
  rw [integral_mul_const, integral_mul_const, h.rep, Complex.mul_conj']
  ring

lemma pairing_col (h : State n p K) (y : Y) :
    (∫ x, pairing p K (x,y) ∂μ) = (‖p y‖ : ℂ)^2 := by
  have eq (x : Y) : pairing p K (x,y) =
      conj (K y x * p x * (‖p x‖ : ℂ)^2) * p y := by
    simp only [pairing, h.sym y x, map_mul, map_pow, Complex.conj_ofReal]
    ring
  simp_rw [eq]
  rw [integral_mul_const, integral_conj, h.first, Complex.conj_mul']

lemma density_cont (h : State n p K) (z : Y) : Continuous (density n p z) :=
  (weight_cont n z).mul (h.cp.pow 4)

lemma density_nn (n : ℕ) (p : Y → ℂ) (z x : Y) : 0 ≤ density n p z x :=
  mul_nonneg (weight_pos _ _ _).le (by positivity)

lemma schur_cont (h : State n p K) (z : Y) :
    Continuous fun r : Y × Y => gauss n r.1 r.2 * density n p z r.1 := by
  have hg : Continuous (fun r : Y × Y => gauss n r.1 r.2) := by
    unfold gauss scaled
    fun_prop
  have hd : Continuous (fun r : Y × Y => density n p z r.1) :=
    (density_cont h z).comp continuous_fst
  exact hg.mul hd

lemma schur_swap (h : State n p K) (z : Y) :
    Continuous fun r : Y × Y => gauss n r.2 r.1 * density n p z r.2 := by
  have hs : Continuous (Prod.swap : Y × Y → Y × Y) := continuous_swap
  have he := (schur_cont h z).comp hs
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using he

lemma schur (hn : 1 ≤ n) (h : State n p K) (z : Y) :
    (∫ x, ∫ y, gauss n x y * density n p z x ∂μ ∂μ) ≤
      8 * ∫ x, density n p z x ∂μ := by
  have hc := schur_cont h z
  rw [← integral_const_mul]
  refine integral_mono (finite_double hc |>.integral_prod_left)
    ((ci (density_cont h z)).const_mul _) ?_
  intro x
  change (∫ y, gauss n x y * density n p z x ∂μ) ≤ 8 * density n p z x
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (gauss_mass hn x) (density_nn _ _ _ _)

lemma schur_pair (hn : 1 ≤ n) (h : State n p K) (z : Y) :
    (∫ r : Y × Y, 1/64 * (gauss n r.1 r.2 * density n p z r.1 +
      gauss n r.2 r.1 * density n p z r.2) ∂μ.prod μ) ≤
      (∫ x, density n p z x ∂μ) / 4 := by
  have hc := schur_cont h z
  have hd := schur_swap h z
  rw [integral_const_mul, integral_add (finite_double hc) (finite_double hd),
    integral_prod _ (finite_double hc), integral_prod_symm _ (finite_double hd)]
  linarith only [schur hn h z]

/-- Evaluate the same double integral in the two orders. The row integral uses
reproduction and the column integral uses the first variation. -/
lemma difference (hn : 1 ≤ n) (h : State n p K) (z : Y) :
    (∫ x, density n p z x ∂μ) - (∫ x, weight n z x * ‖p x‖ ^ 2 ∂μ) ≤
      (∫ x, density n p z x ∂μ) / 4 := by
  let A := fun r : Y × Y => (weight n z r.1 : ℂ) * pairing p K r
  let B := fun r : Y × Y => (weight n z r.2 : ℂ) * pairing p K r
  have hA : Integrable A (μ.prod μ) :=
    pairing_integrable h ((weight_cont n z).comp continuous_fst)
  have hB : Integrable B (μ.prod μ) :=
    pairing_integrable h ((weight_cont n z).comp continuous_snd)
  have ha : (∫ r, A r ∂μ.prod μ) = Complex.ofReal (∫ x, density n p z x ∂μ) := by
    rw [integral_prod _ hA, ← integral_complex_ofReal]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [A, integral_const_mul, pairing_row h, density, Complex.ofReal_mul,
      Complex.ofReal_pow]
  have hb : (∫ r, B r ∂μ.prod μ) = Complex.ofReal (∫ x, weight n z x * ‖p x‖ ^ 2 ∂μ) := by
    rw [integral_prod_symm _ hB, ← integral_complex_ofReal]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    simp only [B, integral_const_mul, pairing_col h, Complex.ofReal_mul, Complex.ofReal_pow]
  have hc := schur_cont h z
  have hd := schur_swap h z
  have hbound : ‖∫ r, A r - B r ∂μ.prod μ‖ ≤ (∫ x, density n p z x ∂μ) / 4 := by
    refine le_trans ?_ (schur_pair hn h z)
    have hfin := finite_double ((continuous_const (y := (1:ℝ)/64)).mul (hc.add hd))
    exact norm_integral_le_of_norm_le hfin
      (Eventually.of_forall fun r => pointwise h z r.1 r.2)
  rw [integral_sub hA hB, ha, hb, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hbound
  exact (le_abs_self _).trans hbound

lemma local_fourth (hn : 1 ≤ n) (h : State n p K) (z : Y) :
    (∫ x, density n p z x ∂μ) ≤ 2 * ∫ x, weight n z x ∂μ := by
  have hi := ci (density_cont h z)
  have hw := ci (weight_cont n z)
  have hquad : Integrable (fun x => weight n z x * ‖p x‖ ^ 2) μ :=
    ci ((weight_cont n z).mul (h.cp.pow 2))
  have hle : (∫ x, weight n z x * ‖p x‖ ^ 2 ∂μ) ≤
      ∫ x, 1/4 * density n p z x + weight n z x ∂μ := by
    refine integral_mono hquad ((hi.const_mul _).add hw) ?_
    intro x
    change weight n z x * ‖p x‖ ^ 2 ≤ 1/4 * density n p z x + weight n z x
    unfold density
    linarith [mul_nonneg (weight_pos n z x).le (sq_nonneg (‖p x‖^2 - 2))]
  rw [integral_add (hi.const_mul _) hw, integral_const_mul] at hle
  linarith [difference hn h z]

lemma upper (hn : 1 ≤ n) (h : State n p K) (z : Y) :
    ‖p z‖ ≤ 32 * 4096^2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hw := ci (weight_cont n z)
  have hd := ci (density_cont h z)
  have hle : ‖p z‖ ≤ ∫ x, 4 * ((n:ℝ)+1) * (weight n z x + density n p z x) ∂μ := by
    rw [← h.rep z]
    refine norm_integral_le_of_norm_le ((hw.add hd).const_mul _) (Eventually.of_forall ?_)
    intro x
    change ‖K z x * p x‖ ≤ 4 * ((n:ℝ)+1) * (weight n z x + density n p z x)
    have hp : ‖p x‖ ≤ 1 + ‖p x‖^4 := by
      rcases le_total ‖p x‖ 1 with hle | hge
      · exact hle.trans (le_add_of_nonneg_right (by positivity))
      · linarith [le_self_pow₀ hge (by decide : (4:ℕ) ≠ 0)]
    rw [norm_mul]
    refine (mul_le_mul (decay_weight h z x) hp (norm_nonneg _)
      (mul_nonneg (by positivity) (weight_pos _ _ _).le)).trans_eq ?_
    unfold density
    ring
  rw [integral_const_mul, integral_add hw hd] at hle
  refine hle.trans ?_
  have hs : (∫ x, weight n z x ∂μ) + (∫ x, density n p z x ∂μ) ≤ 3 * (4096^2 / (n:ℝ)) := by
    linarith [weight_mass hn z, local_fourth hn h z]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 4 * ((n:ℝ)+1))).trans ?_
  field_simp
  linarith

lemma far_gauss {M t : ℝ} (hM : 1 ≤ M) (ht : 1024 * M^2 ≤ t) :
    Real.exp (-t^2/8)^2 * M^2 ≤ (1/64) * Real.exp (-t^2/16) := by
  have he : M^2 ≤ (1/64) * Real.exp (3 * t^2 / 16) := by
    have ht1 : 1 ≤ t := by nlinarith
    nlinarith [Real.add_one_le_exp (3 * t^2 / 16)]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  push_cast
  ring

lemma far (h : State n p K) {M : ℝ} (hM : 1 ≤ M) (hp : ∀ y, ‖p y‖ ≤ M)
    (x y : Y) (hxy : 1024 * M^2 ≤ scaled n x y) :
    ‖K x y‖^2 * ‖p y‖^2 ≤ (((n:ℝ)+1)/64) * gauss n x y := by
  have hle := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (decay h x y) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (hp y) 2) (sq_nonneg _) (sq_nonneg _)
  refine hle.trans ?_
  rw [mul_pow, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (far_gauss hM hxy) (sq_nonneg _)).trans_eq ?_
  unfold gauss
  ring

/-- The second variation forces a point of definite size near every center. -/
lemma lower (hn : 1 ≤ n) (h : State n p K) {M : ℝ} (hM : 1 ≤ M) (hp : ∀ y, ‖p y‖ ≤ M)
    (x : Y) : ∃ y, scaled n x y ≤ 1024 * M^2 ∧ 1/2 ≤ ‖p y‖ := by
  by_contra! hall
  have hk : Continuous (fun y => ‖K x y‖^2) := by
    simp_rw [h.nk]
    exact continuous_const.mul (((continuous_const.add (dot_cont x)).div_const _).pow n)
  have hi := ci hk
  have hg := ci (gauss_cont n x)
  have hle : (∫ y, ‖K x y‖^2 * ‖p y‖^2 ∂μ) ≤
      ∫ y, 1/4 * ‖K x y‖^2 + (((n:ℝ)+1)/64) * gauss n x y ∂μ := by
    refine integral_mono (ci (hk.mul (h.cp.pow 2)))
      ((hi.const_mul _).add (hg.const_mul _)) ?_
    intro y
    change ‖K x y‖^2 * ‖p y‖^2 ≤ 1/4 * ‖K x y‖^2 + (((n:ℝ)+1)/64) * gauss n x y
    rcases le_total (scaled n x y) (1024 * M^2) with hxy | hyx
    · have hpy := pow_le_pow_left₀ (norm_nonneg _) (hall y hxy).le 2
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (gauss_pos _ _ _).le)
      linarith [mul_le_mul_of_nonneg_left hpy (sq_nonneg ‖K x y‖)]
    · exact le_add_of_nonneg_of_le (by positivity) (far h hM hp x y hyx)
  rw [integral_add (hi.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul,
    kernel_mass h x] at hle
  have hsecond := h.second x
  rw [kernel_mass h x] at hsecond
  linarith [mul_le_mul_of_nonneg_left (gauss_mass hn x)
    (by positivity : (0:ℝ) ≤ ((n:ℝ)+1)/64)]

end Localization

theorem bounds : ∃ M L : ℝ, 1 ≤ M ∧ 1 ≤ L ∧ ∀ (n : ℕ), 1 ≤ n →
    ∀ (p : Y → ℂ) (K : Y → Y → ℂ), State n p K →
      (∀ y, ‖p y‖ ≤ M) ∧ ∀ x : Y, ∃ y : Y, Real.sqrt n * dist x y ≤ L ∧ 1/2 ≤ ‖p y‖ := by
  let M := (32:ℝ) * 4096^2
  have hM : 1 ≤ M := by norm_num [M]
  refine ⟨M, 1024 * M^2, hM, by nlinarith, ?_⟩
  intro n hn p K h
  exact ⟨Localization.upper hn h, Localization.lower hn h hM (Localization.upper hn h)⟩

end LC
end
