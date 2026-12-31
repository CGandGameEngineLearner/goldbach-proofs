import Conjectures.Bsd.ClosureHwCelllongZero.Proof.S3

noncomputable section
open Real Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open Conjectures.Bsd.SeedTests.Window
namespace FlipHarm.Walsh

variable {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {n : ℕ}

lemma family_dirichlet (hn : 0 < n) (hf : ∀ i ∈ s, Test (f i))
    (hl : ∀ u v, ∑ i ∈ s, (f i u - f i v)^2 ≤ (u-v)^2) (x y : Cube n) :
    ∑ i ∈ s, (kernel (f i) (f i) 1 - kernel (f i) (f i) (rho x y)) ≤ 2*(1-rho x y) := by
  let A (i : ι) (w : Space n) :=
    f i (eval x w)*f i (eval x w) + f i (eval y w)*f i (eval y w)
      - 2 * (f i (eval x w)*f i (eval y w))
  have integr (i) (hi : i ∈ s) : Integrable (A i) (gaussian n) :=
    ((int_eval (hf i hi) (hf i hi) x x).add
      (int_eval (hf i hi) (hf i hi) y y)).sub
      ((int_eval (hf i hi) (hf i hi) x y).const_mul _)
  have val (i) (hi : i ∈ s) : (∫ w, A i w ∂gaussian n) =
      2*(kernel (f i) (f i) 1 - kernel (f i) (f i) (rho x y)) := by
    have hx := int_eval (hf i hi) (hf i hi) x x
    have hy := int_eval (hf i hi) (hf i hi) y y
    have hz := int_eval (hf i hi) (hf i hi) x y
    unfold A
    rw [integral_sub (hx.fun_add hy) (hz.const_mul _),integral_add hx hy,integral_const_mul,
      ← diagonal hn (hf i hi) x,← diagonal hn (hf i hi) y,← kernel_joint hn (hf i hi) (hf i hi) x y]
    ring
  obtain ⟨hh,hint⟩ := all_second (point x - point y)
  have h : (∫ w, ∑ i ∈ s, A i w ∂gaussian n) ≤
      ∫ w, ⟪w,point x - point y⟫ ^ 2 ∂gaussian n := by
    apply integral_mono (integrable_finsetSum s integr) hint
    intro w
    dsimp only
    rw [inner_sub_right]
    refine le_trans (le_of_eq ?_) (hl (eval x w) (eval y w))
    exact sum_congr rfl fun i _ => by unfold A; ring
  rw [integral_finsetSum s integr,sum_congr rfl val,← mul_sum,hh,
    norm_sub_sq_real,point_norm hn,point_norm hn,point_inner] at h
  linarith only [h]

theorem family_cost (hn : 0 < n) (hf : ∀ i ∈ s, Test (f i))
    (hl : ∀ u v, ∑ i ∈ s, (f i u - f i v)^2 ≤ (u-v)^2) :
    ∑ A : Finset (Fin n), (A.card:ℝ)*(∑ i ∈ s, spec (f i) (f i) A) ≤ 2 := by
  let K := fun t => ∑ i ∈ s, kernel (f i) (f i) t
  let g := fun A : Finset (Fin n) => ∑ i ∈ s, spec (f i) (f i) A
  let d := fun A : Finset (Fin n) => A.card
  have evalPoly (t : ℝ) : poly d g t = ∑ i ∈ s, approx n (f i) (f i) t := by
    unfold g d approx poly
    simp_rw [mul_sum]
    rw [sum_comm]
  have eg : poly d g 1 = K 1 := by
    rw [evalPoly]
    exact sum_congr rfl fun i hi => approx_one hn (hf i hi) (hf i hi)
  apply left_cost d g
  intro t ht ht'
  have et : poly d g t = ∑ x : Cube n, ∑ y : Cube n, law t x y * K (rho x y) := by
    rw [evalPoly]
    calc
      _ = ∑ i ∈ s, ∑ x : Cube n, ∑ y : Cube n,
            law t x y * kernel (f i) (f i) (rho x y) :=
        sum_congr rfl fun i hi => approx_eq hn (hf i hi) (hf i hi) t
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => (mul_sum _ _ _).symm
  rw [eg,et]
  have hh : (∑ x : Cube n, ∑ y : Cube n, (law t x y * K 1 - law t x y * K (rho x y))) ≤
      ∑ x : Cube n, ∑ y : Cube n, 2*(law t x y - law t x y * rho x y) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have hz := law_nonneg (show |t| ≤ 1 by rw [abs_of_pos ht];exact ht'.le) x y
    have hw := mul_le_mul_of_nonneg_left (family_dirichlet s f hn hf hl x y) hz
    rw [sum_sub_distrib] at hw
    unfold K
    linarith only [hw]
  simp only [← mul_sum,sum_sub_distrib,← sum_mul,law_sum,one_mul,law_mean hn] at hh
  exact hh

namespace ClipSteps
variable (M : ℕ) (R : ℕ → ℝ) (c : ℕ → ℂ)

def path (x : ℝ) :=
  ∑ j ∈ range M, c j * ((clip (R (j+1)) x - clip (R j) x : ℝ) : ℂ)

lemma path_shift (u v : ℝ) :
    path M R c u - path M R c v = ∑ j ∈ range M, c j *
      (((clip (R (j+1)) u - clip (R j) u) - (clip (R (j+1)) v - clip (R j) v) : ℝ) : ℂ) := by
  unfold path
  simp_rw [Complex.ofReal_sub,mul_sub,sum_sub_distrib]

lemma path_le {B : ℝ} (hB : 0 ≤ B) (hr : Monotone R) (h₀ : 0 ≤ R 0)
    (hc : ∀ j < M, ‖c j‖ ≤ B) {u v : ℝ} (h : v ≤ u) :
    ‖path M R c u - path M R c v‖ ≤ B*(u-v) := by
  let d (j : ℕ) := clip (R j) u - clip (R j) v
  have step (j : ℕ) :
      (clip (R (j+1)) u - clip (R j) u) - (clip (R (j+1)) v - clip (R j) v) =
      d (j+1) - d j := by unfold d; ring
  rw [path_shift]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b:=∑ j ∈ range M, B*(d (j+1)-d j))
  · refine sum_le_sum fun j hj => ?_
    have e := Fine.clip_up (hr (Nat.le_succ j)) h
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr e),step]
    exact mul_le_mul_of_nonneg_right (hc j (mem_range.mp hj)) (by rw [← step];exact sub_nonneg.mpr e)
  · rw [← mul_sum,sum_range_sub]
    apply mul_le_mul_of_nonneg_left _ hB
    have e := Fine.radius_up h₀ h
    have m := clip_sub_le (R M) u v
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at m
    unfold d
    linarith only [e,(abs_le.mp m).2]

lemma path_lip {B : ℝ} (hB : 0 ≤ B) (hr : Monotone R) (h₀ : 0 ≤ R 0)
    (hc : ∀ j < M, ‖c j‖ ≤ B) (u v : ℝ) :
    ‖path M R c u - path M R c v‖ ≤ B*|u-v| := by
  rcases le_total v u with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact path_le M R c hB hr h₀ hc h
  · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact path_le M R c hB hr h₀ hc h

def coord (b : Bool) (z : ℂ) := if b then z.re else z.im

lemma path_test (B : ℝ) (b : Bool) :
    Test (fun x => coord b (path M R c x)/B) := by
  have h : Continuous (path M R c) := by
    unfold path clip
    fun_prop
  constructor
  · cases b <;> simp only [coord,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  · refine ⟨(∑ j ∈ range M, ‖c j‖ * (|R (j+1)| + |R j|)) / |B|,?_⟩
    intro x
    rw [abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    have u : |coord b (path M R c x)| ≤ ‖path M R c x‖ := by
      cases b
      · exact Complex.abs_im_le_norm _
      · exact Complex.abs_re_le_norm _
    refine u.trans ((norm_sum_le _ _).trans ?_)
    refine sum_le_sum fun j _ => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (clip_le_left ..) (clip_le_left ..))) (norm_nonneg _)

lemma path_cost {B : ℝ} (hB : 0 < B) (hr : Monotone R) (h₀ : 0 ≤ R 0)
    (hc : ∀ j < M, ‖c j‖ ≤ B) (hn : 0 < n) :
    ∑ A : Finset (Fin n), (A.card:ℝ) *
      (∑ b : Bool, spec (fun x => coord b (path M R c x)/B)
        (fun x => coord b (path M R c x)/B) A) ≤ 2 := by
  apply family_cost univ (fun b x => coord b (path M R c x)/B) hn
    (fun b _ => path_test M R c B b)
  intro u v
  have e := pow_le_pow_left₀ (norm_nonneg _) (path_lip M R c hB.le hr h₀ hc u v) 2
  rw [mul_pow,sq_abs,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im] at e
  simp only [Fintype.sum_bool,coord,if_true,Bool.false_eq_true,if_false]
  field_simp
  linarith only [e]

def response (A : Finset (Fin n)) (w : Space n) :=
  ∑ j ∈ range M, c j * ((factor (clip (R (j+1))) A w - factor (clip (R j)) A w : ℝ) : ℂ)

lemma response_eq (A : Finset (Fin n)) (w : Space n) :
    response M R c A w = ∑ x : Cube n, (chi A x:ℂ) * path M R c (eval x w) := by
  unfold response path factor
  simp_rw [← sum_sub_distrib,Complex.ofReal_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun j _ => ?_
  push_cast
  ring

lemma coord_eq (A : Finset (Fin n)) (w : Space n) (b : Bool) (B : ℝ) :
    factor (fun x => coord b (path M R c x)/B) A w = coord b (response M R c A w) / B := by
  rw [response_eq]
  cases b <;> simp [factor,coord,Complex.re_sum,Complex.im_sum,mul_div_assoc,sum_div]

lemma response_mean (A : Finset (Fin n)) {B : ℝ} (hB : 0 < B) :
    (∫ w, ‖response M R c A w‖^2 ∂gaussian n) / (Fintype.card (Cube n):ℝ)^2 =
      B^2 * (∑ b : Bool, spec (fun x => coord b (path M R c x)/B)
        (fun x => coord b (path M R c x)/B) A) := by
  let f := fun (b : Bool) x => coord b (path M R c x)/B
  have pointwise (w : Space n) :
      ‖response M R c A w‖^2 = B^2 * (∑ b : Bool, factor (f b) A w * factor (f b) A w) := by
    unfold f
    simp_rw [coord_eq]
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Fintype.sum_bool,coord,Bool.false_eq_true,↓reduceIte]
    field_simp
    <;> ring
  simp_rw [pointwise]
  rw [integral_const_mul,integral_finsetSum _ (fun b _ =>
    factor_int (path_test M R c B b) (path_test M R c B b) A)]
  unfold spec
  rw [mul_div_assoc,sum_div]

theorem response_cost {B : ℝ} (hB : 0 < B) (hr : Monotone R) (h₀ : 0 ≤ R 0)
    (hc : ∀ j < M, ‖c j‖ ≤ B) (hn : 0 < n) :
    (∑ A : Finset (Fin n), (A.card:ℝ) *
      ((∫ w, ‖response M R c A w‖^2 ∂gaussian n) / (Fintype.card (Cube n):ℝ)^2)) ≤
      B^2 * 2 := by
  apply le_trans (b:=B^2 * _ ) _ (mul_le_mul_of_nonneg_left
    (path_cost M R c hB hr h₀ hc hn) (sq_nonneg B))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun A _ => by rw [response_mean M R c A hB];ring)

end ClipSteps
end FlipHarm.Walsh
end
