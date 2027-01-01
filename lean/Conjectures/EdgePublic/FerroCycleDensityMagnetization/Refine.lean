import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Operators

noncomputable section
namespace FTOD.CD
open Finset
open scoped Classical
variable {I J Ω U : Type} [Fintype I] [Fintype J] [Fintype Ω] [Fintype U]

def countU (y : J → I → Bool) (j : J) :=
  (univ.filter fun i => y j i = true).card

lemma Q_count (s : ℂ) (x : I → Bool) :
    Q s x = (1+s)^(univ.filter fun i => x i = true).card := by
  rw [Q,← Finset.prod_filter,prod_const]

def Refines (w : Ω → ℝ) (y : Ω → J → I → Bool) (v : U → ℝ) (z : U → J → I → Bool) :=
  ∀ f : (J → I → Bool) → ℝ, (∀ x y, (∀ j, countU x j = countU y j) → f x = f y) →
    (∑ u, w u * f (y u)) = ∑ a, v a * f (z a)

variable {w : Ω → ℝ} {y : Ω → J → I → Bool} {v : U → ℝ} {z : U → J → I → Bool}

def fiber (w : Ω → ℝ) (y : Ω → J → I → Bool) (c : J → ℕ) : ℝ :=
  ∑ u, if countU (y u) = c then w u else 0

lemma fiber_pos (hw : ∀ u, 0 ≤ w u) {u : Ω} (hu : w u ≠ 0) :
    0 < fiber w y (countU (y u)) := by
  exact sum_pos' (fun a _ => ite_nonneg (hw a) le_rfl)
    ⟨u,mem_univ _,by rw [ite_eq_left rfl];exact (hw u).lt_of_ne (Ne.symm hu)⟩

lemma fiber_eq (hr : Refines w y v z) (c : J → ℕ) : fiber w y c = fiber v z c := by
  have h := hr (fun x => if countU x = c then 1 else 0)
    (fun x y e => by rw [show countU x = countU y from funext e])
  simpa only [fiber,mul_ite,mul_one,mul_zero] using h

def glue (w : Ω → ℝ) (y : Ω → J → I → Bool) (v : U → ℝ) (z : U → J → I → Bool)
    (a : Ω × U) :=
  if countU (z a.2) = countU (y a.1) then
    w a.1 * v a.2 / fiber w y (countU (y a.1)) else 0

omit [Fintype U] in
lemma glue_nneg (hw : ∀ u, 0 ≤ w u) (hv : ∀ a, 0 ≤ v a) (a : Ω × U) :
    0 ≤ glue w y v z a := by
  exact ite_nonneg (div_nonneg (mul_nonneg (hw _) (hv _))
    (sum_nonneg fun u _ => ite_nonneg (hw u) le_rfl)) le_rfl

lemma first_sum (hw : ∀ u, 0 ≤ w u) (hr : Refines w y v z) (u : Ω) :
    ∑ a, glue w y v z (u,a) = w u := by
  by_cases hu : w u = 0
  · simp [glue,hu]
  have hc := fiber_pos (y:=y) hw hu
  have he (a : U) : glue w y v z (u,a) =
      w u * (if countU (z a) = countU (y u) then v a else 0) / fiber w y (countU (y u)) := by
    simp only [glue,mul_ite,mul_zero,ite_div,zero_div]
  simp only [he,← Finset.sum_div,← Finset.mul_sum]
  change w u * fiber v z (countU (y u)) / _ = _
  rw [← fiber_eq hr,mul_div_cancel_right₀ _ hc.ne']

lemma second_sum (hv : ∀ a, 0 ≤ v a) (hr : Refines w y v z) (a : U) :
    ∑ u, glue w y v z (u,a) = v a := by
  have he (u : Ω) : glue w y v z (u,a) =
      (if countU (y u) = countU (z a) then w u else 0) * v a / fiber v z (countU (z a)) := by
    simp only [glue]
    by_cases h : countU (z a) = countU (y u)
    · rw [ite_eq_left h,ite_eq_left h.symm,← h,fiber_eq hr]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),zero_mul,zero_div]
  simp only [he,← Finset.sum_div,← sum_mul]
  change fiber w y (countU (z a)) * v a / _ = _
  rw [fiber_eq hr]
  by_cases h : v a = 0
  · simp [h]
  rw [mul_comm,mul_div_cancel_right₀ _ (fiber_pos (y:=z) hv h).ne']

lemma ident (hw : ∀ u, 0 ≤ w u) (hr : Refines w y v z) (f : Ω → ℝ) :
    (∑ a, glue w y v z a * f a.1) = ∑ u, w u * f u := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun u _ => by dsimp only; rw [← sum_mul,first_sum hw hr]

lemma marginal (hv : ∀ a, 0 ≤ v a) (hr : Refines w y v z) (f : U → ℝ) :
    (∑ a, glue w y v z a * f a.2) = ∑ u, v u * f u := by
  rw [Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun a _ => by dsimp only; rw [← sum_mul,second_sum hv hr]

lemma safe_glue (hw : ∀ u, 0 ≤ w u) (hr : Refines w y v z) {χ : Ω → J → ℝ}
    (hs : Safe w y χ) : Safe (glue w y v z) (fun a => z a.2) (fun a => χ a.1) := by
  intro s b hh
  refine ne_of_eq_of_ne ?_ (hs s b hh)
  rw [Read,Read,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [← first_sum hw hr u,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : countU (z a) = countU (y u)
  · congr 1
    refine prod_congr rfl fun j _ => ?_
    simp only [Q_count]
    rw [show (univ.filter fun i => z a j i = true).card =
      (univ.filter fun i => y u j i = true).card from congrFun h j]
  · simp [glue,h]

end FTOD.CD
