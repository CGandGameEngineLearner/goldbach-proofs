import Conjectures.TriangleLogSaving.Bh03.Common
import Conjectures.TriangleLogSaving.Bh03.Contour

noncomputable section
open scoped Classical
open Finset Filter
namespace BH26

private def pa (P : ℕ → Bool) (α t : ℝ) (q : ℕ → ℂ)
    {m : ℕ} (z : Fin (m+1) × ℕ) : ℂ :=
  q z.1.val * ((a P z.2 : ℂ) * (wt (α/2) z.2 : ℂ) * phase t z.2)

private def px (h : ℝ) {m : ℕ} (z : Fin (m+1) × ℕ) : ℝ :=
  Real.log z.2 - z.1.val * h

private def pScale (α h : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), Real.exp ((3-α/2)*(j*h))

private def pTotal (P : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, |a P n| * wt 3 n

theorem phase_norm (t : ℝ) (n : ℕ) : ‖phase t n‖ = 1 := by
  simp only [phase, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, mul_zero, neg_zero, zero_mul,
    sub_zero, Real.exp_zero]

private lemma pa_norm (P : ℕ → Bool) (α h t : ℝ) (q : ℕ → ℂ)
    {m : ℕ} (z : Fin (m+1) × ℕ) :
    ‖pa P α t q z‖ * Real.exp (-(3-α/2)*px h z) =
      (‖q z.1.val‖ * Real.exp ((3-α/2)*(z.1.val*h))) * (|a P z.2| * wt 3 z.2) := by
  simp only [pa, px, wt, norm_mul, Complex.norm_real, Real.norm_eq_abs, phase_norm, mul_one,
    abs_of_pos (Real.exp_pos _)]
  have hh : Real.exp (-(α/2)*Real.log z.2) * Real.exp (-(3 - α/2)*(Real.log z.2-z.1.val*h)) =
      Real.exp ((3-α/2)*(z.1.val*h))*Real.exp (-3*Real.log z.2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [mul_assoc, mul_assoc, hh]
  ring

private lemma packet_summable {P : ℕ → Bool} {α : ℝ} (edge : Edge P α)
    (h t : ℝ) (q : ℕ → ℂ) (m : ℕ) :
    Summable (fun z : Fin (m+1) × ℕ =>
      ‖pa P α t q z‖ * Real.exp (-(3-α/2)*px h z)) := by
  apply (summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).mpr
  refine ⟨fun j => ?_, (hasSum_fintype _).summable⟩
  have ha := (edge.right 3 (by linarith [edge.le_one])).2.2.1
  simp only [pa_norm]
  exact Summable.mul_left _ ha

private lemma packet_bound {P : ℕ → Bool} {α : ℝ} (edge : Edge P α)
    (h t : ℝ) {q : ℕ → ℂ} {m : ℕ} {K : ℝ}
    (hq : (∑ j ∈ range (m+1), ‖q j‖) ≤ K) :
    (∑' z : Fin (m+1) × ℕ, ‖pa P α t q z‖ * Real.exp (-(3-α/2)*px h z))
       ≤ K * pScale α h m * pTotal P := by
  rw [(packet_summable edge h t q m).tsum_prod, tsum_fintype]
  simp only [pa_norm, tsum_mul_left]
  have ht : 0 ≤ pTotal P := tsum_nonneg (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  have hs : 0 ≤ pScale α h m := sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun j => ‖q j‖ * Real.exp ((3-α/2)*(j*h)))]
  refine mul_le_mul_of_nonneg_right ?_ ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq hs)
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun k : ℕ => Real.exp ((3-α/2)*(k*h)))
      (fun _ _ => (Real.exp_pos _).le) hj) (norm_nonneg _)

private lemma pa_dir_term (P : ℕ → Bool) (α h t : ℝ) (q : ℕ → ℂ)
    {m : ℕ} (z : Fin (m+1) × ℕ) (w : ℂ) :
    pa P α t q z * Complex.exp (-w * (px h z : ℂ)) =
      (q z.1.val * Complex.exp ((((z.1.val:ℝ)*h:ℝ):ℂ)*w)) *
      ((a P z.2 : ℂ) *
        Complex.exp (-(((α/2:ℝ):ℂ) + (t:ℂ)*Complex.I + w) * (Real.log z.2 : ℂ))) := by
  simp only [pa, px, phase, wt, Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_mul]
  have H : Complex.exp (-((α/2:ℝ):ℂ) * (Real.log z.2:ℂ)) *
      Complex.exp (-(t:ℂ)*Complex.I * (Real.log z.2:ℂ)) *
      Complex.exp (-w*((Real.log z.2:ℂ) - ((z.1.val:ℝ):ℂ)*h)) =
    Complex.exp (((z.1.val:ℝ):ℂ)*h*w) *
      Complex.exp (-(((α/2:ℝ):ℂ) + (t:ℂ)*Complex.I + w) * (Real.log z.2:ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  calc
    _ = q z.1.val * a P z.2 *
      (Complex.exp (-((α/2:ℝ):ℂ) * (Real.log z.2:ℂ)) *
       Complex.exp (-(t:ℂ)*Complex.I * (Real.log z.2:ℂ)) *
       Complex.exp (-w*((Real.log z.2:ℂ) - ((z.1.val:ℝ):ℂ)*h))) := by ring
    _ = _ := by rw [H]; ring

private lemma packet_dir {P : ℕ → Bool} {α : ℝ} (edge : Edge P α)
    (h t : ℝ) (q : ℕ → ℂ) (m : ℕ) (w : ℂ) (hw : w.re = 3-α/2) :
    (∑' z : Fin (m+1) × ℕ, pa P α t q z * Complex.exp (-w * (px h z : ℂ))) =
      qpoly q m h w * Dir (a P) (((α/2:ℝ):ℂ) + (t:ℂ)*Complex.I + w) := by
  have S : Summable (fun z : Fin (m+1) × ℕ =>
        pa P α t q z * Complex.exp (-w * (px h z : ℂ))) := by
    refine Summable.of_norm_bounded (packet_summable edge h t q m) (fun z => ?_)
    simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, hw, le_refl]
  rw [S.tsum_prod, tsum_fintype, qpoly, ← Fin.sum_univ_eq_sum_range, sum_mul,
    dir_eq_exp (a_zero P)]
  apply sum_congr rfl
  intro j _
  simp only [pa_dir_term, tsum_mul_left]

private lemma packet_gaussian (P : ℕ → Bool) (α h t u : ℝ) (q : ℕ → ℂ)
    (m : ℕ) (hs : Summable (fun z : Fin (m+1) × ℕ =>
      pa P α t q z * (Real.exp (-(px h z - u)^2 / (4*(1/8)*u)) : ℂ))) :
    (∑' z : Fin (m+1) × ℕ, pa P α t q z *
      (Real.exp (-(px h z - u)^2 / (4*(1/8)*u)) : ℂ)) =
      ∑ j ∈ range (m+1), q j * full P α u (j*h) t := by
  rw [hs.tsum_prod, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [full, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have he : -(Real.log n-j.val*h-u)^2/(4*(1/8)*u) =
      -2*(Real.log n-u-j.val*h)^2/u := by ring
  simp only [pa, px, Y, W, he, Complex.ofReal_mul]
  ring

def PacketOutput (P : ℕ → Bool) (α : ℝ) : Prop :=
  ∃ (m : ℕ) (K h κ : ℝ), 0 < K ∧ 0 < κ ∧
   ∀ᶠ u : ℝ in atTop, ∃ G : Finset ℕ, GoodGrid u G ∧
    ∀ l ∈ G, ∃ q : ℕ → ℂ, (∑ j ∈ range (m+1), q j) = 1 ∧
      (∑ j ∈ range (m+1), ‖q j‖) ≤ K ∧
      ‖∑ j ∈ range (m+1), q j * full P α u (j*h) (grid (T u) l)‖ ≤ Real.exp (-κ*u)

theorem packet_shift {P : ℕ → Bool} {α : ℝ} (edge : Edge P α)
    (hi : HighInput P α) : PacketOutput P α := by
  obtain ⟨m,K,d,H,h,hK,hd,hd1,hH,hHB,he⟩ := hi
  let K' := max K (K * pScale α h m * pTotal P)
  have hK' : 0 < K' := hK.trans_le (le_max_left _ _)
  obtain ⟨κ,hκ,hs⟩ := gauss_shift (by norm_num : 0 < (1/8:ℝ)) hd
    (by linarith [edge.le_one] : 0 < 3-α/2) hH hK'
    (by nlinarith : (1/8:ℝ)*d^2 < d) hHB
  refine ⟨m,K,h,κ,hK,hκ,?_⟩
  filter_upwards [he, hs, eventually_ge_atTop (0:ℝ)] with u hu hv hu₀
  obtain ⟨G,hG,hF⟩ := hu
  refine ⟨G,hG,?_⟩
  intro l hl
  let t := grid (T u) l
  obtain ⟨q,J₀,hq,hq',hJ,hD⟩ := hF l hl
  refine ⟨q,hq,hq',?_⟩
  obtain ⟨h1,h2⟩ := hv (pa P α t q) (px h) J₀ (packet_summable edge h t q m)
    ((packet_bound edge h t hq').trans (le_max_right _ _))
    (fun w h1 h2 h3 => ⟨(hJ w h1 h2 h3).1,
      (hJ w h1 h2 h3).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))⟩)
    (fun y hy => (hD y hy).trans (packet_dir edge h t q m _ (by simp)).symm)
  rw [packet_gaussian P α h t u q m h1] at h2
  exact h2

end BH26
