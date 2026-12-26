import Conjectures.TriangleLogSaving.Bh03.Base

noncomputable section
open Finset Filter
open Real (log)
open scoped Classical
namespace BH26

theorem grid_size_pos {t : ℝ} (ht : 0 < t) : 0 < gridSize t := by
  unfold gridSize
  exact Nat.ceil_pos.mpr (by positivity)

theorem grid_extreme :
    ∀ᶠ u : ℝ in atTop, 2 ≤ N u ∧ 256 * (N u : ℝ)^4 ≤ T u := by
  filter_upwards [eventually_ge_atTop 64] with u hu
  constructor
  · unfold N
    rw [Nat.le_floor_iff (Real.exp_pos _).le]
    norm_num
    linarith only [hu, Real.add_one_le_exp (3*u)]
  have hc : 256 ≤ Real.exp (4*u) := by
    linarith only [hu, Real.add_one_le_exp (4*u)]
  have hN : (N u:ℝ) ≤ Real.exp (3*u) := Nat.floor_le (Real.exp_pos _).le
  refine (mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 4)
    (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, T]
  congr 1
  norm_num
  ring

private lemma grid_sep_aux {x y A : ℝ} (hx : 0 < x) (hy : x+1 ≤ y) (ha : y ≤ A) :
    1 ≤ A * (log y - log x) := by
  have hy' : 0 < y := by linarith only [hx,hy]
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hy')
  rw [Real.log_div hx.ne' hy'.ne'] at hl
  have hl' := mul_le_mul_of_nonneg_right hl hy'.le
  rw [sub_mul _ _ y, sub_mul _ _ y, div_mul_cancel₀ _ hy'.ne', one_mul] at hl'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha
    (sub_nonneg.mpr (Real.log_le_log hx (by linarith only [hy]))))
  linarith only [hl',hy]

private lemma grid_sep {n m A : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : n ≤ A) (hb : m ≤ A)
    (hne : n ≠ m) : 1 ≤ (A:ℝ) * |log m - log n| ∧ |log m - log n| ≤ A := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  have ha' : (n:ℝ) ≤ A := by exact_mod_cast ha
  have hb' : (m:ℝ) ≤ A := by exact_mod_cast hb
  constructor
  · rcases lt_or_gt_of_ne hne with h|h
    · refine (grid_sep_aux hn' (by exact_mod_cast h) hb').trans ?_
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    · rw [abs_sub_comm]
      refine (grid_sep_aux hm' (by exact_mod_cast h) ha').trans ?_
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
  · exact abs_sub_le_iff.mpr
      ⟨by linarith only [Real.log_le_sub_one_of_pos hm', Real.log_natCast_nonneg n, hb'],
       by linarith only [Real.log_le_sub_one_of_pos hn', Real.log_natCast_nonneg m, ha']⟩

private def gridE (z : ℝ) := Complex.exp ((z:ℂ)*Complex.I)

private lemma gridE_norm (z : ℝ) : ‖gridE z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma gridE_lower {z : ℝ} (hz : |z| ≤ 1) : |z|/2 ≤ ‖gridE z - 1‖ := by
  have hz' : |z| ≤ Real.pi / 2 := by linarith only [hz,Real.pi_gt_three]
  have hc : (1:ℝ)/2 ≤ 2/Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_lt_four])
  have hl := (mul_le_mul_of_nonneg_right hc (abs_nonneg z)).trans
    (Real.mul_abs_le_abs_sin hz')
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [gridE, Complex.sub_im, Complex.one_im, sub_zero, Complex.exp_ofReal_mul_I_im]
  linarith only [hl]

private lemma gridE_geom {z : ℝ} (hz : |z| ≤ 1) (k : ℕ) :
    ‖∑ l ∈ range k, (gridE z)^l‖ * |z| ≤ 4 := by
  have hl := mul_le_mul_of_nonneg_left (gridE_lower hz)
    (norm_nonneg (∑ l ∈ range k, (gridE z)^l))
  rw [← norm_mul, geom_sum_mul] at hl
  have hu := hl.trans (norm_sub_le _ _)
  rw [norm_pow, gridE_norm, one_pow, norm_one] at hu
  linarith only [hu]

private lemma grid_cross (t : ℝ) (n m : ℕ) :
    phase t n * star (phase t m) = gridE (t*(log m - log n)) := by
  rw [phase, phase, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, gridE]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul,
    Complex.ofReal_sub]
  ring

private lemma gridE_formula (t y : ℝ) (l : ℕ) :
    gridE (grid t l * y) = gridE (t*y) * (gridE (t / gridSize t * y))^l := by
  rw [gridE, gridE, gridE, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [grid]
  push_cast
  ring

private lemma gridE_sum {t y A : ℝ} (ht : 0 < t) (ha : 0 ≤ A)
    (hlo : 1 ≤ A * |y|) (hhi : |y| ≤ t) :
    ‖∑ l ∈ range (gridSize t), gridE (grid t l * y)‖ ≤
      (gridSize t:ℝ) * (4*A/t) := by
  have hg : 0 < (gridSize t:ℝ) := Nat.cast_pos.mpr (grid_size_pos ht)
  have ht' : t^2 ≤ (gridSize t:ℝ) := Nat.le_ceil _
  have hstep : |t / gridSize t * y| ≤ 1 := by
    rw [abs_mul, abs_of_pos (div_pos ht hg), div_mul_eq_mul_div, div_le_one hg]
    exact (mul_le_mul_of_nonneg_left hhi ht.le).trans (by rwa [← sq])
  have hsum := gridE_geom hstep (gridSize t)
  simp only [gridE_formula, ← mul_sum, norm_mul, gridE_norm, one_mul]
  rw [← mul_div_assoc, le_div_iff₀ ht]
  let H := ‖∑ l ∈ range (gridSize t), (gridE (t / gridSize t * y))^l‖
  have hH : 0 ≤ H := norm_nonneg _
  calc
    H * t ≤ H * t * (A * |y|) := le_mul_of_one_le_right (by positivity) hlo
    _ = H * |t / gridSize t * y| * (A * gridSize t) := by
      rw [abs_mul, abs_of_pos (div_pos ht hg)]
      field_simp
    _ ≤ 4 * (A * gridSize t) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring

def gridKernel (t : ℝ) (n m : ℕ) : ℝ :=
  ∑ l ∈ range (gridSize t), (phase (grid t l) n * star (phase (grid t l) m)).re

theorem grid_kernel_diag (t : ℝ) (n : ℕ) : gridKernel t n n = gridSize t := by
  simp only [gridKernel,grid_cross,sub_self,mul_zero]
  simp [gridE]

theorem grid_kernel_off {n m A : ℕ} {t : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : n ≤ A) (hb : m ≤ A)
    (hne : n ≠ m) (ht : (A:ℝ) ≤ t) :
    |gridKernel t n m| ≤ (gridSize t:ℝ) * (4*(A:ℝ)/t) := by
  have ht' : 0 < t := lt_of_lt_of_le (by exact_mod_cast (show 0 < A by omega)) ht
  obtain ⟨hlo,hhi⟩ := grid_sep hn hm ha hb hne
  unfold gridKernel
  rw [← Complex.re_sum]
  simp only [grid_cross]
  exact (Complex.abs_re_le_norm _).trans (gridE_sum ht' (Nat.cast_nonneg _) hlo (hhi.trans ht))

end BH26
end

noncomputable section
open Finset Filter
open scoped Classical
namespace BH26

variable {ι κ : Type}

private def grdD (s : Finset ι) (f : ι → ℕ) (x : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, (x i:ℂ) * phase t (f i)

private lemma grd_re (x y : ℝ) (z w : ℂ) :
    ((x:ℂ) * z * star ((y:ℂ) * w)).re = x*y*(z*star w).re := by
  simp
  ring

private lemma grd_point (s : Finset ι) (r : Finset κ) (f : ι → ℕ) (g : κ → ℕ)
    (x : ι → ℝ) (y : κ → ℝ) (t : ℝ) :
    (grdD s f x t * star (grdD r g y t)).re =
      ∑ i ∈ s, ∑ j ∈ r, x i * y j * (phase t (f i) * star (phase t (g j))).re := by
  simp only [grdD, star_sum, sum_mul, mul_sum, Complex.re_sum, grd_re]
  rw [sum_comm]

private lemma grd_expand (s : Finset ι) (r : Finset κ) (f : ι → ℕ) (g : κ → ℕ)
    (x : ι → ℝ) (y : κ → ℝ) (t : ℝ) :
    (∑ l ∈ range (gridSize t),
      (grdD s f x (grid t l) * star (grdD r g y (grid t l))).re) =
      ∑ i ∈ s, ∑ j ∈ r, x i * y j * gridKernel t (f i) (g j) := by
  simp_rw [grd_point]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm

private lemma grd_term {t : ℝ} {n m a : ℕ}
    (hn : 1 ≤ n ∧ n ≤ a) (hm : 1 ≤ m ∧ m ≤ a) (ht : (a:ℝ) ≤ t) (x y : ℝ) :
    |x*y*gridKernel t n m - (gridSize t:ℝ)*(if n=m then x*y else 0)| ≤
      (gridSize t:ℝ) * (2*a/t) * (x^2 + y^2) := by
  have hp : 0 ≤ t := (Nat.cast_nonneg _).trans ht
  by_cases h : n = m
  · rw [h, grid_kernel_diag, ite_eq_left rfl, mul_comm (x*y), sub_self, abs_zero]
    positivity
  rw [ite_eq_right h, mul_zero, sub_zero, abs_mul]
  have hxy : 2*|x*y| ≤ x^2 + y^2 := by
    rw [abs_mul, ← sq_abs x, ← sq_abs y]
    nlinarith only [sq_nonneg (|x|-|y|)]
  calc
    _ ≤ |x*y| * ((gridSize t:ℝ) * (4*a/t)) := mul_le_mul_of_nonneg_left
      (grid_kernel_off hn.1 hm.1 hn.2 hm.2 h ht) (abs_nonneg _)
    _ = (gridSize t:ℝ)*(2*a/t)*(2*|x*y|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hxy (by positivity)

private lemma grd_double {a : ℕ} {s : Finset ι} {r : Finset κ}
    (hs : s.card ≤ a) (hr : r.card ≤ a) (x : ι → ℝ) (y : κ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ r, ((x i)^2 + (y j)^2)) ≤
      (a:ℝ) * ((∑ i ∈ s, (x i)^2) + (∑ j ∈ r, (y j)^2)) := by
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))

private lemma grd_mean {t : ℝ} {a : ℕ} {s : Finset ι} {r : Finset κ}
    (f : ι → ℕ) (g : κ → ℕ) (x : ι → ℝ) (y : κ → ℝ)
    (hs : s.card ≤ a) (hr : r.card ≤ a)
    (hf : ∀ i ∈ s, 1 ≤ f i ∧ f i ≤ a) (hg : ∀ j ∈ r, 1 ≤ g j ∧ g j ≤ a)
    (ht : (a:ℝ) ≤ t) :
    |(∑ l ∈ range (gridSize t),
      (grdD s f x (grid t l) * star (grdD r g y (grid t l))).re) -
      (gridSize t:ℝ)*(∑ i ∈ s, ∑ j ∈ r, if f i=g j then x i*y j else 0)| ≤
      (gridSize t:ℝ)*(2*(a:ℝ)^2/t)*((∑ i ∈ s, (x i)^2) + (∑ j ∈ r, (y j)^2)) := by
  rw [grd_expand, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ (gridSize t:ℝ)*(2*a/t)*(∑ i ∈ s, ∑ j ∈ r, ((x i)^2+(y j)^2)) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      exact grd_term (hf i hi) (hg j hj) ht (x i) (y j)
    _ ≤ (gridSize t:ℝ)*(2*a/t)*((a:ℝ)*((∑ i ∈ s, (x i)^2) + (∑ j ∈ r, (y j)^2))) := by
      have hp : 0 ≤ t := (Nat.cast_nonneg _).trans ht
      exact mul_le_mul_of_nonneg_left (grd_double hs hr x y) (by positivity)
    _ = _ := by ring

private lemma grd_size {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 2 n) :
    s.card ≤ n ∧ (∀ i ∈ s, 1 ≤ id i ∧ id i ≤ n) := by
  refine ⟨(card_le_card hs).trans ?_, ?_⟩
  · rw [Nat.card_Icc]
    omega
  · intro i hi
    have h := mem_Icc.mp (hs hi)
    exact ⟨by dsimp; omega, h.2⟩

private lemma grd_high {n : ℕ} {t : ℝ} (hn : 2 ≤ n) (ht : 256*(n:ℝ)^4 ≤ t) :
    (n:ℝ) ≤ t ∧ (n:ℝ)^2 ≤ t ∧ 4*(n:ℝ)^2 / t ≤ 1/128 ∧ 4*((n:ℝ)^2)^2 / t ≤ 2 := by
  have h2 : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h4 : 4 ≤ (n:ℝ)^2 := by nlinarith only [h2]
  have hx : 512*(n:ℝ)^2 ≤ t := by
    linarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg (n:ℝ)),ht,sq_nonneg (n:ℝ)]
  have hp : 0 < t := by linarith only [h4,hx]
  refine ⟨?_,?_,(div_le_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
  · nlinarith only [hx,h2,h4]
  · linarith only [hx,h4]
  · linarith only [hx]
  · linarith only [ht, hp]

private lemma grd_diag {s r : Finset ℕ} (hr : r ⊆ s) (x : ℕ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ r, if id i = id j then x i*x j else 0) = ∑ j ∈ r, (x j)^2 := by
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  simp only [id_eq, sum_ite_eq', ite_eq_left (hr hj), sq]

private lemma grd_energy {s r : Finset ℕ} (hr : r ⊆ s) (x : ℕ → ℝ) :
    (∑ i ∈ r, (x i)^2) ≤ ∑ i ∈ s, (x i)^2 :=
  sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => sq_nonneg _)

private lemma grd_mixed {n : ℕ} {t : ℝ} {s r : Finset ℕ}
    (hn : 2 ≤ n) (ht : 256*(n:ℝ)^4 ≤ t) (hs : s ⊆ Icc 2 n) (hr : r ⊆ s)
    (x : ℕ → ℝ) :
    |(∑ l ∈ range (gridSize t), (poly s x (grid t l) * star (poly r x (grid t l))).re) -
      (gridSize t:ℝ)*(∑ j ∈ r, (x j)^2)| ≤ (gridSize t:ℝ)*((∑ i ∈ s, (x i)^2)/128) := by
  obtain ⟨ht', _, hratio, _⟩ := grd_high hn ht
  obtain ⟨hs₁,hs₂⟩ := grd_size hs
  obtain ⟨hr₁,hr₂⟩ := grd_size (hr.trans hs)
  have h := grd_mean id id x x hs₁ hr₁ hs₂ hr₂ ht'
  rw [grd_diag hr] at h
  have ht0 := (Nat.cast_nonneg _).trans ht'
  refine h.trans ?_
  calc
    _ ≤ (gridSize t:ℝ)*(2*(n:ℝ)^2/t)*((∑ i ∈ s, (x i)^2) + (∑ i ∈ s, (x i)^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (grd_energy hr x)) (by positivity)
    _ = (gridSize t:ℝ)*((4*(n:ℝ)^2/t)*(∑ i ∈ s, (x i)^2)) := by ring
    _ ≤ (gridSize t:ℝ)*((1/128)*(∑ i ∈ s, (x i)^2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hratio (by positivity)) (Nat.cast_nonneg _)
    _ = _ := by ring

private lemma grd_square (z : ℂ) : (z * star z).re = ‖z‖^2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma grd_sq {n : ℕ} {t : ℝ} {s : Finset ℕ}
    (hn : 2 ≤ n) (ht : 256*(n:ℝ)^4 ≤ t) (hs : s ⊆ Icc 2 n) (x : ℕ → ℝ) :
    (∑ l ∈ range (gridSize t), ‖poly s x (grid t l)‖^2) ≤
      (gridSize t:ℝ)*(2 * ∑ k ∈ Icc 2 n, (x k)^2) := by
  have h := (abs_le.mp (grd_mixed hn ht hs (Subset.refl _) x)).2
  simp only [grd_square] at h
  have hpos : 0 ≤ (gridSize t:ℝ) * ∑ k ∈ s, (x k)^2 := by positivity
  have he := mul_le_mul_of_nonneg_left (grd_energy hs x) (Nat.cast_nonneg (α:=ℝ) (gridSize t))
  linarith only [h,hpos,he]

theorem grid_sq {n : ℕ} {t : ℝ} (hn : 2 ≤ n) (ht : 256*(n:ℝ)^4 ≤ t) (x : ℕ → ℝ) :
    (∑ l ∈ range (gridSize t), ‖poly (Icc 2 n) x (grid t l)‖^2) ≤
      (gridSize t:ℝ)*(2 * ∑ k ∈ Icc 2 n, (x k)^2) :=
  grd_sq hn ht (Subset.refl _) x

theorem grid_prime_sq {n : ℕ} {t : ℝ} (hn : 2 ≤ n) (ht : 256*(n:ℝ)^4 ≤ t) (x : ℕ → ℝ) :
    (∑ l ∈ range (gridSize t), ‖poly ((Icc 2 n).filter Nat.Prime) x (grid t l)‖^2) ≤
      (gridSize t:ℝ)*(2 * ∑ k ∈ Icc 2 n, (x k)^2) :=
  grd_sq hn ht (filter_subset _ _) x

theorem grid_mixed {n : ℕ} {t : ℝ} (hn : 2 ≤ n) (ht : 256*(n:ℝ)^4 ≤ t) (x : ℕ → ℝ) :
    (gridSize t:ℝ) * ((∑ k ∈ (Icc 2 n).filter Nat.Prime, (x k)^2) -
      (∑ k ∈ Icc 2 n, (x k)^2)/128) ≤
      ∑ l ∈ range (gridSize t),
        (poly (Icc 2 n) x (grid t l) * star (poly ((Icc 2 n).filter Nat.Prime) x (grid t l))).re := by
  have h := (abs_le.mp (grd_mixed hn ht (Subset.refl _) (filter_subset Nat.Prime _) x)).1
  linarith only [h]


private def grdFreq (z : ℕ × ℕ) := z.1 * z.2
private def grdCoef (x : ℕ → ℝ) (z : ℕ × ℕ) := x z.1 * x z.2

private lemma grd_prime_eq {p q r s : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (h : p*q = r*s) : (r,s) = (p,q) ∨ (r,s) = (q,p) := by
  have hd : p ∣ r*s := by rw [← h]; exact dvd_mul_right _ _
  rcases hp.dvd_mul.mp hd with h₁|h₂
  · have hpr := (Nat.prime_dvd_prime_iff_eq hp hr).mp h₁
    subst r
    have hqs := mul_left_cancel₀ hp.ne_zero h
    exact Or.inl (by rw [hqs])
  · have hps := (Nat.prime_dvd_prime_iff_eq hp hs).mp h₂
    subst s
    rw [mul_comm r] at h
    have hqr := mul_left_cancel₀ hp.ne_zero h
    exact Or.inr (by rw [hqr])

private lemma grd_pair_case {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime)
    {z w : ℕ × ℕ} (hz : z ∈ s ×ˢ s) (hw : w ∈ s ×ˢ s) (h : grdFreq z = grdFreq w) :
    w = z ∨ w = z.swap := by
  have hv := mem_product.mp hw
  exact grd_prime_eq (hp _ (mem_product.mp hz).1) (hp _ hv.1) (hp _ hv.2) h

private lemma grd_pair_row {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime)
    (x : ℕ → ℝ) (z : ℕ × ℕ) (hz : z ∈ s ×ˢ s) :
    (∑ w ∈ s ×ˢ s, if grdFreq z = grdFreq w then grdCoef x z * grdCoef x w else 0) ≤
      2*(grdCoef x z)^2 := by
  let f := (s ×ˢ s).filter (fun w => grdFreq z = grdFreq w)
  have hs : f ⊆ {z,z.swap} := by
    intro w hw
    rw [mem_insert,mem_singleton]
    exact grd_pair_case hp hz (mem_filter.mp hw).1 (mem_filter.mp hw).2
  have hc : (f.card:ℝ) ≤ 2 := by exact_mod_cast (card_le_card hs).trans card_le_two
  rw [← sum_filter]
  calc
    _ = ∑ _w ∈ f, (grdCoef x z)^2 := by
      refine sum_congr rfl fun w hw => ?_
      have h := hs hw
      rw [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · ring
      · simp only [grdCoef,Prod.fst_swap,Prod.snd_swap]
        ring
    _ = (f.card:ℝ)*(grdCoef x z)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

private lemma grd_pair_diag {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) (x : ℕ → ℝ) :
    (∑ z ∈ s ×ˢ s, ∑ w ∈ s ×ˢ s,
      if grdFreq z = grdFreq w then grdCoef x z * grdCoef x w else 0) ≤
      2*(∑ z ∈ s ×ˢ s, (grdCoef x z)^2) := by
  rw [mul_sum]
  exact sum_le_sum (grd_pair_row hp x)

private lemma grd_pair_energy (s : Finset ℕ) (x : ℕ → ℝ) :
    (∑ z ∈ s ×ˢ s, (grdCoef x z)^2) = (∑ i ∈ s, (x i)^2)^2 := by
  rw [sum_product, sq (∑ i ∈ s, (x i)^2), sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun q _ => mul_pow _ _ _

private lemma grd_pair_wave {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime)
    (x : ℕ → ℝ) (t : ℝ) :
    grdD (s ×ˢ s) grdFreq (grdCoef x) t = (poly s x t)^2 := by
  unfold grdD poly
  rw [sum_product, sq, sum_mul]
  refine sum_congr rfl fun p hp' => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq' => ?_
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr (hp p hp').pos
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr (hp q hq').pos
  dsimp only [grdFreq, grdCoef, phase]
  rw [Nat.cast_mul, Real.log_mul hp0.ne' hq0.ne', Complex.ofReal_add, Complex.ofReal_mul,
    mul_add, Complex.exp_add]
  ring

private lemma grd_pair_mean {n : ℕ} {t : ℝ} {s : Finset ℕ}
    (hn : 2 ≤ n) (ht : 256*(n:ℝ)^4 ≤ t) (hs : s ⊆ Icc 2 n)
    (hp : ∀ p ∈ s, p.Prime) (x : ℕ → ℝ) :
    (∑ l ∈ range (gridSize t), ‖poly s x (grid t l)‖^4) ≤
      (gridSize t:ℝ)*(4 * (∑ z ∈ s ×ˢ s, (grdCoef x z)^2)) := by
  obtain ⟨_,hv,_,hu⟩ := grd_high hn ht
  have ht' : ((n^2:ℕ):ℝ) ≤ t := by simpa only [Nat.cast_pow] using hv
  have hx : 4*((n^2:ℕ):ℝ)^2/t ≤ 2 := by simpa only [Nat.cast_pow] using hu
  have hc : (s ×ˢ s).card ≤ n^2 := by
    rw [card_product, ← sq]
    exact Nat.pow_le_pow_left (grd_size hs).1 _
  have hb : ∀ z ∈ s ×ˢ s, 1 ≤ grdFreq z ∧ grdFreq z ≤ n^2 := by
    intro z hz
    obtain ⟨hp',hq'⟩ := mem_product.mp hz
    have hi := (grd_size hs).2 _ hp'
    have hj := (grd_size hs).2 _ hq'
    exact ⟨Nat.mul_pos hi.1 hj.1, (Nat.mul_le_mul hi.2 hj.2).trans_eq (sq _).symm⟩
  have h := (abs_le.mp (grd_mean grdFreq grdFreq (grdCoef x) (grdCoef x)
    hc hc hb hb ht')).2
  have hsq (u : ℝ) : ‖grdD (s ×ˢ s) grdFreq (grdCoef x) u‖^2 =
      ‖poly s x u‖^4 := by
    rw [grd_pair_wave hp, norm_pow, ← pow_mul]
  simp only [grd_square, hsq] at h
  let D := ∑ z ∈ s ×ˢ s, ∑ w ∈ s ×ˢ s,
    if grdFreq z = grdFreq w then grdCoef x z * grdCoef x w else 0
  let E := ∑ z ∈ s ×ˢ s, (grdCoef x z)^2
  let L := (gridSize t:ℝ)
  have he : 0 ≤ E := sum_nonneg (fun _ _ => sq_nonneg _)
  have hl : 0 ≤ L := Nat.cast_nonneg _
  have hd : L * D ≤ L * (2*E) := mul_le_mul_of_nonneg_left (grd_pair_diag hp x) hl
  have hr : L * (2*((n^2:ℕ):ℝ)^2/t) * (E+E) ≤ L * (2*E) := by
    calc
      _ = L * (4*((n^2:ℕ):ℝ)^2/t * E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx he) hl
  exact (sub_le_iff_le_add.mp h).trans ((add_le_add hr hd).trans_eq (by unfold L E; ring))

theorem grid_fourth {n : ℕ} {t : ℝ} (hn : 2 ≤ n) (ht : 256*(n:ℝ)^4 ≤ t) (x : ℕ → ℝ) :
    (∑ l ∈ range (gridSize t), ‖poly ((Icc 2 n).filter Nat.Prime) x (grid t l)‖^4) ≤
      (gridSize t:ℝ)*(4 * (∑ k ∈ Icc 2 n, (x k)^2)^2) := by
  refine (grd_pair_mean hn ht (filter_subset Nat.Prime _) (fun p hp => (mem_filter.mp hp).2) x).trans ?_
  rw [grd_pair_energy]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (grd_energy (filter_subset Nat.Prime _) x) 2) (by norm_num))
    (Nat.cast_nonneg _)

end BH26
end
