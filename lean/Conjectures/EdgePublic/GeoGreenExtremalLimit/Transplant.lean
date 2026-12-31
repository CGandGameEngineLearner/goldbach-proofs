import Conjectures.EdgePublic.GeoGreenExtremalLimit.Weights

noncomputable section
namespace GLim
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n m : ℕ} {p : ℝ} {x : Fin n → Y}

def aa (z y : Y) : ℂ := (lift y).1 * conj (lift z).1 + (lift y).2 * conj (lift z).2
def bb (m n : ℕ) (z y : Y) : ℂ :=
  (Real.sqrt ((n:ℝ)/m) : ℂ) * lin (lift y) (lift z)
def rad (m n : ℕ) (z y : Y) := Real.sqrt (‖aa z y‖^2 + ‖bb m n z y‖^2)
def mass (m n : ℕ) (z y : Y) := ‖aa z y‖^(n-m) * rad m n z y ^ m

lemma aa_sq (z y : Y) : ‖aa z y‖^2 = 1 - (dist z y / 2)^2 := by
  rw [aa, dot_lift,dot_comm,dot_dist]
  ring
lemma bb_sq (m n : ℕ) (z y : Y) : ‖bb m n z y‖^2 = (n:ℝ)/m * (dist z y / 2)^2 := by
  rw [bb,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by positivity),lin_dist,dist_comm]
lemma rad_sq (m n : ℕ) (z y : Y) :
    rad m n z y ^ 2 = 1 - (dist z y / 2)^2 + (n:ℝ)/m * (dist z y / 2)^2 := by
  rw [rad, Real.sq_sqrt (by positivity),aa_sq,bb_sq]
lemma rad_p (hm : 1 ≤ m) (hn : m ≤ n) (z y : Y) : 0 < rad m n z y := by
  have h : (1:ℝ) ≤ n / (m:ℝ) := (le_div_iff₀ (np hm)).mpr
    (by rw [one_mul]; exact_mod_cast hn)
  have hh : 1 ≤ rad m n z y ^ 2 := by
    rw [rad_sq]
    linarith [le_mul_of_one_le_left (sq_nonneg (dist z y / 2)) h]
  have h0 : 0 ≤ rad m n z y := Real.sqrt_nonneg _
  nlinarith
lemma mass_nn (m n : ℕ) (z y : Y) : 0 ≤ mass m n z y := by unfold mass rad; positivity
lemma mass_est (hm : 1 ≤ m) (hn : m ≤ n) (z y : Y) :
    mass m n z y ≤ 1 ∧ ∀ R δ : ℝ, n*(dist z y/2)^2 ≤ R → 2*R ≤ m → 4*R^2 ≤ δ*m →
    1-δ ≤ mass m n z y :=
  mass_bounds hm hn (sq_nonneg _) (by linarith [aa_sq z y,sq_nonneg ‖aa z y‖])
    (norm_nonneg _) (Real.sqrt_nonneg _) (aa_sq _ _) (rad_sq _ _ _ _)

lemma factor_any (a b : ℂ) : ∃ (c : ℝ) (x : Y), ∀ y : Y,
    ‖a * (lift y).1 + b * (lift y).2‖ = c * dist y x := by
  by_cases h : a ≠ 0 ∨ b ≠ 0
  · exact linear_factor a b h
  push Not at h
  exact ⟨0,north,by simp [h.1,h.2]⟩

def linNorm (m n : ℕ) (z x y : Y) :=
  ‖aa z y * (lift x).2 - bb m n z y * (lift x).1‖

lemma linNorm_eq (m n : ℕ) (z x : Y) : ∃ (c : ℝ) (w : Y), ∀ y,
    linNorm m n z x y = c * dist y w := by
  let r : ℂ := (Real.sqrt ((n:ℝ)/m) : ℂ)
  obtain ⟨c,w,h⟩ := factor_any (conj (lift z).1 * (lift x).2 - r * (lift z).2 * (lift x).1)
    (conj (lift z).2 * (lift x).2 + r * (lift z).1 * (lift x).1)
  refine ⟨c,w,fun y => ?_⟩
  rw [← h,linNorm]
  congr 1
  unfold aa bb lin r
  ring

lemma sample_exists (hm : 1 ≤ m) (hn : m ≤ n) (z : Y) :
    ∃ u : Y → Y, Continuous u ∧ ∀ x y : Y,
      linNorm m n z x y = rad m n z y * (dist (u y) x / 2) := by
  have h (y : Y) : ∃ w : Y, ∀ x, linNorm m n z x y = rad m n z y * (dist w x / 2) := by
    let r := rad m n z y
    have hr : 0 < r := rad_p hm hn z y
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hunit : ‖aa z y / (r : ℂ)‖^2 + ‖bb m n z y / (r : ℂ)‖^2 = 1 := by
      rw [norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
        div_pow,div_pow,← add_div,div_eq_iff (by positivity : r^2 ≠ 0),one_mul]
      exact (Real.sq_sqrt (by positivity)).symm
    obtain ⟨w,hw⟩ := lin_exists (aa z y / (r : ℂ),bb m n z y / (r : ℂ)) hunit
    refine ⟨w,fun x => ?_⟩
    have he : aa z y * (lift x).2 - bb m n z y * (lift x).1 =
        -(r : ℂ) * lin (lift x) (aa z y / (r : ℂ),bb m n z y / (r : ℂ)) := by
      simp only [lin]
      field_simp
      ring
    rw [linNorm,he,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hw,dist_comm]
  choose u hu using h
  refine ⟨u,?_,fun x y => hu y x⟩
  have rc : Continuous (rad m n z) := by
    have he : rad m n z = fun y => Real.sqrt (1 - (dist z y / 2)^2 +
        (n:ℝ)/m * (dist z y / 2)^2) := by
      funext y
      rw [← rad_sq,Real.sqrt_sq (rad_p hm hn _ _).le]
    rw [he]
    fun_prop
  have hc (x : Y) : Continuous (fun y => dist (u y) x) := by
    obtain ⟨c,w,hw⟩ := linNorm_eq m n z x
    have he (y) : dist (u y) x = 2*(c*dist y w)/rad m n z y := by
      rw [← hw,hu,eq_div_iff (rad_p hm hn _ _).ne']
      ring
    simp_rw [he]
    exact Continuous.div (show Continuous (fun y : Y => 2*(c*dist y w)) by fun_prop) rc (fun _ => (rad_p hm hn _ _).ne')
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simpa [ContinuousAt] using (hc (u y)).continuousAt (x := y)

lemma add_factors (x : Fin m → Y) (z : Y) (j : ℕ) :
    ∃ v : Fin (m+j) → Y, ∀ y, amp v y = dist y z ^ j * amp x y := by
  induction j with
  | zero => exact ⟨x,by simp⟩
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨Fin.cons z v,fun y => ?_⟩
    have he : amp (Fin.cons z v) y = dist y z * amp v y := by
      simp only [amp,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [he,hv,pow_succ]
    ring

lemma pad (hn : m ≤ n) (x : Fin m → Y) (z : Y) :
    ∃ v : Fin n → Y, ∀ y, amp v y = dist y z ^ (n-m) * amp x y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  exact add_factors x z j

lemma transplant (hm : 1 ≤ m) (hn : m ≤ n) (z : Y) :
    ∃ u : Y → Y, Continuous u ∧ ∀ (x : Fin m → Y) (T : Rot),
      ∃ f : Y → ℂ, BddM f ∧ (∀ y, proj n f y = f y) ∧
        ∀ y, ‖f y‖ = mass m n z y * F x (sphereIsoEquiv T (u y)) := by
  obtain ⟨u,hc,hu⟩ := sample_exists hm hn z
  refine ⟨u,hc,fun x T => ?_⟩
  let v (i : Fin m) := (sphereIsoEquiv T).symm (x i)
  have hv (i : Fin m) (y : Y) : dist (u y) (v i) = dist (sphereIsoEquiv T (u y)) (x i) := by
    rw [← dist_iso T (u y) (v i)]
    simp [v]
  choose c w hw using fun i => linNorm_eq m n z (v i)
  obtain ⟨d,a,ha⟩ := factor_any (conj (lift z).1) (conj (lift z).2)
  have ha' (y) : ‖aa z y‖ = d * dist y a := by rw [← ha,aa,mul_comm (lift y).1,mul_comm (lift y).2]
  obtain ⟨b,hb⟩ := pad hn w a
  let C := d^(n-m) * (∏ i, c i) * 2^m * A m
  have hC (y : Y) : mass m n z y * F x (sphereIsoEquiv T (u y)) = C * amp b y := by
    have hp := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => (hw i y).symm.trans (hu (v i) y))
    simp only [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,hv] at hp
    rw [mass,ha',F,hb,mul_pow]
    unfold amp C
    field_simp at hp
    linear_combination -d^(n-m) * dist y a ^ (n-m) * A m * hp
  have hpos : 0 ≤ C := by
    obtain ⟨y,hy⟩ := (amp_ae b).exists
    exact nonneg_of_mul_nonneg_left ((hC y) ▸
      mul_nonneg (mass_nn m n z y) (Fnn x (sphereIsoEquiv T (u y))) :
        0 ≤ C * amp b y) hy
  let k : ℂ := ((C * 2^n : ℝ) : ℂ)
  refine ⟨fun y => k * wave b y,bmconst (wave_bdd _) _,fun y => ?_,fun y => ?_⟩
  · unfold proj
    simp_rw [mul_left_comm (ker n y _) k,integral_const_mul,reproduce]
  · rw [hC,norm_mul,wave_norm]
    unfold k
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    field_simp

end GLim
end
