import Conjectures.EdgePublic.GeoGreenExtremalLimit.Tiling

noncomputable section
namespace GLim
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n m : ℕ} {p : ℝ} {x : Fin n → Y}

variable {K R β M : ℝ}

def glue (D : Mosaic n K R β) (f : Y → Y → ℂ) (y : Y) :=
  (D.w y : ℂ) * f (D.c y) y

lemma glue_bm (D : Mosaic n K R β) {f : Y → Y → ℂ} (hf : ∀ a, BddM (f a))
    (hb : ∀ a y, ‖f a y‖ ≤ M) : BddM (glue D f) := by
  refine ⟨(Complex.continuous_ofReal.comp D.wc).measurable.mul
    (meas_patch D.cm D.cs (fun a => (hf a).1)),M,fun y => ?_⟩
  rw [glue,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (D.wb y).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (D.wb y).2).trans (hb _ _)

lemma glue_lip (D : Mosaic n K R β) (hK : 1 ≤ K) (hM : 0 ≤ M)
    {f : Y → Y → ℂ} (hb : ∀ a y, ‖f a y‖ ≤ M) (y z : Y) :
    ‖glue D f z - (D.w y : ℂ)*f (D.c y) z‖ ≤ (scaled n y z / K)*(2*M) := by
  have hk : 0 < K := by linarith
  have hr := scaled_nn n y z
  by_cases e : D.c z = D.c y
  · have h := D.lip z y
    rw [sc] at h
    have hl : |D.w z - D.w y| ≤ scaled n y z / K :=
      abs_le.mpr ⟨by linarith [D.lip y z],by linarith⟩
    rw [glue,e,← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hl ((hb _ _).trans (by linarith)) (norm_nonneg _) (by positivity)
  · apply (norm_sub_le _ _).trans
    have hz := D.diff z y e
    rw [sc] at hz
    rw [glue,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (D.wb z).1,abs_of_nonneg (D.wb y).1]
    linarith only [mul_le_mul hz (hb (D.c z) z) (norm_nonneg _) (by positivity),
      mul_le_mul (D.diff y z (Ne.symm e)) (hb (D.c y) z) (norm_nonneg _) (by positivity)]

lemma first_moment (hK : 1 ≤ K) (n : ℕ) (y z : Y) :
    ‖ker n y z‖ * (scaled n y z / K) ≤ gauss n y z * (Real.exp 36/K) := by
  have hk : 0 < K := by linarith
  have ht := scaled_nn n y z
  have h : scaled n y z * Real.exp (-scaled n y z ^ 2 / 8) ≤
      Real.exp 36 * Real.exp (-scaled n y z ^ 2 / 16) := by
    refine (mul_le_mul_of_nonneg_right
      (show scaled n y z ≤ Real.exp (scaled n y z) by linarith [Real.add_one_le_exp (scaled n y z)])
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    nlinarith [sq_nonneg (scaled n y z-8)]
  refine (mul_le_mul_of_nonneg_right (decay n y z) (by positivity)).trans ?_
  unfold gauss
  field_simp
  simpa [neg_div,mul_comm] using h


theorem glue_error (D : Mosaic n K R β) (hn : 1 ≤ n) (hK : 1 ≤ K) (hM : 0 ≤ M)
    {f : Y → Y → ℂ} (hf : ∀ a, BddM (f a)) (hb : ∀ a y, ‖f a y‖ ≤ M)
    (hr : ∀ a y, proj n (f a) y = f a y) (y : Y) :
    ‖proj n (glue D f) y - glue D f y‖ ≤ H/K * (2*M) := by
  have he : glue D f y = (D.w y : ℂ)*proj n (f (D.c y)) y := by rw [hr]; rfl
  rw [he,proj,proj,← integral_const_mul,← integral_sub
    (mul_i (ker_bdd n y) (glue_bm D hf hb)) ((mul_i (ker_bdd n y) (hf _)).const_mul _)]
  have hk : 0 < K := by linarith
  refine (norm_integral_le_of_norm_le ((ci (gauss_cont n y)).mul_const (Real.exp 36/K*(2*M)))
    (.of_forall fun z => ?_)).trans ?_
  · rw [mul_left_comm (D.w y : ℂ),← mul_sub,norm_mul]
    apply (mul_le_mul_of_nonneg_left (glue_lip D hK hM hb y z) (norm_nonneg _)).trans
    rw [← mul_assoc,← mul_assoc (gauss n y z)]
    exact mul_le_mul_of_nonneg_right (first_moment hK _ _ _) (by positivity)
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (gauss_mass hn y) (by positivity)).trans_eq
    (by unfold H; ring)

/- Only the lower estimate needs to exclude the thin collars. -/
theorem approximate (D : Mosaic n K R β) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hm : 1 ≤ m) (hn : m ≤ n) (x : Fin m → Y) (hx : ∀ y, F x y ≤ M)
    {δ : ℝ} (hd : 0 < δ) (hk : H/K * (2*M) ≤ δ)
    (hR : 2*R ≤ m) (hδ : 4*R^2 ≤ δ/M * m) :
    ∃ u : Y → Y, Measurable u ∧ ∀ T : Rot, ∃ g : Y → ℂ, Chart n g ∧ BddM g ∧
      ∀ y, ‖g y‖ ≤ F x (sphereIsoEquiv T (u y)) + δ ∧
        (D.w y = 1 → F x (sphereIsoEquiv T (u y)) ≤ ‖g y‖ + 2*δ) := by
  choose u hc hu using transplant hm hn
  refine ⟨fun y => u (D.c y) y, meas_patch D.cm D.cs (fun a => (hc a).measurable),fun T => ?_⟩
  choose f hf hr he using fun a => hu a x T
  have hle (a y) : ‖f a y‖ ≤ F x (sphereIsoEquiv T (u a y)) := by
    rw [he]
    exact mul_le_of_le_one_left (Fnn x _) (mass_est hm hn a y).1
  have hb (a y) : ‖f a y‖ ≤ M := (hle a y).trans (hx _)
  obtain ⟨hg,hm'⟩ := proj_ok (glue_bm D hf hb) n
  refine ⟨_,hg,hm',fun y => ?_⟩
  have hM' : 0 < M := by linarith
  have herr := (glue_error D (hm.trans hn) hK hM'.le hf hb hr y).trans hk
  have h := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans herr))
  have hh : ‖glue D f y‖ = D.w y * ‖f (D.c y) y‖ := by
    rw [glue,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (D.wb y).1]
  rw [hh] at h
  constructor
  · linarith only [h.2,hle (D.c y) y,
      mul_le_of_le_one_left (norm_nonneg (f (D.c y) y)) (D.wb y).2]
  intro hy
  rw [hy,one_mul,he] at h
  have hlow := (mass_est hm hn (D.c y) y).2 R (δ/M) (D.near y) hR hδ
  have hy' := mul_le_mul_of_nonneg_right hlow (Fnn x (sphereIsoEquiv T (u (D.c y) y)))
  have hcost := mul_le_mul_of_nonneg_left (hx (sphereIsoEquiv T (u (D.c y) y)))
    (show 0 ≤ δ/M by positivity)
  rw [div_mul_cancel₀ _ hM'.ne'] at hcost
  linarith only [h.1,hy',hcost]

end GLim
end
