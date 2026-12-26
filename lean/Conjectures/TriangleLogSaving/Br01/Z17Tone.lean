import Conjectures.TriangleLogSaving.Br01.Z16Meas

section PartTone
noncomputable section
namespace Osc
open Complex
open scoped ComplexConjugate

def band (l : ℝ) := {z : ℂ | |l*z.im| ≤ 2}
def tone (l : ℝ) (z : ℂ) := Complex.exp (I*l*z)

lemma band_closed (l : ℝ) : IsClosed (band l) :=
  isClosed_le (continuous_const.mul continuous_im).abs continuous_const

lemma band_convex {l : ℝ} (hl : 0 < l) : Convex ℝ (band l) := by
  rw [show band l = {z : ℂ | -2/l ≤ z.im} ∩ {z : ℂ | z.im ≤ 2/l} by
    ext z
    change |l*z.im| ≤ 2 ↔ -2/l ≤ z.im ∧ z.im ≤ 2/l
    rw [abs_le,div_le_iff₀ hl,le_div_iff₀ hl,mul_comm l]]
  exact (convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _)

lemma tone_der (l : ℝ) (z : ℂ) : HasDerivAt (tone l) (tone l z * (I*l)) z := by
  unfold tone
  simpa using (((hasDerivAt_id' z).const_mul (I*l)).cexp)

lemma tone_norm {l : ℝ} {z : ℂ} (hz : z ∈ band l) : ‖tone l z‖ ≤ 9 := by
  rw [tone,norm_exp]
  have h₀ : (I*l*z).re ≤ 2 := by
    change |l*z.im| ≤ 2 at hz
    simp
    linarith [(abs_le.mp hz).1]
  have hh := Real.exp_one_lt_three
  apply (Real.exp_le_exp.mpr h₀).trans
  rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_pos 1]

lemma tone_bar (l : ℝ) : barD (tone l) = 0 :=
  funext fun z => barD_holo (tone_der l z).differentiableAt

lemma dual_bar (l : ℝ) : barD (conj ∘ tone l) =
    fun z => 2*conj (I*l)*conj (tone l z) := by
  ext1 z
  have hh := (conjCLE.hasFDerivAt (x := tone l z)).comp z
    ((tone_der l z).hasFDerivAt.restrictScalars ℝ)
  change barD (conjCLE ∘ tone l) z = _
  rw [barD_of_has hh]
  simp [smul_eq_mul]
  ring_nf
  simp
  ring

variable {l A : ℝ} {f : ℂ → ℂ}

lemma tone_on (hl : 1 ≤ l) : On (band l) (tone l) (9*l) := by
  have hp := zero_lt_one.trans_le hl
  refine ⟨by positivity,fun z hz => (tone_norm hz).trans (by linarith), fun z hz w hw => ?_⟩
  refine (band_convex hp).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (tone_der l x).differentiableAt) ?_ hw hz
  intro x hx
  rw [(tone_der l x).deriv,norm_mul,norm_mul,norm_I,norm_real,Real.norm_eq_abs,
    abs_of_pos hp,one_mul]
  exact mul_le_mul_of_nonneg_right (tone_norm hx) hp.le

lemma Mild.tone (hf : Mild f A) (hl : 1 ≤ l) (hs : tsupport f ⊆ band l) :
    Mild (fun z => f z * Osc.tone l z) (4*A*(9*l)) := by
  refine hf.paste hs (by unfold Osc.tone;fun_prop) (tone_on hl) ?_
  rw [tone_bar]
  exact ⟨by linarith,fun z _ => by rw [Pi.zero_apply,norm_zero];linarith,fun z hz w hw => by
    simp only [Pi.zero_apply,sub_zero,norm_zero]
    exact mul_nonneg (by linarith) (norm_nonneg _)⟩

lemma Mild.dual (hf : Mild f A) (hl : 1 ≤ l) (hs : tsupport f ⊆ band l) :
    Mild (fun z => f z * conj (Osc.tone l z)) (4*A*(18*l^2)) := by
  have hp := zero_lt_one.trans_le hl
  refine hf.paste (g := conj ∘ Osc.tone l) hs
    (conjCLE.contDiff.comp (by unfold Osc.tone;fun_prop))
    ((tone_on hl).conj.weak (by nlinarith)) ?_
  rw [dual_bar]
  apply ((tone_on hl).conj.const_mul _).weak
  rw [norm_mul,norm_conj,norm_mul,norm_I,norm_real,Real.norm_eq_abs,abs_of_pos hp]
  norm_num
  linarith
end Osc
end
end PartTone

section PartTile
noncomputable section
namespace Osc
open Complex MeasureTheory Filter Topology

def tile (j r : ℝ) := {z : ℂ | |z.re - j| ≤ r ∧ |z.im| ≤ r}
def planeCost := 1 + (volume : Measure ℂ).real (Metric.closedBall 0 8)
lemma planeCost_one : 1 ≤ planeCost := le_add_of_nonneg_right measureReal_nonneg

lemma tile_ball (j r : ℝ) : tile j r ⊆ Metric.closedBall (j:ℂ) (2*r) := by
  intro z hz
  rw [Metric.mem_closedBall,dist_eq_norm]
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,sub_im,ofReal_re,ofReal_im,sub_zero]
  linarith [hz.1,hz.2]

lemma tile_comp (j r : ℝ) : IsCompact (tile j r) :=
  (isCompact_closedBall _ _).of_isClosed_subset
    ((isClosed_le (continuous_re.sub continuous_const).abs continuous_const).inter
      (isClosed_le continuous_im.abs continuous_const)) (tile_ball j r)

lemma tile_vol (j : ℝ) : volume.real (tile j 4) ≤ planeCost := by
  apply (measureReal_mono (tile_ball j 4) (isCompact_closedBall _ _).measure_lt_top.ne).trans
  unfold planeCost Measure.real
  rw [Measure.addHaar_closedBall_center,show (2:ℝ)*4=8 by norm_num]
  exact le_add_of_nonneg_left zero_le_one

lemma tile_inner {j r s : ℝ} (h : r < s) : tile j r ⊆ interior (tile j s) := by
  intro z hz
  have he : IsOpen {w : ℂ | |w.re-j| < s ∧ |w.im| < s} :=
    (isOpen_lt (continuous_re.sub continuous_const).abs continuous_const).inter
      (isOpen_lt continuous_im.abs continuous_const)
  have hu : {w : ℂ | |w.re-j| < s ∧ |w.im| < s} ⊆ tile j s := fun w hw => ⟨hw.1.le,hw.2.le⟩
  exact interior_maximal hu he ⟨hz.1.trans_lt h,hz.2.trans_lt h⟩

lemma cut_mild (l : ℂ →L[ℝ] ℝ) (hl : ∀ z, |l z| ≤ ‖z‖)
    {A a : ℝ} (hA : 1 ≤ A) (ha : |a| ≤ A) (c : ℝ) :
    Mild (fun z => (cut (a*l z+c):ℂ)) (48*A^2) := by
  have h₀ := track_mild l hl hA ha
  have hh := ((h₀ c).add (h₀ (c-1))).add (h₀ (c+1))
  simp only [cut_eq,ofReal_add,add_assoc]
  simp only [track,← add_sub_assoc,add_assoc] at hh
  exact hh.weak (by linarith)

def cover (j : ℝ) (z : ℂ) := (cut (z.re - j):ℂ)*(cut z.im:ℂ)

lemma cover_mild (j : ℝ) : Mild (cover j) 10000 := by
  have hc := (cut_mild reCLM abs_re_le_norm le_rfl (a := 1) (by norm_num) (-j)).mul
    (cut_mild imCLM abs_im_le_norm le_rfl (a := 1) (by norm_num) 0)
  unfold cover
  simpa [sub_eq_add_neg] using hc.weak (show _ ≤ (10000:ℝ) by norm_num)

lemma cover_supp (j : ℝ) : tsupport (cover j) ⊆ tile j 2 := by
  apply closure_minimal _ (tile_comp j 2).isClosed
  intro z hz
  by_contra hn
  apply hz
  change ¬ (|z.re-j| ≤ 2 ∧ |z.im| ≤ 2) at hn
  by_cases hx : |z.re-j| ≤ 2
  · simp [cover,cut_off (not_le.mp (fun hh => hn ⟨hx,hh⟩)).le]
  simp [cover,cut_off (not_le.mp hx).le]

lemma cover_test (j : ℝ) : Test (tile j 4) (cover j) 10000 :=
  (cover_mild j).test (tile_comp _ _) ((cover_supp j).trans (tile_inner (by norm_num))) (by norm_num)

lemma cover_nn (j : ℝ) (z : ℂ) : 0 ≤ (cover j z).re := by
  simp only [cover,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (cut_nn _) (cut_nn _)

lemma cover_eq {j : ℝ} {z : ℂ} (hz : z ∈ tile j 1) : cover j z = 1 := by
  simp [cover,cut,hz.1,hz.2]
end Osc
end
end PartTile

section PartRays
noncomputable section
namespace Osc
open MeasureTheory Filter Complex

abbrev Ray := ℂ × ℝ × ℝ × ℝ
def rays (j R : ℝ) : Measure Ray := (volume.restrict (tile j 4)).prod
  ((volume.restrict (Set.Icc 0 R)).prod gau2)

instance tile_fin (j : ℝ) : IsFiniteMeasure (volume.restrict (tile j 4)) :=
  ⟨by simp [(tile_comp j 4).measure_lt_top]⟩
instance rays_fin (j R : ℝ) : IsFiniteMeasure (rays j R) := by unfold rays;infer_instance

def front (f : ℂ → ℂ) (p : Ray) := -barD f p.1 / mass * spear p.2.2
def note (r : ℝ) (F : ℂ → ℂ) (p : Ray) :=
  osc p.2.1 p.2.2 ((r:ℂ)*F p.1) ((r:ℂ)*deriv F p.1)
def scan (f : ℂ → ℂ) (r : ℝ) (F : ℂ → ℂ) (p : Ray) := front f p * note r F p

variable {j R r A : ℝ} {f F : ℂ → ℂ}
lemma rays_ae (j R : ℝ) : ∀ᵐ p ∂rays j R, p.1 ∈ tile j 4 ∧ p.2.1 ∈ Set.Icc 0 R :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (tile_comp j 4).measurableSet)).and
    (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Icc)))

lemma rays_formula {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : Ray → E} (hi : Integrable g (rays j R)) :
    (∫ p, g p ∂rays j R) =
    ∫ z in tile j 4, ∫ t in Set.Icc 0 R, ∫ u, g (z,t,u) ∂gau2 := by
  unfold rays at hi ⊢
  rw [integral_prod _ hi]
  exact integral_congr_ae (hi.prod_right_ae.mono fun z hz => integral_prod _ hz)

lemma osc_ct : Continuous (fun p : (ℝ × ℝ × ℝ) × ℂ × ℂ =>
    osc p.1.1 p.1.2 p.2.1 p.2.2) := by unfold osc cis proj; fun_prop

lemma front_ct (hs : ContDiff ℝ 1 f) : Continuous (front f) := by
  have hb := barD_cont hs
  unfold front spear
  fun_prop

lemma scan_size (h : Test (tile j 4) f A) (p : Ray) (hz : p.1 ∈ tile j 4)
    {B : ℝ} (hb : ‖deriv F p.1‖ ≤ B) (r : ℝ) :
    ‖scan f r F p‖ ≤ (A/mass*2*|r| * B)*‖p.2.2‖ := by
  rw [scan,note,norm_mul,osc_norm,norm_mul,front,norm_mul,norm_div,norm_neg,norm_real,
    Real.norm_eq_abs,abs_of_pos mass_pos,norm_real,Real.norm_eq_abs]
  have ha := h.nn
  have hm := mass_pos
  exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (h.bound _ hz) hm.le)
      (spear_le _) (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (by positivity) (by positivity)).trans_eq (by ring)

lemma rays_lp (j R : ℝ) : MemLp (fun p : Ray => ‖p.2.2‖) 2 (rays j R) := by
  have hi : MemLp id 2 gau2 := by
    apply (integrable_norm_rpow_iff (f := id) (by fun_prop) (by norm_num : (2:ENNReal) ≠ 0)
      (by norm_num)).mp
    simpa using gau2_mom 2
  exact (hi.norm.comp_snd (volume.restrict (Set.Icc 0 R))).comp_snd (volume.restrict (tile j 4))
end Osc
end
end PartRays
