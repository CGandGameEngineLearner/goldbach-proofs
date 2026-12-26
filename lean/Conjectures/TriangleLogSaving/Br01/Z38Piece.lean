import Conjectures.TriangleLogSaving.Br01.Z17Tone
import Conjectures.TriangleLogSaving.Br01.Z19RayTime
import Conjectures.TriangleLogSaving.Br01.Z02Absorb

section PartPiece
noncomputable section
namespace Osc
open Complex Filter Topology
open scoped ComplexConjugate

def flat (j T l : ℝ) (z : ℂ) : ℂ :=
  (bell (z.re-j):ℂ) * (bell (z.re/T):ℂ) * (cut (l*z.im):ℂ)

def piece (j T l : ℝ) (z : ℂ) := flat j T l z * tone l z

def diag (j T l : ℝ) (z : ℂ) : ℂ :=
  (bell (z.re-j):ℂ) * ((bell (z.re/T):ℂ) * (cut (l*z.im):ℂ)) ^ 2 *
    tone l z * conj (tone l z)

def smoothBudget (l : ℝ) := 10^18*l^8

variable {T l : ℝ}

lemma flat_mild (j : ℝ) (hT : 1 ≤ T) (hl : 1 ≤ l) :
    Mild (flat j T l) (200000*l^2) := by
  have h₀ := track_mild reCLM abs_re_le_norm le_rfl (a := 1) (by norm_num) (-j)
  have h₁ := track_mild reCLM abs_re_le_norm le_rfl (a := T⁻¹)
    (by rw [abs_inv,abs_of_pos (zero_lt_one.trans_le hT)]; exact inv_le_one_of_one_le₀ hT) 0
  have h₂ := cut_mild imCLM abs_im_le_norm hl (a := l)
    (abs_le.mpr ⟨by linarith,le_rfl⟩) 0
  have he := ((h₀.mul h₁).mul h₂).weak (show _ ≤ 200000*l^2 by nlinarith [sq_nonneg l])
  unfold flat
  simp only [track,reCLM_apply,imCLM_apply,one_mul,add_zero,← sub_eq_add_neg] at he
  simpa only [div_eq_inv_mul] using he

def flatD (j T l : ℝ) (z : ℂ) := flat j T l z *
  ((bell (z.re/T):ℂ) * (cut (l*z.im):ℂ))

lemma flatD_mild (j : ℝ) (hT : 1 ≤ T) (hl : 1 ≤ l) :
    Mild (flatD j T l) (3000000000*l^4) := by
  have h₁ := track_mild reCLM abs_re_le_norm le_rfl (a := T⁻¹)
    (by rw [abs_inv,abs_of_pos (zero_lt_one.trans_le hT)]; exact inv_le_one_of_one_le₀ hT) 0
  have h₂ := cut_mild imCLM abs_im_le_norm hl (a := l)
    (abs_le.mpr ⟨by linarith,le_rfl⟩) 0
  have he := ((flat_mild j hT hl).mul (h₁.mul h₂)).weak (show _ ≤ 3000000000*l^4 by
    nlinarith [show 0 ≤ l^4 by positivity])
  unfold flatD
  simp only [track,reCLM_apply,imCLM_apply,add_zero] at he
  simpa only [div_eq_inv_mul] using he

lemma flat_supp (j T l : ℝ) : tsupport (flat j T l) ⊆
    {z : ℂ | |z.re-j| ≤ 1} ∩ band l := by
  apply closure_minimal _ ((isClosed_le (continuous_re.sub continuous_const).abs
    continuous_const).inter (band_closed l))
  intro z hz
  constructor
  · by_contra hh
    change ¬ |z.re-j| ≤ 1 at hh
    exact hz (by simp [flat,bell_off (not_le.mp hh).le])
  by_contra hh
  exact hz (by simp [flat,cut_off (not_le.mp hh).le])

lemma tile_of_flat {j : ℝ} (hl : 2 ≤ l) : tsupport (flat j T l) ⊆ tile j 1 := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := flat_supp j T l hz
  refine ⟨h₁,?_⟩
  change |l*z.im| ≤ 2 at h₂
  rw [abs_mul,abs_of_pos (by linarith : 0 < l)] at h₂
  nlinarith [abs_nonneg z.im]
end Osc
end
end PartPiece

section PartSmoothPiece
noncomputable section
namespace Osc
open Complex Filter Topology
open scoped ComplexConjugate

variable {T l : ℝ}
lemma smoothBudget_one (hl : 1 ≤ l) : 1 ≤ smoothBudget l := by
  unfold smoothBudget
  linarith [one_le_pow₀ hl (n := 8)]

lemma smoothBudget_pw (hl : 1 ≤ l) (k : ℕ) (hk : k ≤ 8) (c : ℝ) (hc : c ≤ 10^18) :
    c*l^k ≤ smoothBudget l :=
  mul_le_mul hc (pow_le_pow_right₀ hl hk) (by have := zero_lt_one.trans_le hl; positivity) (by norm_num)

lemma piece_mild (j : ℝ) (hT : 1 ≤ T) (hl : 1 ≤ l) :
    Mild (piece j T l) (smoothBudget l) := by
  have hx := (flat_mild j hT hl).tone hl ((flat_supp j T l).trans Set.inter_subset_right)
  apply hx.weak
  exact le_trans (le_of_eq (by ring)) (smoothBudget_pw hl 3 (by decide) 7200000 (by norm_num))

lemma diag_mild (j : ℝ) (hT : 1 ≤ T) (hl : 1 ≤ l) :
    Mild (diag j T l) (smoothBudget l) := by
  have hs : tsupport (flatD j T l) ⊆ band l := by
    refine Set.Subset.trans ?_ ((flat_supp j T l).trans Set.inter_subset_right)
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    exact subset_tsupport _ (show flat j T l z ≠ 0 from
      fun h => hz (by simp [flatD,h]))
  have h₀ := (flatD_mild j hT hl).tone hl hs
  have h₁ := h₀.dual hl (by
    apply closure_minimal _ (band_closed l)
    intro z hz
    exact hs (subset_tsupport _ (show flatD j T l z ≠ 0 from
      fun h => hz (by simp [h]))))
  rw [show diag j T l = fun z => flatD j T l z*tone l z*conj (tone l z) by
    ext1 z; unfold diag flatD flat;ring]
  exact h₁.weak ((le_of_eq (by ring)).trans
    (smoothBudget_pw hl 7 (by decide) 7776000000000 (by norm_num)))

lemma piece_sup (j T l : ℝ) : tsupport (piece j T l) ⊆ tsupport (flat j T l) := by
  apply closure_mono
  intro z hz
  exact fun h => hz (by unfold piece; rw [h,zero_mul])

lemma diag_sup (j T l : ℝ) : tsupport (diag j T l) ⊆ tsupport (flat j T l) := by
  apply closure_mono
  intro z hz
  exact fun h => hz (by
    rw [diag,show (bell (z.re-j):ℂ) * ((bell (z.re/T):ℂ) * (cut (l*z.im):ℂ)) ^ 2 =
      flat j T l z * ((bell (z.re/T):ℂ)*(cut (l*z.im):ℂ)) by unfold flat; ring]
    rw [h];ring)

lemma piece_test (j : ℝ) (hT : 1 ≤ T) (hl : 2 ≤ l) :
    Test (tile j 4) (piece j T l) (smoothBudget l) :=
  (piece_mild j hT (by linarith)).test (tile_comp _ _)
    ((piece_sup j T l).trans ((tile_of_flat hl).trans (tile_inner (by norm_num))))
    (smoothBudget_one (by linarith))

lemma diag_test (j : ℝ) (hT : 1 ≤ T) (hl : 2 ≤ l) :
    Test (tile j 4) (diag j T l) (smoothBudget l) :=
  (diag_mild j hT (by linarith)).test (tile_comp _ _)
    ((diag_sup j T l).trans ((tile_of_flat hl).trans (tile_inner (by norm_num))))
    (smoothBudget_one (by linarith))
end Osc
end
end PartSmoothPiece

section PartWindow
noncomputable section
namespace Osc
open Complex
open scoped ComplexConjugate

def localBell (j : ℝ) (z : ℂ) := (bell (z.re-j) : ℂ)
def wideBell (T : ℝ) (z : ℂ) := (bell (z.re/T) : ℂ)
def taper (l : ℝ) (z : ℂ) := (cut (l*z.im) : ℂ)
def cutSlope (x : ℝ) := edge x + edge (x-1) + edge (x+1)

lemma localBell_eq (j : ℝ) : localBell j = track reCLM 1 (-j) := by
  ext1 z;simp [localBell,track,sub_eq_add_neg]
lemma wideBell_eq (T : ℝ) : wideBell T = track reCLM T⁻¹ 0 := by
  ext1 z;simp [wideBell,track,div_eq_inv_mul]

lemma localBell_mild (j : ℝ) : Mild (localBell j) 16 := by
  simpa [localBell_eq,sub_eq_add_neg] using
    track_mild reCLM abs_re_le_norm le_rfl (a := 1) (by norm_num) (-j)
lemma wideBell_mild {T : ℝ} (ht : 1 ≤ T) : Mild (wideBell T) 16 := by
  have h := track_mild reCLM abs_re_le_norm le_rfl (a := T⁻¹)
    (by rw [abs_inv,abs_of_pos (zero_lt_one.trans_le ht)]; exact inv_le_one_of_one_le₀ ht) 0
  simpa [wideBell_eq,div_eq_inv_mul] using h
lemma taper_mild {l : ℝ} (hl : 1 ≤ l) : Mild (taper l) (48*l^2) := by
  simpa using! cut_mild imCLM abs_im_le_norm hl (a := l)
    (abs_le.mpr ⟨by linarith,le_rfl⟩) 0

lemma localBell_bar (j : ℝ) (z : ℂ) : barD (localBell j) z = edge (z.re-j) := by
  have h := congrFun (bar_track reCLM 1 (-j)) z
  simpa [localBell_eq,sub_eq_add_neg,markAxis] using h
lemma wideBell_bar (T : ℝ) (z : ℂ) : barD (wideBell T) z = (edge (z.re/T) : ℂ) / T := by
  have h := congrFun (bar_track reCLM T⁻¹ 0) z
  simpa [wideBell_eq,div_eq_inv_mul,markAxis] using h

lemma plus_bar {f g : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (z : ℂ) :
    barD (fun w => f w + g w) z = barD f z + barD g z := by
  change barD (f+g) z = _
  rw [barD_of_has ((hf.differentiable one_ne_zero z).hasFDerivAt.add
    (hg.differentiable one_ne_zero z).hasFDerivAt)]
  simp [barD];ring

lemma taper_bar {l : ℝ} (hl : 1 ≤ l) (z : ℂ) :
    barD (taper l) z = I*l*(cutSlope (l*z.im):ℂ) := by
  have he : taper l = fun w => track imCLM l 0 w + track imCLM l (-1) w + track imCLM l 1 w := by
    ext1 w;simp [taper,track,cut_eq,sub_eq_add_neg]
  have h := track_mild imCLM abs_im_le_norm hl (a := l) (abs_le.mpr ⟨by linarith,le_rfl⟩)
  rw [he,plus_bar ((h 0).sm.add (h (-1)).sm) (h 1).sm,plus_bar (h 0).sm (h (-1)).sm,
    bar_track,bar_track,bar_track]
  simp [markAxis,cutSlope,sub_eq_add_neg];ring

lemma cutSlope_le (x : ℝ) : |cutSlope x| ≤ 6 := by
  unfold cutSlope
  linarith [abs_add_le (edge x) (edge (x-1)),abs_add_le (edge x + edge (x-1)) (edge (x+1)),
    edge_abs x,edge_abs (x-1),edge_abs (x+1)]
end Osc
end
end PartWindow

section PartBright
noncomputable section
namespace Osc
open Complex
open scoped ComplexConjugate

structure Bright (l : ℝ) (f : ℂ → ℂ) (A : ℝ) : Prop where
  nn : 0 ≤ A
  sm : ContDiff ℝ 1 f
  val : ∀ z ∈ band l, ‖f z‖ ≤ A
  slope : ∀ z ∈ band l, ‖barD f z‖ ≤ A*l

variable {l T A B : ℝ} {f g : ℂ → ℂ}
lemma Bright.mul (h : Bright l f A) (k : Bright l g B) :
    Bright l (fun z => f z * g z) (2*A*B) := by
  have hp := mul_nonneg h.nn k.nn
  refine ⟨by linarith,h.sm.mul k.sm,fun z hz => ?_,fun z hz => ?_⟩
  · exact (Jet.bound_mul (h.val _ hz) (k.val _ hz)).trans (by linarith)
  rw [barD_mul (h.sm.differentiable one_ne_zero z) (k.sm.differentiable one_ne_zero z)]
  exact (Jet.bound_add (Jet.bound_mul (h.slope _ hz) (k.val _ hz))
    (Jet.bound_mul (h.val _ hz) (k.slope _ hz))).trans_eq (by ring)

lemma Bright.of_mild (hl : 1 ≤ l) (hf : Mild f A) : Bright l f A :=
  ⟨hf.val.nn,hf.sm,fun z _ => hf.val.sup z,fun z _ =>
    (hf.bar.sup z).trans (le_mul_of_one_le_right hf.val.nn hl)⟩

lemma bright_taper (hl : 1 ≤ l) : Bright l (taper l) 6 := by
  refine ⟨by norm_num,(taper_mild hl).sm,fun z _ => ?_,fun z _ => ?_⟩
  · rw [taper,norm_real,Real.norm_eq_abs,abs_of_nonneg (cut_nn _)]
    linarith [cut_le (l*z.im)]
  rw [taper_bar hl,norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans_le hl),norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (cutSlope_le _) (by linarith)

lemma bright_tone (hl : 1 ≤ l) : Bright l (tone l) 9 := by
  refine ⟨by norm_num,by unfold tone;fun_prop,fun z => tone_norm,fun z _ => ?_⟩
  rw [tone_bar,Pi.zero_apply,norm_zero];linarith

lemma bright_dual (hl : 1 ≤ l) : Bright l (fun z => conj (tone l z)) 18 := by
  refine ⟨by norm_num, conjCLE.contDiff.comp (bright_tone hl).sm,fun z hz => ?_,fun z hz => ?_⟩
  · rw [norm_conj];linarith [tone_norm hz]
  change ‖barD (conj ∘ tone l) z‖ ≤ _
  rw [dual_bar,norm_mul,norm_mul,norm_conj,norm_conj,norm_mul,norm_I,one_mul,norm_real,
    Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hl)]
  norm_num
  nlinarith [tone_norm hz]

lemma bright_global (h : Bright l f A) (hs : tsupport f ⊆ band l) (z : ℂ) :
    ‖barD f z‖ ≤ A*strip l z := by
  by_cases hz : z ∈ band l
  · rw [strip_on hz];exact h.slope z hz
  rw [barD_vanish (mt (@hs z) hz),norm_zero,strip_off hz,mul_zero]
end Osc
end
end PartBright
