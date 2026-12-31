import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Induction
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Fourier
-- SPDX-License-Identifier: Apache-2.0

/-! ### MixDeriv -/

/-! Uniform derivative bounds on a fixed compact set under multiplication and composition. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open scoped Nat

/-- A bound on derivatives through a specified order on the fixed compact support. -/
def localDerivs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : Space → E) (B : ℝ) :=
  ∀ j ≤ n, ∀ x ∈ tsupport bump, ‖iteratedFDeriv ℝ j f x‖ ≤ B

variable {n : ℕ} {A B : ℝ}

theorem fixed_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ localDerivs n f B := by
  have hc := bump.hasCompactSupport
  have hs (j : ℕ) := IsCompact.exists_bound_of_continuousOn hc
    (hf.continuous_iteratedFDeriv (m:=j) (by simp)).continuousOn
  choose b hb using hs
  let B := ∑ j ∈ range (n+1), |b j|
  have hu : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1+B, by linarith, fun j hj x hx => ?_⟩
  exact (hb j x hx).trans ((le_abs_self _).trans ((single_le_sum
    (f:=fun j => |b j|) (fun _ _ => abs_nonneg _) (mem_range_succ_iff.mpr hj)).trans
      (le_add_of_nonneg_left zero_le_one)))

theorem localDerivs.mul {f g : Space → ℂ} (hf : localDerivs n f A)
    (hg : localDerivs n g B) (hf' : ContDiff ℝ ∞ f) (hg' : ContDiff ℝ ∞ g)
    (ha : 0 ≤ A) (hb : 0 ≤ B) :
    localDerivs n (fun x => f x*g x) (2^n*A*B) := by
  intro j hj x hx
  refine (norm_iteratedFDeriv_mul_le hf' hg' x (n:=j) (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ range (j+1), (j.choose i:ℝ) * A * B := by
      refine sum_le_sum fun i hi => ?_
      have hh := (mem_range_succ_iff.mp hi).trans hj
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hf i hh x hx) (Nat.cast_nonneg _))
        (hg (j-i) ((Nat.sub_le j i).trans hj) x hx) (norm_nonneg _) (by positivity)
    _ = 2^j*A*B := by
      rw [←sum_mul,←sum_mul,←Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := by gcongr; norm_num

theorem localDerivs.compose {f : Space → ℝ} {g : ℝ → ℂ} (hf : localDerivs n f A)
    (hf' : ContDiff ℝ ∞ f) (hg' : ContDiff ℝ ∞ g)
    (ha : 1 ≤ A) (hb : 0 ≤ B) (hg : ∀ j ≤ n, ∀ x, ‖iteratedDeriv j g x‖ ≤ B) :
    localDerivs n (fun x => g (f x)) ((n.factorial : ℝ)*B*A^n) := by
  intro j hj x hx
  have h₁ (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i g (f x)‖ ≤ B := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hg _ (hi.trans hj) _
  have h₂ (i : ℕ) (h : 1 ≤ i) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i f x‖ ≤ A^i :=
    (hf i (hi.trans hj) x hx).trans (le_self_pow₀ ha (by omega))
  exact (norm_iteratedFDeriv_comp_le hg' hf' (by simp : (j:ℕ∞ω) ≤ ∞) x h₁ h₂).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hj)) hb)
      (pow_le_pow_right₀ ha hj) (pow_nonneg (zero_le_one.trans ha) _) (by positivity))

/-- All derivative bounds in the single denominator variable. -/
structure Profile (W : ℕ → ℝ) (f : ℝ → ℂ) : Prop where
  sm : ContDiff ℝ ∞ f
  bound : ∀ j, ∀ x, ‖iteratedDeriv j f x‖ ≤ W j
  supp : ∀ x ∉ Set.Icc (1:ℝ) 2, f x = 0

def totalW (n : ℕ) (W : ℕ → ℝ) := 1 + ∑ i ∈ range (n+1), |W i|

lemma totalW_pos (n : ℕ) (W : ℕ → ℝ) : 0 < totalW n W := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)

lemma Profile.cap {W : ℕ → ℝ} {f : ℝ → ℂ} (h : Profile W f) (j : ℕ) (hj : j ≤ n)
    (x : ℝ) : ‖iteratedDeriv j f x‖ ≤ totalW n W :=
  (h.bound _ _).trans ((le_abs_self _).trans ((single_le_sum (f:=fun i => |W i|)
    (fun _ _ => abs_nonneg _) (mem_range_succ_iff.mpr hj)).trans
      (le_add_of_nonneg_left zero_le_one)))

end MovingPlane.Average
end

/-! ### MixSymbol -/

/-! A family of compactly supported weights incorporating the archimedean phase. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

def ribbon (x : ℝ) := Real.smoothTransition (6-4*x)

lemma ribbon_small {x : ℝ} (hx : 5/4 ≥ x) : ribbon x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma ribbon_large {x : ℝ} (hx : 3/2 ≤ x) : ribbon x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma ribbon_sm : ContDiff ℝ ∞ ribbon := Real.smoothTransition.contDiff.comp (by fun_prop)
lemma ribbon_pos (x : ℝ) : 0 ≤ ribbon x := Real.smoothTransition.nonneg _
lemma ribbon_max (x : ℝ) : ribbon x ≤ 1 := Real.smoothTransition.le_one _

def time (p : Space) := p 5 / guard (ratio p)
lemma time_sm : ContDiff ℝ ∞ time := gd (pr 5) ratio_sm

def pulse (c x : ℝ) := osc (c*x)
lemma pulse_sm (c : ℝ) : ContDiff ℝ ∞ (pulse c) :=
  (osc_smooth.of_le le_top).comp (contDiff_const.mul contDiff_id)

lemma pulse_bound {Y c : ℝ} (hY : 1 ≤ Y) (hc : |c| ≤ Y) {n j : ℕ} (hj : j ≤ n)
    (x : ℝ) : ‖iteratedDeriv j (pulse c) x‖ ≤ 8^n*Y^n := by
  have he : ‖iteratedDeriv j (pulse c) x‖ = (2*Real.pi*|c|)^j :=
    Bfi47.phase_deriv j c x
  rw [he, ←mul_pow]
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul (by linarith [Real.pi_lt_four])
    hc (abs_nonneg _) (by norm_num)) j).trans (pow_le_pow_right₀ (by linarith) hj)

def design (p : Space) : ℂ :=
  ((bump p * ribbon (p 0) * ratio p : ℝ):ℂ) * osc (drift p)
lemma design_sm : ContDiff ℝ ∞ design :=
  (Complex.ofRealCLM.contDiff.comp ((bump.contDiff.mul
    (ribbon_sm.comp (pr 0))).mul ratio_sm)).mul ((osc_smooth.of_le le_top).comp drift_sm)

def piece (c : ℝ) (f : ℝ → ℂ) (p : Space) :=
  design p * f (ratio p) * pulse c (time p)

lemma piece_sm (c : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (piece c f) :=
  (design_sm.mul (hf.comp ratio_sm)).mul ((pulse_sm _).comp time_sm)

lemma piece_support (c : ℝ) (f : ℝ → ℂ) : tsupport (piece c f) ⊆ tsupport bump := by
  apply closure_mono
  intro p hp
  exact fun h => hp (by simp [piece,design,show bump p = 0 from h])

lemma piece_compact (c : ℝ) (f : ℝ → ℂ) : HasCompactSupport (piece c f) :=
  IsCompact.of_isClosed_subset bump.hasCompactSupport (isClosed_tsupport _) (piece_support ..)

def symbol (c : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : 𝓢(Space,ℂ) :=
  (piece_compact c f).toSchwartzMap (piece_sm c hf)

theorem symbol_bound (W : ℕ → ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Y c : ℝ) {f : ℝ → ℂ}, 1 ≤ Y → |c| ≤ Y →
      (hf : Profile W f) → localDerivs n (symbol c hf.sm) (K*Y^n) := by
  obtain ⟨A,hA,h₁⟩ := fixed_bound ratio_sm n
  obtain ⟨B,hB,h₂⟩ := fixed_bound time_sm n
  obtain ⟨C,hC,h₃⟩ := fixed_bound design_sm n
  have ht := totalW_pos n W
  have hn : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨2^n * (2^n*C*(n.factorial*totalW n W*A^n)) *
    (n.factorial*8^n*B^n),by positivity,?_⟩
  intro Y c f hY hc hf
  have h₄ := h₁.compose ratio_sm hf.sm hA ht.le hf.cap
  have h₅ := h₂.compose time_sm (pulse_sm c) hB (B:=8^n*Y^n) (by positivity)
    (fun _ hj => pulse_bound hY hc hj)
  have he := (h₃.mul h₄ design_sm (hf.sm.comp ratio_sm) (by positivity) (by positivity)).mul
    h₅ (design_sm.mul (hf.sm.comp ratio_sm)) ((pulse_sm _).comp time_sm)
    (by positivity) (by positivity)
  convert he using 1
  · rfl
  ring

end MovingPlane.Average
end

/-! ### MixRibbon -/

/-! A subrectangle of fixed relative measure avoids both edges of the determinant cutoff. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

def innerFace (U : Strip) (i : Bool) : Set Row :=
  orient i ⁻¹' (Set.Icc U.P (5/4*U.P) ×ˢ Set.Icc 0 U.W)

lemma inner_meas (U : Strip) (i : Bool) : MeasurableSet (innerFace U i) :=
  (m_orient i).measurable (measurableSet_Icc.prod measurableSet_Icc)

lemma inner_sub (U : Strip) (i : Bool) : innerFace U i ⊆ U.face i :=
  fun _ h => ⟨⟨h.1.1,h.1.2.trans (by linarith [U.hp])⟩,h.2⟩

lemma inner_vol (U : Strip) (i : Bool) : volume.real (innerFace U i) = U.area/4 := by
  rw [innerFace,(m_orient i).measureReal_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change (volume.prod volume).real _ = _
  rw [measureReal_prod_prod,Real.volume_real_Icc_of_le (by linarith [U.hp]),
    Real.volume_real_Icc_of_le U.hw.le,Strip.area]
  ring

def shade (a : Edge) (y : Chart) := ribbon (wide a false y.2)
def light (a b : Edge) := ∫ y in a.rect b, shade a y

lemma light_ge (a b : Edge) : a.U.area*b.U.area/4 ≤ light a b := by
  let s := b.U.face true ×ˢ innerFace a.U false
  have hs : MeasurableSet s := (b.U.face_meas _).prod (inner_meas ..)
  have he : s ⊆ a.rect b := fun _ h => ⟨h.1,inner_sub _ _ h.2⟩
  have hv : volume.real s = a.U.area*b.U.area/4 := by
    change (volume.prod volume).real (_ ×ˢ _) = _
    rw [measureReal_prod_prod,Strip.face_volume,inner_vol]
    ring
  have hi : IntegrableOn (shade a) (a.rect b) := by
    have hm : Measurable (shade a) := ribbon_sm.continuous.measurable.comp
      (by unfold wide; have := (continuous_lead false).measurable; fun_prop)
    refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (a.rect_fin b))
      hm.aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
    rw [shade,Real.norm_eq_abs,abs_of_nonneg (ribbon_pos _)]
    exact ribbon_max _
  have hh : (∫ y in s, shade a y) = a.U.area*b.U.area/4 := by
    rw [setIntegral_congr_fun hs (g:=fun _ => (1:ℝ)),setIntegral_const,hv,smul_eq_mul,mul_one]
    intro y hy
    apply ribbon_small
    exact (div_le_iff₀ a.U.hp).mpr hy.2.1.2
  rw [←hh]
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ => ribbon_pos _) (Eventually.of_forall he)

lemma light_pos (a b : Edge) : 0 < light a b :=
  (div_pos (mul_pos a.U.area_pos b.U.area_pos) (by norm_num : (0:ℝ)<4)).trans_le (light_ge ..)

variable {a b : Edge} {Z : ℝ} {J : Column} {y : Chart}

lemma active_roof (h : Match a b Z) (hy : y ∈ J.live a b)
    (hr : J.c/Z ∈ Set.Icc (1:ℝ) 2) (hs : shade a y ≠ 0) : roof (J.index y) = 1 := by
  have ha : lead false y.2 ≤ 3/2*a.U.P :=
    (div_le_iff₀ a.U.hp).mp (le_of_not_ge (fun he => hs (ribbon_large he)))
  have hb := Strip.face_stock hy.1.1
  have hu := mul_le_mul hb.2.1 ha (Strip.face_stock hy.1.2).pos.le (by linarith [b.U.hp])
  have hn : 0 ≤ y.1.2*y.2.1 := mul_nonneg hy.1.1.2.1 hy.1.2.2.1
  simp only [lead,ite_true,Bool.false_eq_true,ite_false] at hu
  have hl := (one_le_div h.pos).mp hr.1
  have hf := (div_le_iff₀ h.pos).mp hr.2
  refine roof_one ⟨(le_div_iff₀ J.cp).mpr (by linarith only [(h.wedge_bounds hy.1).1,hf]),
    (div_le_iff₀ J.cp).mpr ?_⟩
  rw [wedge]
  linarith only [hu,hn,h.scale,hl,h.pos]

end MovingPlane.Average
end

/-! ### MixCoords -/

/-! The variable Fourier weight in normal coordinates reproduces both phase corrections. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open MovingPlane.Sep

def origin : Gauge := ⟨0,0,0,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
lemma bump_unit {p : Space} (hp : ∀ j, |p j| ≤ 64) : bump p = 1 := by
  have h : p ∈ Metric.closedBall (0:Space) bump.rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply le_of_sq_le_sq _ bump.rIn_pos.le
    rw [EuclideanSpace.norm_sq_eq]
    refine (sum_le_sum (g:=fun _ => (64:ℝ)^2) fun j _ => ?_).trans ?_
    · rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hp _) 2
    norm_num [bump]
  exact bump.one_of_mem_closedBall h

lemma normal_coords {x x' y y' z m n l a b r : ℝ}
    (hx : x ∈ Set.Icc (1:ℝ) 2) (hx' : x' ∈ Set.Icc (1:ℝ) 2)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hy' : y' ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (1:ℝ) 16) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (hn : n ∈ Set.Icc (0:ℝ) 1) (hl : l ∈ Set.Icc (0:ℝ) 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (he : (4*x*x'-l*y*y')/z = r)
    (f : ℝ → ℂ) (c : ℝ) (hf : ∀ x ∉ Set.Icc (1:ℝ) 2, f x = 0) :
    piece c f (point x x' y y' z m n l a b 0 0 0 1) =
    (ribbon x:ℂ)*(r:ℂ) * (f r * osc (c*m*r⁻¹)) * osc ((a*m*y'/x+b*n*y/x')/r) := by
  let g := origin
  have h₁ {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) : |w| ≤ 64 := by
    rw [abs_of_nonneg hw.1]; linarith only [hw.2]
  have h₂ {w : ℝ} (hw : w ∈ Set.Icc (1:ℝ) 2) : |w| ≤ 64 := by
    rw [abs_of_nonneg (zero_le_one.trans hw.1)]; linarith only [hw.2]
  have h₃ : |z| ≤ 64 := by
    rw [abs_of_nonneg (zero_le_one.trans hz.1)]; linarith only [hz.2]
  have h₄ : |g.q| ≤ 64 := by
    rw [abs_of_nonneg (by linarith only [g.hq.1])]; linarith only [g.hq.2]
  let p := point x x' y y' z m n l a b g.u g.v g.d g.q
  have hr : ratio p = r := by
    change (4*x*x'-l*y*y')/guard z = r
    rw [guard_eq (by linarith only [hz.1]),he]
  have hp : bump p = 1 := bump_unit (point_small (h₂ hx) (h₂ hx') (h₁ hy) (h₁ hy') h₃
    (h₁ hm) (h₁ hn) (h₁ hl) (ha.trans (by norm_num)) (hb.trans (by norm_num))
    (g.hu.trans (by norm_num)) (g.hv.trans (by norm_num)) (g.hd.trans (by norm_num)) h₄)
  change piece c f p = _
  rw [piece,design,hp,one_mul,time,hr]
  by_cases h : r ∈ Set.Icc (1:ℝ) 2
  · have hd : drift p = (a*m*y'/x+b*n*y/x')/r := by
      rw [drift,hr,guard_eq (x:=r) (by linarith only [h.1])]
      change (a*m*y'/guard x+b*n*y/guard x'-(0*m+0*n))/r = _
      rw [guard_eq (by linarith only [hx.1]),guard_eq (by linarith only [hx'.1])]
      ring
    rw [hd,pulse,guard_eq (x:=r) (by linarith only [h.1]),Complex.ofReal_mul]
    change (ribbon x:ℂ)*r*_ * _ * osc (c*(m/r)) = _
    rw [div_eq_mul_inv m r,←mul_assoc c]
    ring
  simp [hf r h]

set_option maxHeartbeats 700000 in
theorem piece_eval {a b : Edge} {Z : ℝ} (h : Match a b Z) {p : Site} (hp : p ∈ rangeOf a b)
    (f : ℝ → ℂ) (c : ℝ) (hf : ∀ x ∉ Set.Icc (1:ℝ) 2, f x = 0) :
    piece c f (coords a b Z origin p) =
    (ribbon (wide a false p.1.2):ℂ)*(frac Z p:ℂ) *
      (f (frac Z p) * osc (c*index a p.1.1*(frac Z p)⁻¹)) *
        (correction a false Z p * correction b true Z p) := by
  refine (normal_coords (wide_mem hp.1.2.1) (wide_mem hp.2.2.1)
    (thin_mem hp.1.2.1) (thin_mem hp.2.2.1) hp.1.2.2 (index_mem hp.1.1)
    (index_mem hp.2.1) (lean_mem h) (speed_abs h) (speed_abs h.symm) (frac_eq h p) f c hf).trans ?_
  rw [add_div,osc_add]
  rw [←drift_eq a b Z false p hp.1.1,←drift_eq b a Z true p hp.2.1]
  rfl

end MovingPlane.Average
end

/-! ### MixDecay -/

/-! A single integrable Fourier majorant for all the archimedean weights. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

def patchVol := 1 + volume.real (tsupport bump)
lemma patchVol_pos : 0 < patchVol := add_pos_of_pos_of_nonneg zero_lt_one measureReal_nonneg

variable {f : 𝓢(Space,ℂ)} {A : ℝ} {m n : ℕ}

lemma l1_estimate (h : localDerivs n f A) (ha : 0 ≤ A)
    (hs : tsupport (f : Space → ℂ) ⊆ tsupport bump) (hm : m ≤ n) :
    (∫ x, ‖iteratedFDeriv ℝ m (f : Space → ℂ) x‖) ≤ patchVol * A := by
  have ht : IsCompact (tsupport bump) := bump.hasCompactSupport
  have h₀ (x : Space) (hx : x ∉ tsupport bump) : ‖iteratedFDeriv ℝ m (f : Space → ℂ) x‖ = 0 :=
    norm_eq_zero.mpr (by_contra fun hn => hx (hs (support_iteratedFDeriv_subset m hn)))
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero h₀]
  have hi : Integrable (fun x => ‖iteratedFDeriv ℝ m (f : Space → ℂ) x‖) := by
    simpa only [pow_zero,one_mul] using f.integrable_pow_mul_iteratedFDeriv volume 0 m
  refine (setIntegral_mono_on hi.integrableOn
    (integrableOn_const (C:=A) ht.measure_lt_top.ne) ht.measurableSet (h m hm)).trans ?_
  rw [setIntegral_const, smul_eq_mul, patchVol]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ha

lemma decay_power (h : localDerivs n f A) (ha : 0 ≤ A)
    (hs : tsupport (f : Space → ℂ) ⊆ tsupport bump) (ξ : Space) :
    ‖ξ‖^n * ‖𝓕 f ξ‖ ≤ 2^n*((n+1:ℕ):ℝ) * (patchVol*A) := by
  have he := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K:=⊤) (N:=⊤)
    (f.smooth ⊤) (fun i j _ _ => f.integrable_pow_mul_iteratedFDeriv volume i j)
    (k:=0) (n:=n) le_top le_top ξ
  simp only [norm_iteratedFDeriv_zero, Nat.cast_zero,mul_zero,zero_add,pow_zero,
    one_mul,sum_product,range_one,sum_singleton] at he
  rw [SchwartzMap.fourier_coe]
  refine he.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s:=range (n+1)) (g:=fun _ => patchVol*A)
      (fun j hj => l1_estimate h ha hs (mem_range_succ_iff.mp hj))

def feeDecay (n : ℕ) := 2^(n-1)*(1+2^n*((n+1:ℕ):ℝ))*patchVol

lemma feeDecay_pos (n : ℕ) : 0 < feeDecay n := by
  have := patchVol_pos
  unfold feeDecay; positivity

theorem decay (h : localDerivs n f A) (ha : 0 ≤ A)
    (hs : tsupport (f : Space → ℂ) ⊆ tsupport bump) (ξ : Space) :
    (1+‖ξ‖)^n * ‖𝓕 f ξ‖ ≤ feeDecay n * A := by
  have h₀ : ‖𝓕 f ξ‖ ≤ patchVol*A := by
    rw [SchwartzMap.fourier_coe]
    refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
    simpa only [norm_iteratedFDeriv_zero] using l1_estimate h ha hs (Nat.zero_le n)
  refine (mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg ξ) n)
    (norm_nonneg _)).trans ?_
  rw [mul_assoc, add_mul, one_pow,one_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₀ (decay_power h ha hs ξ))
    (by positivity : 0 ≤ (2:ℝ)^(n-1))).trans_eq (by unfold feeDecay; ring)

def fade (ξ : Space) := 1/(1+‖ξ‖)^18

lemma fade_pos (ξ : Space) : 0 < fade ξ := by unfold fade; positivity
lemma fade_int : Integrable (fun ξ : Space => fade ξ * (1+‖ξ‖)) := by
  have hr := integrable_one_add_norm (E:=Space) (μ:=volume) (r:=(17:ℕ))
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine hr.congr (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,fade]
  field_simp

def fadeCost := 1+∫ ξ : Space, fade ξ * (1+‖ξ‖)

lemma fadeCost_pos : 0 < fadeCost := add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun ξ =>
    mul_nonneg (fade_pos _).le (by positivity))

end MovingPlane.Average
end

/-! ### MixUniform -/

/-! The uniform majorant for a sequence of normalized weights. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

def Decays (W : ℕ → ℝ) (K : ℝ) :=
  ∀ {f : ℝ → ℂ} (hf : Profile W f) {Y c : ℝ}, 1 ≤ Y → |c| ≤ Y → ∀ ξ,
    ‖𝓕 (symbol c hf.sm) ξ‖ ≤ K*Y^18*fade ξ

theorem decay_exists (W : ℕ → ℝ) : ∃ K : ℝ, 0 < K ∧ Decays W K := by
  obtain ⟨K,hK,h⟩ := symbol_bound W 18
  refine ⟨feeDecay 18*K,mul_pos (feeDecay_pos _) hK,?_⟩
  intro f hf Y c hY hc ξ
  have he := decay (h _ _ hY hc hf) (by positivity) (piece_support _ f) ξ
  rw [fade,←mul_div_assoc,mul_one,le_div_iff₀' (by positivity)]
  exact he.trans_eq (by ring)

/-- The data with uniform Fourier separation. -/
structure Smooth {a b : Edge} (w : Weight a b) (W : ℕ → ℝ) where
  profile : ∀ n, Profile W (w.g n)
  c : ℝ
  range : |c| ≤ w.Y
  phase : ∀ m ∈ a.I, w.ξ m = c*index a m

namespace Smooth
variable {a b : Edge} {w : Weight a b} {W : ℕ → ℝ} (s : Smooth w W)

def kernel (n : ℕ) := symbol s.c (s.profile n).sm

def hat (ξ : Space) (n : ℕ) := 𝓕 (s.kernel n) ξ

lemma hat_le {K : ℝ} (h : Decays W K) (ξ : Space) (n : ℕ) :
    ‖s.hat ξ n‖ ≤ K*w.Y^18*fade ξ := h (s.profile n) w.one s.range _

end Smooth

end MovingPlane.Average
end

/-! ### MixSample -/

/-! Exact recovery of the weighted Kloosterman term from the modified strip integral. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate
open MovingPlane.Sep WattEnergy

namespace Smooth
variable {a b : Edge} {w : Weight a b} {W : ℕ → ℝ} (s : Smooth w W)
variable {I : Finset Column} {J : Column} {Z B X K T : ℝ} {m n : ℕ} {L : Level} {t : ZMod L.k}


lemma resolved (h : Match a b Z) (hm : m ∈ a.I) (hn : n ∈ b.I)
    {y : Chart} (hy : y ∈ J.live a b) :
    J.factor a b m n y * test a b Z origin (s.kernel n) (J.site m n y) =
      (shade a y:ℂ) * (a.a m * b.a n * ((J.c/Z:ℝ):ℂ) * w.eval m n (J.c/Z)) := by
  let p := J.site m n y
  have he : (s.kernel n : Space → ℂ) = piece s.c (w.g n) := rfl
  rw [test,he,piece_eval h (Column.site_in hm hn hy) _ _ (s.profile n).supp,
    Column.frac_site hy,Column.factor]
  change a.a m * b.a n * J.shift a b m n y *
    ((roof (J.index y):ℂ)^2 * ((shade a y:ℂ)*((J.c/Z:ℝ):ℂ) *
      (w.g n (J.c/Z)*osc (s.c*index a m*(J.c/Z)⁻¹)) *
      (correction a false Z p * correction b true Z p))) = _
  rw [←s.phase m hm, ←Weight.eval]
  by_cases hr : J.c/Z ∈ Set.Icc (1:ℝ) 2
  · by_cases hs : shade a y = 0
    · simp [hs]
    rw [active_roof h hy hr hs,Complex.ofReal_one,one_pow,one_mul]
    linear_combination (a.a m*b.a n*(shade a y:ℂ)*((J.c/Z:ℝ):ℂ)*w.eval m n (J.c/Z)) *
      Column.cancel_phase h hy m n
  simp [Weight.eval,w.outside n hn _ hr]

lemma sample_eval (J : Column) (h : Match a b Z) (hm : m ∈ a.I) (hn : n ∈ b.I) :
    J.sample a b m n (test a b Z origin (s.kernel n)) =
      (light a b:ℂ) * (a.a m * b.a n * ((J.c/Z:ℝ):ℂ) * w.eval m n (J.c/Z)) := by
  rw [Column.sample,setIntegral_congr_fun (J.live_meas a b) (fun _ hy => s.resolved h hm hn hy),
    integral_mul_const]
  by_cases hr : J.c/Z ∈ Set.Icc (1:ℝ) 2
  · rw [Column.live_eq h hr,integral_complex_ofReal]
    rfl
  simp [Weight.eval,w.outside n hn _ hr]

def unitForm (a b : Edge) (Z : ℝ) (J : Column) (m n : ℕ) (F : Space → ℂ) :=
  (((J.c^2)⁻¹:ℝ):ℂ) * (J.kloosterman (a.freq m) (b.freq n) *
    J.sample a b m n (test a b Z origin F))

lemma unit_tests (J : Column) (m n : ℕ) : Tests (unitForm a b Z J m n) :=
  ((sample_tests a b Z origin J m n).const_mul _).const_mul _

lemma unit_eval (J : Column) (h : Match a b Z) (hm : m ∈ a.I) (hn : n ∈ b.I) :
    unitForm a b Z J m n (s.kernel n) = ((light a b/Z:ℝ):ℂ) * w.term J Z m n := by
  rw [unitForm,s.sample_eval J h hm hn,Weight.term]
  have hj : (J.c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr J.cp.ne'
  push_cast
  field_simp


end Smooth
end MovingPlane.Average
end

/-! ### MixRay -/

/-! Fourier separation absorbs every varying transform into the right-hand coefficient. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate
open MovingPlane.Sep WattEnergy

namespace Smooth
variable {a b : Edge} {w : Weight a b} {W : ℕ → ℝ} (s : Smooth w W)
variable {I : Finset Column} {J : Column} {Z B X K T : ℝ} {m n : ℕ} {L : Level} {t : ZMod L.k}


def ray (I : Finset Column) (Z : ℝ) (ξ : Space) :=
  ∑ J ∈ I, ∑ m ∈ a.I, ∑ n ∈ b.I, s.hat ξ n * unitForm a b Z J m n (plane ξ)

lemma ray_int (I : Finset Column) (Z : ℝ) : Integrable (s.ray I Z) :=
  integrable_finsetSum _ fun J _ => integrable_finsetSum _ fun m _ =>
    integrable_finsetSum _ fun n _ => (unit_tests J m n).int (s.kernel n)

lemma ray_eval (h : Match a b Z) (I : Finset Column) :
    (∫ ξ, s.ray I Z ξ) = ((light a b/Z:ℝ):ℂ) * w.trace I Z := by
  have hi (J : Column) (m n : ℕ) :
      Integrable (fun ξ => s.hat ξ n * unitForm a b Z J m n (plane ξ)) :=
    (unit_tests J m n).int (s.kernel n)
  unfold ray
  rw [Weight.trace,mul_sum,
    integral_finsetSum _ (fun J _ => integrable_finsetSum _ fun m _ =>
      integrable_finsetSum _ fun n _ => hi J m n)]
  refine sum_congr rfl fun J _ => ?_
  rw [mul_sum,integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => hi J m n))]
  refine sum_congr rfl fun m hm => ?_
  rw [mul_sum,integral_finsetSum _ (fun n _ => hi J m n)]
  refine sum_congr rfl fun n hn => ?_
  rw [←s.unit_eval J h hm hn]
  exact ((unit_tests J m n).inv (s.kernel n)).symm

def mask (ξ : Space) (p : Key) := s.hat ξ p.1.1 * (right ξ).wave b true p

lemma mask_factor (hk : 0 < K) (hd : Decays W K) (ξ : Space) :
    Factor (rangeOf a b) true (s.mask ξ) (K*w.Y^18*fade ξ) := by
  have hh : Measurable (s.hat ξ) := measurable_of_countable _
  refine ⟨(hh.comp (measurable_fst.comp measurable_fst)).mul ((right ξ).meas ..),
    mul_nonneg (by positivity) (fade_pos _).le,fun p _ => ?_⟩
  rw [mask,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Tone.bound ..)).trans (s.hat_le hd _ _)

lemma masked_sample (ξ : Space) (J : Column) (m n : ℕ) :
    J.sample a b m n (pair ((left ξ).wave a false) (s.mask ξ)) =
    s.hat ξ n * J.sample a b m n (pair ((left ξ).wave a false) ((right ξ).wave b true)) := by
  rw [Column.sample,Column.sample,←integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [pair,mask]
  have he : (proj true (J.site m n y)).1.1 = n := rfl
  rw [he]
  ring

lemma ray_form (ξ : Space) :
    s.ray I Z ξ = scalar a b Z origin ξ *
      form a b I (pair ((left ξ).wave a false) (s.mask ξ)) := by
  simp only [ray,unitForm,form,evaluate,mul_sum,s.masked_sample,sample_plane]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring


end Smooth
end MovingPlane.Average
end

/-! ### MixGram -/

/-! The diagonal on the left only depends on the fixed congruence subgroup. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate
open MovingPlane.Sep WattEnergy

namespace Smooth
variable {a b : Edge} {w : Weight a b} {W : ℕ → ℝ} (s : Smooth w W)
variable {I : Finset Column} {J : Column} {Z B X K T : ℝ} {m n : ℕ} {L : Level} {t : ZMod L.k}


lemma exchange_room {G F : ChartGroup} {i : Bool} {f : Chart → ℂ}
    {E : Room G} {D : Room F} (he : G.link i i = F.link i i)
    (hf : Packet E f) (hg : Packet D f) :
    E.corr i i f f = D.corr i i f f := by
  have h {G F : ChartGroup} {E : Room G} {D : Room F}
      (he : G.link i i = F.link i i) (hf : Packet D f)
      (p : Motion) (hp : p ∈ E.active i i) (hn : p ∉ D.active i i) :
      (∫ y, f y * conj (f (p.move y))) = 0 := by
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ D.box
    · have hy' : p.move y ∉ D.box := fun h₀ => hn (D.mem_active.mpr
        ⟨he ▸ (E.mem_active.mp hp).1,y,hy,h₀⟩)
      simp [hf.outside _ hy']
    simp [hf.outside _ hy]
  rw [Room.corr_eq hf hf.toRegular,Room.corr_eq hg hg.toRegular]
  rw [←sum_subset (inter_subset_left : E.active i i ∩ D.active i i ⊆ E.active i i) (fun p hp hn =>
    h (E:=E) he hg p hp (fun h₀ => hn (mem_inter.mpr ⟨hp,h₀⟩)))]
  exact sum_subset inter_subset_right (fun p hp hn =>
    h (E:=D) he.symm hf p hp (fun h₀ => hn (mem_inter.mpr ⟨h₀,hp⟩)))

lemma exchange_power {H : Level} {D : ℝ} (e : H.straight = L.straight)
    (ha : a.U.cover ≤ B) (hb : a.U.cover ≤ D) (t : ZMod L.k) (u : Tone) :
    power a false u B H =
    ‖(L.window t D).corr false false (u.batch a false).signal (u.batch a false).signal‖ := by
  unfold power
  exact congrArg norm (exchange_room ((show (same H).link false false =
    L.straight from e).trans (Level.straight_at t false).symm)
    (packet _ _ ha) ((u.batch a false).packet hb L t))

lemma ray_sq {H : Level} (e : H.straight = L.straight) (ha : a.U.cover ≤ B)
    (h : Match a b Z) (hc : Covers L t Z I) (ht : Allowance X T) (hb : b.Fits X)
    (hk : 0 < K) (hd : Decays W K) (ξ : Space) :
    ‖s.ray I Z ξ‖^2 ≤ power a false (left ξ) B H *
      (720*b.U.area*T^3*(b.energy*(K*w.Y^18*fade ξ)^2)*b.cost L) := by
  let D := max a.U.cover b.U.cover
  have hD : a.U.cover ≤ D := le_max_left _ _
  have hE : b.U.cover ≤ D := le_max_right _ _
  have hf := (left ξ).factor a false (rangeOf a b)
  have hg := s.mask_factor hk hd ξ
  let v := b.batch true hg.meas hg.nn
  rw [s.ray_form, norm_mul,scalar_norm,one_mul,pure_eq h hc hD hE hf hg,
    exchange_power e ha hD t]
  have he := (b.sparse true hg.meas hg.nn).sieve L t b.pos hE ht
    (Int.natAbs_pos.mpr b.nz) hb.1 hb.2
  rw [Edge.batch_power] at he
  exact (Room.cauchy_sq (((left ξ).batch a false).packet hD L t)
    (v.packet hE L t) false true).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))


end Smooth
end MovingPlane.Average
end

/-! ### MixSum -/

/-! An elementary duality estimate for families of integrable Fourier contributions. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

def Supported (P : Space → ℝ) (f : Space → ℂ) :=
  Integrable f ∧ ∀ ξ, ‖f ξ‖^2 ≤ P ξ * (fade ξ)^2

lemma zero_supported {P : Space → ℝ} (hp : ∀ ξ, 0 ≤ P ξ) : Supported P 0 :=
  ⟨integrable_zero _ _ _,fun ξ => by simpa using mul_nonneg (hp ξ) (sq_nonneg (fade ξ))⟩

variable {S : Finset ℕ} {P : ℕ → Space → ℝ} {A : ℝ}

def BoundedFamily (S : Finset ℕ) (P : ℕ → Space → ℝ) (A : ℝ) :=
  (∀ u ξ, 0 ≤ P u ξ) ∧ (∀ ξ, ∑ u ∈ S, P u ξ ≤ A*(1+‖ξ‖)^2)

theorem BoundedFamily.integral (h : BoundedFamily S P A) (ha : 0 < A)
    {f : ℕ → Space → ℂ} (hf : ∀ u ∈ S, Supported (P u) (f u)) :
    (∑ u ∈ S, ‖∫ ξ, f u ξ‖^2) ≤ fadeCost^2*A := by
  let y (u : ℕ) := ∫ ξ, f u ξ
  let Z := ∑ u ∈ S, ‖y u‖^2
  have hz : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  change Z ≤ _
  rcases hz.eq_or_lt with he|hp
  · rw [←he]; positivity
  let v (ξ : Space) := ∑ u ∈ S, conj (y u) * f u ξ
  have hv : (∫ ξ, v ξ) = (Z:ℂ) := by
    unfold v Z
    rw [integral_finsetSum _ (fun u hu => (hf u hu).1.const_mul _),Complex.ofReal_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [integral_const_mul]
    change conj (y u) * y u = _
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h₁ (ξ : Space) : ‖v ξ‖ ≤ fade ξ * (1+‖ξ‖) * Real.sqrt (Z*A) := by
    have ht := fade_pos ξ
    apply le_of_sq_le_sq _ (by positivity)
    have hs : ‖v ξ‖^2 ≤ Z * ∑ u ∈ S, (P u ξ * (fade ξ)^2) := by
      refine Folding.cs_squares S _ (fun u => ‖y u‖^2) (fun u => P u ξ * (fade ξ)^2)
        (fun _ _ => sq_nonneg _) (fun u _ => mul_nonneg (h.1 ..) (sq_nonneg _)) ?_
      intro u hu
      rw [norm_mul,Complex.norm_conj,mul_pow]
      exact mul_le_mul_of_nonneg_left ((hf u hu).2 _) (sq_nonneg _)
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ Z*A)]
    rw [←sum_mul] at hs
    exact hs.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h.2 ξ) (sq_nonneg _)) hz).trans_eq (by ring))
  have hb := norm_integral_le_of_norm_le (fade_int.mul_const (Real.sqrt (Z*A)))
    (f:=v) (Eventually.of_forall h₁)
  rw [hv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz,integral_mul_const] at hb
  have hl : Z ≤ fadeCost * Real.sqrt (Z*A) :=
    hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _))
  have hh := pow_le_pow_left₀ hz hl 2
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ Z*A)] at hh
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh]

end MovingPlane.Average
end

/-! ### MixBudget -/

/-! Uniform bounds at the individual levels with a controlled sum of squares. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

def Capacity (P : Space → ℝ) (B : ℝ) :=
  ∀ f, Supported P f → ‖∫ ξ, f ξ‖^2 ≤ B

variable {S : Finset ℕ} {P : ℕ → Space → ℝ} {A B C : ℝ}

lemma BoundedFamily.single (h : BoundedFamily S P A) (ha : 0 < A) {u : ℕ} (hu : u ∈ S) :
    Capacity (P u) (fadeCost^2*A) := by
  intro f hf
  have hl : BoundedFamily {u} P A := ⟨h.1,fun ξ =>
    (sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hu) (fun _ _ _ => h.1 _ ξ)).trans
      (h.2 ξ)⟩
  simpa only [sum_singleton] using hl.integral ha (f:=fun _ => f) (by simpa using hf)

lemma BoundedFamily.pick (h : BoundedFamily S P A) (ha : 0 < A) (u : ℕ) :
    ∃ f, Supported (P u) f ∧ (u ∈ S → Capacity (P u) (2*‖∫ ξ, f ξ‖^2)) := by
  by_cases hu : u ∈ S
  · let R := {x : ℝ | ∃ f, Supported (P u) f ∧ x = ‖∫ ξ, f ξ‖^2}
    have hn : R.Nonempty := ⟨_,0,zero_supported (h.1 u),rfl⟩
    have hb : BddAbove R := by
      refine ⟨fadeCost^2*A,?_⟩
      rintro _ ⟨f,hf,rfl⟩
      exact h.single ha hu _ hf
    have hh (f) (hf : Supported (P u) f) : ‖∫ ξ, f ξ‖^2 ≤ sSup R :=
      le_csSup hb ⟨f,hf,rfl⟩
    by_cases hp : 0 < sSup R
    · obtain ⟨v,⟨f,hf,rfl⟩,hv⟩ := exists_lt_of_lt_csSup hn (half_lt_self hp)
      exact ⟨f,hf,fun _ g hg => (hh g hg).trans (by linarith only [hv])⟩
    refine ⟨0,zero_supported (h.1 u),fun _ g hg =>
      (hh g hg).trans ((le_of_not_gt hp).trans (by positivity))⟩
  exact ⟨0,zero_supported (h.1 u),fun he => False.elim (hu he)⟩

theorem BoundedFamily.budget (h : BoundedFamily S P A) (ha : 0 < A) :
    ∃ G : ℕ → ℝ, (∀ u, 0 ≤ G u) ∧ (∑ u ∈ S, G u ≤ 2*fadeCost^2*A) ∧
      ∀ u ∈ S, Capacity (P u) (G u) := by
  choose f hf hb using h.pick ha
  refine ⟨fun u => 2*‖∫ ξ, f u ξ‖^2, fun _ => by positivity,?_,hb⟩
  rw [←mul_sum,mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (h.integral ha (fun _ _ => hf _)) (by norm_num)

lemma Capacity.scaled {R : Space → ℝ} (h : Capacity R B)
    {f : Space → ℂ} (hf : Integrable f) (hc : 0 ≤ C)
    (he : ∀ ξ, ‖f ξ‖^2 ≤ R ξ * (fade ξ)^2 * C) :
    ‖∫ ξ, f ξ‖^2 ≤ B*C := by
  rcases hc.eq_or_lt with hz|hp
  · subst C
    have hz (ξ : Space) : f ξ = 0 := by
      have hh := he ξ
      rw [mul_zero] at hh
      exact norm_eq_zero.mp (le_antisymm (by nlinarith only [hh]) (norm_nonneg _))
    simp [funext hz]
  have hs := Real.sqrt_pos.mpr hp
  let d := ((Real.sqrt C:ℝ):ℂ)⁻¹
  have hsc (z : ℂ) : ‖d*z‖^2 = ‖z‖^2/C := by
    rw [norm_mul,mul_pow]
    unfold d
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,inv_pow,Real.sq_sqrt hp.le]
    ring
  have hh := h (fun ξ => d*f ξ) ⟨hf.const_mul d,fun ξ => by
    rw [hsc]
    exact (div_le_iff₀ hp).mpr (he ξ)⟩
  rw [integral_const_mul,hsc] at hh
  exact (div_le_iff₀ hp).mp hh

end MovingPlane.Average
end

/-! ### MixArithmetic -/

/-! The mixed Kloosterman estimate with a level-dependent bound for the interval side. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate
open MovingPlane.Sep WattEnergy

namespace Smooth
variable {a b : Edge} {w : Weight a b} {W : ℕ → ℝ} (s : Smooth w W)
variable {I : Finset Column} {J : Column} {Z B X K T : ℝ} {m n : ℕ} {L : Level} {t : ZMod L.k}


end Smooth

def Rate (a : Edge) (H : Level) (G : ℝ) :=
  Capacity (fun ξ => power a false (left ξ) a.U.cover H) (a.U.area*a.M*G)

namespace Smooth
variable {a b : Edge} {w : Weight a b} {W : ℕ → ℝ} (s : Smooth w W)
variable {I : Finset Column} {Z B X K T G Y : ℝ} {L H : Level} {t : ZMod L.k}

include s in
theorem cost (e : H.straight = L.straight) (hG : Rate a H G)
    (h : Match a b Z) (hc : Covers L t Z I) (ht : Allowance X T) (hb : b.Fits X)
    (hk : 0 < K) (hd : Decays W K) :
    ‖w.trace I Z‖^2 ≤ 11520*T^3*(K*w.Y^18)^2 * (Z^2/(a.U.area*b.U.area)) *
      (a.M*b.energy) * (G*b.cost L) := by
  have hu := a.U.area_pos
  have hv := b.U.area_pos
  have ht' := ht.pos
  have ha := a.pos
  have hm := b.energy_nn
  have hh := b.cost_pos L
  have hz := h.pos
  have hl := light_pos a b
  let D := 720*b.U.area*T^3*(b.energy*(K*w.Y^18)^2)*b.cost L
  have hp := Capacity.scaled hG (f:=s.ray I Z) (s.ray_int ..)
    (C:=D) (by unfold D; positivity) (fun ξ =>
      (s.ray_sq e le_rfl h hc ht hb hk hd ξ).trans_eq (by unfold D; ring))
  rw [s.ray_eval h,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos hl hz),mul_pow] at hp
  apply le_of_mul_le_mul_left _ (show 0 < (a.U.area*b.U.area/4/Z)^2 by positivity)
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (light_ge a b) hz.le) 2) (sq_nonneg _)).trans (hp.trans_eq ?_)
  unfold D
  field_simp
  ring

include s in
theorem arithmetic (e : H.straight = L.straight) (hG : Rate a H G)
    (hY : 0 < Y) (h : Match a b (Y*L.root)) (t : ZMod L.k)
    (ht : Allowance X T) (hb : b.Fits X) (hk : 0 < K) (hd : Decays W K) :
    ‖w.arithmetic L t Y‖^2 ≤
      (L.r:ℝ) * (11520*T^3*(K*w.Y^18)^2 * ((Y*L.root)^2/(a.U.area*b.U.area)) *
        (a.M*b.energy) * (G*b.cost L)) := by
  rw [w.trace_arithmetic L t Y hY,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos L.root_pos,mul_pow,L.root_sq]
  exact mul_le_mul_of_nonneg_left (s.cost e hG h (L.covers t _) ht hb hk hd)
    (Nat.cast_nonneg _)


end Smooth
end MovingPlane.Average
end

/-! ### MixLine -/

/-! Summing the individual capacities over all progression twists. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


variable {U : Strip} {Q G : ℝ}

def simple (y : ℕ) : Twist := ⟨y,0⟩

lemma Grade.family (h : l.Grade Q U.area G) (hg : 0 ≤ G) (hU : 2*U.W ≤ U.P) (y : ℕ) :
    BoundedFamily (span Q)
      (fun u ξ => power (l.edge (simple y) U hU) false (left ξ) U.cover (l.stage u))
      (U.area*l.M*G) := by
  refine ⟨fun _ _ => power_nn .., fun ξ => ?_⟩
  have h₀ := h U hU rfl (simple y) false (left ξ) U.cover le_rfl
  simp only [edge,simple,abs_zero,add_zero,one_pow,mul_one,←mul_assoc] at h₀
  refine h₀.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (left_w ξ) 1) 2) ?_)
  exact mul_nonneg (mul_nonneg U.area_pos.le l.mp.le) hg

lemma Grade.allow (h : l.Grade Q U.area G) (hp : 0 < G) (hU : 2*U.W ≤ U.P) (y : ℕ) :
    ∃ z : ℕ → ℝ, (∀ u, 0 ≤ z u) ∧ (∑ u ∈ span Q, z u ≤ 2*fadeCost^2*G) ∧
    ∀ u ∈ span Q, Rate (l.edge (simple y) U hU) (l.stage u) (z u) := by
  have hu := U.area_pos
  have hm := l.mp
  have hd := mul_pos hu hm
  obtain ⟨z,hz,hb,hc⟩ := (h.family hp.le hU y).budget (by positivity)
  refine ⟨fun u => z u/(U.area*l.M),fun u => div_nonneg (hz _) hd.le,?_,?_⟩
  · rw [←sum_div,div_le_iff₀ hd]
    exact hb.trans_eq (by ring)
  intro u hq
  unfold Rate
  change Capacity _ (U.area * l.M * (z u / (U.area*l.M)))
  rw [mul_div_cancel₀ _ hd.ne']
  exact hc u hq

def Pool (l : Line) (Q : ℝ) (U : Strip) (hU : 2*U.W ≤ U.P) (z : ℕ → ℝ) (G : ℝ) :=
  (∀ u, 0 ≤ z u) ∧ (∑ u ∈ span Q, z u ≤ G) ∧
    ∀ u ∈ span Q, ∀ y < l.k, Rate (l.edge (simple y) U hU) (l.stage u) (z u)

theorem Grade.pool (h : l.Grade Q U.area G) (hp : 0 < G) (hU : 2*U.W ≤ U.P) :
    ∃ z : ℕ → ℝ, l.Pool Q U hU z (l.k*(2*fadeCost^2*G)) := by
  choose z hz hsum hrate using h.allow hp hU
  refine ⟨fun u => ∑ y ∈ range l.k, z y u,fun _ => sum_nonneg fun _ _ => hz ..,?_,?_⟩
  · rw [sum_comm]
    exact (sum_le_sum fun y _ => hsum y).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])
  intro u hu y hy f hf
  exact (hrate y u hu f hf).trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun y => z y u) (fun y _ => hz y u) (mem_range.mpr hy))
    (mul_nonneg U.area_pos.le l.mp.le))

end Line
end MovingPlane.Average
end

/-! ### MixAnchor -/

/-! Choose the same left-hand strip throughout a level average. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

variable {U V Z : ℝ}

def anchor (hu : 0 < U) : Strip :=
  ⟨Real.sqrt (2*U),U/Real.sqrt (2*U),by positivity,by positivity⟩

lemma anchor_area (hu : 0 < U) : (anchor hu).area = U :=
  mul_div_cancel₀ _ (anchor hu).hp.ne'

lemma anchor_half (hu : 0 < U) : 2*(anchor hu).W ≤ (anchor hu).P := by
  have hp : 0 < Real.sqrt (2*U) := by positivity
  change 2*(U/Real.sqrt (2*U)) ≤ Real.sqrt (2*U)
  field_simp
  exact (Real.sq_sqrt (by positivity : 0 ≤ 2*U)).ge

theorem windows_fixed (hu : 0 < U) (hv : 0 < V) (hz : 0 < Z) (he : U*V ≤ 4*Z^2) :
    ∃ w : Windows U V Z, w.left = anchor hu := by
  let P := Real.sqrt (2*U)
  let Q := 4*Z/P
  have hp : 0 < P := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < Q := by unfold Q; positivity
  have he₁ : P^2 = 2*U := Real.sq_sqrt (by positivity)
  have he₂ : 2*V ≤ Q^2 := by
    rw [show Q = 4*Z/P from rfl,div_pow,le_div_iff₀ (by positivity),he₁]
    linarith
  refine ⟨⟨⟨P,U/P,hp,by positivity⟩,⟨Q,V/Q,hq,by positivity⟩,?_,?_,?_,?_,?_⟩,rfl⟩
  · change 2*(U/P) ≤ P
    field_simp
    exact he₁.ge
  · change 2*(V/Q) ≤ Q
    field_simp
    exact he₂
  · exact mul_div_cancel₀ _ hp.ne'
  · exact mul_div_cancel₀ _ hp.ne'
  exact mul_div_cancel₀ _ hq.ne'


lemma pin {U V Z : ℝ} (w : Windows U V Z) :
    ∃ v : Windows U V Z, ∃ hu : 0 < U, v.left = anchor hu := by
  have hu := w.left.area_pos
  have hv := w.right.area_pos
  rw [w.one] at hu
  rw [w.two] at hv
  have hz : 0 < Z := by linarith only [w.scale,mul_pos w.left.hp w.right.hp]
  have he : U*V ≤ 4*Z^2 := by
    have hw := mul_le_mul w.half₁ w.half₂ (mul_pos (by norm_num) w.right.hw).le w.left.hp.le
    rw [←congrArg₂ (· * ·) w.one w.two,Strip.area,Strip.area,mul_mul_mul_comm,w.scale]
    rw [w.scale] at hw
    nlinarith only [mul_le_mul_of_nonneg_left hw hz.le]
  obtain ⟨v,hv'⟩ := windows_fixed hu hv hz he
  exact ⟨v,hu,hv'⟩

lemma straight_eq {a b : Level} (hk : a.k = b.k) (hq : a.q = b.q) :
    a.straight = b.straight := by
  cases a
  cases b
  unfold Level.straight
  unfold Level.q at hq ⊢
  dsimp only at hk hq ⊢
  subst_vars
  rw [hq]

lemma Line.link {l : Line} {L : Level} {u : ℕ} (hu : 0 < u)
    (hk : l.k = L.k) (hq : l.k*u = L.q) :
    (l.stage u).straight = L.straight :=
  straight_eq hk ((l.stage_q hu).trans hq)

end MovingPlane.Average
end
