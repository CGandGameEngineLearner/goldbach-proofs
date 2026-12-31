import Mathlib

noncomputable section
namespace SpCell
open MeasureTheory Complex
def d {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℂ → F) (a z : ℂ) := fderiv ℝ f z a
theorem ds {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}
    (hf : ContDiff ℝ ⊤ f) (a : ℂ) : ContDiff ℝ ⊤ (d f a) :=
  (hf.fderiv_right (by simp : (⊤ : WithTop ℕ∞)+1 ≤ ⊤)).clm_apply contDiff_const

theorem line {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}
    (hf : ContDiff ℝ ⊤ f) (a z : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => f (z + (t:ℂ) * a)) (d f a (z + (x:ℂ)*a)) x := by
  have h : HasDerivAt (fun t : ℝ => z + (t:ℂ) * a) a x := by
    simpa using (((hasDerivAt_id' x).ofReal_comp.mul_const a).const_add z)
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x h)

theorem dir {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}
    (hf : ContDiff ℝ ⊤ f) (a z : ℂ) :
    HasDerivAt (fun t : ℝ => f (z + (t:ℂ) * a)) (d f a z) 0 := by
  simpa using line hf a z 0

theorem sym {f : ℂ → ℂ} (hf : ContDiff ℝ ⊤ f) (u v z : ℂ) :
    d (d f u) v z = d (d f v) u z := by
  unfold d
  have hf' := (hf.fderiv_right (by simp : (⊤ : WithTop ℕ∞)+1 ≤ ⊤)).differentiable (by simp) z
  rw [fderiv_clm_apply hf' (differentiableAt_const u),
      fderiv_clm_apply hf' (differentiableAt_const v)]
  simpa using (hf.contDiffAt (x:=z)).isSymmSndFDerivAt (by simp) v u
abbrev mu : Measure ℝ := volume.restrict (Set.Ioc 0 1)
def atC (v w : ℂ) (f : ℂ → ℝ) (p : ℝ × ℝ) := f ((p.1:ℂ)*v+(p.2:ℂ)*w)
theorem intC (v w : ℂ) {f : ℂ → ℝ} (hf : Continuous f) :
    Integrable (atC v w f) (mu.prod mu) := by
  unfold mu
  rw [Measure.prod_restrict]
  refine IntegrableOn.mono_set ?_ (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  · apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact (hf.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.1:ℂ)*v+(p.2:ℂ)*w))).continuousOn


def av (v w : ℂ) (f : ℂ → ℝ) := ∫ p, atC v w f p ∂mu.prod mu
theorem av_eq (v w : ℂ) {f : ℂ → ℝ} (hf : Continuous f) :
    av v w f = ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f ((x:ℂ)*v+(y:ℂ)*w) := by
  unfold av
  rw [integral_prod _ (intC v w hf)]
  simp only [intervalIntegral.integral_of_le zero_le_one, mu, atC]
theorem zero (v w : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ ⊤ f) (hp : ∀ z, f (z+w) = f z) :
    av v w (d f w) = 0 := by
  rw [av_eq v w (ds hf w).continuous]
  have H (x : ℝ) : (∫ y in (0:ℝ)..1, d f w ((x:ℂ)*v+(y:ℂ)*w)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => line hf w (x*v) y)
      (((ds hf w).continuous.comp (by fun_prop : Continuous (fun y : ℝ => (x:ℂ)*v+(y:ℂ)*w))).intervalIntegrable _ _)]
    simp [hp]
  simp [H]

theorem zero2 (v w : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hp : ∀ z, f (z+v) = f z) : av v w (d f v) = 0 := by
  rw [← zero w v hf hp]
  unfold av
  rw [integral_prod _ (intC w v (ds hf v).continuous), integral_prod_symm _ (intC v w (ds hf v).continuous)]
  simp only [atC, add_comm]

theorem zero3 (v w : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hp : ∀ z, f (z+v) = f z) (hq : ∀ z, f (z+w) = f z)
    (h : 0 < v.re*w.im-v.im*w.re) :
    av v w (d f 1) = 0 ∧ av v w (d f I) = 0 := by
  have eq (a : ℂ) : av v w (d f a) = a.re * av v w (d f 1) + a.im * av v w (d f I) := by
    unfold av
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((intC v w (ds hf 1).continuous).const_mul _)
        ((intC v w (ds hf I).continuous).const_mul _)]
    congr 1
    ext p
    unfold atC d
    have ha : (a.re : ℝ) • (1 : ℂ) + (a.im : ℝ) • I = a := by
      simp [Complex.real_smul]
    rw [← ha, map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  have e1 := eq v
  have e2 := eq w
  rw [zero2 v w hf hp] at e1
  rw [zero v w hf hq] at e2
  constructor
  · apply (mul_eq_zero.mp (show (v.re*w.im-v.im*w.re)*av v w (d f 1)=0 by
      linear_combination v.im * e2 - w.im * e1)).resolve_left h.ne'
  · apply (mul_eq_zero.mp (show (v.re*w.im-v.im*w.re)*av v w (d f I)=0 by
      linear_combination w.re * e1 - v.re * e2)).resolve_left h.ne'

def X (f : ℂ → ℂ) (A : ℂ → ℝ) (u z : ℂ) := d f u z - I * (A z:ℂ) * f z
def J (f : ℂ → ℂ) (A : ℂ → ℝ) (u z : ℂ) := (star (f z) * X f A u z).im
variable {f : ℂ → ℂ} {A : ℂ → ℝ}
theorem smooth (hf : ContDiff ℝ ⊤ f) (ha : ContDiff ℝ ⊤ A) (u : ℂ) :
    ContDiff ℝ ⊤ (J f A u) := by
  have hs := ds hf u
  unfold J X
  apply (Complex.imCLM.contDiff (𝕜 := ℝ)).comp (f := fun z => star (f z) * (d f u z - I * (A z:ℂ) * f z))
  apply ContDiff.mul
  · exact Complex.conjCLE.contDiff.comp hf
  · exact hs.sub ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ha)).mul hf)
theorem per (hf : ContDiff ℝ ⊤ f) (u v : ℂ) {q : ℂ → ℝ} (hq : ContDiff ℝ ⊤ q)
    (hp : ∀ z, f (z+v) = Complex.exp (I*(q z:ℂ))*f z)
    (ha : ∀ z, A (z+v) = A z+d q u z) : ∀ z, J f A u (z+v) = J f A u z := by
  intro z
  have hh := (((dir hq u z).ofReal_comp.const_mul I).cexp.mul (dir hf u z))
  have h1 := dir hf u (z+v)
  have hh' : (fun t : ℝ => f (z+v+(t:ℂ)*u)) = (fun t : ℝ =>
        Complex.exp (I * (q (z + (t:ℂ) * u) : ℂ)) * f (z+(t:ℂ)*u)) := by
    ext t
    rw [add_right_comm, hp]
  rw [hh'] at h1
  have he := h1.unique hh
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at he
  have hx : X f A u (z+v) = Complex.exp (I*(q z:ℂ))*X f A u z := by
    unfold X
    rw [he, hp, ha, Complex.ofReal_add]
    ring
  unfold J
  rw [hx, hp, star_mul, ← mul_assoc, mul_assoc (star (f z))]
  have hhx : star (Complex.exp (I*(q z:ℂ))) * Complex.exp (I*(q z:ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  rw [hhx, mul_one]

theorem dj (hf : ContDiff ℝ ⊤ f) (ha : ContDiff ℝ ⊤ A) (u v z : ℂ) :
    d (J f A u) v z =
      (star (d f v z)*X f A u z + star (f z) * (d (d f u) v z -
        (I*((d A v z:ℝ):ℂ) * f z + I*(A z:ℂ) * d f v z))).im := by
  have hh := ((dir hf v z).star.mul
    ((dir (ds hf u) v z).sub ((((dir ha v z).ofReal_comp.const_mul I).mul (dir hf v z)))))
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hh
  have he := (dir (smooth hf ha u) v z).unique hi
  simp only [Pi.mul_apply, Pi.sub_apply, Complex.ofReal_zero, zero_mul, add_zero] at he
  exact he
theorem av_sub (v w : ℂ) {g h : ℂ → ℝ} (hg : Continuous g) (hh : Continuous h) :
    av v w (fun z => g z - h z) = av v w g - av v w h := by
  unfold av
  rw [← integral_sub (intC v w hg) (intC v w hh)]
  rfl
theorem normSq (x : ℂ) : ‖x‖^2 = x.re*x.re+x.im*x.im := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

theorem point {B : ℂ → ℝ} (hf : ContDiff ℝ ⊤ f) (ha : ContDiff ℝ ⊤ A)
    (hb : ContDiff ℝ ⊤ B) (z : ℂ) :
    ‖X f A 1 z‖^2 + ‖X f B I z‖^2 - ‖X f A 1 z + I * X f B I z‖^2 -
      (d B 1 z - d A I z) * ‖f z‖^2 = d (J f B I) 1 z - d (J f A 1) I z := by
  rw [dj hf hb, dj hf ha, sym hf I 1]
  simp only [normSq, X, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem main {B : ℂ → ℝ} (hf : ContDiff ℝ ⊤ f) (ha : ContDiff ℝ ⊤ A)
    (hb : ContDiff ℝ ⊤ B) (v w : ℂ) (hdet : 0 < v.re*w.im-v.im*w.re)
    (hp : ∀ r ∈ ({v,w} : Set ℂ), ∃ q : ℂ → ℝ, ContDiff ℝ ⊤ q ∧ ∀ z,
      f (z+r) = Complex.exp (I*(q z:ℂ))*f z ∧ A (z+r) = A z+d q 1 z ∧ B (z+r) = B z+d q I z)
    (l η : ℝ) (hl : 0 < l) :
    let h := 1-(1-l)*η
    let ρ := fun z => ‖f z‖^2
    let H := fun z => d B 1 z - d A I z
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (fun z =>
      ‖X f A 1 z‖^2+‖X f B I z‖^2-ρ z+ρ z^2/2+(H z-h)^2/(2*l)) ((x:ℂ)*v+(y:ℂ)*w)) =
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (fun z =>
      ‖X f A 1 z+I*X f B I z‖^2+(H z-h+l*ρ z)^2/(2*l)+(1-l)*(ρ z^2/2-η*ρ z))
        ((x:ℂ)*v+(y:ℂ)*w)) := by
  intro h ρ H
  have hper (r : ℂ) (hr : r ∈ ({v,w} : Set ℂ)) :
      (∀ z, J f A 1 (z+r) = J f A 1 z) ∧ (∀ z, J f B I (z+r) = J f B I z) := by
    obtain ⟨q,hq,hp'⟩ := hp r hr
    exact ⟨per hf 1 r hq (fun z => (hp' z).1) (fun z => (hp' z).2.1),
      per hf I r hq (fun z => (hp' z).1) (fun z => (hp' z).2.2)⟩
  have hv := hper v (by simp)
  have hw := hper w (by simp)
  let a := fun z => ‖X f A 1 z‖^2+‖X f B I z‖^2-ρ z+ρ z^2/2+(H z-h)^2/(2*l)
  let b := fun z => ‖X f A 1 z+I*X f B I z‖^2+(H z-h+l*ρ z)^2/(2*l)+(1-l)*(ρ z^2/2-η*ρ z)
  have cf := hf.continuous
  have ca := ha.continuous
  have cb := hb.continuous
  have df := (ds hf 1).continuous
  have dg := (ds hf I).continuous
  have da := (ds ha I).continuous
  have db := (ds hb 1).continuous
  have ac : Continuous a := by unfold a ρ H X; fun_prop
  have bc : Continuous b := by unfold b ρ H X; fun_prop
  have he : (fun z => a z - b z) =
      (fun z => d (J f B I) 1 z - d (J f A 1) I z) := by
    funext z
    rw [← point hf ha hb]
    unfold a b h ρ H
    field_simp
    ring
  rw [← av_eq v w ac, ← av_eq v w bc, ← sub_eq_zero, ← av_sub v w ac bc, he,
    av_sub v w (ds (smooth hf hb I) 1).continuous (ds (smooth hf ha 1) I).continuous,
    (zero3 v w (smooth hf hb I) hv.2 hw.2 hdet).1,
    (zero3 v w (smooth hf ha 1) hv.1 hw.1 hdet).2, sub_zero]
end SpCell
end

open SpCell in
theorem Conjectures.EdgePublic.GeoSelfdualCellSplitting : (by
  classical
  exact (let Field := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)
let dx := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+(t:ℂ))) 0
let dy := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+Complex.I*(t:ℂ))) 0
let B := fun (U : Field) z => dx U.2.2 z-dy U.2.1 z
let X := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*U.1 z
let Y := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*U.1 z
let ok := fun U : Field => ContDiff ℝ ⊤ U.1 ∧ ContDiff ℝ ⊤ U.2.1 ∧ ContDiff ℝ ⊤ U.2.2
let jac := fun (U : Field) z => dx (fun w => (U.1 w).re) z * dy (fun w => (U.1 w).im) z -
 dy (fun w => (U.1 w).re) z * dx (fun w => (U.1 w).im) z

let cell := fun (v w : ℂ) (f : ℂ → ℝ) =>
 ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f ((x:ℂ)*v+(y:ℂ)*w)
let det := fun v w : ℂ => v.re*w.im-v.im*w.re
let period := fun (U : Field) (v : ℂ) =>
 ∃ q : ℂ → ℝ, ContDiff ℝ ⊤ q ∧ ∀ z : ℂ, U.1 (z+v) = Complex.exp (Complex.I*(q z:ℂ))*U.1 z ∧
 U.2.1 (z+v) = U.2.1 z+dx q z ∧ U.2.2 (z+v) = U.2.2 z+dy q z
let valid := fun U v w => ok U ∧ 0 < det v w ∧ period U v ∧ period U w

∀ U v w, valid U v w → ∀ l η : ℝ, 0 < l → l < 1 →
 let h := 1-(1-l)*η
 let ρ := fun z => ‖U.1 z‖^2
 cell v w (fun z => ‖X U z‖^2+‖Y U z‖^2-ρ z+ρ z^2/2+(B U z-h)^2/(2*l)) =
 cell v w (fun z => ‖X U z+Complex.I*Y U z‖^2+(B U z-h+l*ρ z)^2/(2*l)+(1-l)*(ρ z^2/2-η*ρ z)))) := by
  classical
  intro Field dx dy B X Y ok jac cell det period valid U v w hu l η hl _
  obtain ⟨⟨hf,ha,hb⟩,hdet,hv,hw⟩ := hu
  have dxr (g : ℂ → ℝ) (hg : ContDiff ℝ ⊤ g) (z : ℂ) : dx g z = d g 1 z := by
    simpa [dx] using (dir hg 1 z).deriv
  have dyr (g : ℂ → ℝ) (hg : ContDiff ℝ ⊤ g) (z : ℂ) : dy g z = d g Complex.I z := by
    simpa [dy, mul_comm] using (dir hg Complex.I z).deriv
  have hx : X U = SpCell.X U.1 U.2.1 1 := by
    funext z
    have e := (dir hf 1 z).deriv
    simp only [mul_one] at e
    simp only [X, SpCell.X, e]
  have hy : Y U = SpCell.X U.1 U.2.2 Complex.I := by
    funext z
    have e := (dir hf Complex.I z).deriv
    simp only [mul_comm _ Complex.I] at e
    simp only [Y, SpCell.X, e]
  have hB : B U = fun z => d U.2.2 1 z - d U.2.1 Complex.I z := by
    funext z
    simp only [B, dxr _ hb, dyr _ ha]
  rw [hx, hy, hB]
  apply SpCell.main hf ha hb v w hdet _ l η hl
  intro r hr
  have hr' : period U r := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl
    · exact hv
    · exact hw
  obtain ⟨q,hq,he⟩ := hr'
  exact ⟨q,hq,fun z => by simpa only [dxr _ hq,dyr _ hq] using he z⟩

