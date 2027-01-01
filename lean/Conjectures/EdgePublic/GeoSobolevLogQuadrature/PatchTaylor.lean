import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PatchTail

noncomputable section
namespace GSQ.Patch
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

def kappa (R T : ℝ) := T^2 / (4 * R^2)

def coeff (b s : ℝ) := (8 * Real.pi) * (1+b*s)^2 * deriv bump s

def slope (b s : ℝ) :=
  (8*Real.pi) * (2*(1+b*s)*b) * deriv bump s +
    (8*Real.pi) * (1+b*s)^2 * deriv (deriv bump) s

lemma coeff_smooth : ContDiff ℝ ∞ (Function.uncurry coeff) := by
  have h := (contDiff_infty_iff_deriv.mp smooth_bump).2
  exact (contDiff_const.mul ((contDiff_const.add
    (contDiff_fst.mul contDiff_snd)).pow 2)).mul (h.comp contDiff_snd)

lemma slope_smooth : ContDiff ℝ ∞ (Function.uncurry slope) := by
  have h := (contDiff_infty_iff_deriv.mp smooth_bump).2
  have h1 := (contDiff_infty_iff_deriv.mp h).2
  have hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1 + p.1*p.2) := by fun_prop
  exact ((contDiff_const.mul ((contDiff_const.mul hv).mul contDiff_fst)).mul
    (h.comp contDiff_snd)).add
    ((contDiff_const.mul (hv.pow 2)).mul (h1.comp contDiff_snd))

lemma coeff_deriv (b s : ℝ) : HasDerivAt (coeff b) (slope b s) s := by
  have h := (((((hasDerivAt_id' s).const_mul b).const_add 1).pow 2).const_mul
    (8 * Real.pi)).fun_mul (((contDiff_infty_iff_deriv.mp smooth_bump).2.differentiable
      (by simp) s).hasDerivAt)
  unfold coeff slope
  simpa only [Nat.cast_ofNat,mul_one,Nat.reduceSub,pow_one,Pi.pow_apply] using h

lemma profile_eq (R T s : ℝ) : profile R T s = coeff (kappa R T) s / T^2 := by
  unfold profile coeff kappa
  ring

lemma profile_d_eq (R T s : ℝ) : deriv (profile R T) s = slope (kappa R T) s / T^2 := by
  rw [profile_deriv]
  unfold slope kappa
  ring

abbrev Vars := ℝ × ℝ × ℂ × ℂ

def path (x : Vars) : ℝ := coeff x.2.1 (‖x.2.2.1 - x.1 • x.2.2.2‖^2)

def q1 : Vars → ℝ := ellQuot path
def q2 : Vars → ℝ := ellQuot q1

lemma path_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {z d : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hz : ContDiff ℝ ∞ z) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (fun x => coeff (b x) (‖z x - a x • d x‖^2)) :=
  by
    let h := fun x => z x - a x • d x
    have hh : ContDiff ℝ ∞ h := hz.sub (ha.smul hd)
    have hn : ContDiff ℝ ∞ (fun x => ‖h x‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (f := h) hh
    change ContDiff ℝ ∞ (Function.uncurry coeff ∘ fun x => (b x, ‖h x‖ ^ 2))
    exact coeff_smooth.comp (f := fun x => (b x, ‖h x‖ ^ 2)) (hb.prodMk hn)

lemma path_smooth : ContDiff ℝ ∞ path :=
  path_comp (a := fun z : Vars => z.1) (b := fun z => z.2.1)
    (z := fun z => z.2.2.1) (d := fun z => z.2.2.2)
    contDiff_fst (contDiff_fst.comp contDiff_snd)
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))

lemma quot_smooth {f : Vars → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (ellQuot f) :=
  contDiffOn_univ.mp (ellQuot_on isOpen_univ (fun _ _ _ _ => trivial) hf.contDiffOn)

lemma q1_smooth : ContDiff ℝ ∞ q1 := quot_smooth path_smooth
lemma q2_smooth : ContDiff ℝ ∞ q2 := quot_smooth q1_smooth

lemma path_zero (b : ℝ) (z d : ℂ) : path (0,b,z,d) = coeff b (‖z‖^2) := by simp [path]

lemma path_tangent (b : ℝ) (z d : ℂ) :
    q1 (0,b,z,d) = slope b (‖z‖^2) * (-(2*⟪z,d⟫)) := by
  have h := ellQuot_zero (U := univ) isOpen_univ path_smooth.contDiffOn
    (y := (b,z,d)) (mem_univ _)
  have he : HasDerivAt (fun a : ℝ => z - a • d) (-d) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_sub z
  have hd := he.norm_sq
  simp only [zero_smul,sub_zero,inner_neg_right,mul_neg] at hd
  have hm := (coeff_deriv b _).comp 0 hd
  simp only [zero_smul,sub_zero] at hm
  exact h.unique hm

lemma quot1_eq (a b : ℝ) (z d : ℂ) :
    coeff b (‖z-a • d‖^2) - coeff b (‖z‖^2) = a * q1 (a,b,z,d) := by
  have hh := ellQuot_mul isOpen_univ (fun _ _ _ _ => trivial) path_smooth.contDiffOn
    (mem_univ (a,b,z,d))
  rw [show path (0,(a,b,z,d).2) = _ from path_zero b z d] at hh
  exact hh

lemma quot2_eq (a b : ℝ) (z d : ℂ) :
    q1 (a,b,z,d) = slope b (‖z‖^2) * (-(2*⟪z,d⟫)) + a * q2 (a,b,z,d) := by
  have hh := ellQuot_mul isOpen_univ (fun _ _ _ _ => trivial) q1_smooth.contDiffOn
    (mem_univ (a,b,z,d))
  rw [← path_tangent,add_comm]
  exact sub_eq_iff_eq_add.mp hh

def rest (a b : ℝ) (z d : ℂ) : ℝ :=
  q1 (a,b,z,d) - q2 (a,b,z,d)*⟪z,d⟫/‖d‖^2

def angle (b : ℝ) (z d : ℂ) : ℝ :=
  slope b (‖z‖^2) * spin (z^2) d

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : E} {a b : E → ℝ} {z d : E → ℂ}

lemma rest_smooth (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hz : ContDiffAt ℝ ∞ z x) (hd : ContDiffAt ℝ ∞ d x) (hne : d x ≠ 0) :
    ContDiffAt ℝ ∞ (fun u => rest (a u) (b u) (z u) (d u)) x := by
  have h := ha.prodMk (hb.prodMk (hz.prodMk hd))
  exact (q1_smooth.contDiffAt.comp x h).sub
    (((q2_smooth.contDiffAt.comp x h).mul (hz.inner ℝ hd)).div ((hd.norm ℝ hne).pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)))

lemma angle_smooth (hb : ContDiffAt ℝ ∞ b x)
    (hz : ContDiffAt ℝ ∞ z x) (hd : ContDiffAt ℝ ∞ d x) (hne : d x ≠ 0) :
    ContDiffAt ℝ ∞ (fun u => angle (b u) (z u) (d u)) x := by
  exact (slope_smooth.contDiffAt.comp x
    (hb.prodMk ((contDiff_norm_sq ℝ).contDiffAt.comp x hz))).mul (spin_diff (hz.pow 2) hd hne)

end GSQ.Patch
