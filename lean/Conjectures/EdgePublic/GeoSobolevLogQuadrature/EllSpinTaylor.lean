import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSpinQuot

noncomputable section
namespace GSQ
open Set
open scoped ContDiff

def spinDomain : Set (ℝ × ℂ × ℂ) := {x | ‖(x.1:ℂ) * x.2.1‖ < 1 ∧ x.2.2 ≠ 0}

def spinParam (x : ℝ × ℂ × ℂ) : ℝ := ellL (x.1 * x.2.1) x.2.2

def spinRem (s : ℝ) (ξ d : ℂ) : ℝ := ellQuot (ellQuot spinParam) (s,ξ,d)

lemma spinDomain_open : IsOpen spinDomain := by
  exact (isOpen_lt (f := fun x : ℝ × ℂ × ℂ => ‖(x.1:ℂ) * x.2.1‖)
    (by fun_prop) continuous_const).inter
    (isOpen_ne_fun (f := fun x : ℝ × ℂ × ℂ => x.2.2) (by fun_prop) continuous_const)

lemma spinDomain_star : ellStar spinDomain := by
  intro x hx l hl
  refine ⟨?_,hx.2⟩
  change ‖((l*x.1:ℝ):ℂ) * x.2.1‖ < 1
  rw [Complex.ofReal_mul,mul_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hl.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hl.2).trans_lt hx.1

lemma spinParam_on : ContDiffOn ℝ ∞ spinParam spinDomain := by
  intro x hx
  have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × ℂ × ℂ => z.2.1) x := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × ℂ × ℂ => z.2.2) x := by fun_prop
  exact (ellL_diff ((ellReal_diff contDiffAt_fst).mul h1) h2 hx.1 hx.2).contDiffWithinAt

lemma spinRem_on : ContDiffOn ℝ ∞ (ellQuot (ellQuot spinParam)) spinDomain :=
  ellQuot_on spinDomain_open spinDomain_star
    (ellQuot_on spinDomain_open spinDomain_star spinParam_on)

lemma spinRem_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → ℝ} {ξ d : E → ℂ} {x : E} (hs : ContDiffAt ℝ ∞ s x)
    (hξ : ContDiffAt ℝ ∞ ξ x) (hd : ContDiffAt ℝ ∞ d x)
    (he : ‖(s x:ℂ) * ξ x‖ < 1) (hne : d x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => spinRem (s z) (ξ z) (d z)) x := by
  have hh : (s x,ξ x,d x) ∈ spinDomain := ⟨he,hne⟩
  exact (spinRem_on.contDiffAt (spinDomain_open.mem_nhds hh)).comp x
    (hs.prodMk (hξ.prodMk hd))

theorem ellL_taylor {s : ℝ} {ξ d : ℂ} (he : ‖(s:ℂ) * ξ‖ < 1) (hd : d ≠ 0) :
    ellL (s * ξ) d = 2*s*spin ξ d + s^2 * spinRem s ξ d := by
  have hm : (s,ξ,d) ∈ spinDomain := ⟨he,hd⟩
  have hz : ((0:ℝ),ξ,d) ∈ spinDomain := ⟨by simp,hd⟩
  have h0 : ellQuot spinParam (0,ξ,d) = 2*spin ξ d :=
    (ellQuot_zero spinDomain_open spinParam_on hz).unique (ellL_deriv ξ d)
  have h1 := ellQuot_mul spinDomain_open spinDomain_star spinParam_on hm
  have h2 := ellQuot_mul spinDomain_open spinDomain_star
    (ellQuot_on spinDomain_open spinDomain_star spinParam_on) hm
  change ellL (s * ξ) d - ellL ((0:ℝ) * ξ) d = s * ellQuot spinParam (s,ξ,d) at h1
  rw [Complex.ofReal_zero,zero_mul,ellL_zero,sub_zero] at h1
  change ellQuot spinParam (s,ξ,d) - ellQuot spinParam (0,ξ,d) = s * spinRem s ξ d at h2
  rw [h0] at h2
  linear_combination h1 + s*h2

end GSQ
