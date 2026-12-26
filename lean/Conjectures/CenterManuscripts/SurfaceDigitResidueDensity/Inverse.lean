import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Diff

/-!
The inverse of (y,z) ↦ (y,z − y log(1+z)) is smooth near zero. Its second component gives the
correction to the leading approximation for the real digit crossing.
-/

namespace SDR
noncomputable section
open Filter Topology Finset

open Real
structure Root where
  f : ℝ × ℝ → ℝ
  cd : ContDiffAt ℝ ⊤ f 0
  zero : f 0 = 0
  eqn : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), f p - p.1 * log (1 + f p) = p.2

lemma root_exists : Nonempty Root := by
  let F (p : ℝ × ℝ) := (p.1, p.2 - p.1 * log (1+p.2))
  have hz : F 0 = 0 := by simp [F]
  have hc : ContDiffAt ℝ ⊤ F 0 := by unfold F; fun_prop (disch := simp)
  have hd : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : _ →L[ℝ] _) 0 := by
    have f1 := hasFDerivAt_fst (𝕜:=ℝ) (p:=(0:ℝ × ℝ))
    have f2 := hasFDerivAt_snd (𝕜:=ℝ) (p:=(0:ℝ × ℝ))
    have h := f1.prodMk (f2.sub (f1.mul ((f2.const_add 1).log (by simp))))
    convert h using 1
    ext <;> simp
  let e := hc.toOpenPartialHomeomorph F hd (by simp)
  have he : (0:ℝ × ℝ) ∈ e.target := hz ▸ hc.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have h0 : e.symm 0 = 0 := by
    conv => lhs; rw [← hz]
    exact hc.localInverse_apply_image hd (by simp)
  have hh : ContDiffAt ℝ ⊤ e.symm 0 := by
    have h := hc.to_localInverse hd (by simp)
    rw [hz] at h
    exact h
  refine ⟨⟨fun p => (e.symm p).2, hh.snd, by simp [h0],?_⟩⟩
  filter_upwards [e.open_target.mem_nhds he] with p hp
  have ht : F (e.symm p) = p := e.right_inv hp
  have hx : (e.symm p).1 = p.1 := by have ht1 := congrArg Prod.fst ht; exact ht1
  rw [← hx]
  exact congrArg Prod.snd ht

abbrev Pars := ℝ × ℝ × ℝ × ℝ
def base : Pars := (0,0,1,0)
def poly (p : Pars) (x : ℝ) := (1+x)^2 + p.1*(1+x) + p.2.1
def arg (p : Pars) (x : ℝ) := (poly p x * p.2.2.2, poly p x * p.2.2.1 - 1)
def fine (r : Root) (p : Pars) (x : ℝ) := poly p x * log (1+r.f (arg p x))

lemma arg_zero : arg base 0 = 0 := by simp [arg,base,poly]

lemma fine_cd (r : Root) : ContDiffAt ℝ ⊤ (Function.uncurry (fine r)) (base,0) := by
  have h : ContDiffAt ℝ ⊤ r.f (arg base 0) := arg_zero.symm ▸ r.cd
  have hd := h.comp (f:=Function.uncurry arg) (base,0)
    (by unfold Function.uncurry arg poly; fun_prop)
  refine ContDiffAt.mul (f := Function.uncurry poly) ?_ ((contDiffAt_const.add hd).log ?_)
  · unfold Function.uncurry poly; fun_prop
  · simp [Function.uncurry,arg_zero,r.zero]

lemma fine_eq (r : Root) : fine r base =ᶠ[𝓝 0] fun x => (1+x)^2 * (2 * log (1+x)) := by
  have h : Tendsto (arg base) (𝓝 0) (𝓝 0) := by
    rw [← arg_zero]
    exact (show Continuous (arg base) by unfold arg poly; fun_prop).continuousAt
  filter_upwards [h.eventually r.eqn] with x hx
  change r.f _ - (arg base x).1 * log _ = (arg base x).2 at hx
  simp only [arg,poly,base,mul_zero,zero_mul,add_zero,mul_one,sub_zero] at hx
  simp only [fine,arg,poly,base,mul_zero,zero_mul,add_zero,mul_one,hx,add_sub_cancel,Real.log_pow]
  norm_num

lemma step_deriv {f g : ℝ → ℝ} {k : ℕ} (h : ∀ x, 0 < 1+x → HasDerivAt f (g x) x) :
    iteratedDeriv (k+1) f 0 = iteratedDeriv k g 0 := by
  rw [iteratedDeriv_succ']
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with x hx
  exact (h x (by linarith)).deriv

lemma fine_deriv (r : Root) : iteratedDeriv 8 (fine r base) 0 = -480 := by
  rw [(fine_eq r).iteratedDeriv_eq]
  refine (step_deriv (k:=7) (g:=fun x => 2*(1+x)*(2*log (1+x)) + 2*(1+x)) ?_).trans ?_
  · intro x h
    have hx := (hasDerivAt_id' x).const_add 1
    have hl := hx.log h.ne'
    convert ((hx.fun_pow 2).fun_mul (hl.const_mul 2)) using 1
    field_simp; ring
  refine (step_deriv (k:=6) (g:=fun x => 4*log (1+x) + 6) ?_).trans ?_
  · intro x h
    have hx := (hasDerivAt_id' x).const_add 1
    have hl := hx.log h.ne'
    convert (((hx.const_mul 2).fun_mul (hl.const_mul 2)).add (hx.const_mul 2)) using 1
    field_simp; ring
  refine (step_deriv (k:=5) (g:=fun x => 4/(1+x)^1) ?_).trans ?_
  · intro x h
    have hx := (hasDerivAt_id' x).const_add 1
    have hl := hx.log h.ne'
    convert ((hl.const_mul 4).add_const 6) using 1
    field_simp
  refine (step_deriv (k:=4) (g:=fun x => -4/(1+x)^2) ?_).trans ?_
  · intro x h
    have hx := (hasDerivAt_id' x).const_add 1
    convert ((hasDerivAt_const x (4:ℝ)).div (hx.fun_pow 1) (by positivity)) using 1
    field_simp; ring
  refine (step_deriv (k:=3) (g:=fun x => 8/(1+x)^3) ?_).trans ?_
  · intro x h
    have hx := (hasDerivAt_id' x).const_add 1
    convert ((hasDerivAt_const x (-4:ℝ)).div (hx.fun_pow 2) (by positivity)) using 1
    field_simp; ring
  refine (step_deriv (k:=2) (g:=fun x => -24/(1+x)^4) ?_).trans ?_
  · intro x h
    have hx := (hasDerivAt_id' x).const_add 1
    convert ((hasDerivAt_const x (8:ℝ)).div (hx.fun_pow 3) (by positivity)) using 1
    field_simp; ring
  refine (step_deriv (k:=1) (g:=fun x => 96/(1+x)^5) ?_).trans ?_
  · intro x h
    have hx := (hasDerivAt_id' x).const_add 1
    convert ((hasDerivAt_const x (-24:ℝ)).div (hx.fun_pow 4) (by positivity)) using 1
    field_simp; ring
  refine (step_deriv (k:=0) (g:=fun x => -480/(1+x)^6) ?_).trans ?_
  · intro x h
    have hx := (hasDerivAt_id' x).const_add 1
    convert ((hasDerivAt_const x (96:ℝ)).div (hx.fun_pow 5) (by positivity)) using 1
    field_simp; ring
  norm_num

end
end SDR
