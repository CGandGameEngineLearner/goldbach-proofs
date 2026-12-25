import Conjectures.Bsd.ClosureUpperWaveBV1

open Conjectures.Bsd.ErUpperMegaB
open Filter
open scoped Topology

namespace HalfPlaneBridge
variable {E : WeierstrassCurve ℚ} {f g : ℂ → ℂ}

lemma agree (a : HW.Euler E f) (b : HW.Euler E g) :
    f =ᶠ[𝓝 (2:ℂ)] g := by
  have near : ∀ᶠ z : ℂ in 𝓝 2, 3/2 < z.re :=
    (Complex.continuous_re.tendsto _).eventually_const_lt (by norm_num)
  exact near.mono fun z hz => (a z hz).unique (b z hz)

lemma localEq (hf : HW.IsLFunction E f) (bg : HW.Euler E g)
    (hg : ∀ z : ℂ, 1 < z.re → DifferentiableAt ℂ g z ∧ g z ≠ 0)
    {z : ℂ} (hz : 1 < z.re) : f =ᶠ[𝓝 z] g := by
  let U := {s : ℂ | 1 < s.re}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have pre : IsPreconnected U :=
    (convex_halfSpace_gt Complex.reLm.isLinear 1).isPreconnected
  have ag : AnalyticOnNhd ℂ g U :=
    DifferentiableOn.analyticOnNhd (fun w hw => (hg w hw).1.differentiableWithinAt) op
  have af : AnalyticOnNhd ℂ f U := fun w _ => hf.1.analyticAt w
  have eq := af.eqOn_of_preconnected_of_eventuallyEq ag pre
    (show (2:ℂ) ∈ U by simp [U]) (agree hf.2 bg)
  exact (op.eventually_mem hz).mono fun w hw => eq hw

lemma zeroFree (h : HW.Radial E) (hf : HW.IsLFunction E f) {s : ℂ} (hs : 1 < s.re) :
    f s ≠ 0 := by
  obtain ⟨g,bg,hg,_⟩ := h
  rw [(localEq hf bg hg hs).eq_of_nhds]
  exact (hg s hs).2

lemma bound (a : Arithmetic) (E : WeierstrassCurve ℚ) (he : E.IsElliptic)
    (L : ℂ → ℂ) (h : HW.IsLFunction E L) :
    (∀ s : ℂ, 3/2 < s.re → L s ≠ 0) ∧
    ∃ n : ℕ, analyticOrderAt L 1 = (n : ℕ∞) ∧ HW.pointRank E ≤ (n : Cardinal) :=
  ⟨fun _ hs => zeroFree (a E he).2.2 h (by linarith),(a E he).1 L h⟩
end HalfPlaneBridge
open HalfPlaneBridge

theorem Conjectures.Bsd.UpperWbWindowToUpperRoots : (Conjectures.Bsd.UpperWaveBV1.WaveBWindowToUpperRoots) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro radial E he L h s hs _
    exact zeroFree (radial E he) h hs
  · intro radial E he L h r _ hr
    obtain ⟨g,bg,hg,d⟩ := radial E he
    filter_upwards [d r hr (r-1/2) (by linarith),self_mem_nhdsWithin] with x hx hp
    have xp : 0 < x := hp
    have eq := localEq h bg hg (show 1 < (1+(x:ℂ)).re by simp [xp])
    rw [eq.eq_of_nhds,eq.deriv_eq]
    exact hx
  · intro completion ar E he
    obtain ⟨L,Λ,h,_⟩ := completion E he
    refine ⟨⟨L,h,?_⟩,fun f hf => bound ar E he f hf⟩
    intro g hg
    have hg' : HW.IsLFunction E g := hg
    exact AnalyticOnNhd.eq_of_eventuallyEq
      (fun w _ => hg'.1.analyticAt w) (fun w _ => h.1.analyticAt w) (agree hg'.2 h.2)
  · intro _ ar E he L h
    exact bound ar E he L h
