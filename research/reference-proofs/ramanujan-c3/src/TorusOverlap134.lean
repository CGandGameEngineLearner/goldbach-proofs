import TorusCurve134
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module MvPolynomial
noncomputable section
variable {m r : ℕ}

theorem curve_intersect (f g : ℂ → ℂ) (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (hf : f 1 ≠ 0) (hg : g 0 ≠ 0) : ∃ z, f z ≠ 0 ∧ g z ≠ 0 := by
  by_contra! he
  have hz : ∀ᶠ z in nhds (0 : ℂ), g z ≠ 0 :=
    dg.continuous.continuousAt.eventually_ne hg
  have h : Filter.EventuallyEq (nhds (0 : ℂ)) f (fun _ => 0) :=
    hz.mono fun z h => by_contra fun hn => h (he z hn)
  have a : AnalyticOnNhd ℂ f Set.univ := fun z _ => df.analyticAt z
  exact hf (congrFun (a.eq_of_eventuallyEq (fun _ _ => analyticAt_const) h) 1)

open Reynolds
theorem torus_shift {H L : Subgroup (GLPoints m ℂ)} (T : TorusChart r H)
    (h : T.t.range ≤ L) (x : SplitPoints r ℂ) : openShift L (T.t x) := by
  intro p q hp hq
  let e := fun (f : Reg m ℂ) (z : ℂ) => eval (entriesInv (T.t (joinTorus x z))) f
  have hd (f : Reg m ℂ) : Differentiable ℂ (e f) := by
    exact joinTorus_diff x (T.regular_span (RingHom.id ℂ) f)
  obtain ⟨z,a,b⟩ := curve_intersect (e p) (e q) (hd p) (hd q)
    (by simpa only [e,joinTorus_one] using hp)
    (by simpa only [e,joinTorus_zero,map_one] using hq)
  exact ⟨_,h ⟨joinTorus x z,rfl⟩,a,b⟩

#print axioms torus_shift
