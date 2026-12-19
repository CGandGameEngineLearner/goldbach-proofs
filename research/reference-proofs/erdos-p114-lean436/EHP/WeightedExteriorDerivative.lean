module

public import EHP.WeightedExteriorDegree

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

theorem weightedExteriorAtDegree_derivative (B:ℂ[X]) (m:ℕ) (hB:B.natDegree≤m)
    (g H:ℂ→ℂ) (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (t:ℂ) (ht:t∈ball (0:ℂ) 1) (ht0:t≠0) :
    t*deriv (weightedExteriorAtDegree B m g H) t=
      (m:ℂ)*weightedExteriorAtDegree B m g H t -
      t^m*B.derivative.eval (g t/t)*exteriorJacobian g t*H t/t +
      t^(m+1)*B.eval (g t/t)*deriv H t := by
  have he : weightedExteriorAtDegree B m g H =ᶠ[𝓝 t]
      (fun s=>s^m*B.eval (g s/s)*H s) := by
    filter_upwards [eventually_ne_nhds ht0] with s hs
    exact weightedExteriorAtDegree_nonzero B m hB g H s hs
  have hf : HasDerivAt (fun s:ℂ=>g s/s) ((deriv g t*t-g t)/t^2) t := by
    simpa only [Pi.div_apply,id_eq,mul_one] using!
      (hga t ht).differentiableAt.hasDerivAt.div (hasDerivAt_id t) ht0
  have hd := (((hasDerivAt_id t).pow m).mul
    ((B.hasDerivAt (g t/t)).comp (h:=fun s:ℂ=>g s/s) t hf)).mul
      (hHa t ht).differentiableAt.hasDerivAt
  have hder := (hd.congr_of_eventuallyEq he).deriv
  rw [hder,weightedExteriorAtDegree_nonzero B m hB g H t ht0]
  simp only [Function.comp_def,Pi.mul_apply,Pi.pow_apply,id_eq,mul_one,exteriorJacobian]
  have hp : (m:ℂ)*t^(m-1)*t=(m:ℂ)*t^m := by
    by_cases hm:m=0
    · subst m; simp
    · rw [mul_assoc,←pow_succ, Nat.sub_add_cancel (by omega : 1≤m)]
  rw [pow_succ]
  field_simp [ht0]
  linear_combination t*B.eval (g t/t)*H t*hp

end EHP
