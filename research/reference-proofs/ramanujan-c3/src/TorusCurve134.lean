import CenterConsequence133
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module MvPolynomial
noncomputable section
variable {m r : ℕ}

def joinTorus (x : SplitPoints r ℂ) (z : ℂ) : SplitPoints r ℂ :=
  fun i => Units.mk0 (Complex.exp (z * Complex.log (x i))) (Complex.exp_ne_zero _)

theorem joinTorus_zero (x : SplitPoints r ℂ) : joinTorus x 0 = 1 := by
  funext i
  apply Units.ext
  simp [joinTorus]

theorem joinTorus_one (x : SplitPoints r ℂ) : joinTorus x 1 = x := by
  funext i
  apply Units.ext
  simp [joinTorus,Complex.exp_log]

theorem joinTorus_diff (x : SplitPoints r ℂ) {f : SplitPoints r ℂ → ℂ}
    (h : f ∈ weightSpan ℂ r) : Differentiable ℂ (fun z => f (joinTorus x z)) := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    change Differentiable ℂ (fun z => ((∏ i, joinTorus x z i ^ a i : ℂˣ) : ℂ))
    simp only [Units.coe_prod,Units.val_zpow_eq_zpow_val]
    apply Differentiable.fun_finsetProd
    intro i _
    exact (differentiable_id.mul_const (Complex.log (x i))).cexp.zpow
      (Or.inl fun _ => Complex.exp_ne_zero _)
  | zero => exact differentiable_const _
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul a _ _ ha => exact ha.const_smul a

#print axioms joinTorus_diff
