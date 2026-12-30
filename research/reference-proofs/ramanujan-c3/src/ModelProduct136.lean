import ClosedModels136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

namespace ModelSpace

variable {X : Type}
  (K : Set B.G) (j : X → SL →* B.G)
variable (a : valid K j)

def product : W × SL →* B.G where
  toFun z := (a.val.2 z.1).val * j a.val.1 z.2
  map_one' := by change (a.val.2 1).val * j a.val.1 1 = 1; rw [a.property.1,map_one,mul_one]
  map_mul' := by
    rintro ⟨u,s⟩ ⟨v,t⟩
    simp only [Prod.mk_mul_mk,a.property.2.1,map_mul,mul_assoc]
    rw [← mul_assoc (j _ s),← a.property.2.2.2,mul_assoc]

theorem left_value (w : W) : product K j a (w,1) = (a.val.2 w).val := by
  change _ * j a.val.1 1 = _
  rw [map_one,mul_one]

theorem right_value (s : SL) : product K j a (1,s) = j a.val.1 s := by
  change (a.val.2 1).val * _ = _
  rw [a.property.1,one_mul]

theorem upper_cov (φ : W × SL →* B.G) (N : End ℂ (Fin m → ℂ))
    (hn : ∃ n : ℕ, 2 ≤ n ∧ N^n = 0 ∧ ∀ t, wdValue φ (1,upper t) = truncated n N t)
    (w : W) (z : ℂˣ) : conjMap (φ (w,diagonal z)).val N = (z : ℂ)^2 • N := by
  obtain ⟨n,_,he,h⟩ := hn
  have hv : Velocity (fun t => wdValue φ (1,upper t)) N := by
    simp_rw [h]
    exact truncVelocity _ _ he
  have eq (t : ℂ) : (w,diagonal z) * (1,upper t) * (w,diagonal z)⁻¹ =
      (1,upper ((z : ℂ)^2*t)) := by
    ext1
    · simp
    · simp [diagUpper]
  have hl := (Velocity.const (φ (w,diagonal z)).val.val).mul hv
  have hr := (hv.reparam (f := fun t => (z : ℂ)^2*t)
    (by simp) ((hasDerivAt_id' (0 : ℂ)).const_mul _)).mul (Velocity.const (φ (w,diagonal z)).val.val)
  have e := hl.unique (hr.congr (Filter.Eventually.of_forall fun t => by
    simpa only [map_mul] using! congrArg (wdValue φ) (mul_inv_eq_iff_eq_mul.mp (eq t))))
  simp only [zero_mul,add_zero,zero_add,mul_zero,mul_one] at e
  rw [conj_apply,e,mul_assoc,Units.mul_inv,mul_one]

#print axioms upper_cov
#print axioms product
