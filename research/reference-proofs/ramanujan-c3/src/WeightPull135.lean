import Positive135
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {g : GLPoints m ℂ} {q : SplitPoints r ℂ → SplitPoints r ℂ}
  (eq : ∀ t, g * T.t t * g⁻¹ = T.t (q t))

include eq in
theorem normalizer_weight (i : Fin r) :
    ∃ a : Weight r, ∀ t, wtEval a t = q t i := by
  have h1 : q 1 = 1 := T.injective (by rw [← eq,map_one,mul_one,mul_inv_cancel])
  have hm (t s) : q (t*s) = q t * q s := by
    apply T.injective
    rw [← eq,map_mul,map_mul,← eq,← eq]
    group
  let χ : SplitPoints r ℂ →* ℂ := {
    toFun := fun t => q t i
    map_one' := by simp [h1]
    map_mul' := by intro a b; simp [hm] }
  obtain ⟨p,hp⟩ := T.inverse i
  let P := rightShift (MvPolynomial.bind₁ (leftSlots g) p) g⁻¹
  have e : ⇑χ = fun t => MvPolynomial.eval (entriesInv (T.t t)) P := by
    funext t
    unfold P
    rw [eval_rightShift,eval_leftShift,← mul_assoc,eq]
    exact (hp (q t)).symm
  obtain ⟨a,h⟩ := weightSpan.character χ (by rw [e];exact T.regular_span (RingHom.id ℂ) P)
  exact ⟨a,fun t => Units.ext (DFunLike.congr_fun h t)⟩

#print axioms normalizer_weight
