import AxisBound
namespace ResearchSupport.Defs.Ramanujan.C3.PureComparison
open Module Integration
noncomputable section


variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [Group W] [TopologicalSpace W] {D : WeilFrame W} {B : DualFrame W V}
  {P Q : LocalWD D B} {φ ψ : W × SL →* B.G}


variable (hp : Completes P φ) (hq : Completes Q ψ)
    (X : End ℂ V) (he : Q.N * X = X * P.N)

theorem half_le (D : WeilFrame W) : ‖(D.half D.frob : ℂ)‖ ≤ 1 := by
  have h : (1 : ℝ) < D.q := by exact_mod_cast D.q_gt
  have hs := Real.one_le_sqrt.mpr h.le
  simp only [WeilFrame.half,halfNorm,MonoidHom.coe_mk,OneHom.coe_mk,D.degree_frob,zpow_one,
    Units.val_mk0,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact inv_le_one_of_one_le₀ hs

omit [FiniteDimensional ℂ V] in
theorem split_frob (hp : Completes P φ) (n : ℕ) :
    (P.r D.frob).val.val ^ n = wdValue φ (D.frob^n,1) * slice φ (diagonal (D.half D.frob ^ n)) := by
  have e : (P.r D.frob).val.val = wdValue φ (D.frob,diagonal (D.half D.frob)) :=
    congrArg (fun g : B.G => g.val.val) (hp.1.1 D.frob).symm
  rw [e,← map_pow,map_pow diagonal]
  change wdValue φ (D.frob^n,diagonal (D.half D.frob)^n) =
    wdValue φ (D.frob^n,1) * wdValue φ (1,diagonal (D.half D.frob)^n)
  rw [← map_mul]
  simp

omit [FiniteDimensional ℂ V] in
theorem split_inv (hp : Completes P φ) (n : ℕ) :
    ((P.r D.frob).val⁻¹).val ^ n =
      slice φ (diagonal (D.half D.frob ^ n))⁻¹ * wdValue φ ((D.frob^n)⁻¹,1) := by
  have e : ((P.r D.frob).val⁻¹).val = wdValue φ (D.frob,diagonal (D.half D.frob))⁻¹ := by
    change _ = (φ ((D.frob,diagonal (D.half D.frob))⁻¹)).val.val
    rw [← hp.1.1 D.frob,map_inv φ]
    rfl
  rw [e,← map_pow,inv_pow,map_pow diagonal]
  change wdValue φ ((D.frob^n)⁻¹,(diagonal (D.half D.frob)^n)⁻¹) =
    wdValue φ (1,(diagonal (D.half D.frob)^n)⁻¹) * wdValue φ ((D.frob^n)⁻¹,1)
  rw [← map_mul]
  simp

include hp hq he in
theorem frob_control (bp : BoundedWeil (B := B) φ) (bq : BoundedWeil (B := B) ψ) :
    controlled boundedSeq (fun n =>
      (Q.r D.frob).val.val ^ n * X * ((P.r D.frob).val⁻¹).val ^ n) := by
  have h : ∀ n : ℕ, ‖((D.half D.frob ^ n : ℂˣ) : ℂ)‖ ≤ 1 := by
    intro n
    rw [Units.val_pow_eq_pow_val,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (half_le D)
  have ha := axis_bound hp hq X he (fun n => D.half D.frob ^ n) h
  have hq' : controlled boundedSeq (fun n : ℕ => wdValue ψ (D.frob^n,1)) := by
    intro v l
    obtain ⟨c,hc⟩ := bq v l
    exact ⟨c,fun n => hc _⟩
  have hp' : controlled boundedSeq (fun n : ℕ => wdValue φ ((D.frob^n)⁻¹,1)) := by
    intro v l
    obtain ⟨c,hc⟩ := bp v l
    exact ⟨c,fun n => hc _⟩
  simpa only [split_frob hq,split_inv hp,mul_assoc] using
    controlled_mul boundedSeq (controlled_mul boundedSeq hq' ha) hp'
