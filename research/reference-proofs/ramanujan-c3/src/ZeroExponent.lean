import TwistCommutes
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S : StandardLevi (G.group.localPoints v) r}
  (e : RealExponent S)


open ResearchSupport.Defs.Ramanujan.Integration


theorem exponent_zero (D : BasedDual G B r) (p : PlaceLift v)
    (h : exponentElement e D p = 1) (b : Weight r) :
    ∑ i, e.power i * (pairing (e.weight i) b : ℝ) = 0 := by
  let t := fun i => coEval (e.weight i) (normPower p.frame.q p.frame.q_gt (e.power i))
  have ht : ∏ i, t i = 1 := by
    apply D.target.injective
    rw [map_one]
    exact (asGL m).map_eq_one_iff.mp h
  have hw := congrArg (weightCharacter ℂ b) ht
  rw [map_prod,map_one] at hw
  change ∏ i, (wtEval b (t i) : ℂ) = 1 at hw
  have hq : (0 : ℝ) < p.frame.q := by exact_mod_cast Nat.zero_lt_of_lt p.frame.q_gt
  have hlog : 0 < Real.log p.frame.q := Real.log_pos (by exact_mod_cast p.frame.q_gt)
  have ha := congrArg (fun z : ℂ => Real.log ‖z‖) hw
  rw [norm_prod,Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (wtEval b (t i)).ne_zero),
    norm_one,Real.log_one] at ha
  apply (mul_eq_zero.mp (show (∑ i, e.power i * (pairing (e.weight i) b : ℝ)) *
      Real.log p.frame.q = 0 from ?_)).resolve_right hlog.ne'
  rw [Finset.sum_mul,← neg_zero,← ha,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hc : pairing b (e.weight i) = pairing (e.weight i) b := by simp [pairing,mul_comm]
  simp only [t,eval_pair,hc,Units.val_zpow_eq_zpow_val,norm_zpow,normPower,Units.val_mk0,
    Complex.norm_real,Real.norm_of_nonneg (Real.rpow_pos_of_pos hq _).le,Real.log_zpow,Real.log_rpow hq]
  ring
