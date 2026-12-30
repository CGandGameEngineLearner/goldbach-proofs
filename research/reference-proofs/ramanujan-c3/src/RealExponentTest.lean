import Torus
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S : StandardLevi (G.group.localPoints v) r}
  (e : RealExponent S)

theorem real_exponent_one (D : BasedDual G B r) (p : PlaceLift v)
    (h : ∀ z, (exponentElement e D p).val.HasEigenvalue z → ‖z‖ = 1) :
    exponentElement e D p = 1 := by
  unfold exponentElement
  apply (asGL m).map_eq_one_iff.mpr
  apply torus_trivial _ _ _ h
  intro a
  have hq : (0 : ℝ) < p.frame.q := by exact_mod_cast Nat.zero_lt_of_lt p.frame.q_gt
  simp [wtEval,Finset.prod_apply,coEval,normPower,norm_prod,norm_zpow,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hq _).le]

theorem pure_twist_trivial (L : DualLeviAt C p S)
    (P Q : LocalWD p.frame L.frame) (ht : IsRealParameterTwist L e P Q)
    (u : IntertwinerBound P Q) (w : IntertwinerBound Q P)
    (hc : Commute (exponentElement e D p).val (P.r p.frame.frob).val.val)
    (hn : Commute (exponentElement e D p).val P.N) :
    exponentElement e D p = 1 := by
  have he : (Q.r p.frame.frob).val.val =
      (exponentElement e D p).val * (P.r p.frame.frob).val.val := by
    rw [ht.2,p.frame.degree_frob,zpow_one]
    rfl
  exact real_exponent_one e D p (unit_spectrum P Q u w _ ht.1 he hc hn)
