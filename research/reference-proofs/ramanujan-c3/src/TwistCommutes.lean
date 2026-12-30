import RealExponentTest
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S : StandardLevi (G.group.localPoints v) r}
  (e : RealExponent S)


open ResearchSupport.Defs.Ramanujan.Integration

theorem twist_commutes (L : DualLeviAt C p S)
    (P Q : LocalWD p.frame L.frame) (ht : IsRealParameterTwist L e P Q) :
    Commute (exponentElement e D p).val (P.r p.frame.frob).val.val ∧
    Commute (exponentElement e D p).val P.N := by
  let a := exponentElement e D p
  let w := p.frame.frob
  let b := (P.r w).val
  have h : (Q.r w).val = a * b := by rw [ht.2,p.frame.degree_frob,zpow_one]
  constructor
  · have f := ht.2 (w*w)
    rw [map_mul,Subgroup.coe_mul,h,map_mul,toAdd_mul,
      p.frame.degree_frob,zpow_add,zpow_one,map_mul,Subgroup.coe_mul] at f
    have u : a * b * (a * b) = a * a * (b * b) := f
    rw [← mul_assoc,← mul_assoc (a*a),mul_right_cancel_iff,mul_assoc,mul_assoc,
      mul_left_cancel_iff] at u
    exact congrArg Units.val u.symm
  · have f := Q.covariance w
    rw [ht.1,h] at f
    have hb : conjMap b P.N = (p.frame.half w : ℂ)^2 • P.N := P.covariance w
    have fa : conjMap a (conjMap b P.N) = (p.frame.half w : ℂ)^2 • P.N := by
      convert f using 1
      simp [conjMap,mul_assoc]
    rw [hb,map_smul] at fa
    have ha := smul_right_injective (End ℂ (Fin m → ℂ))
      (pow_ne_zero 2 (p.frame.half w).ne_zero) fa
    change a.val * P.N * (a⁻¹).val = P.N at ha
    change a.val * P.N = P.N * a.val
    exact (by rw [mul_assoc _ (a⁻¹).val, Units.inv_mul,mul_one] :
      a.val * P.N = a.val * P.N * (a⁻¹).val * a.val).trans (congrArg (· * a.val) ha)
