import BoundProduct
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η) (p : PlaceLift v)



open ResearchSupport.Defs.Ramanujan.Integration

def DualDegreeData.removeShift (C : PinnedAction D)
    (φ : p.weil × SL →* B.G) : p.weil × SL →* B.G where
  toFun a := (d.shift p a.1)⁻¹ * φ a
  map_one' := by
    have h : d.shift p 1 = 1 := Subtype.ext (by simp [shift,weilValue])
    change (d.shift p 1)⁻¹ * φ 1 = 1
    rw [h,map_one,inv_one,one_mul]
  map_mul' a b := by
    have h : d.shift p (a*b).1 = d.shift p b.1 * d.shift p a.1 := by
      apply Subtype.ext
      simp [shift,weilValue,mul_add,← zpow_add,add_comm]
    have hc : Commute (d.shift p b.1) (φ a) :=
      Subtype.ext ((d.commutes C (Reynolds.based_orbit D).generates (φ a)).zpow_left _).eq
    rw [h,mul_inv_rev,map_mul,mul_assoc,← mul_assoc (d.shift p b.1)⁻¹,
      hc.inv_left.eq,mul_assoc,mul_assoc]

theorem DualDegreeData.pure_unshift (C : PinnedAction D)
    (P Q : LocalWD p.frame (localDual B p)) (h : PureZero P)
    (g : B.G) (hr : ∀ w, g * (show B.G from P.r w) * g⁻¹ =
      d.shiftedWeil p C (Reynolds.based_orbit D).generates Q.r w)
    (hN : conjMap g.val P.N = Q.N) : PureZero Q := by
  obtain ⟨φ,⟨⟨hd,n,hn,ha,hu⟩,hj,hp⟩,hb⟩ := h
  let ψ := (MulAut.conj g).toMonoidHom.comp φ
  let f := d.removeShift p C ψ
  have e (s : SL) : f (1,s) = g * (show B.G from φ (1,s)) * g⁻¹ := by
    have he : d.shift p 1 = 1 := Subtype.ext (by simp [shift,weilValue])
    change (d.shift p 1)⁻¹ * ψ (1,s) = ψ (1,s)
    rw [he,inv_one,one_mul]
  have sc : SemiconjBy g.val.val P.N Q.N := by
    change g.val.val * P.N = Q.N * g.val.val
    rw [← hN]
    change g.val.val * P.N = g.val.val * P.N * (g.val⁻¹).val * g.val.val
    rw [mul_assoc _ (g.val⁻¹).val,Units.inv_mul,mul_one]
  have hc : Q.N^n = 0 := by
    apply g.val.mul_left_inj.mp
    rw [← (sc.pow_right n).eq,ha,mul_zero,zero_mul]
  refine ⟨f,⟨⟨fun w => ?_,n,hn,hc,fun t => ?_⟩,fun s => ?_,fun v l => ?_⟩,fun v l => ?_⟩
  · change (d.shift p w)⁻¹ * (g * (show B.G from φ (w,diagonal (p.frame.half w))) * g⁻¹) = Q.r w
    rw [hd,hr]
    exact inv_mul_cancel_left _ _
  · change (f (1,upper t)).val.val = _
    rw [e]
    change g.val.val * wdValue φ (1,upper t) * (g.val⁻¹).val = _
    rw [hu,rootIntertwine g.val Q.N P.N n n hc ha hN t,mul_assoc,Units.mul_inv,mul_one]
  · change (f (1,s)).val ∈ B.J
    rw [e]
    exact B.normal g.val g.property _ (hj s)
  · obtain ⟨q,hq⟩ := hp ((g.val⁻¹).val v) (l.comp g.val.val)
    refine ⟨q,fun s => ?_⟩
    change l ((f (1,s)).val.val v) = _
    rw [e]
    exact hq s
  · exact d.bound_product p (fun w => (ψ (w,1)).val.val v)
      (fun r => hb ((g.val⁻¹).val v) (r.comp g.val.val)) l
