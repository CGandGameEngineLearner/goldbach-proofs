import Orthogonal141
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)



open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm


open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

def outer (C : PinnedAction D) (g : absoluteGaloisGroup F) : GLPoints m ℂ :=
  (asGL m).symm (C.lift g).val

theorem move_weight (C : PinnedAction D) (g : absoluteGaloisGroup F)
    (hu : RootMap D.target (neutral B) b u) (t : SplitPoints r ℂ) :
    (D.target.t t).val * move (outer C g) (velocity u) =
      (wtEval (C.chars g b) t : ℂ) • (move (outer C g) (velocity u) * (D.target.t t).val) := by
  obtain ⟨s,hs,he⟩ := C.transport g⁻¹ t
  have hc : (outer C g)⁻¹ * D.target.t t * outer C g = D.target.t s := by
    simp only [outer,dualConj,map_inv,Subgroup.coe_inv,inv_inv] at hs ⊢
    exact hs
  have e : D.target.t t * outer C g = outer C g * D.target.t s := by rw [← hc];group
  have f : (outer C g)⁻¹ * D.target.t t = D.target.t s * (outer C g)⁻¹ := by rw [← hc];group
  have a : (D.target.t s).val * velocity u =
      (wtEval b s : ℂ) • (velocity u * (D.target.t s).val) := by
    have q := congrArg (fun M => M * (D.target.t s).val) (velocity_weight hu s)
    simpa only [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one,smul_mul_assoc] using q
  unfold move
  have hw := he (C.chars g b)
  rw [map_inv] at hw
  change wtEval ((C.chars g).symm (C.chars g b)) s = _ at hw
  rw [LinearEquiv.symm_apply_apply] at hw
  rw [← hw,← Matrix.mul_assoc,← Matrix.mul_assoc,← Units.val_mul,e,Units.val_mul,
    Matrix.mul_assoc _ (D.target.t s).val,a,mul_smul_comm,smul_mul_assoc,
    Matrix.mul_assoc _ ((outer C g)⁻¹).val,← Units.val_mul,f,Units.val_mul]
  simp only [Matrix.mul_assoc]

#print axioms move_weight
