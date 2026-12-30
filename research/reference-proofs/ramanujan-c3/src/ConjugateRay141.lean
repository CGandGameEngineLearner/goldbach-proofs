import ConstantPair141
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

open scoped Matrix.Norms.Operator
open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

def move (g : GLPoints m ℂ) (X : Matrix (Fin m) (Fin m) ℂ) :=
  g.val * X * (g⁻¹).val

theorem moved_deriv (hu : RootMap T U b u) (z : ℂ) (g : GLPoints m ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => move g (u (z*x)).val)
      ((z • move g (velocity u)) * move g (u (z*t)).val) t := by
  have e := ((ray_at hu z t).const_mul g.val).mul_const (g⁻¹).val
  unfold move
  simpa only [Matrix.mul_assoc,smul_mul_assoc,mul_smul_comm,Units.inv_mul,Units.inv_mul_cancel_left] using! e

theorem moved_pair {w : ℂ → GLPoints m ℂ} (hu : RootMap T U b u)
    (hw : RootMap T U (-b) w) (g : GLPoints m ℂ) (H : Matrix (Fin m) (Fin m) ℂ)
    (h : (move g (velocity u))ᴴ * H = H * move g (velocity w)) (z : ℂ) :
    (move g (u z).val)ᴴ * H = H * move g (w (star z)).val := by
  have e := constant_pair _ _ _ (star z • move g (velocity w)) H
    (moved_deriv hu z g) (fun t => by simpa only [neg_smul] using moved_deriv hw (-star z) g t)
    (by rw [conjTranspose_smul,smul_mul_assoc,h,mul_smul_comm])
    (by simp [move,hu.2.1]) (by simp [move,hw.2.1])
  simp only [Complex.ofReal_one,mul_one] at e
  have he : move g (w (-star z)).val * move g (w (star z)).val = 1 := by
    unfold move
    simp only [Matrix.mul_assoc,Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc (w _).val,← Units.val_mul,← hw.2.2.1,neg_add_cancel,hw.2.1]
    simp
  conv => rhs;rw [← e]
  rw [Matrix.mul_assoc _ (move g (w _).val),he,Matrix.mul_one]

#print axioms moved_pair
