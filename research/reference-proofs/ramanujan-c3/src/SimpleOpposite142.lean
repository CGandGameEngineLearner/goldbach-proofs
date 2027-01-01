import TransportRoot142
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

variable (A : TangentForm C)

def gramUnit : GLPoints m ℂ := A.positive.isUnit.unit

theorem simple_adj (i : SimpleIndex D) :
    adjRoot (gramUnit A) (C.pin i.val) = A.v i := by
  funext z
  have h := moved_pair (pinned_positive (C := C) i) (A.lower i) 1 A.H
    (by simpa only [move,inv_one,Units.val_one,Matrix.one_mul,Matrix.mul_one] using! A.paired i) (star z)
  simp only [move,inv_one,Units.val_one,Matrix.one_mul,Matrix.mul_one,star_star] at h
  have e := adjRoot_eq (gramUnit A) (C.pin i.val) z
  apply Units.ext
  apply A.positive.isUnit.mul_left_cancel
  exact e.symm.trans h

theorem line_scale (i : SimpleIndex D) (w : ℂ → GLPoints m ℂ)
    (hw : RootMap D.target (neutral B) (-i.val) w) :
    ∃ a : ℂˣ, ∀ z, w z = A.v i ((a : ℂ)*z) := by
  rw [← simple_adj A i]
  exact adjoint_line_unique community_criterion (pinned_positive (C := C) i)
    (gramUnit A) A.positive (by rw [simple_adj]; exact A.lower i) hw

#print axioms line_scale
