import PhasePair141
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

variable (C : PinnedAction D)

theorem standard_matrix (x : GLPoints m ℂ) :
    matrixOf Matrix.toLinAlgEquiv'.symm x = x.val := by
  change Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' x.val) = _
  exact AlgEquiv.symm_apply_apply _ _

theorem phase_moved {a : Weight r} {x y : ℂ → GLPoints m ℂ}
    (hx : RootMap D.target (neutral B) a x) (hy : RootMap D.target (neutral B) (-a) y)
    (t : SplitPoints r ℂ) (ht : Phase t) (g : absoluteGaloisGroup F)
    (H : Square m) (he : (move (outer C g) (velocity x))ᴴ * H = H * move (outer C g) (velocity y)) :
    (move (outer C g) (velocity x))ᴴ * ((D.target.t t).valᴴ * H * (D.target.t t).val) =
      ((D.target.t t).valᴴ * H * (D.target.t t).val) * move (outer C g) (velocity y) := by
  refine phase_pair _ _ _ _ _ (move_weight C g hx t) ?_ he
  rw [move_weight C g hy t,map_neg,Complex.star_def,← Complex.inv_eq_conj (ht _)]
  simp [wtEval,Finset.prod_inv_distrib]

#print axioms phase_moved
#print axioms standard_matrix
