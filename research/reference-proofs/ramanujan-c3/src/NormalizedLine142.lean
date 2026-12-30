import SimpleOpposite142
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

def twice (X Y : Square m) := (X*Y-Y*X)*X-X*(X*Y-Y*X)

theorem norm_line (i : SimpleIndex D) :
    twice (velocity (C.pin i.val)) (velocity (A.v i)) = (2 : ℂ) • velocity (C.pin i.val) := by
  unfold twice
  rw [(A.triple i).1,sub_sub_cancel]

theorem move_twice (g : GLPoints m ℂ) (X Y : Square m) (h : twice X Y = (2 : ℂ) • X) :
    twice (move g X) (move g Y) = (2 : ℂ) • move g X := by
  have he := congrArg (coordChange g) h
  unfold twice at he
  simp only [map_sub,map_mul,map_smul] at he
  exact he

theorem scale_twice {X Y : Square m} (hx : X ≠ 0) (a : ℂ)
    (h : twice X Y = (2 : ℂ) • X) (ha : twice X (a • Y) = (2 : ℂ) • X) : a = 1 := by
  have e : twice X (a • Y) = a • twice X Y := by
    simp only [twice,mul_smul_comm,smul_mul_assoc,← smul_sub]
  rw [e,h] at ha
  exact (smul_left_injective ℂ (smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hx))
    (ha.trans (one_smul ℂ _).symm)

#print axioms scale_twice
#print axioms move_twice
#print axioms norm_line
