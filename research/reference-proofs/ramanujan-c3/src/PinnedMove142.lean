import NormalizedLine142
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

variable (g : absoluteGaloisGroup F) (i : SimpleIndex D)
def shiftedIndex (C : PinnedAction D) (g : absoluteGaloisGroup F) (i : SimpleIndex D) :
    SimpleIndex D := ⟨C.chars g i.val,(C.preserve g _ i.property).1⟩

theorem move_pin :
    move (outer C g) (velocity (C.pin i.val)) = velocity (C.pin (shiftedIndex C g i).val) := by
  unfold move
  rw [velocity_conjugate (pinned_positive (C := C) i)]
  exact congrArg velocity (funext (C.preserve g _ i.property).2)

theorem move_negative :
    move (outer C g) (velocity (A.v i)) = velocity (A.v (shiftedIndex C g i)) := by
  let j := shiftedIndex C g i
  let w := fun z => outer C g * A.v i z * (outer C g)⁻¹
  have hw : RootMap D.target (neutral B) (-j.val) w := by
    have h := outer_root C g (A.lower i)
    rw [map_neg] at h
    exact h
  obtain ⟨a,e⟩ := line_scale A j w hw
  have he : move (outer C g) (velocity (A.v i)) = (a : ℂ) • velocity (A.v j) := by
    unfold move
    rw [velocity_conjugate (A.lower i)]
    exact velocity_scale (A.lower j) _ e
  have h := move_twice (outer C g) _ _ (norm_line A i)
  rw [move_pin g i,he] at h
  have ha := scale_twice (velocity_nonzero (pinned_positive (C := C) j)) _ (norm_line A j) h
  rw [he,ha,one_smul]

theorem pin_equation :
    (move (outer C g) (velocity (C.pin i.val)))ᴴ * A.H =
      A.H * move (outer C g) (velocity (A.v i)) := by
  rw [move_pin,move_negative]
  exact A.paired _

#print axioms pin_equation
