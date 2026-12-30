import SimpleConsequence142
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

theorem fixed_twice (i : SimpleIndex D) :
    twice (velocity (C.pin i.val)) (velocity ((lines C).v i)) = (2 : ℂ) • velocity (C.pin i.val) := by
  unfold twice
  rw [(lines_normalized C i).1,sub_sub_cancel]

theorem fixed_move (g : absoluteGaloisGroup F) (i : SimpleIndex D) :
    move (outer C g) (velocity ((lines C).v i)) =
      velocity ((lines C).v (shiftedIndex C g i)) := by
  let j := shiftedIndex C g i
  let w := fun z => outer C g * (lines C).v i z * (outer C g)⁻¹
  have hw : RootMap D.target (neutral B) (-j.val) w := by
    have h := outer_root C g ((lines C).root i)
    rw [map_neg] at h
    exact h
  have hj := pinned_positive (C := C) j
  obtain ⟨a,e⟩ := scale_unique_velocity community_criterion hj ((lines C).root j) hw
    ⟨2,by norm_num,fixed_twice C j⟩
  have he : move (outer C g) (velocity ((lines C).v i)) = (a : ℂ) • velocity ((lines C).v j) := by
    unfold move
    rw [velocity_conjugate ((lines C).root i)]
    exact e
  have h := move_twice (outer C g) _ _ (fixed_twice C i)
  rw [move_pin g i,he] at h
  have ha := scale_twice (velocity_nonzero hj) _ (fixed_twice C j) h
  rw [he,ha,one_smul]

#print axioms fixed_move
