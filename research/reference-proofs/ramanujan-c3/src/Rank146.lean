import Single146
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

theorem small_velocity [Subsingleton (SimpleIndex D)] : SimpleVelocity C := by
  cases isEmpty_or_nonempty (SimpleIndex D) with
  | inl h => exact ⟨1,Matrix.PosDef.one,fun i => (h.false i).elim⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨H,hp,he⟩ := individual C i
    exact ⟨H,hp,fun j => (Subsingleton.elim i j) ▸ he⟩

theorem small_polar [Subsingleton (SimpleIndex D)] (q : PlaceLift v) : LeviPolar C q :=
  aligned_polar C (Specialization.alignment (Specialization.extension C)) (small_velocity C) q

theorem rotation_polar (h : BoundedRotations C) (q : PlaceLift v) : LeviPolar C q :=
  aligned_polar C (Specialization.alignment (Specialization.extension C)) (velocity_from_rotations C h) q

#print axioms small_polar
#print axioms rotation_polar
