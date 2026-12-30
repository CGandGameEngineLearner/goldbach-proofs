import OrbitForm141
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

theorem ray_zero (hu : RootMap T U b u) (z : ℂ) :
    HasDerivAt (fun t : ℝ => (u (z*t)).val) (z • velocity u) 0 := by
  have hd := velocity_deriv hu
  have h : HasDerivAt (fun t : ℂ => (u (z*t)).val) (z • velocity u) 0 := by
    have e : HasDerivAt (fun t => (u t).val) (velocity u) (z*0) := by simpa using hd
    exact e.scomp 0 (by simpa using (hasDerivAt_id' (0 : ℂ)).const_mul z)
  change HasDerivAt (fun (t : ℂ) i j => (u (z*t)).val i j) (fun i j => (z • velocity u) i j) 0 at h
  change HasDerivAt (fun (t : ℝ) i j => (u (z*t)).val i j) (fun i j => (z • velocity u) i j) 0
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  apply HasDerivAt.comp_ofReal (e := fun t => (u (z*t)).val i j)
  simpa using (hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j)

theorem ray_at (hu : RootMap T U b u) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (u (z*x)).val) ((z • velocity u) * (u (z*t)).val) t := by
  have a := (show HasDerivAt (fun x : ℝ => (u (z*x)).val) (z • velocity u) (t-t) by
    simpa using ray_zero hu z).comp_sub_const t t
  have e (x : ℝ) : (u (z*(x-t : ℝ))).val * (u (z*t)).val = (u (z*x)).val := by
    rw [← Units.val_mul,← hu.2.2.1,Complex.ofReal_sub,mul_sub,sub_add_cancel]
  simpa only [e] using! a.mul_const (u (z*t)).val

#print axioms ray_at
