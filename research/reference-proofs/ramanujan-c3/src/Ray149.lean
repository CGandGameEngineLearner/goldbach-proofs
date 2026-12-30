import Flow149
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


open scoped ComplexOrder
namespace CompactLie

variable {b : Weight r} {u v : ℂ → GLPoints m ℂ} {T : TorusChart r (neutral B)}

theorem ray_right (hu : RootMap T (neutral B) b u) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (u (z*x)).val) ((u (z*t)).val * (z • velocity u)) t := by
  have a := (show HasDerivAt (fun x : ℝ => (u (z*x)).val) (z • velocity u) (t-t) by
    simpa using ray_zero hu z).comp_sub_const t t
  have e (x : ℝ) : (u (z*t)).val * (u (z*(x-t : ℝ))).val = (u (z*x)).val := by
    rw [← Units.val_mul,← hu.2.2.1,Complex.ofReal_sub,mul_sub,add_sub_cancel]
  simpa only [e] using! a.const_mul (u (z*t)).val

theorem ray_act (hu : RootMap T (neutral B) b u) (z : ℂ) (X : Square m) (t : ℝ) :
    HasDerivAt (fun x : ℝ => actMatrix (u (z*x)) X)
      (br (z • velocity u) (actMatrix (u (z*t)) X)) t := by
  have k (x : ℝ) : (u (z*x))⁻¹ = u (-z*x) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hu.2.2.1,neg_mul,add_neg_cancel,hu.2.1]
  have a := ((ray_at hu z t).mul_const X).mul (ray_right hu (-z) t)
  simpa only [actMatrix,br,k,Pi.mul_def,neg_smul,Matrix.mul_neg,Matrix.mul_assoc,
    sub_eq_add_neg] using! a

theorem deriv_sharp {f : ℝ → Square m} {X : Square m} {t : ℝ} (e : HasDerivAt f X t) :
    HasDerivAt (fun s => (f s)ᴴ) Xᴴ t := by
  change HasDerivAt (fun s i j => star (f s j i)) (fun i j => star (X j i)) t
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp e j) i).star

#print axioms ray_act
#print axioms deriv_sharp
