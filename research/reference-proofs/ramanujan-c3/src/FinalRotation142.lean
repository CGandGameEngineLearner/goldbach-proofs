import AdjointClosure142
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

theorem bar_phase (t : SplitPoints r ℂ) (h : Phase t) : barT t = t⁻¹ := by
  apply character_separate
  intro a
  rw [bar_weight]
  have e : wtEval a t⁻¹ = (wtEval a t)⁻¹ := by
    simp [wtEval,Finset.prod_inv_distrib]
  rw [e]
  apply Units.ext
  rw [Units.val_inv_eq_inv_val]
  exact (Complex.inv_eq_conj (h a)).symm

theorem final_rotations (C : PinnedAction D) (H : Square m)
    (ht : ∀ t, Phase t → D.target.t t ∈ isometries H) (i : Fin r) :
    D.target.t (Pi.mulSingle i Reynolds.rotation) ∈ isometries (finalGram C H) := by
  let t : SplitPoints r ℂ := Pi.mulSingle i Reynolds.rotation
  have e : t = lattice Reynolds.rotation (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) := by
    funext j
    by_cases h : j = i <;> simp [t,lattice,h]
  have h : Phase t := by rw [e];exact fun a => rotation_weight a _
  change (D.target.t t).valᴴ * finalGram C H * (D.target.t t).val = _
  rw [final_torus C H ht,bar_phase t h,map_inv,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]

theorem all_roots (H : Square m) (h : simpleEquations A H)
    (ht : ∀ t, Phase t → D.target.t t ∈ isometries H)
    (P : GLPoints m ℂ) (hp : P.val = finalGram C H)
    (hu : RootMap D.target (neutral B) b u) :
    RootMap D.target (neutral B) (-b) (adjRoot P u) := by
  apply adjRoot_map P hu
  · rw [hp];exact final_rotations C H ht
  exact dag_closed A H h ht P hp (hu.2.2.2.1 (star 1))

#print axioms all_roots
