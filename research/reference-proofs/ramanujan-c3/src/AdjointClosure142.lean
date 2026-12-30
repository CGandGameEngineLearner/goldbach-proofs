import SimpleAverage142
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

def dag (P x : GLPoints m ℂ) := P⁻¹ * star x * P

def dagSource (P : GLPoints m ℂ) (L : Subgroup (GLPoints m ℂ)) : Subgroup (GLPoints m ℂ) where
  carrier := {x | dag P x ∈ L}
  one_mem' := by simp [dag]
  mul_mem' := by
    intro x y hx hy
    have h : dag P (x*y) = dag P y * dag P x := by unfold dag;rw [star_mul];group
    change dag P (x*y) ∈ L
    rw [h]
    exact L.mul_mem hy hx
  inv_mem' := by
    intro x hx
    have h : dag P x⁻¹ = (dag P x)⁻¹ := by unfold dag;rw [star_inv];group
    change dag P x⁻¹ ∈ L
    rw [h]
    exact L.inv_mem hx

theorem dag_eq (P x y : GLPoints m ℂ) (h : x.valᴴ * P.val = P.val * y.val) :
    dag P x = y := by
  apply Units.ext
  change (P⁻¹).val * x.valᴴ * P.val = _
  rw [Matrix.mul_assoc,h,Units.inv_mul_cancel_left]

theorem dag_inv (P : GLPoints m ℂ) (hp : P.val.PosDef) (x : GLPoints m ℂ) :
    dag P (dag P x) = x := by
  have hs : star P = P := Units.ext hp.isHermitian
  unfold dag
  rw [star_mul,star_mul,star_star,star_inv,hs]
  group

theorem dag_closed (H : Square m) (h : simpleEquations A H)
    (ht : ∀ t, Phase t → D.target.t t ∈ isometries H)
    (P : GLPoints m ℂ) (hp : P.val = finalGram C H) :
    neutral B ≤ dagSource P (neutral B) := by
  have e (i : SimpleIndex D) (z : ℂ) : dag P (C.pin i.val z) = A.v i (star z) :=
    dag_eq _ _ _ (by rw [hp];exact final_simple A H h i z)
  apply A.generate
  · rintro _ ⟨t,rfl⟩
    change dag P _ ∈ neutral B
    rw [dag_eq P _ (D.target.t (barT t)) (by rw [hp];exact final_torus C H ht t)]
    exact D.target.inside ⟨_,rfl⟩
  · intro i z
    change dag P _ ∈ neutral B
    rw [e]
    exact (A.lower i).2.2.2.1 _
  intro i z
  change dag P _ ∈ neutral B
  have hf : P.val.PosDef := by rw [hp];exact pulled_pos _ _ _ h.1
  have he := e i (star z)
  rw [star_star] at he
  rw [← he,dag_inv P hf]
  exact (pinned_positive i).2.2.2.1 _

#print axioms dag_closed
