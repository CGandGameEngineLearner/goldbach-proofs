import FixedAverage143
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

theorem fixed_closed (H : Square m) (h : FixedForm C H)
    (ht : ∀ t, Phase t → D.target.t t ∈ isometries H)
    (P : GLPoints m ℂ) (hp : P.val = finalGram C H) :
    Subgroup.closure D.simpleGenerators ≤ dagSource P (neutral B) := by
  have hf : P.val.PosDef := by rw [hp];exact pulled_pos _ _ _ h.1
  apply pin_generates C P hf (fun i => by
    rw [fixed_relative C H h P hp];exact (lines C).root i)
  · rintro _ ⟨t,rfl⟩
    change dag P _ ∈ neutral B
    rw [dag_eq P _ (D.target.t (barT t)) (by rw [hp];exact final_torus C H ht t)]
    exact D.target.inside ⟨_,rfl⟩
  · intro i
    change dag P _ ∈ neutral B
    rw [dag_eq P _ ((lines C).v i (star 1)) (by rw [hp];exact fixed_pair C H h i 1)]
    exact ((lines C).root i).2.2.2.1 _
  intro i
  change dag P (dag P (C.pin i.val (star 1))) ∈ neutral B
  rw [dag_inv P hf]
  exact (pinned_positive (C := C) i).2.2.2.1 _

#print axioms fixed_closed
