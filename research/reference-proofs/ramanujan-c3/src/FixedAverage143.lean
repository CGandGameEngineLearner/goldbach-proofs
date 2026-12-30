import LineTransport143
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

def FixedForm (H : Square m) : Prop :=
  H.PosDef ∧ ∀ i : SimpleIndex D, (velocity (C.pin i.val))ᴴ * H =
    H * velocity ((lines C).v i)

theorem fixed_average (h : SimpleVelocity C) :
    ∃ H, FixedForm C H ∧ ∀ t, Phase t → D.target.t t ∈ isometries H := by
  refine phase_fixed D.target (FixedForm C) h ?_
  intro H t hh ht
  refine ⟨pos_add H hh.1 (D.target.t t),fun i => ?_⟩
  have e := phase_moved C (pinned_positive (C := C) i) ((lines C).root i) t ht 1 H
  have f : outer C 1 = 1 := by simp [outer]
  simp only [f,move,inv_one,Units.val_one,Matrix.one_mul,Matrix.mul_one] at e
  rw [Matrix.mul_add,Matrix.add_mul,hh.2 i,e (hh.2 i)]

theorem fixed_pair (H : Square m) (h : FixedForm C H) (i : SimpleIndex D) (z : ℂ) :
    (C.pin i.val z).valᴴ * finalGram C H = finalGram C H * ((lines C).v i (star z)).val := by
  apply final_pair
  intro g
  refine moved_pair (pinned_positive (C := C) i) ((lines C).root i) (outer C g) H ?_ z
  rw [move_pin,fixed_move]
  exact h.2 _

theorem fixed_relative (H : Square m) (h : FixedForm C H) (P : GLPoints m ℂ)
    (hp : P.val = finalGram C H) (i : SimpleIndex D) :
    adjRoot P (C.pin i.val) = (lines C).v i := by
  funext z
  change dag P (C.pin i.val (star z)) = _
  apply dag_eq
  rw [hp,fixed_pair C H h,star_star]

#print axioms fixed_relative
#print axioms fixed_average
