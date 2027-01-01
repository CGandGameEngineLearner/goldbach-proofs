import PinnedMove142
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

def simpleEquations (H : Square m) : Prop :=
  H.PosDef ∧ ∀ (i : SimpleIndex D) g,
    (move (outer C g) (velocity (C.pin i.val)))ᴴ * H =
      H * move (outer C g) (velocity (A.v i))

theorem simple_average : ∃ H, simpleEquations A H ∧ ∀ t, Phase t → D.target.t t ∈ isometries H := by
  refine phase_fixed D.target (simpleEquations A) ⟨A.H,A.positive,fun i g => pin_equation A g i⟩ ?_
  intro H t h ht
  refine ⟨pos_add H h.1 (D.target.t t),fun i g => ?_⟩
  rw [Matrix.mul_add,Matrix.add_mul,h.2 i g,phase_moved C (pinned_positive i)
    (A.lower i) t ht g H (h.2 i g)]

def finalGram (C : PinnedAction D) (H : Square m) := pulled Matrix.toLinAlgEquiv'.symm C H

theorem final_pair (H : Square m) (x y : GLPoints m ℂ)
    (h : ∀ g, (dualConj (B := B) (C.lift g) x).valᴴ * H =
        H * (dualConj (B := B) (C.lift g) y).val) :
    x.valᴴ * finalGram C H = finalGram C H * y.val := by
  have e := pulled_pair Matrix.toLinAlgEquiv'.symm C H x y (fun g => by
    rw [standard_matrix,standard_matrix];exact h g)
  rw [standard_matrix,standard_matrix] at e
  exact e

theorem final_torus (C : PinnedAction D) (H : Square m)
    (ht : ∀ t, Phase t → D.target.t t ∈ isometries H) (t : SplitPoints r ℂ) :
    (D.target.t t).valᴴ * finalGram C H = finalGram C H * (D.target.t (barT t)).val := by
  apply final_pair
  intro g
  obtain ⟨s,he,hf⟩ := torus_transport C g t
  rw [he,hf]
  exact torus_hermitian H ht s

theorem final_simple (H : Square m) (h : simpleEquations A H) (i : SimpleIndex D) (z : ℂ) :
    (C.pin i.val z).valᴴ * finalGram C H = finalGram C H * (A.v i (star z)).val := by
  apply final_pair
  intro g
  exact moved_pair (pinned_positive i) (A.lower i) (outer C g) H (h.2 i g) z

#print axioms final_simple
#print axioms simple_average
#print axioms final_torus
