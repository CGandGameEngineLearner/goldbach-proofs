import GramTangent142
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

theorem finite_simple (D : BasedDual G B r) : Finite (SimpleIndex D) := by
  let _ := (finite_rootWeights D).to_subtype
  let f : SimpleIndex D → rootWeights D := fun i => ⟨i.val,by
    obtain ⟨x,hx⟩ := i.property.1
    exact ⟨x,root_enlarge D.definedBorel.1 hx⟩⟩
  exact Finite.of_injective f fun _ _ e => Subtype.ext (congrArg (fun j : rootWeights D => j.val) e)

def SimpleVelocity (C : PinnedAction D) : Prop :=
  ∃ H : Square m, H.PosDef ∧ ∀ i : SimpleIndex D,
    (velocity (C.pin i.val))ᴴ * H = H * velocity ((lines C).v i)

theorem metric_iff_velocity (C : PinnedAction D) : SimpleMetric C ↔ SimpleVelocity C := by
  constructor
  · rintro ⟨H,hp,h⟩
    have he : RootMetric C (lines C) 1 H := ⟨hp,h⟩
    obtain ⟨P,hP,hG⟩ := root_metric_average C (lines C) 1 H he
    refine ⟨P.val,hP,fun i => ?_⟩
    have e : adjRoot P (C.pin i.val) = (lines C).v i := by
      funext z
      simpa using gram_line_all C (lines C) P 1 hG i z
    have ha := adjRoot_pair P (pinned_positive (C := C) i)
      (by rw [e];exact (lines C).root i)
    rw [e] at ha
    exact ha
  rintro ⟨H,hp,h⟩
  refine ⟨H,hp,fun i => ?_⟩
  have e := moved_pair (pinned_positive (C := C) i) ((lines C).root i) 1 H
    (by simpa only [move,inv_one,Units.val_one,Matrix.one_mul,Matrix.mul_one] using h i) 1
  simpa only [move,inv_one,Units.val_one,Matrix.one_mul,Matrix.mul_one,star_one] using e

#print axioms metric_iff_velocity
#print axioms finite_simple
