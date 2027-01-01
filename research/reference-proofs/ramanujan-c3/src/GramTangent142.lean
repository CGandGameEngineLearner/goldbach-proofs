import FixedLines142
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

def SimpleMetric (C : PinnedAction D) : Prop :=
  ∃ H : Square m, H.PosDef ∧ ∀ i : SimpleIndex D,
    (C.pin i.val 1).valᴴ * H = H * ((lines C).v i 1).val

theorem form_of_simple (hg : neutral B ≤ Subgroup.closure D.simpleGenerators)
    (hm : SimpleMetric C) : Nonempty (TangentForm C) := by
  obtain ⟨H,hp,h⟩ := hm
  have he : RootMetric C (lines C) 1 H := ⟨hp,h⟩
  obtain ⟨P,hP,hG⟩ := root_metric_average C (lines C) 1 H he
  have e (i : SimpleIndex D) : adjRoot P (C.pin i.val) = (lines C).v i := by
    funext z
    simpa using gram_line_all C (lines C) P 1 hG i z
  have ha (i : SimpleIndex D) :
      RootMap D.target (neutral B) (-i.val) (adjRoot P (C.pin i.val)) := by
    rw [e]
    exact (lines C).root i
  refine ⟨⟨P.val,hP,hG.1,(lines C).v,(lines C).root,?_,lines_normalized C,?_⟩⟩
  · intro i
    rw [← e]
    exact adjRoot_pair P (pinned_positive i) (ha i)
  intro L ht hu hv
  refine hg.trans (pin_generates C P hP ha L ht (fun i => hu i 1) ?_)
  intro i
  rw [e]
  exact hv i 1

theorem pinning_of_metric (hg : neutral B ≤ Subgroup.closure D.simpleGenerators)
    (hm : SimpleMetric C) : CompactPinning C := by
  obtain ⟨X⟩ := form_of_simple hg hm
  exact compact_of_tangent X

#print axioms pinning_of_metric
