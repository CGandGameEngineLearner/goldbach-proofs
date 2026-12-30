import ModelSlice136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

namespace ModelSpace
open Reynolds
variable {X : Type} [TopologicalSpace X] [TopologicalSpace B.G]
  (K : Set B.G) (j : X → SL →* B.G)
variable (a : valid K j)

variable (H : Family K j)

theorem slice_continuous [IsTopologicalGroup B.G] (D : WeilFrame W) :
    SliceContinuous (fun u => slice K j u H D) := by
  intro w l
  have b : Continuous (fun u : valid K j => (u.val.2 w).val) :=
    continuous_subtype_val.comp ((continuous_apply w).comp (continuous_snd.comp continuous_subtype_val))
  have c := (H.cont (diagonal (D.half w))).comp (continuous_fst.comp
    (continuous_subtype_val (p := fun z => z ∈ valid K j)))
  exact (H.coeff l).comp (b.mul c)

end ModelSpace

open ModelSpace
def UniformFamily (D : WeilFrame W) (B : DualFrame W (Fin m → ℂ)) : Prop :=
  ∃ (_ : TopologicalSpace B.G) (_ : IsTopologicalGroup B.G) (_ : T2Space B.G)
    (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
    (K : Set B.G) (j : X → SL →* B.G) (H : Family K j),
    ∀ Q : LocalWD D B, PureZero Q → ∃ a : valid K j,
      jointValue (J := B.J) (slice K j a H D).r = jointValue Q.r

def PureApprox (P : LocalWD D B) : Prop :=
  JointApprox (fun Q : {Q : LocalWD D B // PureZero Q} =>
    jointValue (J := B.J) Q.val.r) (jointValue P.r)

theorem pure_approx_compact (P : LocalWD D B) (h : UniformFamily D B) (ha : PureApprox P) :
    CompactApproximation P := by
  obtain ⟨_,_,_,X,_,_,K,j,H,hu⟩ := h
  have hc := compact_valid K j H.compact H.cont H.fibers
  refine ⟨valid K j,inferInstance,isCompact_iff_compactSpace.mp hc,_,slice_continuous K j H D,?_⟩
  intro s ε he
  obtain ⟨Q,hq⟩ := ha s ε he
  obtain ⟨a,e⟩ := hu Q.val Q.property
  refine ⟨a,fun i hi => ?_⟩
  dsimp only
  rw [e]
  exact hq i hi

#print axioms pure_approx_compact
