import CompactSlice136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

open Conjectures.GeneralizedRamanujan
theorem pure_representative (P Q : LocalWD D B) (hq : PureZero Q)
    (g : B.G) (hg : g.val ∈ B.J) (e : ∀ w, g * Q.r w * g⁻¹ = P.r w) :
    ∃ Z : LocalWD D B, Z.r = P.r ∧ PureZero Z := by
  let Z : LocalWD D B := { P with
    N := conjMap g.val Q.N
    tangent := TangentConjugation _ B.J g.val (B.normal _ g.property) Q.N Q.tangent
    nilpotent := by
      obtain ⟨n,h⟩ := Q.nilpotent
      exact ⟨n,by rw [← conjugate_power,h,map_zero]⟩
    covariance := by
      intro w
      rw [← e]
      apply rebase_covariance g.val (Q.r w).val
      exact Q.covariance w }
  have h : Matches Q Z := ⟨g,hg,e,rfl⟩
  exact ⟨Z,rfl,(PureZeroTransport _ _ _ _ Q Z h).mp hq⟩

def CompactApproximation (P : LocalWD D B) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (A : X → BoundedSlice D B),
    SliceContinuous A ∧
    JointApprox (fun x => jointValue (J := B.J) (A x).r) (jointValue P.r)

theorem compact_limit [IsTopologicalGroup W] (P : LocalWD D B) (ha : CompactApproximation P) :
    ∃ Q : LocalWD D B, PureZero Q ∧ jointValue (J := B.J) Q.r = jointValue P.r := by
  obtain ⟨X,_,_,A,hc,h⟩ := ha
  obtain ⟨x,hx⟩ := joint_compact _ _ (word_continuous A hc) h
  obtain ⟨Q,hq,he⟩ := pure_of_slice P (A x) hx
  exact ⟨Q,hq,by rw [he];exact hx⟩

#print axioms pure_representative
#print axioms compact_limit
