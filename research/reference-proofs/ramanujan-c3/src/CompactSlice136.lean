import JointCompact136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

structure BoundedSlice (D : WeilFrame W) (B : DualFrame W (Fin m → ℂ)) where
  r : W →* B.G
  overAction : ∀ w, B.proj (r w) = B.action w
  N : End ℂ (Fin m → ℂ)
  tangent : Tangent B.J N
  covariance : ∀ w, conjMap (r w).val N = (D.half w : ℂ)^2 • N
  φ : W × SL →* B.G
  realizes : RealizesWD r D.half N φ
  inside : ∀ s, (φ (1,s)).val ∈ B.J
  algebraic : RegularSlice φ
  bounded : BoundedWeil (B := B) φ

theorem pure_of_slice [IsTopologicalGroup W] (P : LocalWD D B) (A : BoundedSlice D B)
    (he : jointValue (J := B.J) A.r = jointValue P.r) :
    ∃ Q : LocalWD D B, PureZero Q ∧ Q.r = A.r := by
  obtain ⟨hf,hs⟩ := inertia_from_words P A.r A.φ he A.realizes.1 A.bounded
  have hd : (A.r D.frob).val.val.IsSemisimple := by
    rw [← A.realizes.1]
    exact limit_frobenius A.φ A.algebraic A.bounded _ _
  obtain ⟨n,_,hn,_⟩ := A.realizes.2
  exact ⟨⟨A.r,A.overAction,hf,hs,hd,A.N,A.tangent,⟨n,hn⟩,A.covariance⟩,
    ⟨A.φ,⟨A.realizes,A.inside,A.algebraic⟩,A.bounded⟩,rfl⟩

variable {X : Type} [TopologicalSpace X] [CompactSpace X] (A : X → BoundedSlice D B)

def SliceContinuous : Prop :=
  ∀ w : W, ∀ l : Dual ℂ (End ℂ (Fin m → ℂ)),
    Continuous (fun x => l ((A x).r w).val.val)

omit [CompactSpace X] in
theorem word_continuous (hc : SliceContinuous A) (i : ExcursionWord W B.G B.J) :
    Continuous (fun x => jointValue (A x).r i) := by
  unfold jointValue tupleEval
  let f := fun (x : X) (b : Fin i.arity × Bool × Dual ℂ (End ℂ (Fin m → ℂ))) =>
    b.2.2 (if b.2.1 then ((A x).r (i.legs b.1)).val.val else (((A x).r (i.legs b.1)).val⁻¹).val)
  suffices h : Continuous f from (MvPolynomial.continuous_eval i.test).comp h
  apply continuous_pi
  rintro ⟨j,b,l⟩
  cases b
  · have h := hc (i.legs j)⁻¹ l
    simp only [map_inv] at h
    exact h
  exact hc (i.legs j) l

#print axioms pure_of_slice
#print axioms word_continuous
