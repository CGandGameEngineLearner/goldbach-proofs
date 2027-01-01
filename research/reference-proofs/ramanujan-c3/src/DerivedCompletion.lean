import ClosedExtension
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {B : DualFrame W V} {D : WeilFrame W}

theorem completion_of_derived (P : LocalWD D B)
    (hk : LieAlgebra.IsKilling ℂ (derivedLie B.J)) (hn : P.N ∈ derivedSpace B.J) :
    ∃ ψ, Completes P ψ := by
  let S := derivedLie B.J
  let : LieAlgebra.IsKilling ℂ S := hk
  let : LieAlgebra.IsKilling ℂ (⊤ : LieSubalgebra ℂ S) :=
    LieAlgebra.isKilling_of_equiv (LieSubalgebra.topEquiv (R := ℂ) (L := S)).symm
  have hsT (x : S) : Tangent B.G x.val :=
    fun p h => derivedTangent B.J x.val x.property p (fun u hu => h u (B.sub hu))
  have hcS : ∀ u ∈ B.G, ∀ x ∈ S, conjMap u x ∈ S :=
    fun u hu x hx => derivedConjugation B.J u (B.normal u hu) x hx
  have hi (i : D.degree.ker) : conjMap (P.r i.val).val P.N = P.N := by
    rw [P.covariance,show D.half i.val = 1 from halfNorm_inertia _ _ _ i]
    simp
  have : Finite (inertiaImage P.r D.degree.ker) := P.inertiaFinite
  obtain ⟨n,ψ,hn',hz,hr,_,he,hp⟩ :=
    matrixLift V B.G (closed_extension B) S hsT hcS ⊤ W D.degree.ker D.frob
      (inertiaGenerates _ _ D.degree_frob) P.r D.half (halfNorm_inertia _ _ _)
      (halfNorm_contracts _ _ _ _ D.degree_frob)
      (Conjectures.GeneralizedRamanujan.SemisimpleConjugation V _ P.frobeniusSemisimple)
      ⟨1,one_ne_zero,fun _ => LieSubalgebra.mem_top _⟩ ⟨P.N,hn⟩ (P.covariance _) hi
  exact ⟨ψ,⟨hr,n,hn',hz,he⟩,in_neutral B ψ,hp⟩
