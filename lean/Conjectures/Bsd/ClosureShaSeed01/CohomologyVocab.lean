import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.Topology.LocallyConstant.Basic

/- Ported signature-only from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Upstream unheld module: ShaCohomology.lean.
   Modified: signature definitions only (omitting ContinuousCohomology.tateShafarevich already in Mathlib);
   deep lemmas omitted for crowdsourcing.
   Upstream attribution: Copyright 2026 The Formal Conjectures Authors / Edison Xie, David Kurniadi Angdinata (Apache-2.0). -/

noncomputable section

namespace OAI.NumberTheory.ShaCohomology

open CategoryTheory Limits TopRep ContinuousCohomology

private lemma pi_surj (C : CochainComplex (TopModuleCat ℤ) ℕ) :
    Function.Surjective (C.homologyπ 1).hom := by
  let a := C.homologyIsCokernel 0 1 (by simp)
  let b := TopModuleCat.isColimitCoker (C.toCycles 0 1)
  let e := a.coconePointUniqueUpToIso b
  have h : C.homologyπ 1 ≫ e.hom = TopModuleCat.cokerπ (C.toCycles 0 1) :=
    a.comp_coconePointUniqueUpToIso_hom b WalkingParallelPair.one
  have he : Function.Injective e.hom.hom := (ConcreteCategory.bijective_of_isIso e.hom).1
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (C.toCycles 0 1) (e.hom.hom x)
  exact ⟨z, he ((ConcreteCategory.congr_hom h z).trans hz)⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : TopRep ℤ G}

/-- Underlying homogeneous 1-cochain of a continuous 1-cocycle. -/
abbrev cochain (z : cocycles X 1) : C(G, C(G, X)) :=
  ((homogeneousCochains X).iCycles 1).hom z |>.val

/-- Inhomogeneous crossed-homomorphism evaluation at (1, g). -/
def eval (z : cocycles X 1) : C(G, X) := cochain z 1

/-- Chosen cocycle representative of a continuous H1 cohomology class. -/
def rep (x : continuousCohomology 1 X) : cocycles X 1 :=
  (pi_surj (homogeneousCochains X) x).choose

/-- Embedding of algebraic closures lifting a field homomorphism. -/
def lift {K L : Type} [Field K] [Field L] (f : K →+* L) :
    AlgebraicClosure K →+* AlgebraicClosure L :=
  letI := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toRingHom

end OAI.NumberTheory.ShaCohomology
