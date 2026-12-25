module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

theorem arithmeticActionIdentity_46 {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => arithmeticAction W (Matrix.blockDiagonal t) x (k, j)) = arithmeticAction W (t j) fun i => x (i, j) := by
  funext k
  simp [arithmeticActionEqSum, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem productSubmodulesIdentity_3 [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (pi A).map (Matrix.blockDiagonal t) = pi fun j => (A j).map (t j) := by
  refine aEqB fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact submoduleSystemIff.2 fun j => ⟨_, submoduleSystemIff.1 hx j, (arithmeticActionIdentity_46 t x j).symm⟩
  · choose x hx e using submoduleSystemIff.1 hy
    refine ⟨fun p => x p.2 p.1, submoduleSystemIff.2 hx, funext fun p => ?_⟩
    exact (congrFun (arithmeticActionIdentity_46 t _ p.2) p.1).trans (congrFun (e p.2) p.1)

theorem productSubmodulesIdentity_2 [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (pi B).comap (Matrix.blockDiagonal t) = pi fun j => (B j).comap (t j) :=
  aEqB fun x => by simp only [submoduleSystemIffArithmeticAction, submoduleSystemIff, arithmeticActionIdentity_46]

omit [Fintype κ] in
theorem arithmeticActionMembership {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1) (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => arithmeticAction M.W t x k) ∈ V.1 := by
  have : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, arithmeticAction M.W (t k i • (1 : Matrix Unit Unit R)) fun _ => x i := by
    funext; simp [arithmeticActionEqSum]
  rw [this]
  exact V.1.sum_mem fun i _ => h i ⟨_, hx i, rfl⟩

end SubmoduleSystem.Sub

namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open SubmoduleSystem SubmoduleSystem.Sub

theorem relBound_50 (U : M.toSubmoduleSystem.Sub Unit) (V : J → M.toSubmoduleSystem.Sub Unit) {X : M.toSubmoduleSystem.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) : ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  rw [← M.relIdentity_12 fun _ => U]
  refine le_trans ?_ (M.relBound_5 (matrixInProof_76 R (Prod.snd : Unit × J → J)) _ _)
  refine (M.relBound_3 (fun y hy => ?_) _).trans (M.relBound _ ?_)
  · exact ⟨fun j => y ((), j), aevalMemSubmodule_3.2 (submoduleSystemIff.1 hy), arithmeticActionIdentity_19 _ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [arithmeticActionIdentity_19]
    exact submoduleSystemIff.2 (h x hx)
end MeasuredSubmoduleSystem

end ArithmeticProofFramework
