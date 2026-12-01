import Lib.Shimura.WeakNeron.Birational.ModelMaps

/-! # Frames of relative vector fields and their Jacobian order -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
namespace New.WeakNeron

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {A : Over (Spec (.of K))}

def cstK (A : Over (Spec (.of K))) (U : A.left.Opens) : K →+* Γ(A.left, U) :=
  (A.hom.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

structure VF (A : Over (Spec (.of K))) where
  D : ∀ U : A.left.Opens, Γ(A.left, U) →+ Γ(A.left, U)
  leibniz : ∀ U a b, D U (a * b) = a * D U b + b * D U a
  const : ∀ U c, D U (cstK A U c) = 0
  res : ∀ (U V : A.left.Opens) (h : V ≤ U) a,
    D V ((A.left.presheaf.map (homOfLE h).op).hom a) = (A.left.presheaf.map (homOfLE h).op).hom (D U a)

def jac {I : Type} [Fintype I] [DecidableEq I] (D : I → VF A) (U : A.left.Opens) (t : I → Γ(A.left, U)) : Γ(A.left, U) :=
  (Matrix.of fun i j => (D i).D U (t j)).det

def IsFrame {I : Type} [Fintype I] [DecidableEq I] (D : I → VF A) : Prop :=
  SmoothOfRelativeDimension (Fintype.card I) A.hom ∧ ∀ x : A.left, ∃ (U : A.left.Opens) (t : I → Γ(A.left, U)), x ∈ U ∧ IsUnit (jac D U t)

def HasOrd [IsLocalRing R] {I : Type} [Fintype I] [DecidableEq I] (M : Model R A) (D : I → VF A) (π : R) (n : ℤ) : Prop :=
  (∀ (U : M.Y.left.Opens) (t : I → Γ(M.Y.left, U)), ∃ s : Γ(M.Y.left, U),
    jac D (M.j ⁻¹ᵁ U) (fun i => (M.j.app U).hom (t i)) = cstK A _ (algebraMap R K π ^ n) * (M.j.app U).hom s) ∧
  ∃ (U : M.Y.left.Opens) (t : I → Γ(M.Y.left, U)) (s : Γ(M.Y.left, U)), ((U : Set M.Y.left) ∩ M.sp).Nonempty ∧ IsUnit s ∧
    jac D (M.j ⁻¹ᵁ U) (fun i => (M.j.app U).hom (t i)) = cstK A _ (algebraMap R K π ^ n) * (M.j.app U).hom s

def VF.zero (A : Over (Spec (.of K))) : VF A where
  D _ := 0
  leibniz _ _ _ := by simp
  const _ _ := rfl
  res _ _ _ _ := by simp

end New.WeakNeron
