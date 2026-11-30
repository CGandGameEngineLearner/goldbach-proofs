import New.Congruences.FirstOrder.RitterWeiss
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Equivariant comparison of the two homology modules after real extension -/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open LinearMap
open scoped TensorProduct MonoidAlgebra
section Transport

variable {D : Type} [Group D]
def realAction {M : Type} [AddCommGroup M] [Module ℤ[D] M] (g : D) :=
  (Algebra.lsmul ℤ ℤ M (MonoidAlgebra.of ℤ D g)).baseChange ℝ

variable {M N X Y P : Type} [AddCommGroup M] [Module ℤ[D] M] [AddCommGroup N] [Module ℤ[D] N]
  [AddCommGroup X] [Module ℤ[D] X] [AddCommGroup Y] [Module ℤ[D] Y] [AddCommGroup P] [Module ℤ[D] P]

/-- Equivalence of the real representations obtained by extending the
underlying integral modules of the arithmetic group ring. -/
def SameRealCharacter (D M N : Type) [Group D] [AddCommGroup M] [Module ℤ[D] M]
    [AddCommGroup N] [Module ℤ[D] N] : Prop :=
  ∃ e : (ℝ ⊗[ℤ] M) ≃ₗ[ℝ] (ℝ ⊗[ℤ] N), ∀ g : D,
    e.toLinearMap ∘ₗ realAction (M := M) g = realAction (M := N) g ∘ₗ e.toLinearMap

private def realify (e : M ≃ₗ[ℤ[D]] X) :=
  LinearEquiv.baseChange ℤ ℝ _ _ (e.restrictScalars ℤ)

private theorem realify_intertwines (e : M ≃ₗ[ℤ[D]] X) (g : D) (x : ℝ ⊗[ℤ] M) :
    realify e (realAction (M := M) g x) = realAction (M := X) g (realify e x) := by
  induction x with
  | tmul a x =>
    change a ⊗ₜ[ℤ] e ((MonoidAlgebra.of ℤ D g) • x) = a ⊗ₜ[ℤ] ((MonoidAlgebra.of ℤ D g) • e x)
    rw [e.map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realCharacter_of_place_equivs (i : M ≃ₗ[ℤ[D]] X) (j : N ≃ₗ[ℤ[D]] Y)
    (u : (ℝ ⊗[ℤ] X) ≃ₗ[ℝ] (ℝ ⊗[ℤ] P)) (v : (ℝ ⊗[ℤ] Y) ≃ₗ[ℝ] (ℝ ⊗[ℤ] P))
    (hu : ∀ (g : D) x, u (realAction (M := X) g x) = realAction (M := P) g (u x))
    (hv : ∀ (g : D) y, v (realAction (M := Y) g y) = realAction (M := P) g (v y)) :
    SameRealCharacter D M N := by
  let a := (realify i).trans u
  let b := (realify j).trans v
  have ha (g : D) x : a (realAction (M := M) g x) = realAction (M := P) g (a x) :=
    (congrArg u (realify_intertwines i g x)).trans (hu g _)
  have hb (g : D) y : b (realAction (M := N) g y) = realAction (M := P) g (b y) :=
    (congrArg v (realify_intertwines j g y)).trans (hv g _)
  refine ⟨a.trans b.symm, fun g ↦ LinearMap.ext fun x ↦ b.injective ?_⟩
  change b (b.symm (a (realAction (M := M) g x))) = b (realAction (M := N) g (b.symm (a x)))
  rw [hb, b.apply_symm_apply, b.apply_symm_apply, ha]

/-- Compare two modules by equivariant identifications with one place space. -/
theorem realCharacter_of_common (u : (ℝ ⊗[ℤ] X) ≃ₗ[ℝ] (ℝ ⊗[ℤ] P))
    (v : (ℝ ⊗[ℤ] Y) ≃ₗ[ℝ] (ℝ ⊗[ℤ] P))
    (hu : ∀ (g : D) x, u (realAction (M := X) g x) = realAction (M := P) g (u x))
    (hv : ∀ (g : D) y, v (realAction (M := Y) g y) = realAction (M := P) g (v y)) :
    SameRealCharacter D X Y :=
  realCharacter_of_place_equivs (LinearEquiv.refl _ _) (LinearEquiv.refl _ _) u v hu hv

/-- Two real representations identified with the same place representation
have an equivariant real isomorphism. -/
theorem SameRealCharacter.of_common (hx : SameRealCharacter D X P)
    (hy : SameRealCharacter D Y P) : SameRealCharacter D X Y := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  exact realCharacter_of_common u v (fun g x ↦ LinearMap.congr_fun (hu g) x)
    (fun g y ↦ LinearMap.congr_fun (hv g) y)

/-- Transport an existing character identity through integral group-ring equivalences. -/
theorem realCharacter_congr (i : M ≃ₗ[ℤ[D]] X) (j : N ≃ₗ[ℤ[D]] Y)
    (h : SameRealCharacter D X Y) : SameRealCharacter D M N := by
  obtain ⟨u, hu⟩ := h
  exact realCharacter_of_place_equivs i j u (LinearEquiv.refl _ _)
    (fun g x ↦ LinearMap.congr_fun (hu g) x) (fun _ _ ↦ rfl)

end Transport

/-- The real-character equality at the two ends of the Ritter–Weiss differential. -/
def HasRealKernelCharacter {D X Y V W : Type} [Group D]
    [AddCommGroup X] [Module ℤ[D] X] [AddCommGroup Y] [Module ℤ[D] Y]
    [AddCommGroup V] [Module ℤ[D] V] [AddCommGroup W] [Module ℤ[D] W]
    (Q : TateSquare ℤ[D] X Y V W) : Prop :=
  SameRealCharacter D (ker (kernelDifferential Q)) (Nabla Q)

end New.OddPart.RitterWeiss.Tate
