import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Defs
import Conjectures.Liuxiv.V1DicksonIntersectionParity.Triple

namespace SFrame
open Matrix Module
variable {F : Type} [Field F] {m : ℕ}

noncomputable def q : QuadraticForm F (J m → F) :=
  ∑ i : Fin m, QuadraticMap.linMulLin (LinearMap.proj (Sum.inl i)) (LinearMap.proj (Sum.inr i))

theorem q_eq (x : J m → F) : q x = Q x := by
  simp [q,QuadraticMap.sum_apply,Q]

theorem polar_eq (x y : J m → F) :
    q.polarBilin x y = ∑ i : Fin m,
      (x (Sum.inl i) * y (Sum.inr i) + x (Sum.inr i) * y (Sum.inl i)) := by
  change q (x+y) - q x - q y = _
  simp only [q_eq,Q,Pi.add_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem nd : (q (m:=m) (F:=F)).polarBilin.Nondegenerate := by
  have h (x : J m → F) (hx : ∀ y, q.polarBilin x y = 0) : x = 0 := by
    funext i
    simp only [polar_eq] at hx
    rcases i with i|i
    · simpa [Pi.single_apply] using hx (Pi.single (Sum.inr i) 1)
    · simpa [Pi.single_apply] using hx (Pi.single (Sum.inl i) 1)
  exact ⟨h,fun y hy => h y fun x => (QuadraticMap.polar_comm q y x).trans (hy x)⟩

theorem oneIso : Iso (1 : H F m) := by intro x; simp

theorem mulIso {g h : H F m} (hg : Iso g) (hh : Iso h) : Iso (g*h) := by
  intro x
  rw [Units.val_mul, ← mulVec_mulVec, hg, hh]

theorem invIso {g : H F m} (hg : Iso g) : Iso g⁻¹ := by
  intro x
  rw [← hg ((g⁻¹).val *ᵥ x),mulVec_mulVec, Units.mul_inv, one_mulVec]


noncomputable def inc : (Fin m → F) →ₗ[F] (J m → F) where
  toFun x := Sum.elim x (fun _ => 0)
  map_add' x y := by funext i; cases i <;> simp
  map_smul' a x := by funext i; cases i <;> simp

def lo : (J m → F) →ₗ[F] (Fin m → F) where
  toFun x i := x (Sum.inr i)
  map_add' x y := rfl
  map_smul' a x := rfl

def hi : (J m → F) →ₗ[F] (Fin m → F) where
  toFun x i := x (Sum.inl i)
  map_add' x y := rfl
  map_smul' a x := rfl

theorem incInj : Function.Injective (inc (m:=m) (F:=F)) :=
  fun _ _ e => funext fun i => congrFun e (Sum.inl i)

theorem inj (g : H F m) : Function.Injective g.val.mulVecLin :=
  mulVec_injective_iff_isUnit.mpr g.isUnit

def A (g : H F m) := Matrix.of fun i j : Fin m => g.val (Sum.inl i) (Sum.inl j)

theorem botVec (g : H F m) (x : Fin m → F) : lo (g.val *ᵥ inc x) = C g *ᵥ x := by
  funext i
  simp [lo,C,mulVec,dotProduct,Fintype.sum_sum_type,inc]

theorem topVec (g : H F m) (x : Fin m → F) : hi (g.val *ᵥ inc x) = A g *ᵥ x := by
  funext i
  simp [hi,A,mulVec,dotProduct,Fintype.sum_sum_type,inc]

end SFrame
