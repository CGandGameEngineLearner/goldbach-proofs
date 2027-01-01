import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Geom

namespace SFrame
open Matrix
variable {F : Type} [NontriviallyNormedField F] [CompleteSpace F] {m : ℕ}

theorem localFrame (last : Fin m) (c : F) : IsLocallyClosed (frames last c) := by
  have ho : IsOpen {M : X F m | LinearIndependent F (fun i : Fin m => fun a : J m => M a i)} :=
    (isOpen_setOfPred_linearIndependent (𝕜 := F) (E := J m → F) (ι := Fin m)).preimage
      (show Continuous (fun (M : X F m) i a => M a i) from
        continuous_pi fun i => continuous_pi fun a => continuous_apply_apply a i)
  have hc : IsClosed {M : X F m | ∀ v : Fin m → F, Q (M.mulVec v) = c * (v last)^2} := by
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro v
    apply isClosed_eq _ continuous_const
    unfold Q mulVec dotProduct
    fun_prop
  exact ho.isLocallyClosed.inter hc.isLocallyClosed

theorem upperEq {a : Matrix (Fin m) (Fin m) F} :
    upper a ↔ ∀ i j, j ≤ i → a i j = (1 : Matrix (Fin m) (Fin m) F) i j := by
  constructor
  · intro h i j hij
    rcases hij.eq_or_lt with e|e
    · subst j; simp [h.1]
    · rw [h.2 i j e,one_apply_ne (ne_of_gt e)]
  · intro h
    exact ⟨fun i => by rw [h i i le_rfl,one_apply_eq],
      fun i j e => by rw [h i j e.le,one_apply_ne (ne_of_gt e)]⟩

theorem prodEnt (a b : Matrix (Fin m) (Fin m) F) (i j : Fin m) (hb : upper b)
    (ha : ∀ k, k < j → a i k = 0) : (a*b) i j = a i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [hb.1,mul_one]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h|h
    · rw [ha k h,zero_mul]
    · rw [hb.2 k j h,mul_zero]
  · simp

def unip (F : Type) [NontriviallyNormedField F] [CompleteSpace F] (m : ℕ) : Subgroup (L F m) where
  carrier := {g | upper g.val}
  one_mem' := upperEq.mpr (fun _ _ _ => rfl)
  mul_mem' := by
    intro a b ha hb
    change upper a.val at ha
    apply upperEq.mpr
    intro i j hij
    rw [Units.val_mul,prodEnt _ _ i j hb (fun k hk => ha.2 i k (lt_of_lt_of_le hk hij))]
    exact upperEq.mp ha i j hij
  inv_mem' := by
    intro a ha
    apply upperEq.mpr
    intro i j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hij
      rw [← prodEnt (a⁻¹).val a.val i j ha, Units.inv_mul]
      intro k hk
      rw [ih k hk (by omega),one_apply_ne (by omega)]

noncomputable def upUnit (a : Matrix (Fin m) (Fin m) F) (h : upper a) : L F m :=
  Matrix.nonsingInvUnit a (by
    rw [det_of_isUpperTriangular (show a.IsUpperTriangular from fun i j e => h.2 i j e)]
    simp [h.1])

theorem closedUpper {Y : Type} [TopologicalSpace Y] (f : Y → Matrix (Fin m) (Fin m) F)
    (hc : Continuous f) : IsClosed {x | upper (f x)} := by
  simp only [upperEq,Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_eq (hc.matrix_elem i j) continuous_const

end SFrame
