import Mathlib

set_option maxHeartbeats 1000000 in
theorem Conjectures.InfoInequalities.IngletonLinear : (by
  exact
    ∀ (K W : Type) [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (A B C D : Submodule K W),
      Module.finrank K A + Module.finrank K B + Module.finrank K ↥(A ⊔ B ⊔ C) + Module.finrank K ↥(A ⊔ B ⊔ D) + Module.finrank K ↥(C ⊔ D) ≤
        Module.finrank K ↥(A ⊔ B) + Module.finrank K ↥(A ⊔ C) + Module.finrank K ↥(A ⊔ D) + Module.finrank K ↥(B ⊔ C) + Module.finrank K ↥(B ⊔ D)) := by
  intro K W hK hAdd hMod hFD A B C D
  let U : Submodule K W := A ⊓ B
  let V : Submodule K W := C ⊔ D
  let X : Submodule K W := (A ⊔ C) ⊓ (B ⊔ C)
  let Y : Submodule K W := (A ⊔ D) ⊓ (B ⊔ D)
  have hU_le_X : U ≤ X := by
    refine le_inf ?_ ?_
    · exact le_trans inf_le_left le_sup_left
    · exact le_trans inf_le_right le_sup_left
  have hU_le_Y : U ≤ Y := by
    refine le_inf ?_ ?_
    · exact le_trans inf_le_left le_sup_left
    · exact le_trans inf_le_right le_sup_left
  have hC_le_X : C ≤ X := le_inf le_sup_right le_sup_right
  have hD_le_Y : D ≤ Y := le_inf le_sup_right le_sup_right
  have hV_le_XY : V ≤ X ⊔ Y := by
    refine sup_le ?_ ?_
    · exact le_trans hC_le_X le_sup_left
    · exact le_trans hD_le_Y le_sup_right
  have hUV_le_XY : U ⊔ V ≤ X ⊔ Y :=
    sup_le (le_trans hU_le_X le_sup_left) hV_le_XY
  have h_int_le : U ⊓ V ≤ X ⊓ Y := by
    have hU_le_inf : U ≤ X ⊓ Y := le_inf hU_le_X hU_le_Y
    exact le_trans inf_le_left hU_le_inf
  have hsup_mono : Module.finrank K ↥(U ⊔ V) ≤ Module.finrank K ↥(X ⊔ Y) :=
    Submodule.finrank_mono hUV_le_XY
  have hinf_mono : Module.finrank K ↥(U ⊓ V) ≤ Module.finrank K ↥(X ⊓ Y) :=
    Submodule.finrank_mono h_int_le
  have h' : Module.finrank K ↥U + Module.finrank K ↥V ≤
      Module.finrank K ↥X + Module.finrank K ↥Y := by
    calc
      Module.finrank K ↥U + Module.finrank K ↥V
          = Module.finrank K ↥(U ⊔ V) + Module.finrank K ↥(U ⊓ V) :=
            (Submodule.finrank_sup_add_finrank_inf_eq U V).symm
      _ ≤ Module.finrank K ↥(X ⊔ Y) + Module.finrank K ↥(X ⊓ Y) := by
            exact add_le_add hsup_mono hinf_mono
      _ = Module.finrank K ↥X + Module.finrank K ↥Y :=
            Submodule.finrank_sup_add_finrank_inf_eq X Y
  have h'2 : Module.finrank K ↥(A ⊓ B) + Module.finrank K ↥(C ⊔ D) ≤
      Module.finrank K ↥((A ⊔ C) ⊓ (B ⊔ C)) +
        Module.finrank K ↥((A ⊔ D) ⊓ (B ⊔ D)) := h'
  have hAB := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hsupC : (A ⊔ C) ⊔ (B ⊔ C) = A ⊔ B ⊔ C := by
    calc
      (A ⊔ C) ⊔ (B ⊔ C) = A ⊔ (C ⊔ (B ⊔ C)) := sup_assoc A C (B ⊔ C)
      _ = A ⊔ (B ⊔ C) := by rw [sup_eq_right.mpr (le_sup_right (a := B) (b := C))]
      _ = A ⊔ B ⊔ C := (sup_assoc A B C).symm
  have hX := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ C) (B ⊔ C)
  rw [hsupC] at hX
  have hsupD : (A ⊔ D) ⊔ (B ⊔ D) = A ⊔ B ⊔ D := by
    calc
      (A ⊔ D) ⊔ (B ⊔ D) = A ⊔ (D ⊔ (B ⊔ D)) := sup_assoc A D (B ⊔ D)
      _ = A ⊔ (B ⊔ D) := by rw [sup_eq_right.mpr (le_sup_right (a := B) (b := D))]
      _ = A ⊔ B ⊔ D := (sup_assoc A B D).symm
  have hY := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ D) (B ⊔ D)
  rw [hsupD] at hY
  omega

