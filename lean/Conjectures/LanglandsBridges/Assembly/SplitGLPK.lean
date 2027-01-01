import Conjectures.LanglandsBridges.V3SplitGlValuationFlagIwasawa
import Conjectures.LanglandsBridges.Assembly.Core.AdelicPK

namespace LiuSynthesis.SplitGL
open Conjectures.LanglandsBridges
variable {I : Type} (F : I → Type) [∀ v, Field (F v)] (O : ∀ v, ValuationSubring (F v))
    (n : ℕ)
abbrev LocalLinear (v : I) := (Matrix (Fin n) (Fin n) (F v))ˣ

def integral (v : I) : Subgroup (LocalLinear F n v) where
  carrier := {k | ∀ i j, k.val i j ∈ O v ∧ (k⁻¹).val i j ∈ O v}
  one_mem' := by
    intro i j
    simp only [inv_one,Units.val_one,Matrix.one_apply]
    split <;> simp
  mul_mem' := by
    intro a b ha hb i j
    rw [mul_inv_rev]
    constructor
    · rw [Units.val_mul,Matrix.mul_apply]
      exact (O v).sum_mem fun l _ => mul_mem (ha i l).1 (hb l j).1
    · rw [Units.val_mul,Matrix.mul_apply]
      exact (O v).sum_mem fun l _ => mul_mem (hb i l).2 (ha l j).2
  inv_mem' := by
    intro a ha i j
    rw [inv_inv]
    exact (ha i j).symm

variable {n} {r : ℕ} (b : Fin n → Fin r)

def parabolic : Subgroup (Adeles (LocalLinear F n) (integral F O n)) where
  carrier := {g | ∀ v, (g v).val.BlockTriangular b ∧ ((g v)⁻¹).val.BlockTriangular b}
  one_mem' := by
    intro v
    change (1 : Matrix (Fin n) (Fin n) (F v)).BlockTriangular b ∧
      ((1 : LocalLinear F n v)⁻¹).val.BlockTriangular b
    rw [inv_one,Units.val_one]
    exact ⟨Matrix.blockTriangular_one, Matrix.blockTriangular_one⟩
  mul_mem' := by
    intro g h hg hh v
    change ((g v)*(h v)).val.BlockTriangular b ∧ (((g v)*(h v))⁻¹).val.BlockTriangular b
    rw [mul_inv_rev,Units.val_mul,Units.val_mul]
    exact ⟨(hg v).1.mul (hh v).1,(hh v).2.mul (hg v).2⟩
  inv_mem' := by
    intro g hg v
    change ((g v)⁻¹).val.BlockTriangular b ∧ ((g v)⁻¹⁻¹).val.BlockTriangular b
    rw [inv_inv]
    exact (hg v).symm

variable [DecidableEq I]

theorem localPK (mono : Monotone b) (U : Set I) :
    LocalPK (LocalLinear F n) (integral F O n) (parabolic F O b) U := by
  intro v _ g
  obtain ⟨p,k,eq,hp,hi,hk⟩ := ((V3SplitGlValuationFlagIwasawa (F v) (O v) n).2 r b mono).1 g
  refine ⟨p,?_,by rw [eq,inv_mul_cancel_left]; exact hk⟩
  intro w
  by_cases hw : w = v
  · subst w
    simpa using (show p.val.BlockTriangular b ∧ (p⁻¹).val.BlockTriangular b from ⟨hp,hi⟩)
  · simp [hw,Matrix.blockTriangular_one]

theorem allPlaces (mono : Monotone b) (g : Adeles (LocalLinear F n) (integral F O n)) :
    ∃ (p : parabolic F O b) (k : level (LocalLinear F n) (integral F O n) Set.univ), g = p.val * k.val := by
  obtain ⟨p,c,k,eq,hc⟩ := adelicPK _ _ _ _ (localPK F O b mono Set.univ) g
  have h : c = 1 := by ext i : 1; exact hc i (Set.mem_univ i)
  exact ⟨p,k,by simpa [h] using eq⟩

#print axioms localPK
#print axioms allPlaces
end LiuSynthesis.SplitGL
