
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Core
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Cell


namespace LanglandsGroups.HigherRankBT
noncomputable section
open Matrix
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {π : R} {n : ℕ}
open Weyl


def monMat (F : Type*) [Field F] [Algebra R F] (π : R) (w : Extended n) :
    Matrix (Fin n) (Fin n) F := Matrix.of fun i j =>
  if back w i = j then algebraMap R F π ^ (-weight w i) else 0

theorem monMat_left (π : R) (w : Extended n) (A : Matrix (Fin n) (Fin n) F)
    (i j : Fin n) : (monMat F π w * A) i j = algebraMap R F π ^ (-weight w i) * A (back w i) j := by
  simp [Matrix.mul_apply, monMat, ite_mul]

theorem monMat_mul (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (hp : Irreducible π) (w v : Extended n) :
    monMat F π (w*v) = monMat F π w * monMat F π v := by
  ext i j
  rw [monMat_left]
  simp only [monMat, of_apply, back_mul, weight_mul, neg_add, zpow_add₀ (pi_ne F hp), mul_ite, mul_zero]

theorem monMat_one (F : Type*) [Field F] [Algebra R F] (π : R) :
    monMat F π (1 : Extended n) = 1 := by
  ext i j
  change (if i = j then algebraMap R F π ^ (-(0 : ℤ)) else 0) = _
  simp [Matrix.one_apply]

/-- Cocharacters act on the apartment with the opposite sign to lattice exponents. -/
def mono (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (hp : Irreducible π) {n : ℕ} : Extended n →* GL (Fin n) F where
  toFun w := ⟨monMat F π w, monMat F π w⁻¹,
    by rw [← monMat_mul F hp, mul_inv_cancel, monMat_one],
    by rw [← monMat_mul F hp, inv_mul_cancel, monMat_one]⟩
  map_one' := Units.ext (monMat_one F π)
  map_mul' w v := Units.ext (monMat_mul F hp w v)

theorem mono_apply (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (hp : Irreducible π) (w : Extended n) (i j : Fin n) :
    (mono F hp w).val i j = if back w i = j then algebraMap R F π ^ (-weight w i) else 0 := rfl

variable [IsFractionRing R F]

theorem mono_left (hp : Irreducible π) (w : Extended n) (a : GL (Fin n) F)
    (i j : Fin n) :
    (mono F hp w * a).val i j = algebraMap R F π ^ (-weight w i) * a.val (back w i) j :=
  monMat_left π w _ i j

theorem mono_right (hp : Irreducible π) (w : Extended n) (a : GL (Fin n) F)
    (i j : Fin n) :
    (a * mono F hp w).val i (back w j) = a.val i j * algebraMap R F π ^ (-weight w j) := by
  simp [Units.val_mul, Matrix.mul_apply, mono_apply, mul_ite]

theorem conj_apply (hp : Irreducible π) (w : Extended n) (a : GL (Fin n) F)
    (i j : Fin n) :
    ((mono F hp w)⁻¹ * a * mono F hp w).val (back w i) (back w j) =
      algebraMap R F π ^ (weight w i - weight w j) * a.val i j := by
  rw [mono_right, ← map_inv, mono_left, weight_inv, back_inv]
  simp only [back, Equiv.apply_symm_apply, neg_neg, sub_eq_add_neg, zpow_add₀ (pi_ne F hp)]
  ac_rfl

theorem level_shift (hp : Irreducible π) (a b : ℤ) (x : F) :
    Level π a (algebraMap R F π ^ b * x) ↔ Level π (a-b) x := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨r, mul_left_cancel₀ (zpow_ne_zero b (pi_ne F hp)) ?_⟩
    rw [← mul_assoc, ← zpow_add₀ (pi_ne F hp), add_sub_cancel, h]
  · rintro ⟨r,rfl⟩
    exact ⟨r, by rw [← mul_assoc, ← zpow_add₀ (pi_ne F hp), add_sub_cancel]⟩

theorem good_conj (hp : Irreducible π) (w : Extended n) (a : GL (Fin n) F) :
    Good π ((mono F hp w)⁻¹ * a * mono F hp w) ↔
      ∀ i j, Level π (d i j - offset w i j) (a.val i j) := by
  have H (i j : Fin n) :
      Level π (d (back w i) (back w j))
        (((mono F hp w)⁻¹ * a * mono F hp w).val (back w i) (back w j)) ↔
      Level π (d i j - offset w i j) (a.val i j) := by
    rw [conj_apply, level_shift hp]
    rw [show d i j - offset w i j = d (back w i) (back w j) - (weight w i - weight w j)
      by unfold d offset; omega]
  refine ⟨fun h i j => (H i j).mp (h _ _), fun h i j => ?_⟩
  obtain ⟨i,rfl⟩ := (back w).surjective i
  obtain ⟨j,rfl⟩ := (back w).surjective j
  exact (H i j).mpr (h i j)

theorem normal_zero (hp : Irreducible π) (w : Extended n) (hw : length w = 0)
    (a : GL (Fin n) F) (ha : a ∈ iw π F n hp) :
    mono F hp w * a * (mono F hp w)⁻¹ ∈ iw π F n hp := by
  have H : ∀ b : GL (Fin n) F, Good π b → Good π (mono F hp w * b * (mono F hp w)⁻¹) := by
    intro b hb
    have hz := (length_zero w⁻¹).mp ((length_inv w).trans hw)
    simpa using (good_conj hp w⁻¹ b).mpr (by simpa [hz, Good] using hb)
  exact ⟨H _ ha.1, by rw [show (mono F hp w * a * (mono F hp w)⁻¹)⁻¹ =
    mono F hp w * a⁻¹ * (mono F hp w)⁻¹ by group]; exact H _ ha.2⟩

end
end LanglandsGroups.HigherRankBT
