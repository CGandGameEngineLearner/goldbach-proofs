
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Panels

/-!
# Iwahori–Matsumoto in lattice coordinates

The geometric coordinates of an alcove are the negatives of the exponents of
its lattices. Here the input weight is instead the actual exponent on the
diagonal. Negating the translation part intertwines the two conventions.
-/

namespace LanglandsGroups.HigherRankBT
noncomputable section
open Matrix
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {π : R} {n : ℕ}

open Weyl Hecke IsLocalRing
open scoped Pointwise

def changeSign (n : ℕ) : Extended n ≃* Extended n where
  toFun w := elem (-weight w) w.right
  invFun w := elem (-weight w) w.right
  left_inv w := by change elem (- -weight w) w.right = w; rw [neg_neg]; rfl
  right_inv w := by change elem (- -weight w) w.right = w; rw [neg_neg]; rfl
  map_mul' w v := by
    apply SemidirectProduct.ext
    · apply congrArg Multiplicative.ofAdd
      change -weight (w*v) = weight (elem (-weight w) w.right * elem (-weight v) v.right)
      funext i
      rw [Pi.neg_apply,weight_mul,weight_mul]
      exact neg_add _ _
    · rfl

def imLength (w : Extended n) : ℕ := length (changeSign n w)

def simpleReflection (i j : Fin n) := (changeSign n).symm (refl i j)

theorem imLength_formula (a : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    imLength (elem a σ) =
      (∑ i, ∑ j with i < j ∧ σ.symm i < σ.symm j, (a i - a j).natAbs) +
      (∑ i, ∑ j with i < j ∧ σ.symm j < σ.symm i, (a i - a j + 1).natAbs) := by
  change length (elem (-a) σ) = _
  rw [iwahori_matsumoto]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> simp only [Pi.neg_apply] <;> omega

def dot (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (hp : Irreducible π) {n : ℕ} : Extended n →* GL (Fin n) F :=
  (mono F hp).comp (changeSign n).toMonoidHom

variable [IsFractionRing R F] (hp : Irreducible π)

theorem dot_matrix (a : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    (dot F hp (elem a σ)).val =
      diagonal (fun i => (algebraMap R F) π ^ a i) * Matrix.of (fun i j => if σ j = i then 1 else 0) := by
  ext i j
  rw [diagonal_mul,of_apply]
  change (if σ.symm i = j then (algebraMap R F) π ^ (- -a i) else 0) = _
  simp [← σ.eq_symm_apply, mul_ite, eq_comm]


def cellSet (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (h : Irreducible π) (w : Extended n) :=
  DoubleCoset.doubleCoset (dot F h w) (iw π F n h) (iw π F n h)

theorem length_zero_normalizes {w : Extended n} (h : imLength w = 0) :
    ∀ g : (GL (Fin n) F), (dot F hp (n := n)) w * g * ((dot F hp (n := n)) w)⁻¹ ∈ (iw π F n hp) ↔ g ∈ (iw π F n hp) := by
  intro g
  constructor
  · intro hg
    have hi := normal_zero hp (changeSign n w)⁻¹ (by rw [length_inv]; exact h) _ hg
    rw [map_inv, inv_inv] at hi
    change (mono F hp (changeSign n w))⁻¹ *
      (mono F hp (changeSign n w) * g * (mono F hp (changeSign n w))⁻¹) *
      mono F hp (changeSign n w) ∈ (iw π F n hp) at hi
    rwa [← mul_assoc,inv_mul_cancel_left, mul_assoc,inv_mul_cancel,mul_one] at hi
  · exact normal_zero hp _ h g

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem unique_position (g : (GL (Fin n) F)) : ∃! w : Extended n, g ∈ cellSet F hp w := by
  obtain ⟨w,h,hu⟩ := iwahori_bruhat hp g
  refine ⟨(changeSign n).symm w,?_,fun v hv => (changeSign n).injective ?_⟩
  · change g ∈ DoubleCoset.doubleCoset (mono F hp (changeSign n ((changeSign n).symm w))) (iw π F n hp) (iw π F n hp)
    rw [MulEquiv.apply_symm_apply]
    exact h
  · rw [MulEquiv.apply_symm_apply]
    exact hu _ hv

theorem decomposition :
    (⋃ w : Extended n, cellSet F hp w) = Set.univ ∧
    Pairwise (fun w v : Extended n => Disjoint (cellSet F hp w) (cellSet F hp v)) := by
  constructor
  · exact Set.eq_univ_of_forall fun g => Set.mem_iUnion.mpr (unique_position hp g).exists
  · exact fun _ _ h => Set.disjoint_left.mpr fun {g} ha hb =>
      h ((unique_position hp g).unique ha hb)

theorem length_additive {w v : Extended n}
    (h : imLength (w*v) = imLength w + imLength v) :
    cellSet F hp w * cellSet F hp v = cellSet F hp (w*v) ∧
      conv (T (iw π F n hp) (dot F hp (n := n)) w) (T (iw π F n hp) (dot F hp (n := n)) v) = T (iw π F n hp) (dot F hp (n := n)) (w*v) := by
  unfold imLength at h
  rw [map_mul] at h
  change cellSet F hp w * cellSet F hp v =
    DoubleCoset.doubleCoset (mono F hp (changeSign n (w*v))) (iw π F n hp) (iw π F n hp) ∧
    _ = T (iw π F n hp) (mono F hp) (changeSign n (w*v))
  rw [map_mul]
  exact ⟨(rules F hp n).doubleCoset h,(rules F hp n).additive h⟩

theorem index_formula [Finite (ResidueField R)] (w : Extended n) :
    Nat.card (QuotientGroup.mk '' cellSet F hp w : Set ((GL (Fin n) F) ⧸ (iw π F n hp))) =
      Nat.card (ResidueField R) ^ imLength w :=
  (rules F hp n).card_doubleCoset (panels F hp n) (changeSign n w)

theorem length_zero_index [Finite (ResidueField R)] {w : Extended n} (h : imLength w = 0) :
    Nat.card (QuotientGroup.mk '' cellSet F hp w : Set ((GL (Fin n) F) ⧸ (iw π F n hp))) = 1 := by
  rw [index_formula,h,pow_zero]

theorem simple_index [Finite (ResidueField R)] {i j : Fin n} (s : Simple i j) :
    Nat.card (QuotientGroup.mk '' cellSet F hp (simpleReflection i j) : Set ((GL (Fin n) F) ⧸ (iw π F n hp))) =
      Nat.card (ResidueField R) := by
  rw [index_formula,imLength,simpleReflection,MulEquiv.apply_symm_apply,s.length,pow_one]

theorem quadratic [Finite (ResidueField R)] {i j : Fin n} (s : Simple i j) :
    let q := Nat.card (ResidueField R)
    let a := T (iw π F n hp) (dot F hp (n := n)) (simpleReflection i j)
    conv a a = (q - 1) • a + q • T (iw π F n hp) (dot F hp (n := n)) 1 := by
  have H (w : Extended n) : T (iw π F n hp) (dot F hp (n := n)) w = T (iw π F n hp) (mono F hp) (changeSign n w) := rfl
  dsimp only
  rw [H,H,simpleReflection,MulEquiv.apply_symm_apply,map_one]
  exact (rules F hp n).quadratic (panels F hp n) s

end
end LanglandsGroups.HigherRankBT
