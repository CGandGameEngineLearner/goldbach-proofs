import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
noncomputable section
namespace Dot1Sha.FiniteResidue
open Polynomial
variable {F C : Type*} [Field F] [Field C] [Fintype F]

theorem image_eq (f g : F →+* C) : Set.range f = Set.range g := by
  classical
  let q := Fintype.card F
  let U : Finset C := Finset.univ.image f
  let V : Finset C := Finset.univ.image g
  have hq : 1 < q := Fintype.one_lt_card
  have hU : U.card = q := Finset.card_image_of_injective _ f.injective
  have hV : V.card = q := Finset.card_image_of_injective _ g.injective
  let P : C[X] := X^q-X
  have hd : P.natDegree = q := natDegree_X_pow_sub_X hq
  have hP : P ≠ 0 := by
    intro hp
    rw [hp,natDegree_zero] at hd
    omega
  have hroot (h : F →+* C) (x : F) : h x ∈ P.roots := by
    apply (mem_roots').mpr
    refine ⟨hP, ?_⟩
    have hp : (h x)^q = h x := by
      dsimp [q]
      simpa only [map_pow] using congrArg h (FiniteField.pow_card x)
    change P.eval (h x) = 0
    dsimp [P]
    rw [eval_sub,eval_pow,eval_X,hp,sub_self]
  have hc : (U ∪ V).card ≤ q := by
    rw [← hd]
    apply card_le_degree_of_subset_roots
    intro x hx
    change x ∈ U ∪ V at hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx; exact hroot f y
    · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx; exact hroot g y
  have he₁ : U = U ∪ V := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rwa [hU])
  have he₂ : V = U ∪ V := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rwa [hV])
  have he : U = V := he₁.trans he₂.symm
  ext x
  change (∃ y, f y = x) ↔ (∃ y, g y = x)
  have h := Finset.ext_iff.mp he x
  simpa [U,V] using h

theorem image_equiv (f g : F →+* C) : ∃ φ : F ≃+* F, ∀ x, f (φ x) = g x := by
  have hi (x:F) : ∃ y:F, f y=g x := by
    have h : g x ∈ Set.range g := ⟨x,rfl⟩
    rw [← image_eq f g] at h
    exact h
  choose a ha using hi
  let φ : F →+* F := {
    toFun:=a
    map_one':=f.injective (by rw [ha,map_one,map_one])
    map_zero':=f.injective (by rw [ha,map_zero,map_zero])
    map_add':=fun x y=>f.injective (by simp only [ha,map_add])
    map_mul':=fun x y=>f.injective (by simp only [ha,map_mul]) }
  exact ⟨RingEquiv.ofBijective φ ⟨φ.injective, Finite.injective_iff_surjective.mp φ.injective⟩,ha⟩
end Dot1Sha.FiniteResidue
