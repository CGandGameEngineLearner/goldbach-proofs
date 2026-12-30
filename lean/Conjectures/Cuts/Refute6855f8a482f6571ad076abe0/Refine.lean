import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Shrink

/-
SPDX-License-Identifier: Apache-2.0
-/

/-! Turn the closed pieces into a point-finite open refinement. -/

noncomputable section
namespace CylinderSpace

open Set

variable {Y : Type*} [TopologicalSpace Y] {A : Data} {e : Y ≃ X}

theorem Model.metacompact (d : Model A e) (C : Set (Set Y))
    (h : (∀ U ∈ C, IsOpen U) ∧ ⋃₀ C = univ) (c : C.Countable) :
    ∃ F : Set (Set Y), ((∀ U ∈ F, IsOpen U) ∧ ⋃₀ F = univ) ∧
      (∀ U ∈ F, ∃ V ∈ C, U ⊆ V) ∧ ∀ y, {U ∈ F | y ∈ U}.Finite := by
  classical
  cases isEmpty_or_nonempty Y with
  | inl hy =>
    exact ⟨∅,⟨fun _ h => h.elim,eq_univ_of_forall isEmptyElim⟩,fun _ h => h.elim,isEmptyElim⟩
  | inr hy =>
    obtain ⟨y₀⟩ := hy
    have ne {T : Set (Set Y)} (e : ⋃₀ T = univ) : T.Nonempty := by
      obtain ⟨s,hs,_⟩ := mem_sUnion.mp (show y₀ ∈ ⋃₀ T by rw [e]; trivial)
      exact ⟨s,hs⟩
    obtain ⟨U,eq⟩ := c.exists_eq_range (ne h.2)
    have mem (n : ℕ) : U n ∈ C := eq.symm ▸ mem_range_self n
    have op (n : ℕ) : IsOpen (U n) := h.1 _ (mem n)
    have cov (y : Y) : ∃ n, y ∈ U n := by
      obtain ⟨s,hs,p⟩ := mem_sUnion.mp (show y ∈ ⋃₀ C by rw [h.2]; trivial)
      rw [eq] at hs
      obtain ⟨n,rfl⟩ := hs
      exact ⟨n,p⟩
    obtain ⟨T,t,sub,eT⟩ := d.shrink op cov
    obtain ⟨P,p⟩ := t.exists_eq_range (ne eT)
    have hp (n : ℕ) : Piece U (P n) := sub _ (p.symm ▸ mem_range_self n)
    choose b hb using fun n => (hp n).2
    let I (n : ℕ) := {k | k < n ∧ b k < n}
    let V (n : ℕ) := U n \ ⋃ k ∈ I n, P k
    refine ⟨range V,⟨?_,?_⟩,?_,?_⟩
    · rintro _ ⟨n,rfl⟩
      have fin : (I n).Finite := (finite_Iio n).subset fun _ a => a.1
      exact (op n).sdiff (fin.isClosed_biUnion fun k _ => (hp k).1)
    · apply eq_univ_of_forall
      intro y
      let n := Nat.find (cov y)
      refine mem_sUnion.mpr ⟨V n,mem_range_self _,Nat.find_spec (cov y),?_⟩
      intro a
      obtain ⟨k,ki,hk⟩ := mem_iUnion₂.mp a
      obtain ⟨l,le,g⟩ := hb k y hk
      exact Nat.find_min (cov y) (le.trans_lt ki.2) g
    · rintro _ ⟨n,rfl⟩
      exact ⟨U n,mem n,fun _ a => a.1⟩
    · intro y
      obtain ⟨s,hs,g⟩ := mem_sUnion.mp (show y ∈ ⋃₀ T by rw [eT]; trivial)
      rw [p] at hs
      obtain ⟨k,rfl⟩ := hs
      apply ((finite_Iic (max k (b k))).image V).subset
      rintro _ ⟨⟨n,rfl⟩,a⟩
      refine ⟨n,?_,rfl⟩
      rw [mem_Iic]
      apply le_of_not_gt
      intro lt
      exact a.2 (mem_iUnion₂.mpr ⟨k,max_lt_iff.mp lt,g⟩)

end CylinderSpace
