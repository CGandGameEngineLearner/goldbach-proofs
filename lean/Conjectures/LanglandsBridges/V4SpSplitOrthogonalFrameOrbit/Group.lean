import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Lag

namespace SFrame
open Matrix Module
variable {F : Type} [NontriviallyNormedField F] {m : ℕ}

lemma isoClosed : IsClosed {g : H F m | Iso g} := by
  unfold Iso
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_eq _ continuous_const
  have hu : Continuous (fun g : H F m => g.val) := Units.continuous_val
  unfold Q mulVec dotProduct
  fun_prop

theorem groupExist (F : Type) [NontriviallyNormedField F] (m : ℕ) :
    ∃ G : Subgroup (H F m), (∀ g, g ∈ G ↔ special g) ∧ IsClosed (G : Set (H F m)) := by
  let O : Subgroup (H F m) :=
    { carrier := {g | Iso g}
      one_mem' := oneIso
      mul_mem' := fun ha hb => mulIso ha hb
      inv_mem' := fun ha => invIso ha }
  have h1 : (C (1 : H F m)).rank % 2 = 0 := by
    have e : C (1 : H F m) = 0 := by ext; simp [C,Matrix.one_apply]
    rw [e,Matrix.rank_zero]
  let S : Subgroup O :=
    { carrier := {g | Even (C g.val).rank}
      one_mem' := Nat.even_iff.mpr h1
      mul_mem' := by
        intro a b ha hb
        change Even (C (a.val*b.val)).rank
        rw [Nat.even_iff, parity (show Iso a.val from a.property) (show Iso b.val from b.property),
          Nat.add_mod,Nat.even_iff.mp ha,Nat.even_iff.mp hb]
      inv_mem' := by
        intro a ha
        change Even (C (a.val⁻¹)).rank
        have h := parity (show Iso a.val from a.property) (invIso a.property)
        rw [mul_inv_cancel,h1,Nat.add_mod,Nat.even_iff.mp ha,zero_add,Nat.mod_mod] at h
        exact Nat.even_iff.mpr h.symm }
  have hs : IsOpen (S : Set O) := by
    have hd : Continuous (fun g : O => (A g.val).det) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      have hu : Continuous (fun g : O => g.val.val) := Units.continuous_val.comp continuous_subtype_val
      exact hu.matrix_elem (Sum.inl i) (Sum.inl j)
    have ho : IsOpen {g : O | (A g.val).det ≠ 0} := isOpen_ne_fun hd continuous_const
    have he : A (1 : H F m) = 1 := by ext; simp [A,Matrix.one_apply]
    have hmem : (1 : O) ∈ {g : O | (A g.val).det ≠ 0} := by
      change (A (1 : H F m)).det ≠ 0
      rw [he,det_one];exact one_ne_zero
    apply S.isOpen_of_mem_nhds (g:=1)
    refine Filter.mem_of_superset (ho.mem_nhds hmem) ?_
    intro g h
    exact near (show Iso g.val from g.property)
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  have hc : IsClosed (O : Set (H F m)) := isoClosed
  refine ⟨S.map O.subtype, ?_, hc.isClosedMap_subtype_val _ (S.isClosed_of_isOpen hs)⟩
  intro g
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.property,ha⟩
  · rintro ⟨hg,he⟩
    exact ⟨⟨g,hg⟩,he,rfl⟩

end SFrame
