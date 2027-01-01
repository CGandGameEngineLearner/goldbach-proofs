import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Move

namespace SFrame
open Matrix Module
variable {F : Type} [Field F] {m : ℕ}

lemma zframe (last : Fin m) (c : F) : Z last c ∈ frames last c := by
  have ht (v : Fin m → F) (i : Fin m) : (Z last c *ᵥ v) (Sum.inl i) = v i := by
    simp [Z,mulVec,dotProduct]
  have hb (v : Fin m → F) (i : Fin m) : (Z last c *ᵥ v) (Sum.inr i) =
      if i = last then c * v last else 0 := by
    by_cases h : i = last
    · subst i; simp [Z,mulVec,dotProduct,ite_mul]
    · simp [Z,mulVec,dotProduct,h]
  constructor
  · apply (Matrix.mulVec_injective_iff (M:=Z last c)).mp
    intro x y e
    funext i
    rw [← ht x i,e,ht]
  · intro v
    simp [Q,ht,hb,mul_ite]
    ring

lemma act_frame {last : Fin m} {c : F} {M : X F m} {g : H F m}
    (hg : Iso g) (hM : M ∈ frames last c) : g.val * M ∈ frames last c := by
  constructor
  · apply (Matrix.mulVec_injective_iff (M:=g.val * M)).mp
    intro x y e
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at e
    exact (Matrix.mulVec_injective_iff (M:=M)).mpr (show LinearIndependent F M.col from hM.1) (inj g e)
  · intro x
    rw [← Matrix.mulVec_mulVec,hg,hM.2]

lemma orth_frame {last : Fin m} {c : F} {M : X F m} (hM : M ∈ frames last c)
    (i : Fin m) (s : Finset (Fin m)) (hi : i ∉ s) :
    ∀ t ∈ Submodule.span F (M.col '' (s : Set (Fin m))), B (M.col i) t = 0 := by
  change Submodule.span F (M.col '' (s : Set (Fin m))) ≤ LinearMap.ker (q.polarBilin (M.col i))
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  have hij : i ≠ j := by rintro rfl; exact hi hj
  change q (M.col i + M.col j) - q (M.col i) - q (M.col j) = 0
  rw [← Matrix.mulVec_single_one,← Matrix.mulVec_single_one,← Matrix.mulVec_add]
  simp only [q_eq,hM.2,Pi.add_apply,Pi.single_apply]
  by_cases hi : i = last
  · subst i; simp [hij]
  · simp [Ne.symm hi]

theorem align [Infinite F] (last : Fin m) (c : F) (M : X F m) (hM : M ∈ frames last c) :
    ∃ g : H F m, Iso g ∧ g.val * Z last c = M := by
  have go (s : Finset (Fin m)) :
      ∃ g : H F m, Iso g ∧ ∀ j ∈ s, (g.val * Z last c).col j = M.col j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,oneIso,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨g,hg,hs⟩ := ih
      let U := g.val * Z last c
      have hU : U ∈ frames last c := act_frame hg (zframe last c)
      let W := Submodule.span F (M.col '' (s : Set (Fin m)))
      have hW : W = Submodule.span F (U.col '' (s : Set (Fin m))) := by
        unfold W
        rw [Set.image_congr (show Set.EqOn M.col U.col ↑s from fun j hj => (hs j hj).symm)]
      have hx : U.col i ∉ W := by
        rw [hW]
        exact (show LinearIndependent F U.col from hU.1).notMem_span_image hi
      have hy : M.col i ∉ W :=
        (show LinearIndependent F M.col from hM.1).notMem_span_image hi
      have hq : q (U.col i) = q (M.col i) := by
        rw [← Matrix.mulVec_single_one,← Matrix.mulVec_single_one,q_eq,q_eq,hM.2,hU.2]
      obtain ⟨p,hp,hfix,hp'⟩ := move W _ _ hx hy hq
        (by rw [hW]; exact orth_frame hU i s hi) (orth_frame hM i s hi)
      refine ⟨p*g,mulIso hp hg,?_⟩
      intro j hj
      rw [Units.val_mul,Matrix.mul_assoc]
      change p.val *ᵥ U.col j = M.col j
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hp'
      · rw [show U.col j = M.col j from hs _ hj]
        exact hfix _ (Submodule.subset_span ⟨j,hj,rfl⟩)
  obtain ⟨g,hg,he⟩ := go Finset.univ
  refine ⟨g,hg,?_⟩
  ext i j
  exact congrFun (he j (Finset.mem_univ _)) i

end SFrame
