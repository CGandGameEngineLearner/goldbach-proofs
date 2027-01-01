import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Reflect

namespace SFrame
open Matrix Module
variable {F : Type} [Field F] {m : ℕ}

theorem switch (last : Fin m) (c : F) (hc : c ≠ 0) :
    ∃ g : H F m, Iso g ∧ (C g).rank = 1 ∧ g.val * Z last c = Z last c := by
  let w : J m → F := Sum.elim (Pi.single last 1) (Pi.single last (-c))
  have hq : q w = -c := by
    rw [q_eq]
    simp [Q,w,Pi.single_apply]
  have hb (x : J m → F) : B w x = x (Sum.inr last) - c*x (Sum.inl last) := by
    rw [B,polar_eq]
    simp [w,Pi.single_apply,ite_mul,sub_eq_add_neg,Finset.sum_add_distrib]
  obtain ⟨g,hg,he⟩ := reflect w (by rw [hq];exact neg_ne_zero.mpr hc)
  have hvec (x : Fin m → F) : C g *ᵥ x = x last • (Pi.single last c : Fin m → F) := by
    rw [← botVec, he, hb, hq]
    funext i
    by_cases hi : i = last
    · subst i
      simp [inc,w,lo]
      field_simp <;> simp
    · simp [inc,w,lo,Pi.single_apply,hi]
  refine ⟨g,hg,?_,?_⟩
  · have h : LinearMap.range (C g).mulVecLin =
        Submodule.span F ({Pi.single last c} : Set (Fin m → F)) := by
      ext y
      rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x last,(hvec x).symm⟩
      · rintro ⟨a,rfl⟩
        refine ⟨Pi.single last a, ?_⟩
        rw [Matrix.mulVecLin_apply,hvec,Pi.single_eq_same]
    rw [Matrix.rank,h,finrank_span_singleton]
    intro hz
    exact hc (by simpa using congrFun hz last)
  · ext i j
    change (g.val *ᵥ (Z last c).col j) i = _
    have hz : B w ((Z last c).col j) = 0 := by
      rw [hb]
      by_cases hj : j = last
      · subst j; simp [Z]
      · simp [Z,hj,Ne.symm hj]
    rw [he,hz,zero_div,zero_smul,sub_zero]
    rfl

end SFrame
