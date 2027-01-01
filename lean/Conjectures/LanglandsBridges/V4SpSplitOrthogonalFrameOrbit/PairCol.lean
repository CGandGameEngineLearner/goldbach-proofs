import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Geom

namespace SFrame
open Matrix
variable {F : Type} [NontriviallyNormedField F] [CompleteSpace F] {m : ℕ}

theorem lowerDot (g : H F m) (h : Iso g) (hz : ∀ i j, g.val (.inr i) (.inl j) = 0)
    (last j : Fin m) : (∑ i, A g i j * g.val (.inr i) (.inr last)) =
      if j = last then 1 else 0 := by
  let x : J m → F := Pi.single (.inl j) 1
  let y : J m → F := Pi.single (.inr last) 1
  have he : q.polarBilin (g.val *ᵥ x) (g.val *ᵥ y) = q.polarBilin x y := by
    change q (g.val *ᵥ x + g.val *ᵥ y) - q (g.val *ᵥ x) - q (g.val *ᵥ y) =
      q (x+y) - q x - q y
    unfold Iso at h
    simp only [q_eq,← mulVec_add,h]
  simp only [polar_eq,x,y,mulVec_single_one,hz,zero_mul,add_zero] at he
  simpa [A,Pi.single_apply,hz,eq_comm] using he

theorem botLast (g : H F m) (h : Iso g) (hf : flag g) (last : Fin m) (hl : ∀ i, i ≤ last)
    (i : Fin m) : g.val (.inr i) (.inr last) = if i = last then 1 else 0 := by
  have ht : upper (A g) := hf.2
  have ha : IsUnit (A g) := by
    rw [isUnit_iff_isUnit_det,det_of_isUpperTriangular
      (show (A g).IsUpperTriangular from fun i j e => ht.2 i j e)]
    simp [ht.1]
  have he : (fun t => g.val (.inr t) (.inr last)) = Pi.single last 1 := by
    apply mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_transpose _).mpr ha)
    rw [mulVec_single_one]
    funext j
    change (∑ k, A g k j * g.val (.inr k) (.inr last)) = A g last j
    rw [lowerDot g h hf.1]
    split
    · subst j; exact (ht.1 _).symm
    · exact (ht.2 _ _ (lt_of_le_of_ne (hl j) (by assumption))).symm
  simpa [Pi.single_apply] using congrFun he i

theorem topLast (g : H F m) (h : Iso g) (hf : flag g) (last : Fin m) (hl : ∀ i, i ≤ last) :
    g.val (.inl last) (.inr last) = 0 := by
  have he := h (Pi.single (.inr last) 1)
  rw [mulVec_single_one] at he
  simpa [Q,botLast g h hf last hl,Pi.single_apply] using he

def takeZ (last : Fin m) (c : F) (g : H F m) := Matrix.of fun i j : Fin m =>
    (g.val * Z last c) (.inl i) j
theorem onZ (g : H F m) (last : Fin m) (c : F) (a : J m) (j : Fin m) :
    (g.val * Z last c) a j =
    g.val a (.inl j) + if j = last then g.val a (.inr last) * c else 0 := by
  by_cases hh : j = last <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,Z,hh]

theorem rightZ (last : Fin m) (c : F) (a : Matrix (Fin m) (Fin m) F) (i j : Fin m) :
    (Z last c * a) (.inl i) j = a i j ∧
    (Z last c * a) (.inr i) j = if i = last then c * a last j else 0 := by
  by_cases hh : i = last <;> simp [Matrix.mul_apply,Z,hh]

theorem flagParam (last : Fin m) (hl : ∀ i, i ≤ last) (c : F) (g : H F m)
    (h : Iso g) (hf : flag g) :
    upper (takeZ last c g) ∧ g.val * Z last c = Z last c * takeZ last c g := by
  have ht : upper (A g) := hf.2
  have hu : upper (takeZ last c g) := by
    constructor
    · intro i
      by_cases hi : i = last
      · subst i
        simp [takeZ,onZ,topLast g h hf last hl,show g.val (.inl last) (.inl last) = 1 from ht.1 _]
      simp [takeZ,onZ,hi,show g.val (.inl i) (.inl i) = 1 from ht.1 _]
    · intro i j hj
      simp [takeZ,onZ,show j ≠ last by have := hl i; omega,
        show g.val (.inl i) (.inl j) = 0 from ht.2 _ _ hj]
  refine ⟨hu,?_⟩
  ext a j
  rcases a with i|i
  · exact (rightZ last c (takeZ last c g) i j).1.symm
  rw [onZ,hf.1,zero_add,(rightZ last c _ i j).2,botLast g h hf last hl]
  rcases (hl j).eq_or_lt with e|e
  · subst j; simp [hu.1]
  simp [hu.2 last j e,e.ne]

theorem flagBack (last : Fin m) (hl : ∀ i, i ≤ last) (c : F) (hc : c ≠ 0) (g : H F m)
    (h : special g) (a : L F m) (ha : upper a.val)
    (he : g.val * Z last c = Z last c * a.val) : flag g := by
  have e (i j : Fin m) (hj : j ≠ last) : g.val (.inr i) (.inl j) = 0 := by
    have eq := congrArg (fun M : X F m => M (.inr i) j) he
    simp only [onZ,if_neg hj,add_zero,(rightZ last c a.val i j).2] at eq
    exact eq.trans (by split <;> simp [ha.2 last j (lt_of_le_of_ne (hl j) hj)])
  have cv : C g = vecMulVec (fun i => C g i last) (Pi.single last 1) := by
    ext i j
    by_cases hj : j = last
    · simp [hj,vecMulVec_apply]
    · simp [vecMulVec_apply,Pi.single_apply,hj,C,e i j hj]
  have rle : (C g).rank ≤ 1 := by
    conv => lhs; rw [cv]
    exact rank_vecMulVec_le _ _
  have hr : (C g).rank = 0 := by
    obtain ⟨k,hk⟩ := h.2
    omega
  have hh : LinearMap.range (C g).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  have hz (i j : Fin m) : g.val (.inr i) (.inl j) = 0 := by
    have hm : (C g).mulVecLin (Pi.single j 1) ∈ LinearMap.range (C g).mulVecLin := ⟨_,rfl⟩
    rw [hh,Submodule.mem_bot] at hm
    change (C g) *ᵥ Pi.single j 1 = 0 at hm
    rw [mulVec_single_one] at hm
    exact congrFun hm i
  have hd (i : Fin m) : g.val (.inr i) (.inr last) = if i = last then 1 else 0 := by
    have eq := congrArg (fun M : X F m => M (.inr i) last) he
    simp only [onZ,hz,if_true,zero_add,(rightZ last c a.val i last).2,ha.1,mul_one] at eq
    apply mul_right_cancel₀ hc
    rw [eq]
    split <;> simp
  have hp (i j : Fin m) (hj : j ≠ last) : A g i j = a.val i j := by
    have eq := congrArg (fun M : X F m => M (.inl i) j) he
    simp only [onZ,if_neg hj,add_zero,(rightZ last c a.val i j).1] at eq
    exact eq
  refine ⟨hz,show upper (A g) from ⟨?_,?_⟩⟩
  · intro i
    by_cases hi : i = last
    · subst i
      simpa [hd] using lowerDot g h.1 hz last last
    rw [hp _ _ hi,ha.1]
  · intro i j hj
    rw [hp i j (lt_of_lt_of_le hj (hl i)).ne,ha.2 i j hj]
end SFrame
