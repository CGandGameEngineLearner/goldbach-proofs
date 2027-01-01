import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Defs

namespace OL
variable {k Γ L J : Type} [Field k] [Group Γ] [Fintype L] [DecidableEq L]
    [Fintype J] [DecidableEq J]
    (r : Γ → Matrix L L k) (s : Γ → Matrix J J k)
    (T : Matrix J (L ⊕ Fin 1) k) (U : Matrix (L ⊕ Fin 1) J k)

theorem fixed_iff (htu : T * U = 1) (hut : U * T = 1) (hi : ∀ g, s g * T = T * add (r g)) :
    (∀ x, fixed r x → x = 0) ↔
    (∀ x, fixed s x ↔ ∃ c : k, x = c • T.col (Sum.inr 0)) := by
  have hin : Function.Injective T.mulVec := by
    intro x y h
    have h' := congrArg U.mulVec h
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hut,
      Matrix.one_mulVec, Matrix.one_mulVec] at h'
  have fh (x : L ⊕ Fin 1 → k) : fixed s (T.mulVec x) ↔ fixed r (x ∘ Sum.inl) := by
    unfold fixed
    apply forall_congr'
    intro g
    rw [Matrix.mulVec_mulVec, hi, ← Matrix.mulVec_mulVec, hin.eq_iff]
    simp only [add, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add]
    constructor
    · intro h
      exact funext (fun i => congrFun h (Sum.inl i))
    · intro h
      rw [h]
      funext i
      cases i <;> rfl
  have fl (x : L ⊕ Fin 1 → k) : x ∘ Sum.inl = 0 ↔
      ∃ c : k, T.mulVec x = c • T.col (Sum.inr 0) := by
    constructor
    · intro h
      refine ⟨x (Sum.inr 0),?_⟩
      rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_smul]
      apply congrArg T.mulVec
      funext i
      cases i with
      | inl i =>
        have hz : x (Sum.inl i) = 0 := congrFun h i
        simp [hz,Pi.single_apply]
      | inr i =>
        have hi0 : i = 0 := Subsingleton.elim _ _
        simp [hi0]
    · rintro ⟨c,h⟩
      rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_smul] at h
      rw [hin h]
      funext i
      simp [Pi.single_apply]
  constructor
  · intro h x
    have hx : T.mulVec (U.mulVec x) = x := by
      rw [Matrix.mulVec_mulVec, htu, Matrix.one_mulVec]
    rw [← hx, fh, ← fl]
    exact ⟨h _, fun hz g => by rw [hz,Matrix.mulVec_zero]⟩
  · intro h x hx
    let z : L ⊕ Fin 1 → k := Sum.elim x 0
    exact (fl z).mpr ((h _).mp ((fh z).mpr hx))

theorem ker_iff (htu : T * U = 1) (hut : U * T = 1) (hi : ∀ g, s g * T = T * add (r g)) :
    ∀ g, s g = 1 ↔ r g = 1 := by
  intro g
  constructor
  · intro h
    have he := congrArg (fun X => U * X) (hi g)
    change U * (s g * T) = U * (T * add (r g)) at he
    rw [h, Matrix.one_mul, ← Matrix.mul_assoc, hut, Matrix.one_mul] at he
    have h1 : add (r g) = add (1 : Matrix L L k) := by
      rw [← he]
      exact Matrix.fromBlocks_one.symm
    exact (Matrix.fromBlocks_inj.mp h1).1
  · intro h
    have he := congrArg (fun X => X * U) (hi g)
    change s g * T * U = T * add (r g) * U at he
    rw [h, show add (1 : Matrix L L k) = 1 from Matrix.fromBlocks_one, Matrix.mul_one,
      Matrix.mul_assoc, htu, Matrix.mul_one] at he
    exact he

end OL
