import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Defs
namespace OL
variable {k Γ L J : Type} [Field k] [Group Γ] [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
theorem isoTest (D : Matrix J J k) (T : Matrix J L k) (U : Matrix L J k)
    (htu : T*U=1) (X : Matrix J J k) (Y : Matrix L L k) (hi : X*T = T*Y) :
    X.transpose * D * X = D ↔ Y.transpose * (T.transpose*D*T) * Y = T.transpose*D*T := by
  have eq : T.transpose * (X.transpose * D * X) * T =
      Y.transpose * (T.transpose * D * T) * Y := by
    calc
      _ = (X*T).transpose * D * (X*T) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hi,Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [← eq]
  constructor
  · intro h
    rw [h]
  · intro h
    have inv (M : Matrix J J k) : U.transpose * (T.transpose * M * T) * U = M := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, htu,
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc,htu,Matrix.mul_one]
    exact (inv _).symm.trans ((congrArg (fun Z => U.transpose * Z * U) h).trans (inv _))

theorem transport (B : Matrix L L k) (D : Matrix J J k)
    (r : Γ → Matrix L L k) (s : Γ → Matrix J J k)
    (T : Matrix J L k) (U : Matrix L J k) (htu : T*U=1) (hut : U*T=1)
    (he : T.transpose * D * T = B) (hi : ∀ g, s g * T = T * r g) :
    ((orth D s).Finite ↔ (orth B r).Finite) ∧ (orth D s).ncard = (orth B r).ncard := by
  let f := fun M : Matrix L L k => T * M * U
  have hf (M : Matrix L L k) : U * f M * T = M := by
    unfold f
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,hut,Matrix.one_mul, Matrix.mul_assoc,hut,Matrix.mul_one]
  have inj : Function.Injective f := fun M N h => (hf M).symm.trans ((congrArg (fun X => U*X*T) h).trans (hf N))
  have hmul (M N : Matrix L L k) : f (M*N) = f M * f N := by
    unfold f
    rw [Matrix.mul_assoc (T*M), ← Matrix.mul_assoc U, ← Matrix.mul_assoc U,hut,
      Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have hs (g : Γ) : f (r g) = s g := by
    unfold f
    rw [← hi,Matrix.mul_assoc,htu,Matrix.mul_one]
  have hmem (M : Matrix L L k) : f M ∈ orth D s ↔ M ∈ orth B r := by
    have a : f M * T = T * M := by unfold f; rw [Matrix.mul_assoc,hut,Matrix.mul_one]
    unfold orth
    simp only [Set.mem_setOf_eq]
    rw [isoTest D T U htu _ _ a,he]
    refine and_congr_right fun _ => forall_congr' fun g => ?_
    change f M * s g = s g * f M ↔ M * r g = r g * M
    rw [← hs, ← hmul, ← hmul, inj.eq_iff]
  have hset : orth D s = f '' orth B r := by
    ext X
    constructor
    · intro h
      have hh : f (U*X*T) = X := by
        unfold f
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, htu, Matrix.one_mul, Matrix.mul_assoc, htu, Matrix.mul_one]
      exact ⟨_,(hmem _).mp (by rw [hh]; exact h),hh⟩
    · rintro ⟨M,hm,rfl⟩
      exact (hmem M).mpr hm
  rw [hset, Set.ncard_image_of_injective _ inj]
  exact ⟨⟨fun h => h.of_finite_image inj.injOn, fun h => h.image _⟩, rfl⟩
end OL
