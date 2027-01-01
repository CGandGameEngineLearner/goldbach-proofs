import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Transport
namespace OL
variable {k Γ L J : Type} [Field k] [Group Γ] [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 400000 in
theorem compareRep [IsAlgClosed k] (B : Matrix L L k) (D : Matrix J J k)
    (r : Γ → Matrix L L k) (s : Γ → Matrix J J k)
    (hc : Fintype.card (L ⊕ Fin 1) = Fintype.card J)
    (T : Matrix J (L ⊕ Fin 1) k) (U : Matrix (L ⊕ Fin 1) J k)
    (htu : T*U=1) (hut : U*T=1) (he : T.transpose*D*T=add B)
    (hi : ∀ g, s g * T = T * add (r g)) :
    (preserve B r ↔ preserve D s) ∧
    ∀ g, (s g).charpoly = (r g).charpoly * (Polynomial.X - 1) := by
  have cp (g : Γ) : (s g).charpoly = (add (r g)).charpoly := by
    have h := Matrix.charpoly_mul_comm_of_le (s g * T) U hc.le
    rw [Matrix.mul_assoc, htu, Matrix.mul_one, hi, ← Matrix.mul_assoc U, hut,
      Matrix.one_mul, hc, Nat.sub_self, pow_zero, one_mul] at h
    exact h
  constructor
  · unfold preserve
    refine forall_congr' fun g => ?_
    have hd : (s g).det = (r g).det := by
      rw [Matrix.det_eq_prod_roots_charpoly, cp, ← Matrix.det_eq_prod_roots_charpoly]
      simp [add, Matrix.det_fromBlocks_zero₂₁]
    have ho (A : Matrix L L k) :
        (add A).transpose * add B * add A = add (A.transpose * B * A) := by
      simp [add, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose]
    have inj : Function.Injective (add (k := k) (L := L)) := by
      intro M N e
      simpa only [add, Matrix.toBlocks_fromBlocks₁₁] using congrArg Matrix.toBlocks₁₁ e
    rw [hd, isoTest D T U htu _ _ (hi g), he, ho, inj.eq_iff]
  · intro g
    rw [cp]
    simp [add, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_one]
end OL
