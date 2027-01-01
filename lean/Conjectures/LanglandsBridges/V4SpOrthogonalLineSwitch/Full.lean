import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.FixedTransfer
namespace OL
variable {k Γ L J : Type} [Field k] [Group Γ] [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]

theorem full (n : ℕ) (B : Matrix (Fin (2*n+1)) (Fin (2*n+1)) k)
    (r : Γ → Matrix (Fin (2*n+1)) (Fin (2*n+1)) k)
    (hB : IsUnit B) (hf : Set.Finite {u ∈ orth B r | u.det = 1}) :
    (orth B r).Finite := by
  apply (hf.union (hf.image (fun x => -x))).subset
  rintro u ⟨he, hc⟩
  have hn := ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have ht : u.det ^ 2 = 1 := by
    apply mul_right_cancel₀ hn
    rw [one_mul, sq, mul_right_comm]
    exact h
  rcases sq_eq_one_iff.mp ht with h1 | h1
  · exact Or.inl ⟨⟨he,hc⟩, h1⟩
  · right
    refine ⟨-u, ⟨⟨?_, ?_⟩, ?_⟩, neg_neg u⟩
    · simp only [Matrix.transpose_neg, neg_mul, mul_neg, neg_neg, he]
    · intro g
      exact (hc g).neg_left
    · rw [Matrix.det_neg, Fintype.card_fin, pow_succ, pow_mul, neg_one_sq, one_pow, h1]
      simp

theorem kernels (ρ : Rep k Γ L) (σ : Rep k Γ J)
    (T : Matrix J (L ⊕ Fin 1) k) (U : Matrix (L ⊕ Fin 1) J k)
    (htu : T*U=1) (hut : U*T=1) (hi : ∀ g, mat σ g * T = T * add (mat ρ g)) :
    σ.ker = ρ.ker := by
  ext g
  change σ g = 1 ↔ ρ g = 1
  have h := ker_iff (mat ρ) (mat σ) T U htu hut hi g
  exact ⟨fun e => Units.ext (h.mp (congrArg Units.val e)),
    fun e => Units.ext (h.mpr (congrArg Units.val e))⟩
end OL
