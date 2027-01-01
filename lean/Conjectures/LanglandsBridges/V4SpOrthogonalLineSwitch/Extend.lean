import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Defs
namespace OL

variable {k Γ L J : Type} [Field k] [Group Γ] [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]

private def enlarge : Matrix L L k →* Matrix (L ⊕ Fin 1) (L ⊕ Fin 1) k where
  toFun := add
  map_one' := Matrix.fromBlocks_one
  map_mul' := by
    intro x y
    simp [add,Matrix.fromBlocks_multiply]

theorem addUnit (B : Matrix L L k) (hB : IsUnit B) : IsUnit (add B) :=
  hB.map enlarge

omit [Fintype L] [DecidableEq L] in
theorem addSymm (B : Matrix L L k) (hb : B.transpose = B) : (add B).transpose = add B := by
  simp [add,Matrix.fromBlocks_transpose,hb]

theorem extend (ρ : Rep k Γ L) (T : Matrix J (L ⊕ Fin 1) k) (U : Matrix (L ⊕ Fin 1) J k)
    (htu : T*U=1) (hut : U*T=1) : ∃ σ : Rep k Γ J, ∀ g, mat σ g * T = T * add (mat ρ g) := by
  let f : Γ →* Matrix J J k :=
    { toFun := fun g => T * enlarge (mat ρ g) * U
      map_one' := by simp [mat,htu]
      map_mul' := by
        intro g h
        simp only [mat,map_mul,Units.val_mul,Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U T,hut,Matrix.one_mul] }
  refine ⟨f.toHomUnits,fun g => ?_⟩
  change T * add (mat ρ g) * U * T = _
  rw [Matrix.mul_assoc,hut,Matrix.mul_one]

end OL
