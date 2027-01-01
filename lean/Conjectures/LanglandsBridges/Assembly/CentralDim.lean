import Mathlib

namespace V1Assembly

noncomputable def matrixDim {B : Type} [Group B] {n : ℕ}
    (ι : B →* (Matrix (Fin n) (Fin n) ℂ)ˣ) (M : Subgroup B) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {x | ∃ b ∈ M, (ι b).val = x})

theorem centralDimStrict {B : Type} [Group B] {n : ℕ}
    (ι : B →* (Matrix (Fin n) (Fin n) ℂ)ˣ) (hi : Function.Injective ι)
    (M : Subgroup B) (S : Set B) (h : Subgroup.centralizer S < M) :
    matrixDim ι (Subgroup.centralizer S) < matrixDim ι M := by
  unfold matrixDim
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.span_mono ?_) ?_
  · rintro _ ⟨b,hb,rfl⟩
    exact ⟨b,h.le hb,rfl⟩
  · intro hle
    apply h.not_ge
    intro b hb
    refine Subgroup.mem_centralizer_iff.mpr ?_
    intro a ha
    apply hi
    rw [map_mul, map_mul]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    have hx := hle (Submodule.subset_span (show (ι b).val ∈ {x | ∃ c ∈ M, (ι c).val = x}
      from ⟨b,hb,rfl⟩))
    refine Submodule.span_induction (p := fun x _ => (ι a).val * x = x * (ι a).val)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨c,hc,rfl⟩
      have he := congrArg ι ((Subgroup.mem_centralizer_iff.mp hc) a ha)
      rw [map_mul, map_mul] at he
      exact congrArg Units.val he
    · simp
    · intro x y _ _ ex ey
      rw [mul_add, add_mul, ex, ey]
    · intro r x _ ex
      rw [mul_smul_comm, smul_mul_assoc, ex]

#print axioms centralDimStrict
end V1Assembly
