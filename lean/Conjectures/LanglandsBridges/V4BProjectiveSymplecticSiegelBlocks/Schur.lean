import Mathlib

theorem SB.scalar {k Γ I : Type} [Field k] [IsAlgClosed k] [Group Γ] [Fintype I] [DecidableEq I]
    (σ : Γ →* (Matrix I I k)ˣ) (P : Matrix I I k) (hne : P ≠ 0) (hp : P*P=P)
    (hc : ∀ g, Commute P (σ g).val)
    (hir : ∀ U : Submodule k (I → k), U ≤ LinearMap.range P.mulVecLin →
      (∀ g x, x ∈ U → (σ g).val.mulVec x ∈ U) → U = ⊥ ∨ U = LinearMap.range P.mulVecLin)
    (X : Matrix I I k) (hX : ∀ g, Commute X (σ g).val) (hXP : Commute X P) :
    ∃ a : k, X * P = a • P := by
  let W := LinearMap.range P.mulVecLin
  have nonzero : W ≠ ⊥ := by
    intro h
    apply hne
    apply Matrix.mulVec_injective
    funext x
    have hx : P.mulVec x ∈ W := ⟨x,rfl⟩
    rw [h,Submodule.mem_bot] at hx
    rw [hx,Matrix.zero_mulVec]
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr nonzero
  have stab (A : Matrix I I k) (hA : Commute A P) (x : I → k) (hx : x ∈ W) :
      A.mulVec x ∈ W := by
    obtain ⟨y,rfl⟩ := hx
    refine ⟨A.mulVec y,?_⟩
    change P.mulVec (A.mulVec y) = A.mulVec (P.mulVec y)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hA.eq]
  let T : Module.End k W := X.mulVecLin.restrict (stab X hXP)
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  let U := W ⊓ Module.End.eigenspace X.mulVecLin a
  have hu : v.val ∈ U := by
    refine ⟨v.property,Module.End.mem_eigenspace_iff.mpr ?_⟩
    exact congrArg Subtype.val hv.apply_eq_smul
  have hU : U = W := by
    refine (hir U inf_le_left ?_).resolve_left ?_
    · intro g x hx
      refine ⟨stab _ (hc g).symm _ hx.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
      have h : X.mulVec x = a • x := Module.End.mem_eigenspace_iff.mp hx.2
      change X.mulVec ((σ g).val.mulVec x) = _
      rw [Matrix.mulVec_mulVec,(hX g).eq,← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul]
    · intro h
      rw [h,Submodule.mem_bot] at hu
      exact hv.2 (Subtype.ext hu)
  refine ⟨a,Matrix.mulVec_injective ?_⟩
  funext x
  have hx : P.mulVec x ∈ U := hU.symm ▸ (show P.mulVec x ∈ W from ⟨x,rfl⟩)
  rw [← Matrix.mulVec_mulVec,Matrix.smul_mulVec]
  exact Module.End.mem_eigenspace_iff.mp hx.2
