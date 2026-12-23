import Mathlib
import Conjectures.Bsd.ClosureShaSeed01

/- Adapted from openai/math, lean/OAI/NumberTheory/ShaFiniteness/Jets/Thin.lean,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0.
   Modified for the verified seed, with explicit column witnesses and dimension bound. -/
open Module
open scoped Matrix

theorem Conjectures.Bsd.ClosureShaThinOfKernel : (∀ {K R ι κ : Type*} [Field K] [CommRing R] [Algebra K R] [Fintype κ] {V : Type*} [AddCommGroup V] [Module K V] {m : ℕ} (M : Matrix ι κ R) (s : V →ₗ[K] (κ → K)), Function.Injective s → Fintype.card κ ≤ m + Module.finrank K V → (∀ v : V, Matrix.mulVec M (algebraMap K R ∘ s v) = 0) → OAI.NumberTheory.ShaFiniteness.Jets.Thin m M) := by
  classical
  intro K R ι κ _ _ _ _ V _ _ m M s hs hm h
  let L : (κ → K) →ₗ[K] (ι → R) :=
    (M.mulVecLin.restrictScalars K).comp
      (LinearMap.compLeft (Algebra.linearMap K R) κ)
  have hk : LinearMap.range s ≤ LinearMap.ker L := by
    rintro _ ⟨v, rfl⟩
    exact h v
  have bound : finrank K (LinearMap.range L) ≤ m := by
    have hr := L.finrank_range_add_finrank_ker
    have hd := Submodule.finrank_mono hk
    rw [LinearMap.finrank_range_of_inj hs] at hd
    rw [finrank_fintype_fun_eq_card] at hr
    omega
  have colMem (j : κ) : M.col j ∈ LinearMap.range L := by
    refine ⟨Pi.single j 1, ?_⟩
    change M *ᵥ (algebraMap K R ∘ Pi.single j 1) = M.col j
    rw [show algebraMap K R ∘ Pi.single j 1 = Pi.single j 1 by
      ext; simp [Pi.single_apply]]
    simp [Matrix.mulVec_single]
  let b := finBasis K (LinearMap.range L)
  let c (j : κ) : LinearMap.range L := ⟨M.col j, colMem j⟩
  refine ⟨_, bound, Matrix.of (fun i t => (b t).val i),
    Matrix.of (fun t j => algebraMap K R (b.repr (c j) t)), ?_⟩
  ext i j
  have he := congrArg (·.val i) (b.sum_repr (c j))
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Algebra.smul_def] at he
  rw [Matrix.mul_apply]
  exact he.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
