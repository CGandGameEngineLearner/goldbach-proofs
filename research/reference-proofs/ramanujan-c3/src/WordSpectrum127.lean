import DetWord127
namespace ResearchSupport.Defs.Ramanujan.C3.SatakeTest
open Module MvPolynomial
noncomputable section
variable {m n : ℕ} (i j : Fin n) (z : ℂ)
variable {Γ : Type} [Group Γ] {G J : Subgroup (A m)ˣ}

theorem evaluate (w : Γ) (ρ : Γ →* G) (hne : j ≠ i) :
    jointValue ρ (word (J := J) i j z w) =
      LinearMap.det (algebraMap ℂ (A m) z - (ρ w).val.val) := by
  unfold jointValue
  dsimp only [word]
  rw [det_eval]
  simp [hne,Algebra.algebraMap_eq_smul_one]

theorem same_roots (w : Γ) (ρ τ : Γ →* G) (hn : 2 ≤ n)
    (eq : ∀ b : ExcursionWord Γ G J, b.arity = n → jointValue ρ b = jointValue τ b)
    (ht : UnitRoots (τ w).val.val) : UnitRoots (ρ w).val.val := by
  intro x hx a ha
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  have hv : v ≠ u := by simp [u,v]
  have e := eq (word u v a w) rfl
  rw [evaluate u v a w ρ hv,evaluate u v a w τ hv] at e
  have he : (ρ w).val.val.HasEigenvalue a := End.hasEigenvalue_of_hasEigenvector
    (show (ρ w).val.val.HasEigenvector a x from ⟨End.mem_eigenspace_iff.mpr ha,hx⟩)
  have hh : (τ w).val.val.HasEigenvalue a := by
    rw [End.hasEigenvalue_iff_mem_spectrum,spectrum.mem_iff,LinearMap.isUnit_iff_isUnit_det] at he ⊢
    exact e ▸ he
  obtain ⟨y,hy,ny⟩ := hh.exists_hasEigenvector
  exact ht y ny _ (End.mem_eigenspace_iff.mp hy)

#print axioms same_roots
