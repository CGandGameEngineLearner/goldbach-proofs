import VerifyRadical135
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

open SatakeTest
theorem identity_of_words (ρ τ : W →* B.G)
    (h : jointValue (J := B.J) ρ = jointValue τ)
    (w : W) (ht : τ w = 1) (hs : UnitSpan (ρ w).val.val) : ρ w = 1 := by
  apply Subtype.ext
  apply Units.ext
  change (ρ w).val.val = 1
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span ℂ {y | ∃ z : ℂ, ‖z‖ = 1 ∧ (ρ w).val.val y = z • y} :=
    hs.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,_,hz⟩ := hx
    by_cases e : x = 0
    · simp [e]
    have hn : (1 : Fin 2) ≠ 0 := by decide
    have he := congrFun h (word 0 (1 : Fin 2) z w)
    rw [evaluate _ _ _ _ ρ hn,evaluate _ _ _ _ τ hn] at he
    have a : (ρ w).val.val.HasEigenvalue z := End.hasEigenvalue_of_hasEigenvector
      (show (ρ w).val.val.HasEigenvector z x from ⟨End.mem_eigenspace_iff.mpr hz,e⟩)
    have b : (τ w).val.val.HasEigenvalue z := by
      rw [End.hasEigenvalue_iff_mem_spectrum,spectrum.mem_iff,LinearMap.isUnit_iff_isUnit_det] at a ⊢
      exact he ▸ a
    obtain ⟨y,hy,ny⟩ := b.exists_hasEigenvector
    have k := End.mem_eigenspace_iff.mp hy
    rw [ht] at k
    have ez : z = 1 := smul_left_injective ℂ ny (k.symm.trans (one_smul ℂ y).symm)
    rw [hz,ez,one_smul,one_apply_eq_self]
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,map_add,a,b]
  | smul c _ _ a => rw [map_smul,map_smul,a]

#print axioms identity_of_words
