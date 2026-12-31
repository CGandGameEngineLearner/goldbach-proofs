import Conjectures.Liuxiv.SplittingCentralizerReciprocity
import Conjectures.Liuxiv.CommonSplittingTransport

namespace Liuxiv.EffectiveTwice

open SemidirectProduct LGroupHomomorphism FunctorialityFromReciprocity
open EffectiveSplittingAction CommonSplittingTransport

variable {Δ H : Type*} [Group Δ] [Group H] (τ : Δ →* MulAut H)
  {N : Subgroup Δ} [N.Normal] (hn : N ≤ τ.ker)

def forget : Δ ⧸ N →* Δ ⧸ τ.ker :=
  QuotientGroup.lift N (QuotientGroup.mk' τ.ker) (by rw [QuotientGroup.ker_mk']; exact hn)

theorem kernel_eq : (forget τ hn).ker = (descendAction τ hn).ker := by
  ext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
  exact QuotientGroup.eq_one_iff x

def factor : (Δ ⧸ N) ⧸ (descendAction τ hn).ker →* Δ ⧸ τ.ker :=
  QuotientGroup.lift _ (forget τ hn) (kernel_eq τ hn).ge

noncomputable def compareQuot : (Δ ⧸ N) ⧸ (descendAction τ hn).ker ≃* Δ ⧸ τ.ker :=
  MulEquiv.ofBijective (factor τ hn) (by
    constructor
    · apply (MonoidHom.ker_eq_bot_iff _).mp
      apply le_bot_iff.mp
      intro y hy
      obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective (descendAction τ hn).ker y
      apply (QuotientGroup.eq_one_iff _).mpr
      rw [← kernel_eq]
      exact hy
    · intro z
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective τ.ker z
      exact ⟨QuotientGroup.mk' _ (QuotientGroup.mk' N x), rfl⟩)

noncomputable def compareProduct :
    H ⋊[effective (descendAction τ hn)] ((Δ ⧸ N) ⧸ (descendAction τ hn).ker) ≃*
      H ⋊[effective τ] (Δ ⧸ τ.ker) :=
  SemidirectProduct.congr (MulEquiv.refl H) (compareQuot τ hn) (by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (descendAction τ hn).ker q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    rfl)

theorem compare_projection (x : H ⋊[τ] Δ) :
    compareProduct τ hn (projection (descendAction τ hn) (splittingQuotientHom τ hn x)) =
      projection τ x := rfl

variable {W G : Type*} [Group W] [Group G] (p : W →* Δ) (σ : Δ →* MulAut G)
  (d : WeilCocycleData (σ.comp p) (τ.comp p))

theorem compare_transfer (ρ : Over ((jointMap σ τ).comp p) (leftAction σ τ)) (w : W) :
    compareProduct τ (show jointKernel σ τ ≤ τ.ker from inf_le_right)
      (projection (rightAction σ τ)
        ((transferOver ((jointMap σ τ).comp p) (leftAction σ τ) (rightAction σ τ) d ρ).val w)) =
      (transferMinimal p σ τ d (collapseLeft p σ τ ρ)).val w := by
  rw [← minimal_via_common]
  rfl

#print axioms compare_transfer

open SplittingCentralizerReciprocity

theorem compare_inertia (ρ : Over ((jointMap σ τ).comp p) (leftAction σ τ)) :
    ((projection (rightAction σ τ)).comp
      (transferOver ((jointMap σ τ).comp p) (leftAction σ τ) (rightAction σ τ) d ρ).val).ker =
        (transferMinimal p σ τ d (collapseLeft p σ τ ρ)).val.ker := by
  ext w
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← compare_transfer τ p σ d ρ w]
  exact (map_eq_one_iff _ (compareProduct τ
    (show jointKernel σ τ ≤ τ.ker from inf_le_right)).injective).symm

theorem compare_cuspidality_input (ρ : Over ((jointMap σ τ).comp p) (leftAction σ τ)) :
    FiniteModCenter (effective (rightAction σ τ)) ((projection (rightAction σ τ)).comp
      (transferOver ((jointMap σ τ).comp p) (leftAction σ τ) (rightAction σ τ) d ρ).val) ↔
    FiniteModCenter (effective τ) (transferMinimal p σ τ d (collapseLeft p σ τ ρ)).val := by
  let hnG : jointKernel σ τ ≤ σ.ker := inf_le_left
  let hnH : jointKernel σ τ ≤ τ.ker := inf_le_right
  let η := (overEquiv p σ hnG).symm ρ
  have eq : transferOver ((jointMap σ τ).comp p) (leftAction σ τ) (rightAction σ τ) d ρ =
      overEquiv p τ hnH (transferOver p σ τ d η) := by
    rw [transfer_common]
    exact congrArg (transferOver ((jointMap σ τ).comp p) (leftAction σ τ)
      (rightAction σ τ) d) ((overEquiv p σ hnG).apply_symm_apply ρ).symm
  rw [eq]
  let r := (transferOver p σ τ d η).val
  have hh : (transferMinimal p σ τ d (collapseLeft p σ τ ρ)).val =
      (projection τ).comp r := rfl
  rw [hh]
  exact (finiteModCenter_project_iff (rightAction σ τ) (le_refl _)
    ((splittingQuotientHom τ hnH).comp r)).trans
      ((finiteModCenter_project_iff τ hnH r).trans
        (finiteModCenter_project_iff τ (le_refl _) r).symm)

#print axioms compare_inertia
#print axioms compare_cuspidality_input
end Liuxiv.EffectiveTwice
