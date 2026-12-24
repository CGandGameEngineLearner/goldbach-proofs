import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Frobenius
import Conjectures.Bsd.ClosureShaPadRelativeDifferentStage

noncomputable section
namespace Dot1Sha.IntegralInertia
open NumberField OAI.NumberTheory.RankCircuits
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} [Fact p.val.Prime]

theorem of_local_fractions (v : FinEmb K p) (σ : K ≃ₐ[ℚ] K)
    (hglobal : ∀ a : 𝓞 K, ‖v (σ (a : K)) - v (a : K)‖ < 1)
    (hfrac : ∀ x : K, ‖v x‖ ≤ 1 → ∃ a b : 𝓞 K,
      x * (b : K) = (a : K) ∧ ‖v (b : K)‖ = 1) :
    IsInertia v σ := by
  intro x hx
  obtain ⟨a,b,hab,hb⟩ := hfrac x hx
  have hbσ : ‖v (σ (b : K))‖ = 1 := by
    have h₁ := PadicComplex.isNonarchimedean p.val (v (σ (b : K)) - v (b : K)) (v (b : K))
    rw [sub_add_cancel, hb, max_eq_right (hglobal b).le] at h₁
    apply le_antisymm h₁
    by_contra! h₂
    have h₃ := PadicComplex.isNonarchimedean p.val (-(v (σ (b : K)) - v (b : K))) (v (σ (b : K)))
    have h₄ := h₃.trans_lt (max_lt (by rw [norm_neg]; exact hglobal b) h₂)
    rw [neg_sub, sub_add_cancel, hb] at h₄
    exact (lt_irrefl (1 : ℝ)) h₄
  have hσeq : v (σ x) * v (σ (b : K)) = v (σ (a : K)) := by
    simpa only [map_mul] using congrArg (fun z => v (σ z)) hab
  have heq : v x * v (b : K) = v (a : K) := by
    simpa only [map_mul] using congrArg v hab
  have hf : (v (σ x) - v x) * v (σ (b : K)) =
      (v (σ (a : K)) - v (a : K)) - v x * (v (σ (b : K)) - v (b : K)) := by
    rw [← hσeq, ← heq]; ring
  have hm : ‖v x * (v (σ (b : K)) - v (b : K))‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt (hglobal b)
  have ht := PadicComplex.isNonarchimedean p.val (v (σ (a : K)) - v (a : K)) (-(v x * (v (σ (b : K)) - v (b : K))))
  rw [← sub_eq_add_neg, ← hf, norm_mul, hbσ, mul_one, norm_neg] at ht
  exact ht.trans_lt (max_lt (hglobal a) hm)

end Dot1Sha.IntegralInertia
