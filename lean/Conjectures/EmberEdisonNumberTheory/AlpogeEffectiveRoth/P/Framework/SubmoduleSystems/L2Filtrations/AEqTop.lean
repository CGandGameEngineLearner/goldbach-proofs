module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework

namespace RealValuedLattice
variable {L : Type*} [Lattice L] [RealValuedLattice L]

theorem strictMonotoneLe_2 {a b : L} (h : a ≤ b) : val a ≤ val b := RealValuedLattice.strict.monotone h

theorem addIdentity_27 (a b : L) : rankDistance a b = val a + val b - 2 * val (a ⊓ b) := by
  have := RealValuedLattice.val_sup_add_val_inf a b
  rw [rankDistance]; linarith

theorem valueNonneg_157 (a b : L) : 0 ≤ rankDistance a b :=
  sub_nonneg.2 (strictMonotoneLe_2 (inf_le_left.trans le_sup_left))

theorem subBound_33 (a b : L) : |val a - val b| ≤ rankDistance a b := by
  have h₁ := strictMonotoneLe_2 (inf_le_left : a ⊓ b ≤ a)
  have h₂ := strictMonotoneLe_2 (inf_le_right : a ⊓ b ≤ b)
  rw [addIdentity_27, abs_le]
  constructor <;> linarith

theorem addBound_330 (a b c : L) : rankDistance (a ⊔ c) (b ⊔ c) + rankDistance (a ⊓ c) (b ⊓ c) ≤ rankDistance a b := by
  have h₁ : val ((a ⊓ b) ⊔ c) ≤ val ((a ⊔ c) ⊓ (b ⊔ c)) :=
    strictMonotoneLe_2 (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c))
  have h₂ : val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
    strictMonotoneLe_2 (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
  have h₃ := RealValuedLattice.val_sup_add_val_inf (a ⊔ b) c
  have h₄ := RealValuedLattice.val_sup_add_val_inf (a ⊓ b) c
  rw [rankDistance, rankDistance, rankDistance, ← sup_sup_distrib_right, ← inf_inf_distrib_right]
  linarith

theorem addBound_35 (a b a' b' : L) :
    rankDistance (a ⊔ a') (b ⊔ b') + rankDistance (a ⊓ a') (b ⊓ b') ≤ rankDistance a b + rankDistance a' b' := by
  have h₁ := addBound_330 a b a'
  have h₂ := addBound_330 a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h₂
  have h₃ := relBound_4 (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have h₄ := relBound_4 (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem subBound_30 (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ rankDistance a b := by
  have h₁ := addBound_330 a b u
  have h₂ := valueNonneg_157 (a ⊔ u) (b ⊔ u)
  have h₃ := subBound_33 (a ⊓ u) (b ⊓ u)
  rw [inf_comm u a, inf_comm u b]
  linarith

theorem addBound_41 (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h₁ := RealValuedLattice.val_sup_add_val_inf (u ⊓ a) (u ⊓ b)
  have h₂ : val ((u ⊓ a) ⊔ (u ⊓ b)) ≤ val (u ⊓ (a ⊔ b)) := strictMonotoneLe_2 le_inf_sup
  rw [← inf_inf_distrib_left] at h₁
  linarith

theorem subLeAdd (u : L) {a b : L} (h : a ≤ b) : val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h₁ := subBound_30 u a b
  rw [subIdentity_3 h, abs_sub_comm] at h₁
  exact (le_abs_self _).trans h₁

end RealValuedLattice

namespace CompleteRankLattice
variable {L : Type*} [CompleteRankLattice L]

theorem aEqBot_2 {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (RealValuedLattice.aEqB_3 bot_le (h.trans_eq CompleteRankLattice.val_bot.symm)).symm

theorem aEqTop_2 {a : L} (h : totalRank L ≤ val a) : a = ⊤ := RealValuedLattice.aEqB_3 le_top h

end CompleteRankLattice
end ArithmeticProofFramework
