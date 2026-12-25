import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarParamMono

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular

namespace HeightProduct

lemma mul {a b : ℚ} {k k' : ℕ} (ha : Small k a) (hb : Small k' b) :
    Small (k+k') (a*b) := by
  obtain ⟨h,x,hx⟩ := ha
  obtain ⟨g,y,hy⟩ := hb
  refine ⟨?_, x*y, ?_⟩
  · rw [abs_mul, pow_add]
    exact mul_le_mul h g (abs_nonneg _) (by positivity)
  · rw [Int.cast_mul, ← hx, ← hy, pow_add]
    ring

lemma pureMul {S X Y : Type} [Finite S] {k k' : ℕ} {L : Layout S X} {M : Layout S Y}
    {t : X → ℚ} {u : Y → ℚ} (ht : Pure k L t) (hu : Pure k' M u) :
    Pure (k+k') (L.prod M) (tmul t u) := by
  let := Fintype.ofFinite S
  obtain ⟨f,hf,sf,ef⟩ := ht
  obtain ⟨g,hg,sg,eg⟩ := hu
  refine ⟨fun i => tmul (f i) (g i), fun i p q h => ?_,
    fun i p => mul (sf i p.1) (sg i p.2), fun p => ?_⟩
  · exact congrArg₂ (· * ·) (hf _ _ _ h.1) (hg _ _ _ h.2)
  · simp only [tmul_apply, ef, eg, finprod_eq_prod_of_fintype, Finset.prod_mul_distrib]

end HeightProduct

theorem Conjectures.Bsd.ShaAvStarMixtureRankAlgebra : (((∀ {S X : Type} (k : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure k L t → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k 0 L t) ∧ (∀ {S X : Type} (k k' r r' : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t u : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k r L t → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k' r' L u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture (max k k') (max r r' + 1) L (t + u)) ∧ (∀ {S X Y : Type} [Finite S] (k k' : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (t : X → ℚ) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure k L t → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure k' M u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure (k + k') (L.prod M) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul t u)) ∧ (∀ {S X Y : Type} [Finite S] (k k' r r' : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (t : X → ℚ) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k r L t → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k' r' M u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture (k + k') (r + r') (L.prod M) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul t u)))) := by
  refine ⟨?_, ?_, fun _ _ _ _ _ _ => HeightProduct.pureMul, ?_⟩
  · intro S X k L t ht
    exact ⟨Unit, inferInstance, fun _ => t, by simp, fun _ => ht, by simp⟩
  · rintro S X k l r s L t u ⟨I,d,f,n,hf,ef⟩ ⟨J,e,g,m,hg,eg⟩
    refine ⟨I ⊕ J, inferInstance, Sum.elim f g, ?_, ?_, ?_⟩
    · rw [Fintype.card_sum, pow_succ, mul_two]
      exact Nat.add_le_add (n.trans (Nat.pow_le_pow_right (by decide) (le_max_left r s)))
        (m.trans (Nat.pow_le_pow_right (by decide) (le_max_right r s)))
    · rintro (i|j)
      · exact Conjectures.Bsd.ShaAvStarParamMono.1 _ _ (le_max_left _ _) _ _ (hf i)
      · exact Conjectures.Bsd.ShaAvStarParamMono.1 _ _ (le_max_right _ _) _ _ (hg j)
    · intro x
      simp [Fintype.sum_sum_type, ef, eg]
  · rintro S X Y _ k l r s L M t u ⟨I,d,f,n,hf,ef⟩ ⟨J,e,g,m,hg,eg⟩
    refine ⟨I × J, inferInstance, fun p => tmul (f p.1) (g p.2), ?_,
      fun p => HeightProduct.pureMul (hf p.1) (hg p.2), ?_⟩
    · rw [Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul n m
    · intro p
      simp only [Fintype.sum_prod_type, tmul_apply, ef, eg, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
