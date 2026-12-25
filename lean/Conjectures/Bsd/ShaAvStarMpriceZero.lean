import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarComparisonZeroRight

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarMpriceZero : (∀ (S : Type), ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S, (∀ a b : S, q.d a b = 0) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), t ≠ 0 → q.price.val L t = 0)) := by
  intro S
  classical
  refine ⟨{
    W := fun _ => 0
    price := {
      val := fun L t => if t = 0 then ⊥ else 0
      ultra := ?_
      val_eq_bot := ?_
      val_tmul := ?_
      val_smul := ?_
      mono_kernel := ?_
      width_nonneg := ?_
      width_singleton := ?_
      direct := ?_ }
    preserves := ?_ }, ?_, ?_⟩
  · unfold IsNonarchimedean
    intro x y
    by_cases hx : x = 0
    · subst hx
      simp
    · by_cases hy : y = 0
      · subst hy
        simp
      · have h1 : trivAV ℚ x = 1 := by simp [trivAV, hx]
        have h2 : trivAV ℚ y = 1 := by simp [trivAV, hy]
        rw [h1, h2]
        by_cases hxy : x + y = 0 <;> simp [trivAV, hxy]
  · intro X _ L t
    by_cases ht : t = 0 <;> simp [ht]
  · intro X Y _ _ L M T U
    have htmul : tmul T U = 0 ↔ T = 0 ∨ U = 0 := by
      constructor
      · intro h
        by_contra hc
        push_neg at hc
        obtain ⟨x, hx⟩ := Function.ne_iff.mp hc.1
        obtain ⟨y, hy⟩ := Function.ne_iff.mp hc.2
        simp only [Pi.zero_apply] at hx hy
        have hxy := congrFun h (x, y)
        simp only [tmul_apply, Pi.zero_apply, mul_eq_zero] at hxy
        rcases hxy with h' | h'
        · exact hx h'
        · exact hy h'
      · rintro (rfl | rfl) <;> funext ⟨x, y⟩ <;> simp [tmul]
    by_cases hT : T = 0 <;> by_cases hU : U = 0
    · rw [if_pos (htmul.mpr (Or.inl hT)), if_pos hT, if_pos hU]
      simp
    · rw [if_pos (htmul.mpr (Or.inl hT)), if_pos hT, if_neg hU]
      simp
    · rw [if_pos (htmul.mpr (Or.inr hU)), if_neg hT, if_pos hU]
      simp
    · rw [if_neg (fun h => (htmul.mp h).elim hT hU), if_neg hT, if_neg hU]
      simp
  · intro X _ L c T
    by_cases hc : c = 0
    · subst hc
      simp [logBot, trivAV]
    · have htriv : trivAV ℚ c = 1 := by simp [trivAV, hc]
      have hsmul : c • T = 0 ↔ T = 0 :=
        smul_eq_zero.trans (or_iff_right hc)
      simp [logBot, htriv, hsmul]
  · intro X Y _ _ L M T U g hf hi h
    by_cases hT : T = 0
    · have hU : U = 0 := by
        funext y
        rw [h y, hT]
        simp
      simp [hT, hU]
    · by_cases hU : U = 0 <;> simp [hT, hU]
  · intro s hs
    exact le_rfl
  · intro a
    rfl
  · intro X I _ _ s L T hs hL hT
    obtain ⟨a, ha⟩ := hs
    have hblock : ∀ i, T i ≠ 0 → (∑ j, T j) ≠ 0 := by
      intro i hi hsum
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hi
      simp only [Pi.zero_apply] at hx
      have hterm : ∀ j, j ≠ i → T j x = 0 := by
        intro j hj
        by_contra hjx
        exact hj (hT a ha j i x x (L.refl a x) hjx hx)
      have hsumx : (∑ j, T j) x = T i x := by
        rw [Finset.sum_apply]
        exact Finset.sum_eq_single i (fun j _ hj => hterm j hj)
          (fun hi' => absurd (Finset.mem_univ i) hi')
      rw [hsum] at hsumx
      simp only [Pi.zero_apply] at hsumx
      exact hx hsumx.symm
    show (if (∑ i, T i) = 0 then ⊥ else 0) =
      soft 0 (fun i => if T i = 0 then ⊥ else 0)
    unfold soft
    rw [if_pos rfl]
    by_cases hsum : (∑ i, T i) = 0
    · rw [if_pos hsum]
      have hall : ∀ i, T i = 0 := by
        intro i
        by_contra hi
        exact hblock i hi hsum
      apply le_antisymm bot_le
      apply Finset.sup_le
      intro i _
      simp [hall i]
    · rw [if_neg hsum]
      obtain ⟨i, hi⟩ : ∃ i, T i ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact hsum (Finset.sum_eq_zero fun j _ => hc j)
      apply le_antisymm
      · exact (if_neg hi).ge.trans (Finset.le_sup (f := fun j => if T j = 0 then ⊥ else 0) (Finset.mem_univ i))
      · apply Finset.sup_le
        intro j _
        by_cases hj : T j = 0 <;> simp [hj]
  · unfold Preserves
    intro I _ f X Y _ _ L t M u h
    show (if t = 0 then ⊥ else 0) ≤ (if u = 0 then ⊥ else 0)
    by_cases ht : t = 0
    · simp [ht]
    · by_cases hu : u = 0
      · subst hu
        exact absurd (Conjectures.Bsd.ShaAvStarComparisonZeroRight L t M h) ht
      · simp [ht, hu]
  · intro a b
    simp only [MPrice.d, Price.d]
  · intro X _ L t ht
    show (if t = 0 then ⊥ else 0) = 0
    rw [if_neg ht]
