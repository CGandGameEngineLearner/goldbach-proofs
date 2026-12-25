import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarMixtureRankAlgebra
import Conjectures.Bsd.ShaAvStarSmallError

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular

theorem Conjectures.Bsd.ShaAvStarApproxAlgebra : ((∀ {S X : Type} [Finite S] [Nonempty S] (k : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure k L t → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure k L (-t)) ∧ (∀ {S X : Type} [Finite S] [Nonempty S] (k r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k r L t → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k r L (-t)) ∧ (∀ {S X Y : Type} [Finite S] [Nonempty S] [Finite Y] (b k r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r L t N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r L (-t) N u) ∧ (∀ {S X Y : Type} [Finite S] [Nonempty S] [Finite Y] (b k r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r L t N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r L t N (-u)) ∧ (∀ {S X Y : Type} [Finite Y] (b k k' r r' : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t t' : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx (b + 1) k r L t N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx (b + 1) k' r' L t' N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b (max k k') (max r r' + 1) L (t + t') N u) ∧ (∀ {S X Y : Type} {b b' : ℕ}, b' ≤ b → ∀ (k r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r L t N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b' k r L t N u)) := by
  have hsmall_neg : ∀ (k : ℕ) (x : ℚ), Small k x → Small k (-x) :=
    Conjectures.Bsd.ShaAvStarSmallError.2.2.1
  have herror_neg : ∀ (b : ℕ) (e : ℚ), Error b e → Error b (-e) :=
    Conjectures.Bsd.ShaAvStarSmallError.2.2.2.2.2.2.2.1
  have herror_mono : ∀ {b b' : ℕ}, b' ≤ b → ∀ (e : ℚ),
      Error b e → Error b' e :=
    Conjectures.Bsd.ShaAvStarSmallError.2.2.2.2.2.2.2.2.1
  have herror_add : ∀ (b : ℕ) (e e' : ℚ), Error (b + 1) e →
      Error (b + 1) e' → Error b (e + e') :=
    Conjectures.Bsd.ShaAvStarSmallError.2.2.2.2.2.2.2.2.2.1
  have hmix_add : ∀ {S X : Type} (k k' r r' : ℕ) (L : Layout S X)
      (t u : X → ℚ), Mixture k r L t → Mixture k' r' L u →
      Mixture (max k k') (max r r' + 1) L (t + u) :=
    Conjectures.Bsd.ShaAvStarMixtureRankAlgebra.2.1
  have hpure_neg : ∀ {S X : Type} [Finite S] [Nonempty S] (k : ℕ)
      (L : Layout S X) (t : X → ℚ), Pure k L t → Pure k L (-t) := by
    intro S X _ _ k L t h
    classical
    obtain ⟨s0⟩ := ‹Nonempty S›
    obtain ⟨f, hat, hsmall, ht⟩ := h
    refine ⟨fun s x => if s = s0 then -f s x else f s x, ?_, ?_, ?_⟩
    · intro s x y hrel
      dsimp only
      by_cases hs : s = s0
      · rw [if_pos hs, if_pos hs, hat s x y hrel]
      · rw [if_neg hs, if_neg hs, hat s x y hrel]
    · intro s x
      dsimp only
      by_cases hs : s = s0
      · rw [if_pos hs]
        exact hsmall_neg k _ (hsmall s x)
      · rw [if_neg hs]
        exact hsmall s x
    · intro x
      haveI : Fintype S := Fintype.ofFinite S
      have hprod : (∏ s, (if s = s0 then -f s x else f s x)) =
          -∏ s, f s x := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s0),
          ← Finset.mul_prod_erase _ (fun s => f s x) (Finset.mem_univ s0),
          if_pos rfl]
        have herase : (∏ s ∈ Finset.univ.erase s0,
            (if s = s0 then -f s x else f s x)) =
            ∏ s ∈ Finset.univ.erase s0, f s x :=
          Finset.prod_congr rfl fun s hs =>
            if_neg (Finset.ne_of_mem_erase hs)
        rw [herase]
        ring
      rw [finprod_eq_prod_of_fintype, Pi.neg_apply, ht x,
        finprod_eq_prod_of_fintype, hprod]
  have hmix_neg : ∀ {S X : Type} [Finite S] [Nonempty S] (k r : ℕ)
      (L : Layout S X) (t : X → ℚ), Mixture k r L t → Mixture k r L (-t) := by
    intro S X _ _ k r L t h
    obtain ⟨I, inst, z, hcard, hz, ht⟩ := h
    refine ⟨I, inst, fun i => -z i, hcard,
      fun i => hpure_neg k L (z i) (hz i), ?_⟩
    intro x
    simp only [Pi.neg_apply]
    rw [ht x, Finset.sum_neg_distrib]
  have happ_neg_left : ∀ {S X Y : Type} [Finite S] [Nonempty S] [Finite Y]
      (b k r : ℕ) (L : Layout S X) (t : X → ℚ) (N : Layout S Y)
      (u : Y → ℚ), Approx b k r L t N u → Approx b k r L (-t) N u := by
    intro S X Y _ _ _ b k r L t N u h
    obtain ⟨f, hfmix, herr⟩ := h
    refine ⟨-f, hmix_neg k r (L.prod N) f hfmix, ?_⟩
    intro x
    have happ : applyK (-f) u x = -applyK f u x := by
      haveI : Fintype Y := Fintype.ofFinite Y
      unfold applyK
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => by
        simp only [Pi.neg_apply, neg_mul]
    rw [happ, Pi.neg_apply]
    have heq : -t x - -applyK f u x = -(t x - applyK f u x) := by ring
    rw [heq]
    exact herror_neg b _ (herr x)
  have happ_neg_right : ∀ {S X Y : Type} [Finite S] [Nonempty S] [Finite Y]
      (b k r : ℕ) (L : Layout S X) (t : X → ℚ) (N : Layout S Y)
      (u : Y → ℚ), Approx b k r L t N u → Approx b k r L t N (-u) := by
    intro S X Y _ _ _ b k r L t N u h
    obtain ⟨f, hfmix, herr⟩ := h
    refine ⟨-f, hmix_neg k r (L.prod N) f hfmix, ?_⟩
    intro x
    have happ : applyK (-f) (-u) x = applyK f u x := by
      haveI : Fintype Y := Fintype.ofFinite Y
      unfold applyK
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun y _ => by
        simp only [Pi.neg_apply, neg_mul_neg]
    rw [happ]
    exact herr x
  have happ_add : ∀ {S X Y : Type} [Finite Y] (b k k' r r' : ℕ)
      (L : Layout S X) (t t' : X → ℚ) (N : Layout S Y) (u : Y → ℚ),
      Approx (b + 1) k r L t N u → Approx (b + 1) k' r' L t' N u →
      Approx b (max k k') (max r r' + 1) L (t + t') N u := by
    intro S X Y _ b k k' r r' L t t' N u h h'
    obtain ⟨f, hfmix, herr⟩ := h
    obtain ⟨g, hgmix, herr'⟩ := h'
    refine ⟨f + g, hmix_add k k' r r' (L.prod N) f g hfmix hgmix, ?_⟩
    intro x
    have happ : applyK (f + g) u x = applyK f u x + applyK g u x := by
      haveI : Fintype Y := Fintype.ofFinite Y
      unfold applyK
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
        finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by
        simp only [Pi.add_apply, add_mul]
    rw [happ, Pi.add_apply]
    have heq : t x + t' x - (applyK f u x + applyK g u x) =
        (t x - applyK f u x) + (t' x - applyK g u x) := by ring
    rw [heq]
    exact herror_add b _ _ (herr x) (herr' x)
  have happ_mono : ∀ {S X Y : Type} {b b' : ℕ}, b' ≤ b → ∀ (k r : ℕ)
      (L : Layout S X) (t : X → ℚ) (N : Layout S Y) (u : Y → ℚ),
      Approx b k r L t N u → Approx b' k r L t N u := by
    intro S X Y b b' hb k r L t N u h
    obtain ⟨f, hfmix, herr⟩ := h
    exact ⟨f, hfmix, fun x => herror_mono hb _ (herr x)⟩
  exact ⟨hpure_neg, hmix_neg, happ_neg_left, happ_neg_right, happ_add, happ_mono⟩
