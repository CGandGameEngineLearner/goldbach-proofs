import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarApproxAlgebra
import Conjectures.Bsd.ShaAvStarComparisonTmul

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular

theorem Conjectures.Bsd.ShaAvStarComparisonNegComap : ((∀ {S X Y : Type} [Finite S] [Nonempty S] [Finite X] [Finite Y] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L (-t) N u) ∧ (∀ {S X Y : Type} [Finite S] [Nonempty S] [Finite X] [Finite Y] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N (-u)) ∧ (∀ {S X Y X' Y' : Type} [Finite X] [Finite Y] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ) (e : X' ≃ X) (e' : Y' ≃ Y), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison (L.comap e) (t ∘ e) (N.comap e') (u ∘ e')) ∧ (∀ {X : Type} (t : X → ℚ) (n : ℕ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow (-t) n = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow t n ∨ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow (-t) n = -(Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow t n))) := by
  have happ_neg_left : ∀ {S X Y : Type} [Finite S] [Nonempty S] [Finite Y]
      (b k r : ℕ) (L : Layout S X) (t : X → ℚ) (N : Layout S Y)
      (u : Y → ℚ), Approx b k r L t N u → Approx b k r L (-t) N u :=
    Conjectures.Bsd.ShaAvStarApproxAlgebra.2.2.1
  have happ_neg_right : ∀ {S X Y : Type} [Finite S] [Nonempty S] [Finite Y]
      (b k r : ℕ) (L : Layout S X) (t : X → ℚ) (N : Layout S Y)
      (u : Y → ℚ), Approx b k r L t N u → Approx b k r L t N (-u) :=
    Conjectures.Bsd.ShaAvStarApproxAlgebra.2.2.2.1
  have happ_comap : ∀ {S X Y X' Y' : Type} (b k r : ℕ) (L : Layout S X)
      (t : X → ℚ) (N : Layout S Y) (u : Y → ℚ) (e : X' ≃ X)
      (e' : Y' ≃ Y), Approx b k r L t N u →
      Approx b k r (L.comap e) (t ∘ e) (N.comap e') (u ∘ e') :=
    Conjectures.Bsd.ShaAvStarComparisonTmul.1
  have htpow_neg : ∀ {X : Type} (t : X → ℚ) (n : ℕ),
      tpow (-t) n = tpow t n ∨ tpow (-t) n = -(tpow t n) := by
    intro X t n
    induction n with
    | zero =>
      left
      funext w
      simp [tpow_apply]
    | succ n ih =>
      rcases ih with h | h
      · right
        funext w
        have htail : (∏ i : Fin n, -t (w i.succ)) =
            ∏ i : Fin n, t (w i.succ) := by
          have hc := congrFun h (fun i => w i.succ)
          simpa [tpow_apply, Pi.neg_apply] using hc
        simp only [Pi.neg_apply, tpow_apply, Fin.prod_univ_succ]
        rw [htail]
        ring
      · left
        funext w
        have htail : (∏ i : Fin n, -t (w i.succ)) =
            -(∏ i : Fin n, t (w i.succ)) := by
          have hc := congrFun h (fun i => w i.succ)
          simpa [tpow_apply, Pi.neg_apply] using hc
        simp only [Pi.neg_apply, tpow_apply, Fin.prod_univ_succ]
        rw [htail]
        ring
  have hcomp_neg_left : ∀ {S X Y : Type} [Finite S] [Nonempty S]
      [Finite X] [Finite Y] (L : Layout S X) (t : X → ℚ) (N : Layout S Y)
      (u : Y → ℚ), Comparison L t N u → Comparison L (-t) N u := by
    intro S X Y _ _ _ _ L t N u h c hc
    obtain ⟨k, hk⟩ := h c hc
    refine ⟨k, ?_⟩
    filter_upwards [hk] with n hn
    haveI : Fintype Y := Fintype.ofFinite Y
    haveI : Finite (Fin n → Y) := Finite.of_fintype _
    rcases htpow_neg t n with hsign | hsign
    · rw [hsign]
      exact hn
    · rw [hsign]
      exact happ_neg_left (c * n) (k * n) (n / c) (L.pow n) (tpow t n)
        (N.pow n) (tpow u n) hn
  have hcomp_neg_right : ∀ {S X Y : Type} [Finite S] [Nonempty S]
      [Finite X] [Finite Y] (L : Layout S X) (t : X → ℚ) (N : Layout S Y)
      (u : Y → ℚ), Comparison L t N u → Comparison L t N (-u) := by
    intro S X Y _ _ _ _ L t N u h c hc
    obtain ⟨k, hk⟩ := h c hc
    refine ⟨k, ?_⟩
    filter_upwards [hk] with n hn
    haveI : Fintype Y := Fintype.ofFinite Y
    haveI : Finite (Fin n → Y) := Finite.of_fintype _
    rcases htpow_neg u n with hsign | hsign
    · rw [hsign]
      exact hn
    · rw [hsign]
      exact happ_neg_right (c * n) (k * n) (n / c) (L.pow n) (tpow t n)
        (N.pow n) (tpow u n) hn
  have hcomp_comap : ∀ {S X Y X' Y' : Type} [Finite X] [Finite Y]
      (L : Layout S X) (t : X → ℚ) (N : Layout S Y) (u : Y → ℚ)
      (e : X' ≃ X) (e' : Y' ≃ Y), Comparison L t N u →
      Comparison (L.comap e) (t ∘ e) (N.comap e') (u ∘ e') := by
    intro S X Y X' Y' _ _ L t N u e e' h c hc
    obtain ⟨k, hk⟩ := h c hc
    refine ⟨k, ?_⟩
    filter_upwards [hk] with n hn
    let eX : (Fin n → X') ≃ (Fin n → X) :=
      { toFun := fun w i => e (w i)
        invFun := fun w i => e.symm (w i)
        left_inv := fun w => funext fun i => e.left_inv (w i)
        right_inv := fun w => funext fun i => e.right_inv (w i) }
    let eY : (Fin n → Y') ≃ (Fin n → Y) :=
      { toFun := fun w i => e' (w i)
        invFun := fun w i => e'.symm (w i)
        left_inv := fun w => funext fun i => e'.left_inv (w i)
        right_inv := fun w => funext fun i => e'.right_inv (w i) }
    have hlayoutX : (L.comap e).pow n = (L.pow n).comap eX := by
      apply Layout.ext
      intro s a b
      simp only [Layout.rel_pi, Layout.rel_comap]
      dsimp only [eX]
      exact Iff.rfl
    have hlayoutY : (N.comap e').pow n = (N.pow n).comap eY := by
      apply Layout.ext
      intro s a b
      simp only [Layout.rel_pi, Layout.rel_comap]
      dsimp only [eY]
      exact Iff.rfl
    have hfunX : tpow (t ∘ e) n = tpow t n ∘ eX := by
      funext w
      simp only [Function.comp_apply, tpow_apply]
      dsimp only [eX]
      exact Finset.prod_congr rfl fun i _ => rfl
    have hfunY : tpow (u ∘ e') n = tpow u n ∘ eY := by
      funext w
      simp only [Function.comp_apply, tpow_apply]
      dsimp only [eY]
      exact Finset.prod_congr rfl fun i _ => rfl
    rw [hlayoutX, hlayoutY, hfunX, hfunY]
    exact happ_comap _ _ _ _ _ _ _ eX eY hn
  exact ⟨hcomp_neg_left, hcomp_neg_right, hcomp_comap,
    fun t n => htpow_neg t n⟩
