import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarComparisonTrans
import Conjectures.Bsd.ShaAvStarComparisonPow
import Conjectures.Bsd.ShaAvStarValComapTpow
import Conjectures.Bsd.ShaAvStarPureVal

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular

theorem Conjectures.Bsd.ShaAvStarValRespectsBridge : ((∀ {S X : Type} (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X), L.map id = L) ∧ (∀ {S S' S'' X : Type} (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (f : S → S') (g : S' → S''), (L.map f).map g = L.map (g ∘ f)) ∧ (∀ {S : Type} [Finite S] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Respects p.price) ∧ (∀ {S X Y Z : Type} [Finite S] [Finite X] [Finite Y] [Finite Z] [Nonempty Y] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (v : Y → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Z) (u : Z → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t M v → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison M v N u → p.price.val N u ≤ 0 → p.price.val L t ≤ 0) ∧ (∀ {S X Y : Type} [Finite S] [Finite X] [Finite Y] (m : ℕ) [Finite (Fin m → X)] [Finite (Fin m → Y)] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), 0 < m → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N u → m • p.price.val L t ≤ m • p.price.val N u) ∧ (∀ {S X X' Y Y' : Type} [Finite S] [Finite X] [Finite X'] [Finite Y] [Finite Y'] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ) (L' : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X') (t' : X' → ℚ) (M' : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y') (u' : Y' → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t M u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L' t' M' u' → p.price.val (L.prod L') (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul t t') ≤ p.price.val (M.prod M') (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul u u')) ∧ (∀ {S X : Type} [Finite S] [Finite X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.subsingle S PUnit) (fun _ => 1) → p.price.val L t ≤ 0) ∧ (∀ {S X : Type} [Finite S] [Finite X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.subsingle S PUnit) (fun _ => 1) L t → 0 ≤ p.price.val L t) ∧ (∀ {S X : Type} [Finite S] [Finite X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.subsingle S PUnit) (fun _ => 1) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.subsingle S PUnit) (fun _ => 1) L t → p.price.val L t = 0)) := by
  have hmap_id : ∀ {S X : Type} (L : Layout S X), L.map id = L := by
    intro S X L
    apply Layout.ext
    intro t a b
    simp only [Layout.rel_map]
    exact ⟨fun h => h t rfl,
      fun h s e => by rw [show s = t from e]; exact h⟩
  have hmap_comp : ∀ {S S' S'' X : Type} (L : Layout S X) (f : S → S')
      (g : S' → S''), (L.map f).map g = L.map (g ∘ f) := by
    intro S S' S'' X L f g
    apply Layout.ext
    intro u a b
    simp only [Layout.rel_map]
    exact ⟨fun h s e => h (f s) e s rfl,
      fun h t e s e' => h s (by
        simp only [Function.comp_apply]; rw [e']; exact e)⟩
  have hrespects : ∀ {S : Type} [Finite S] (p : MPrice S),
      Respects p.price := by
    intro S _ p
    unfold Respects
    intro X Y _ _ L t M u h
    have hh := p.preserves (id : S → S) h
    rwa [hmap_id L, hmap_id M] at hh
  have hchain0 : ∀ {S X Y Z : Type} [Finite S] [Finite X] [Finite Y]
      [Finite Z] [Nonempty Y] (p : MPrice S) (L : Layout S X) (t : X → ℚ)
      (M : Layout S Y) (v : Y → ℚ) (N : Layout S Z) (u : Z → ℚ),
      Comparison L t M v → Comparison M v N u →
      p.price.val N u ≤ 0 → p.price.val L t ≤ 0 := by
    intro S X Y Z _ _ _ _ _ p L t M v N u h1 h2 h0
    exact le_trans (hrespects p
      (Conjectures.Bsd.ShaAvStarComparisonTrans.2.2.2.2 L t M v N u h1 h2)) h0
  have hscaled : ∀ {S X Y : Type} [Finite S] [Finite X] [Finite Y] (m : ℕ)
      [Finite (Fin m → X)] [Finite (Fin m → Y)] (p : MPrice S)
      (L : Layout S X) (t : X → ℚ) (N : Layout S Y) (u : Y → ℚ),
      0 < m → Comparison L t N u →
      m • p.price.val L t ≤ m • p.price.val N u := by
    intro S X Y _ _ _ m _ _ p L t N u hm h
    have hh := p.preserves (id : S → S)
      (Conjectures.Bsd.ShaAvStarComparisonPow.2.2 L t N u m hm h)
    rw [hmap_id (L.pow m), hmap_id (N.pow m)] at hh
    simp only [Conjectures.Bsd.ShaAvStarValComapTpow.2.1] at hh
    exact hh
  have htmul : ∀ {S X X' Y Y' : Type} [Finite S] [Finite X] [Finite X']
      [Finite Y] [Finite Y'] (p : MPrice S) (L : Layout S X) (t : X → ℚ)
      (M : Layout S Y) (u : Y → ℚ) (L' : Layout S X') (t' : X' → ℚ)
      (M' : Layout S Y') (u' : Y' → ℚ), Comparison L t M u →
      Comparison L' t' M' u' →
      p.price.val (L.prod L') (tmul t t') ≤
        p.price.val (M.prod M') (tmul u u') := by
    intro S X X' Y Y' _ _ _ _ _ p L t M u L' t' M' u' h1 h2
    rw [p.price.val_tmul, p.price.val_tmul]
    exact add_le_add (hrespects p h1) (hrespects p h2)
  have hanchor_le : ∀ {S X : Type} [Finite S] [Finite X] (p : MPrice S)
      (L : Layout S X) (t : X → ℚ),
      Comparison L t (Layout.subsingle S PUnit) (fun _ => 1) →
      p.price.val L t ≤ 0 := by
    intro S X _ _ p L t h
    have hh := hrespects p h
    rw [Conjectures.Bsd.ShaAvStarPureVal.1 p.price] at hh
    exact hh
  have hanchor_ge : ∀ {S X : Type} [Finite S] [Finite X] (p : MPrice S)
      (L : Layout S X) (t : X → ℚ),
      Comparison (Layout.subsingle S PUnit) (fun _ => 1) L t →
      0 ≤ p.price.val L t := by
    intro S X _ _ p L t h
    have hh := hrespects p h
    rw [Conjectures.Bsd.ShaAvStarPureVal.1 p.price] at hh
    exact hh
  have hanchor_eq : ∀ {S X : Type} [Finite S] [Finite X] (p : MPrice S)
      (L : Layout S X) (t : X → ℚ),
      Comparison L t (Layout.subsingle S PUnit) (fun _ => 1) →
      Comparison (Layout.subsingle S PUnit) (fun _ => 1) L t →
      p.price.val L t = 0 := by
    intro S X _ _ p L t h1 h2
    exact le_antisymm (hanchor_le p L t h1) (hanchor_ge p L t h2)
  exact ⟨hmap_id, hmap_comp, hrespects, hchain0, hscaled, htmul,
    hanchor_le, hanchor_ge, hanchor_eq⟩
