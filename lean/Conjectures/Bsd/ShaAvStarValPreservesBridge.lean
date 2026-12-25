import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarComparisonTrans
import Conjectures.Bsd.ShaAvStarComparisonPow
import Conjectures.Bsd.ShaAvStarValComapTpow
import Conjectures.Bsd.ShaAvStarPureVal

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular

theorem Conjectures.Bsd.ShaAvStarValPreservesBridge : ((∀ {S S' X : Type} (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (f : S → S') (m : ℕ), (L.pow m).map f = (L.map f).pow m) ∧ (∀ {S S' X Y : Type} (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (f : S → S'), (L.prod M).map f = (L.map f).prod (M.map f)) ∧ (∀ {S I X Y Z : Type} [Finite I] [Finite X] [Finite Y] [Finite Z] [Nonempty Y] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (f : I → S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I Y) (v : Y → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I Z) (u : Z → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t M v → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison M v N u → p.price.val (L.map f) t ≤ p.price.val (N.map f) u) ∧ (∀ {S I X Y : Type} [Finite I] [Finite X] [Finite Y] (m : ℕ) [Finite (Fin m → X)] [Finite (Fin m → Y)] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (f : I → S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I Y) (u : Y → ℚ), 0 < m → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N u → p.price.val ((L.pow m).map f) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow t m) ≤ p.price.val ((N.pow m).map f) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow u m)) ∧ (∀ {S I X Y : Type} [Finite I] [Finite X] [Finite Y] (m : ℕ) [Finite (Fin m → X)] [Finite (Fin m → Y)] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (f : I → S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I Y) (u : Y → ℚ), 0 < m → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N u → m • p.price.val (L.map f) t ≤ m • p.price.val (N.map f) u) ∧ (∀ {S I X X' Y Y' : Type} [Finite I] [Finite X] [Finite X'] [Finite Y] [Finite Y'] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (f : I → S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I Y) (u : Y → ℚ) (L' : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I X') (t' : X' → ℚ) (M' : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I Y') (u' : Y' → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t M u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L' t' M' u' → p.price.val ((L.prod L').map f) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul t t') ≤ p.price.val ((M.prod M').map f) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul u u')) ∧ (∀ {S I X Y Z : Type} [Finite I] [Finite X] [Finite Y] [Finite Z] [Nonempty Y] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (f : I → S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I Y) (v : Y → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I Z) (u : Z → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t M v → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison M v N u → p.price.val (N.map f) u ≤ 0 → p.price.val (L.map f) t ≤ 0) ∧ (∀ {S I X Y : Type} [Finite I] [Finite X] [Finite Y] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (f : I → S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout I Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N u → (N.map f).Pure u → p.price.val (L.map f) t ≤ 0)) := by
  have hmap_pow : ∀ {S S' X : Type} (L : Layout S X) (f : S → S') (m : ℕ),
      (L.pow m).map f = (L.map f).pow m := by
    intro S S' X L f m
    apply Layout.ext
    intro t a b
    simp only [Layout.rel_map, Layout.rel_pi]
    exact ⟨fun h i s e => h s e i, fun h s e i => h i s e⟩
  have hmap_prod : ∀ {S S' X Y : Type} (L : Layout S X) (M : Layout S Y)
      (f : S → S'), (L.prod M).map f = (L.map f).prod (M.map f) := by
    intro S S' X Y L M f
    apply Layout.ext
    intro t a b
    simp only [Layout.rel_map, Layout.rel_prod]
    exact ⟨fun h => ⟨fun s e => (h s e).1, fun s e => (h s e).2⟩,
      fun h s e => ⟨h.1 s e, h.2 s e⟩⟩
  have hchain : ∀ {S I X Y Z : Type} [Finite I] [Finite X] [Finite Y]
      [Finite Z] [Nonempty Y] (p : MPrice S) (f : I → S) (L : Layout I X)
      (t : X → ℚ) (M : Layout I Y) (v : Y → ℚ) (N : Layout I Z)
      (u : Z → ℚ), Comparison L t M v → Comparison M v N u →
      p.price.val (L.map f) t ≤ p.price.val (N.map f) u := by
    intro S I X Y Z _ _ _ _ _ p f L t M v N u h1 h2
    exact p.preserves f
      (Conjectures.Bsd.ShaAvStarComparisonTrans.2.2.2.2 L t M v N u h1 h2)
  have hpow : ∀ {S I X Y : Type} [Finite I] [Finite X] [Finite Y] (m : ℕ)
      [Finite (Fin m → X)] [Finite (Fin m → Y)] (p : MPrice S) (f : I → S)
      (L : Layout I X) (t : X → ℚ) (N : Layout I Y) (u : Y → ℚ),
      0 < m → Comparison L t N u →
      p.price.val ((L.pow m).map f) (tpow t m) ≤
        p.price.val ((N.pow m).map f) (tpow u m) := by
    intro S I X Y _ _ _ m _ _ p f L t N u hm h
    exact p.preserves f
      (Conjectures.Bsd.ShaAvStarComparisonPow.2.2 L t N u m hm h)
  have hscaled : ∀ {S I X Y : Type} [Finite I] [Finite X] [Finite Y] (m : ℕ)
      [Finite (Fin m → X)] [Finite (Fin m → Y)] (p : MPrice S) (f : I → S)
      (L : Layout I X) (t : X → ℚ) (N : Layout I Y) (u : Y → ℚ),
      0 < m → Comparison L t N u →
      m • p.price.val (L.map f) t ≤ m • p.price.val (N.map f) u := by
    intro S I X Y _ _ _ m _ _ p f L t N u hm h
    have hh := hpow m p f L t N u hm h
    rw [hmap_pow L f m, hmap_pow N f m] at hh
    simp only [Conjectures.Bsd.ShaAvStarValComapTpow.2.1] at hh
    exact hh
  have htmul : ∀ {S I X X' Y Y' : Type} [Finite I] [Finite X] [Finite X']
      [Finite Y] [Finite Y'] (p : MPrice S) (f : I → S) (L : Layout I X)
      (t : X → ℚ) (M : Layout I Y) (u : Y → ℚ) (L' : Layout I X')
      (t' : X' → ℚ) (M' : Layout I Y') (u' : Y' → ℚ),
      Comparison L t M u → Comparison L' t' M' u' →
      p.price.val ((L.prod L').map f) (tmul t t') ≤
        p.price.val ((M.prod M').map f) (tmul u u') := by
    intro S I X X' Y Y' _ _ _ _ _ p f L t M u L' t' M' u' h1 h2
    rw [hmap_prod L L' f, hmap_prod M M' f, p.price.val_tmul,
      p.price.val_tmul]
    exact add_le_add (p.preserves f h1) (p.preserves f h2)
  have hle0 : ∀ {S I X Y Z : Type} [Finite I] [Finite X] [Finite Y]
      [Finite Z] [Nonempty Y] (p : MPrice S) (f : I → S) (L : Layout I X)
      (t : X → ℚ) (M : Layout I Y) (v : Y → ℚ) (N : Layout I Z)
      (u : Z → ℚ), Comparison L t M v → Comparison M v N u →
      p.price.val (N.map f) u ≤ 0 → p.price.val (L.map f) t ≤ 0 := by
    intro S I X Y Z _ _ _ _ _ p f L t M v N u h1 h2 h0
    exact le_trans (hchain p f L t M v N u h1 h2) h0
  have hpure : ∀ {S I X Y : Type} [Finite I] [Finite X] [Finite Y]
      (p : MPrice S) (f : I → S) (L : Layout I X) (t : X → ℚ)
      (N : Layout I Y) (u : Y → ℚ), Comparison L t N u →
      (N.map f).Pure u → p.price.val (L.map f) t ≤ 0 := by
    intro S I X Y _ _ _ p f L t N u h hp
    exact le_trans (p.preserves f h)
      (Conjectures.Bsd.ShaAvStarPureVal.2.1 p.price (N.map f) u hp)
  exact ⟨hmap_pow, hmap_prod, hchain, hpow, hscaled, htmul, hle0, hpure⟩
