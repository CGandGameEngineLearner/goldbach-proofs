import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarMpricePull : (∀ {S S' : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S') (f : S → S'), ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S, (∀ a b : S, q.d a b = p.d (f a) (f b)) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), q.price.val L t = p.price.val (L.map f) t)) := by
  intro S S' p f
  classical
  refine ⟨{
    W := fun s => p.W (s.image f)
    price := {
      val := fun L t => p.price.val (L.map f) t
      ultra := p.price.ultra
      val_eq_bot := ?_
      val_tmul := ?_
      val_smul := ?_
      mono_kernel := ?_
      width_nonneg := ?_
      width_singleton := ?_
      direct := ?_ }
    preserves := ?_ }, ?_, ?_⟩
  · intro X _ L t
    exact p.price.val_eq_bot
  · intro X Y _ _ L M T U
    show p.price.val ((L.prod M).map f) (tmul T U) =
      p.price.val (L.map f) T + p.price.val (M.map f) U
    rw [Layout.map_prod]
    exact p.price.val_tmul (L.map f) (M.map f) T U
  · intro X _ L c T
    exact p.price.val_smul (L.map f) c T
  · intro X Y _ _ L M T U g hf hi h
    refine p.price.mono_kernel ?_ hi h
    rw [← Layout.map_prod]
    exact hf.map f
  · intro s hs
    apply p.price.width_nonneg
    obtain ⟨a, ha⟩ := hs
    exact ⟨f a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
  · intro a
    show p.W (({a} : Finset S).image f) = 0
    rw [Finset.image_singleton]
    exact p.price.width_singleton (f a)
  · intro X I _ _ s L T hs hL hT
    show p.price.val (L.map f) (∑ i, T i) =
      soft (p.W (s.image f)) (fun i => p.price.val (L.map f) (T i))
    apply p.price.direct
    · obtain ⟨a, ha⟩ := hs
      exact ⟨f a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
    · rw [Layout.supp_map]
      rintro y ⟨x, hx, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hL hx, rfl⟩)
    · intro a' ha' i j x y hrel hi hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      have hrel' := (Layout.rel_map L f (f a) x y).mp hrel
      exact hT a ha i j x y (hrel' a rfl) hi hj
  · unfold Preserves
    intro I _ g X Y _ _ L t M u h
    show p.price.val ((L.map g).map f) t ≤ p.price.val ((M.map g).map f) u
    rw [← Layout.map_comp, ← Layout.map_comp]
    exact p.preserves (f ∘ g) h
  · intro a b
    simp only [MPrice.d, Price.d]
    congr 1
    ext y
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr rfl, rfl⟩
  · intro X _ L t
    rfl
