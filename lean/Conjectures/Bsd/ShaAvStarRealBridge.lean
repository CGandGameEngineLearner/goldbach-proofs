import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarComparisonTrans
import Conjectures.Bsd.ShaAvStarComparisonPow
import Conjectures.Bsd.ShaAvStarPureVal

open Conjectures.Bsd
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Finset


private lemma same {S X : Type} (L : Layout S X) : L.map id = L := by
  apply Layout.ext
  intro s x y
  exact ⟨fun h => h s rfl,fun h i e => (show i = s from e).symm ▸ h⟩

private lemma monotonePrice {S : Type} [Finite S] (p : MPrice S) : Respects p.price := by
  intro X Y _ _ L t M u h
  simpa only [same] using p.preserves id h

private lemma project {x y : WithBot ℝ} (hx : x ≠ ⊥) (h : x ≤ y) :
    x.unbotD 0 ≤ y.unbotD 0 := by
  have hy : y ≠ ⊥ := fun e => hx (le_bot_iff.mp (h.trans_eq e))
  obtain ⟨a,rfl⟩ := WithBot.ne_bot_iff_exists.mp hx
  obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp hy
  exact WithBot.coe_le_coe.mp h

theorem Conjectures.Bsd.ShaAvStarRealBridge : (((∀ {S X Y : Type} [Finite S] [Finite X] [Finite Y] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), t ≠ 0 → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t M u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (L) t ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (M) u) ∧ (∀ {S X Y Z : Type} [Finite S] [Finite X] [Finite Y] [Finite Z] [Nonempty Y] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (v : Y → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Z) (u : Z → ℚ), t ≠ 0 → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t M v → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison M v N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (L) t ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (N) u) ∧ (∀ {S X Y Z : Type} [Finite S] [Finite X] [Finite Y] [Finite Z] [Nonempty Y] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (v : Y → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Z) (u : Z → ℚ), t ≠ 0 → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t M v → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison M v N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (N) u ≤ 0 → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (L) t ≤ 0) ∧ (∀ {S X Y : Type} [Finite S] [Finite X] [Finite Y] (m : ℕ) [Finite (Fin m → X)] [Finite (Fin m → Y)] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), t ≠ 0 → 0 < m → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (L.pow m) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow t m) ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (N.pow m) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow u m)) ∧ (∀ {S X X' Y Y' : Type} [Finite S] [Finite X] [Finite X'] [Finite Y] [Finite Y'] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ) (L' : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X') (t' : X' → ℚ) (M' : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y') (u' : Y' → ℚ), t ≠ 0 → t' ≠ 0 → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t M u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L' t' M' u' → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (L.prod L') (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul t t') ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (M.prod M') (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul u u')) ∧ (∀ {S X : Type} [Finite S] [Finite X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.subsingle S PUnit) (fun _ => 1) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (L) t ≤ 0) ∧ (∀ {S X : Type} [Finite S] [Finite X] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.subsingle S PUnit) (fun _ => 1) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.subsingle S PUnit) (fun _ => 1) L t → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (L) t = 0))) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro S X Y _ _ _ p L t M u ht h
    exact project (mt p.price.val_eq_bot.mp ht) (monotonePrice p h)
  · intro S X Y Z _ _ _ _ _ p L t M v N u ht h g
    exact project (mt p.price.val_eq_bot.mp ht) ((monotonePrice p h).trans (monotonePrice p g))
  · intro S X Y Z _ _ _ _ _ p L t M v N u ht h g le
    exact (project (mt p.price.val_eq_bot.mp ht)
      ((monotonePrice p h).trans (monotonePrice p g))).trans le
  · intro S X Y _ _ _ m _ _ p L t N u ht hm h
    apply project _ (monotonePrice p (ShaAvStarComparisonPow.2.2 L t N u m hm h))
    apply mt p.price.val_eq_bot.mp
    obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
    exact Function.ne_iff.mpr ⟨fun _ => x,prod_ne_zero_iff.mpr fun _ _ => hx⟩
  · intro S X X' Y Y' _ _ _ _ _ p L t M u L' t' M' u' ht ht' h g
    apply project
    · apply mt p.price.val_eq_bot.mp
      obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
      obtain ⟨y,hy⟩ := Function.ne_iff.mp ht'
      exact Function.ne_iff.mpr ⟨(x,y),mul_ne_zero hx hy⟩
    · rw [p.price.val_tmul,p.price.val_tmul]
      exact add_le_add (monotonePrice p h) (monotonePrice p g)
  · intro S X _ _ p L t h
    change (p.price.val L t).unbotD 0 ≤ 0
    by_cases z : p.price.val L t = ⊥
    · rw [z,WithBot.unbotD_bot]
    · exact (project z ((monotonePrice p h).trans_eq
        (ShaAvStarPureVal.1 p.price))).trans_eq (WithBot.unbotD_zero _)
  · intro S X _ _ p L t h g
    change (p.price.val L t).unbotD 0 = 0
    rw [le_antisymm (monotonePrice p h) (monotonePrice p g),ShaAvStarPureVal.1,WithBot.unbotD_zero]
