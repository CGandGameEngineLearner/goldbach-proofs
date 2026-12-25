import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarDTriangle

open Conjectures.Bsd Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular

theorem Conjectures.Bsd.ShaAvStarDReverse : (((∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b c : S), |p.d a c - p.d b c| ≤ p.d a b) ∧ (∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b : S), p.d a b = 0 → ∀ c : S, p.d a c = p.d b c) ∧ (∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b : S), p.d a b = 0 → p.d b a = 0 ∧ ∀ c : S, p.d c a = p.d c b) ∧ (∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b c d : S), |p.d a b - p.d c d| ≤ p.d a c + p.d b d))) := by
  have tri := @ShaAvStarDTriangle.1
  have sym := @ShaAvStarDTriangle.2.2.1
  have rev : ∀ {S : Type} (p : MPrice S) (a b c : S), |p.d a c - p.d b c| ≤ p.d a b := by
    intro S p a b c
    rw [abs_le]
    constructor <;> linarith only [tri p a b c, tri p b a c, sym p a b]
  have eq : ∀ {S : Type} (p : MPrice S) (a b : S), p.d a b = 0 → ∀ c, p.d a c = p.d b c := by
    intro S p a b h c
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (h ▸ rev p a b c))
  refine ⟨rev,eq,?_,?_⟩
  · intro S p a b h
    exact ⟨(sym p b a).trans h,fun c => by rw [sym p c a, sym p c b, eq p a b h]⟩
  · intro S p a b c d
    have i := abs_le.mp (rev p a c b)
    have j := abs_le.mp (rev p b d c)
    rw [abs_le]
    constructor <;> linarith only [i.1,i.2,j.1,j.2,sym p b c,sym p c d]
