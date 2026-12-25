import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarPureWireVal
import Conjectures.Bsd.ShaAvStarMpriceApi

open Conjectures.Bsd Conjectures.Bsd.ShaAvInitialBaseV1
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.RankCircuits.Modular

private lemma trivialNorm {K : Type} [Field K] (x : K) : trivAV K x ≤ 1 := by
  classical
  by_cases h : x = 0
  · simp [h]
  · simp [trivAV, AbsoluteValue.trivial_apply h]

/-- Compose two equality wires by requiring matching labels at the middle
site. This contraction works on every finite alphabet, including repeated sites. -/
private lemma splice {S X : Type} [Fintype X] {W : Finset S → ℝ}
    (p : Price W (trivAV ℚ)) (a b c : S) :
    p.val (Layout.wire a c X) (wire X ℚ) ≤
    p.val (Layout.wire a b X) (wire X ℚ) + p.val (Layout.wire b c X) (wire X ℚ) := by
  classical
  let U := Layout.wire a b X
  let V := Layout.wire b c X
  let R := (U.prod V).prod (Layout.wire a c X)
  let A := fun z : ((X × X) × X × X) × X × X =>
    if z.1.1.1 = z.2.1 then (1:ℚ) else 0
  let B := fun z : ((X × X) × X × X) × X × X =>
    if z.1.1.2 = z.1.2.1 then (1:ℚ) else 0
  let C := fun z : ((X × X) × X × X) × X × X =>
    if z.1.2.2 = z.2.2 then (1:ℚ) else 0
  have ha : R.At a A := by
    intro x y h
    unfold A
    rw [h.1.1.1 rfl,h.2.1 rfl]
  have hb : R.At b B := by
    intro x y h
    unfold B
    rw [h.1.1.2 rfl,h.1.2.1 rfl]
  have hc : R.At c C := by
    intro x y h
    unfold C
    rw [h.1.2.2 rfl,h.2.2 rfl]
  rw [← p.val_tmul]
  apply p.mono_kernel ((ha.pure.mul hb.pure).mul hc.pure) (fun _ => trivialNorm _)
  rintro ⟨u,v⟩
  simp [Fintype.sum_prod_type,tmul,wire,A,B,C,mul_ite,eq_comm]

theorem Conjectures.Bsd.ShaAvStarDTriangle : (((∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b c : S), p.d a c ≤ p.d a b + p.d b c) ∧ (∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a : S), p.d a a = 0) ∧ (∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b : S), p.d a b = p.d b a) ∧ (∀ {S : Type} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice S) (a b : S), 0 ≤ p.d a b))) := by
  refine ⟨?_,ShaAvStarMpriceApi.1,ShaAvStarMpriceApi.2.1,ShaAvStarMpriceApi.2.2.1⟩
  intro S p a b c
  have h := splice (X := Fin 2) p.price a b c
  rw [ShaAvStarPureWireVal.2.2.1, ShaAvStarPureWireVal.2.2.1,
    ShaAvStarPureWireVal.2.2.1, ← WithBot.coe_mul, ← WithBot.coe_mul, ← WithBot.coe_mul,
    ← WithBot.coe_add, WithBot.coe_le_coe, ← add_mul] at h
  exact le_of_mul_le_mul_right h (Real.log_pos (by simp))
