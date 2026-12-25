import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.ArithThesis3
import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.ExtendedRiemannHypothesis_LFunction_Orders

/-
The BSD base already supplies qbar. The supporting files adapt the relevant
parts of the verified Goldbach and Ember Edison developments to share it.
The only zero location input here is the given critical line hypothesis.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence

-- The two interfaces have distinct records but the same local factors and Euler products.
private theorem transportStrip (h : HeckeCriticalStrip) :
    Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeCriticalStrip := by
  intro K _ _ χ
  obtain ⟨D, hD, hL⟩ := h K ⟨χ.character, χ.principal, χ.finite_order⟩
  refine ⟨D, ⟨hD.exists_uniformizer, hD.formula⟩, fun S => ?_⟩
  obtain ⟨L, hEuler, hAnalytic, hRegular⟩ := hL S
  exact ⟨L, ⟨hEuler.nf, hEuler.euler, hEuler.ne⟩, hAnalytic, hRegular⟩

-- Apply the cyclic character argument to the continuation supplied by the hypothesis.
private theorem stripFromLine (h : CriticalLine) : HeckeCriticalStrip := by
  have hL : Arith.Thesis.LTheory.{0} := Arith.Thesis.assemblyStepLTheory
  have hF := classFieldTheory
  have hA := Artin.Euler.theory
  apply heckeCriticalStrip_of_nonvanishing
  apply heckeNonvanishing_of_trivial
  intro F _ s hlo hhi hoff
  obtain ⟨g, hdiff, h1, hagree, hzeros⟩ := h F
  have hg : IsContinuation F g := ⟨hdiff, h1, hagree⟩
  have hs : s ≠ 1 := ne_of_apply_ne Complex.re hhi.ne
  rw [← hg.meromorphicZeta_eq_L, Ne, meromorphicZeta_zero_iff hs]
  exact fun hz => hoff (hzeros s hlo hhi hz)

theorem Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip : (Conjectures.Bsd.ShaAvInitialBaseV1.BlockErhHeckeStrip) := by
  exact fun h => transportStrip (stripFromLine h)
