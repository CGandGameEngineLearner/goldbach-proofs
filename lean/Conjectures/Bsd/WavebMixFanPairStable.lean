import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixFanPairStable :
    (∀ {L Λ ι : Type} [Lattice L] [InfSet L] [SupSet L] (lo hi u x y : L) (a : ℝ) (P : Λ → ℝ → L) (s : Set ι) (av : ι → ℝ) (Pv : ι → Λ → ℝ → L), (Conjectures.Bsd.MegaC14C15.Fan.FanPair hi a P x y ↔ ∃ s' t' : Finset Λ, ∃ d e : Λ → ℝ, Disjoint s' t' ∧ (∀ i ∈ s', 0 ≤ d i) ∧ (∀ i ∈ t', 0 ≤ e i) ∧ (∑ i ∈ s', d i) + (∑ i ∈ t', e i) = a ∧ Conjectures.Bsd.MegaC14C15.Fan.packetMeet hi P s' d = x ∧ Conjectures.Bsd.MegaC14C15.Fan.packetMeet hi P t' e = y) ∧ (Conjectures.Bsd.MegaC14C15.Fan.IsFan lo hi a P → lo ≤ hi ∧ 0 < a ∧ (∀ g t, P g t ∈ Set.Icc lo hi) ∧ (∀ g, Antitone (P g)) ∧ (∀ g, P g 0 = hi) ∧ (∀ g, P g a = lo) ∧ ∀ {x' y' : L}, Conjectures.Bsd.MegaC14C15.Fan.FanPair hi a P x' y' → Conjectures.Bsd.MegaC14C15.IsComplOn lo hi x' y') ∧ (Conjectures.Bsd.MegaC14C15.Fan.FanStable lo hi a P u → u ∈ Set.Icc lo hi ∧ ∀ {x' y' : L}, Conjectures.Bsd.MegaC14C15.Fan.FanPair hi a P x' y' → Conjectures.Bsd.MegaC14C15.SplitsAt x' y' u) ∧ (Conjectures.Bsd.MegaC14C15.Fan.IsFanFam lo hi s av Pv → lo ≤ hi ∧ (∀ {i : ι}, i ∈ s → Conjectures.Bsd.MegaC14C15.Fan.IsFan lo hi (av i) (Pv i)) ∧ ∀ {i j : ι}, i ∈ s → j ∈ s → i ≠ j → ∀ g t, Conjectures.Bsd.MegaC14C15.Fan.FanStable lo hi (av i) (Pv i) (Pv j g t)) ∧ (Conjectures.Bsd.MegaC14C15.Fan.FamStable lo hi s av Pv u → u ∈ Set.Icc lo hi ∧ ∀ {i : ι}, i ∈ s → Conjectures.Bsd.MegaC14C15.Fan.FanStable lo hi (av i) (Pv i) u)) := by
  intro L Λ ι _ _ _ lo hi u x y a P s av Pv
  refine ⟨Iff.rfl, ?_, ?_, ?_, ?_⟩
  · intro h
    refine ⟨h.le, h.pos, fun g t => h.mem g t,
      fun g => h.anti g, fun g => h.zero g, fun g => h.full g, ?_⟩
    intro x' y' hp
    exact h.compl hp
  · intro h
    refine ⟨h.mem, ?_⟩
    intro x' y' hp
    exact h.splits hp
  · intro h
    refine ⟨h.le, ?_, ?_⟩
    · intro i hi
      exact h.fan hi
    · intro i j hi hj hne g t
      exact h.stable hi hj hne g t
  · intro h
    refine ⟨h.mem, ?_⟩
    intro i hi
    exact h.stable hi
