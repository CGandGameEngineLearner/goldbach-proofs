import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Level

/-
Dyadic parameters along the full sequence of mergers.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Iterate.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Iteration of the advance lemma
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

variable {c : Scale}

/-- Parameters after `i` advances -/
structure Track (i : ℕ) (l : Level c) : Prop where
  d : l.dBits = c.S + (c.S - i) * (shield 10000 * c.M - 1)
  t : l.tBits ≤ i * c.S ^ 2
  G : l.GBits = shield 140 * c.S + shield 100 * i

lemma first (c : Scale) :
    ∃ l : Level c, Track 0 l ∧ l.d = c.h ∧ l.t = 1 := by
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  have suffix : shield 10000 * c.dp = c.S + (c.S - 0) * (shield 10000 * c.M - 1) := by
    have h : 1 ≤ shield 10000 * c.M := by rw [shield_eq]; omega
    rw [c.dp_eq, ← mul_assoc, mul_comm, Nat.sub_zero, ← mul_one_add, Nat.add_sub_of_le h]
  exact ⟨{
    d := c.h
    t := 1
    G := c.s ^ shield 140
    d_low := by rw [c.h_pow, c.s_eq]; exact expLe (by omega)
    d_top := le_rfl
    t_top := by
      rw [Nat.le_div_iff_mul_le c.lanes_pos, one_mul, c.H_eq, c.T_eq]
      exact expLe (by omega)
    G_low := le_rfl
    G_top := by
      rw [shield_eq, shield_eq]
      exact Nat.pow_le_pow_right c.s_pos (by decide)
    dBits := shield 10000 * c.dp
    tBits := 0
    GBits := shield 140 * c.S + shield 100 * 0
    d_pow := by rw [c.h_pow, shield_eq, mul_comm]
    t_pow := rfl
    G_pow := by rw [c.s_eq, ← pow_mul, mul_zero, add_zero, mul_comm]
  }, ⟨suffix, Nat.zero_le _, rfl⟩, rfl, rfl⟩

lemma nextStage (layout : Layout c) {i : ℕ} {l : Level c} (h : i < c.S) (at_i : Track i l) :
    ∃ s : Stage c, s.src = l ∧ s.layout = layout ∧ Track (i + 1) s.dst := by
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := l.bands
  have lb : layout.bits ≤ c.R0 := by
    have u := layout.factor_le
    rw [layout.binary, c.r0_eq] at u
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp u
  let Q := layout.factor * radixExtra * l.G
  let side := 1 + (layout.bits + shield 20 + l.GBits)
  have side_eq : 2 * Q = 2 ^ side := by
    unfold Q side
    rw [layout.binary, radixExtra, l.G_pow, ← pow_add, ← pow_add, pow_add 2 1, pow_one]
  let cb := side * c.k
  have cells_eq : 2 ^ cb = (2 * Q) ^ c.k := by rw [side_eq, ← pow_mul]
  have side_le : side ≤ shield 512 * c.S := by
    unfold side
    rw [shield_eq, shield_eq]
    omega
  let db := c.S + (c.S - (i + 1)) * (shield 10000 * c.M - 1)
  have d_eq : l.dBits = db + (shield 10000 * c.M - 1) := by
    rw [at_i.d, show c.S - i = (c.S - (i + 1)) + 1 by omega, add_one_mul, ← add_assoc]
  let Gb := shield 140 * c.S + shield 100 * (i + 1)
  let fb := shield 400000 * c.R0
  let tb := fb + cb + l.tBits
  have t : tb ≤ (i + 1) * c.S ^ 2 := by
    rw [add_one_mul, add_comm]
    refine Nat.add_le_add ?_ at_i.t
    unfold fb cb
    rw [shield_eq] at side_le
    rw [shield_eq]
    refine (Nat.add_le_add_left (Nat.mul_le_mul_right c.k side_le) _).trans ?_
    calc
      _ ≤ c.S * c.S := by
        have a : 400000 * c.R0 ≤ c.S := by omega
        have b : 512 * c.k + 1 ≤ c.S := by omega
        refine le_trans ?_ (Nat.mul_le_mul_left c.S b)
        rw [mul_add, mul_one, add_comm]
        exact Nat.add_le_add (le_of_eq (by ring)) a
      _ = _ := (pow_two _).symm
  have td : tb + c.dH ≤ c.dT := by
    have hu : i + 1 + 10 ≤ c.S ^ 2 := by
      have hs : 12 ≤ c.S := by omega
      nlinarith only [h, hs]
    rw [c.dT_eq, c.dH_eq, c.dJ_eq, show (4 : ℕ) = 2 + 2 by decide, pow_add]
    exact (Nat.add_le_add_right t _).trans (by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ hu)
  let dst : Level c := {
    d := 2 ^ db
    G := 2 ^ Gb
    t := 2 ^ tb
    d_low := by rw [c.s_eq]; exact expLe (Nat.le_add_right ..)
    d_top := by
      refine le_trans ?_ l.d_top
      rw [l.d_pow, d_eq]
      exact expLe (Nat.le_add_right ..)
    G_low := by
      unfold Gb
      rw [c.s_eq, ← pow_mul, mul_comm c.S (shield 140)]
      exact expLe (Nat.le_add_right ..)
    G_top := by
      unfold Gb
      rw [c.s_eq, ← pow_mul, shield_eq, shield_eq, shield_eq]
      exact expLe (by omega)
    t_top := by
      rw [Nat.le_div_iff_mul_le c.lanes_pos, c.H_eq, c.T_eq, ← pow_add]
      exact expLe td
    dBits := db
    tBits := tb
    GBits := Gb
    d_pow := rfl
    t_pow := rfl
    G_pow := rfl
  }
  exact ⟨{
    src := l
    dst
    layout
    Q
    Q_eq := rfl
    cells := 2 ^ cb
    cells_eq
    cellsBits := cb
    cells_pow := rfl
    stride := by
      change l.d = radixD c.M * 2 ^ db
      rw [l.d_pow, d_eq, radixD, add_comm db, pow_add]
    merger := by
      change 2 ^ tb = fanout c * 2 ^ cb * l.t
      unfold tb fb
      rw [shield_eq, fanout_pow, l.t_pow, ← pow_add, ← pow_add, mul_comm 400000]
    growth := by
      change 2 ^ Gb = 2 ^ shield 100 * l.G
      unfold Gb
      rw [l.G_pow, at_i.G, ← pow_add, mul_add, mul_one]
      congr 1
      omega
  }, rfl, rfl, ⟨rfl, t, rfl⟩⟩

lemma last {l : Level c} (h : Track c.S l) : l.d = c.s := by
  rw [l.d_pow, h.d, Nat.sub_self, zero_mul, add_zero, c.s_eq]

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
