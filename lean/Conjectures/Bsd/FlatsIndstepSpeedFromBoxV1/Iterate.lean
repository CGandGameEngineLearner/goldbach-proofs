import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.End
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Track

/- Iteration and final reserves. Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, Speed/Assemble/Iterate.lean, Apache-2.0. -/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire


variable {c : Scale}

lemma stage_margin (l : Level c) : c.r ^ 5 * c.E + c.S ≤ l.U := by
  rw [c.r_eq, c.e_pow, l.U_pow, ← pow_mul, ← pow_add]
  have h := l.bands.g_min
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  unfold Level.uLog
  exact expAdd le_rfl (show c.S ≤ 2 ^ c.S from Nat.lt_two_pow_self.le) (by omega) (by omega)

lemma count_log (c : Scale) : Nat.clog 2 (Nat.card (Fin c.S)) ≤ 2 ^ c.S := by
  rw [Nat.card_fin]
  exact (Nat.clog_le_of_le_pow (show c.S ≤ 2 ^ c.S from Nat.lt_two_pow_self.le)).trans
    Nat.lt_two_pow_self.le

lemma total_saving (c : Scale) :
    Nat.clog 2 (Nat.card (Fin c.S)) + savingBits c ≤ c.E * c.s ^ shield 400 := by
  rw [savingBits, c.e_pow, c.s_eq, shield_eq, shield_eq, ← pow_mul, ← pow_mul, ← pow_add,
    ← pow_add]
  have := c.bit_bound
  exact expAdd (count_log c) le_rfl (by omega) (by omega)

lemma total_gap (c : Scale) :
    c.speedSave + 8 * c.k * Nat.clog 2 (Nat.card (Fin c.S)) ≤ savingGap c := by
  have h : 8 * c.k * Nat.clog 2 (Nat.card (Fin c.S)) ≤ 2 ^ (3 + c.R + c.S) := by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 c.factor_k) (count_log c)
  rw [c.tax_eq, savingGap, shield_eq, c.exp_saved _ (by decide)]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  unfold eLog
  exact expAdd le_rfl h (by omega) (by omega)

/-- For `Speed`, it suffices to advance arbitrary representations.
Loop for `S` stages, with parameters along `Track` (in particular
the merging doesn't run out of ticks). Discards are combined once
at the end; `NearV3` loses just one bit per stage. -/
theorem iterate (layout : Layout c)
    (step : ∀ π (s : Stage c), s.layout = layout → Advance π s) :
    c.Speed := by
  intro π w tag
  let z := c.r ^ 5 * c.E
  have loop (i : ℕ) (hi : i ≤ c.S) :
      ∃ (l : Level c) (r : Rep l) (d : Fin i → Tape c → ℚ), Track i l ∧
      (∀ j, Saving π (savingBits c) (savingGap c) (d j)) ∧
      ∀ x, NearV3 (z + (c.S - i)) (∏ t, w (x t)) (r.eval x + ∑ j, d j x) := by
    induction i with
    | zero =>
      obtain ⟨l, track, dl, tl⟩ := first c
      obtain ⟨r, hr⟩ := start w tag l dl tl
      refine ⟨l, r, fun _ _ => 0, track, fun _ => Saving.zero, fun x => ?_⟩
      rw [hr, Finset.sum_const_zero, add_zero]
      exact NearV3.refl _
    | succ i ih =>
      obtain ⟨l, r, d, track, save, near⟩ := ih (by omega)
      obtain ⟨s, rfl, e, track'⟩ := nextStage layout hi track
      obtain ⟨r', a, sa, ha⟩ := step π s e r
      refine ⟨_, r', Fin.cons a d, track', ?_, fun x => ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact sa
        | succ t => rw [Fin.cons_succ]; exact save t
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc]
        exact (near x).trans ((ha x).add_right _) (lt_min (by omega)
          (by have h : z + c.S ≤ s.src.U := stage_margin s.src; omega))
  obtain ⟨l, r, d, track, save, near⟩ := loop _ le_rfl
  have s := Saving.sum (b := c.E * c.s ^ shield 400) (reserve := c.speedSave)
    save (total_saving c) (total_gap c)
  refine ⟨End.fast r (last track), fun x => ∑ j, d j x, fun x => ?_, s.bound, s.price⟩
  rw [End.exact_eval]
  exact (near x).mono (Nat.le_add_right _ _)

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
