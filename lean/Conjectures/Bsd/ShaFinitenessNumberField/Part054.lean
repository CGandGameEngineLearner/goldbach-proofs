import Conjectures.Bsd.ShaFinitenessNumberField.Part037
import Conjectures.Bsd.ShaFinitenessNumberField.Part050
import Conjectures.Bsd.ShaFinitenessNumberField.Part051
import Conjectures.Bsd.ShaFinitenessNumberField.Part052
import Conjectures.Bsd.ShaFinitenessNumberField.Part053
-- SPDX-License-Identifier: Apache-2.0

-- Descent
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Descent.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS.Arch

open OAI.NumberTheory.RankCircuits NSA Jets Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV

variable {u : ParamV} {D : ActDataV u} {S : Square D.script}
  {t : Tape S} [t.Valid] {m : Meter (F t.Cut)}
  {J : ArchKitV D.arena} {s : ℝ} {W : WorkshopV D s} {M : Type} {l : LayoutV u M}

variable {Y Y₀ X z : F t.Cut}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma dist_args_leV (hz : (blocksV t W).Fits z) (hX : (blocksV t W).Fits X) :
    dist ((blocksV t W).add z (fullV u)) ((blocksV t W).add X (halfV u))
      ≤ dist z X + r0 := by
  rw [hz.add_eq_cadd, hX.add_eq_cadd]
  refine (dist_cadd_le ..).trans (add_le_add le_rfl (t.Ic (by norm_num [r0,C0]) ?_))
  generalize W.coarseProbe = b
  (refine (askSt (adB1 (adB1 start D.S) b) _).use ?_; rintro ⟨⟨_,S⟩,b⟩)
  intro x
  simp only [halfV, fullV, Pi.smul_apply, smul_eq_mul, abs_le]
  constructor <;> linarith [show -r0 < tilt _ (b x) from tilt_large (b x), tilt_nonpos (b x)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma start_objV (a : StartV t m W Y Y₀) (b : ComparatorV t J W l Y X) :
    yB t (fundV u s) X Y₀ ≤ 5 * mistV u ^ 2 := by
  have hd : dist Y₀ X ≤ mistV u + mistV u :=
    (dist_triangle_right ..).trans (add_le_add a.close b.close)
  unfold yB
  have hs : spread t.ht Y₀ / fundV u s ≤ mistV u ^ 2 := by
    rw [div_le_iff₀ (fund_posV u W.pos), mul_comm]
    exact a.spread_le
  exact (add_le_add (pow_le_pow_left₀ dist_nonneg hd 2) hs).trans_eq (by ring)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma movement_sqV (ch : StepChargeV t J W l) (hm : t.Calibrated m)
    (b : ComparatorV t J W l Y X)
    (c : Clean t m W.port l.mark.bits z)
    (hmin : ∀ y, Candidate t m W.port y →
      yB t (fundV u s) X z ≤ yB t (fundV u s) X y + tolV u)
    (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim) (hβ : ∀ x, |β x| ≤ u.r) :
    movementV t J W l i β axis z (fullV u) ^ 2 ≤
      4 * (tolV u * (dist z X + r0 + tolV u/2) + 2 * tolV u) := by
  have hz := c.fitsV
  have hX := b.symm.fitsV (W := W)
  have e := Blocks.step_energy (blocksV t W) (fullV u) (TV t J W l i β axis) (isometry_TV t J W l i β axis)
    hz hX (1/2) (b.motion i β axis hβ)
  let y := stepV t J W l i β axis z
  let R := (blocksV t W).flag (fullV u)
  have he : dist y X ^ 2 + 2 * (1 - 1/2) * (Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair y R - Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair z R) +
      movementV t J W l i β axis z (fullV u) ^ 2 / 4 ≤
      dist z X ^ 2 + tolV u * (dist z X + r0 + tolV u/2) :=
    e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (dist_args_leV hz hX) le_rfl) (by have hp := u.P_pos; unfold tolV; positivity)))
  have hc : spread t.ht y / fundV u s ≤
      spread t.ht z / fundV u s + (Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair y R - Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair z R + tolV u) := by
    refine (div_le_div_of_nonneg_right
      (ch i β axis z ⟨c.simple, c.toCandidate.small hm⟩ c.cap hz)
      (fund_posV u W.pos).le).trans ?_
    rw [add_div, mul_div_cancel_left₀ _ (fund_posV u W.pos).ne']
  specialize hmin y (c.toCandidate.after_stepV J l i β axis)
  unfold yB at hmin
  linarith only [he, hc, hmin]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma movement_transferV {N : ℕ} [NeZero N]
    (c : Clean t m W.port l.mark.bits z)
    (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim) :
    let H := cadd z (W.offset t N)
    dist (TV t J W l i β axis H) H ≤ movementV t J W l i β axis z (fullV u) +
      2 * (r0 / N + r0 / rowsV u) := by
  intro H
  let H' := (blocksV t W).add z (fullV u)
  refine (dist_triangle4 _ (TV t J W l i β axis H') H' H).trans ?_
  rw [(isometry_TV t J W l i β axis).dist_eq, dist_comm H' H]
  have hd : dist H H' ≤ r0 / N + r0 / rowsV u := by
    unfold H H'
    rw [c.fitsV.add_eq_cadd]
    refine (dist_cadd_le ..).trans ?_
    rw [dist_self, zero_add]
    exact W.dist_offset ..
  rw [add_comm (dist H H'), add_assoc, ← two_mul]
  exact add_le_add le_rfl (by gcongr)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
theorem descentV (ch : StepChargeV t J W l) (hm : t.Calibrated m)
    (seed : SeedV t m J W l Y)
    (a : StartV t m W Y Y₀) (b : ComparatorV t J W l Y X)
    {N : ℕ} [NeZero N] (hN : u.P ^ (100 * A) ≤ N) :
    ∃ z, PreparedV t m J W l N Y z := by
  have hc := fund_posV u W.pos
  obtain ⟨ε,he,hε⟩ : ∃ ε : ℝ, ε = tolV u ∧ 0 < ε := by
    unfold tolV
    have hp := u.P_pos
    generalize u.P = p at hp ⊢
    exact ⟨_,rfl,by positivity⟩
  obtain ⟨z,c,hmin⟩ := a.candidate.qYP (ε:=ε) hm
    ((pool_smallV _ _ _ D.large W.pos).prod (u.k_sized D.large W.pos).small)
    D.room b.symm l.disj hc hε
  rw [he] at hmin
  have hz := (hmin _ a.candidate).trans (add_le_add (start_objV a b) le_rfl)
  have hd : dist z X ≤ fogV u / 2 := by
    have hh := div_nonneg (Tape.zCY (c.toCandidate.small hm)) hc.le
    have := (le_add_of_nonneg_right hh).trans hz
    apply le_of_sq_le_sq (this.trans (descent_radV u))
    have := u.L_pos
    unfold fogV
    positivity
  refine ⟨z, seed,c.avoids,c.fresh,c.simple,c.cap,?_,?_,?_⟩
  · exact (dist_triangle _ X _).trans ((add_le_add hd b.close).trans (by exact descent_sumV u))
  · change _ ≤ fundV u s
    have he : spread t.ht z / fundV u s ≤ 1 :=
      ((le_add_of_nonneg_left (sq_nonneg _)).trans hz).trans (by exact descent_smallV u)
    exact (div_le_one hc).mp he
  · intro i β hβ axis H
    refine (movement_transferV (N := N) c i β axis).trans ?_
    have hd' : 0 ≤ dist z X := dist_nonneg
    have hmv : movementV t J W l i β axis z (fullV u) ≤ 1 / u.P ^ (9*A) := by
      exact descent_sqV u (movement_sqV ch hm b c hmin i β axis hβ) hd hd'
    exact motion_boundV u hmv hN

end OAI.NumberTheory.RFS.Arch
end
end
