import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part037
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part050
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part051
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part052
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part053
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

variable {u : ParamV} {D : ActDataVBc u} {S : Square D.script}
  {t : Tape S} [t.Valid] {m : Meter (F t.Cut)}
  {J : ArchKitVBc D.arena} {s : ℝ} {W : WorkshopVBc D s} {M : Type} {l : LayoutVBc u M}

variable {Y Y₀ X z : F t.Cut}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma dist_args_leV (hz : (blocksVBc t W).Fits z) (hX : (blocksVBc t W).Fits X) :
    dist ((blocksVBc t W).add z (fullVBc u)) ((blocksVBc t W).add X (halfVBc u))
      ≤ dist z X + r0Bc := by
  rw [hz.add_eq_cadd, hX.add_eq_cadd]
  refine (dist_cadd_le ..).trans (add_le_add le_rfl (t.Ic (by norm_num [r0Bc,C0Bc]) ?_))
  generalize W.coarseProbe = b
  (refine (askSt (adB1 (adB1 start D.S) b) _).use ?_; rintro ⟨⟨_,S⟩,b⟩)
  intro x
  simp only [halfVBc, fullVBc, Pi.smul_apply, smul_eq_mul, abs_le]
  constructor <;> linarith [show -r0Bc < tilt _ (b x) from tilt_large (b x), tilt_nonpos (b x)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma start_objV (a : StartVBc t m W Y Y₀) (b : ComparatorVBc t J W l Y X) :
    yB t (fundVBc u s) X Y₀ ≤ 5 * mistVBc u ^ 2 := by
  have hd : dist Y₀ X ≤ mistVBc u + mistVBc u :=
    (dist_triangle_right ..).trans (add_le_add a.close b.close)
  unfold yB
  have hs : spread t.ht Y₀ / fundVBc u s ≤ mistVBc u ^ 2 := by
    rw [div_le_iff₀ (fund_posVBc u W.pos), mul_comm]
    exact a.spread_le
  exact (add_le_add (pow_le_pow_left₀ dist_nonneg hd 2) hs).trans_eq (by ring)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma movement_sqV (ch : StepChargeVBc t J W l) (hm : t.Calibrated m)
    (b : ComparatorVBc t J W l Y X)
    (c : Clean t m W.port l.mark.bits z)
    (hmin : ∀ y, Candidate t m W.port y →
      yB t (fundVBc u s) X z ≤ yB t (fundVBc u s) X y + tolVBc u)
    (i : Fin u.capBc) (β : M → ℤ) (axis : Fin u.dim) (hβ : ∀ x, |β x| ≤ u.r) :
    movementVBc t J W l i β axis z (fullVBc u) ^ 2 ≤
      4 * (tolVBc u * (dist z X + r0Bc + tolVBc u/2) + 2 * tolVBc u) := by
  have hz := c.fitsVBc
  have hX := b.symm.fitsVBc (W := W)
  have e := Blocks.step_energy (blocksVBc t W) (fullVBc u) (TVBc t J W l i β axis) (isometry_TVBc t J W l i β axis)
    hz hX (1/2) (b.motion i β axis hβ)
  let y := stepVBc t J W l i β axis z
  let R := (blocksVBc t W).flag (fullVBc u)
  have he : dist y X ^ 2 + 2 * (1 - 1/2) * (Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair y R - Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair z R) +
      movementVBc t J W l i β axis z (fullVBc u) ^ 2 / 4 ≤
      dist z X ^ 2 + tolVBc u * (dist z X + r0Bc + tolVBc u/2) :=
    e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (dist_args_leV hz hX) le_rfl) (by have hp := u.P_posBc; unfold tolVBc; positivity)))
  have hc : spread t.ht y / fundVBc u s ≤
      spread t.ht z / fundVBc u s + (Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair y R - Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair z R + tolVBc u) := by
    refine (div_le_div_of_nonneg_right
      (ch i β axis z ⟨c.simple, c.toCandidate.small hm⟩ c.cap hz)
      (fund_posVBc u W.pos).le).trans ?_
    rw [add_div, mul_div_cancel_left₀ _ (fund_posVBc u W.pos).ne']
  specialize hmin y (c.toCandidate.after_stepVBc J l i β axis)
  unfold yB at hmin
  linarith only [he, hc, hmin]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma movement_transferV {N : ℕ} [NeZero N]
    (c : Clean t m W.port l.mark.bits z)
    (i : Fin u.capBc) (β : M → ℤ) (axis : Fin u.dim) :
    let H := cadd z (W.offset t N)
    dist (TVBc t J W l i β axis H) H ≤ movementVBc t J W l i β axis z (fullVBc u) +
      2 * (r0Bc / N + r0Bc / rowsVBc u) := by
  intro H
  let H' := (blocksVBc t W).add z (fullVBc u)
  refine (dist_triangle4 _ (TVBc t J W l i β axis H') H' H).trans ?_
  rw [(isometry_TVBc t J W l i β axis).dist_eq, dist_comm H' H]
  have hd : dist H H' ≤ r0Bc / N + r0Bc / rowsVBc u := by
    unfold H H'
    rw [c.fitsVBc.add_eq_cadd]
    refine (dist_cadd_le ..).trans ?_
    rw [dist_self, zero_add]
    exact W.dist_offset ..
  rw [add_comm (dist H H'), add_assoc, ← two_mul]
  exact add_le_add le_rfl (by gcongr)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
theorem descentVBc (ch : StepChargeVBc t J W l) (hm : t.Calibrated m)
    (seed : SeedVBc t m J W l Y)
    (a : StartVBc t m W Y Y₀) (b : ComparatorVBc t J W l Y X)
    {N : ℕ} [NeZero N] (hN : u.P ^ (100 * A) ≤ N) :
    ∃ z, PreparedVBc t m J W l N Y z := by
  have hc := fund_posVBc u W.pos
  obtain ⟨ε,he,hε⟩ : ∃ ε : ℝ, ε = tolVBc u ∧ 0 < ε := by
    unfold tolVBc
    have hp := u.P_posBc
    generalize u.P = p at hp ⊢
    exact ⟨_,rfl,by positivity⟩
  obtain ⟨z,c,hmin⟩ := a.candidate.qYP (ε:=ε) hm
    ((pool_smallVBc _ _ _ D.large W.pos).prod (u.k_sizedBc D.large W.pos).small)
    D.room b.symm l.disj hc hε
  rw [he] at hmin
  have hz := (hmin _ a.candidate).trans (add_le_add (start_objV a b) le_rfl)
  have hd : dist z X ≤ fogVBc u / 2 := by
    have hh := div_nonneg (Tape.zCY (c.toCandidate.small hm)) hc.le
    have := (le_add_of_nonneg_right hh).trans hz
    apply le_of_sq_le_sq (this.trans (descent_radVBc u))
    have := u.L_posBc
    unfold fogVBc
    positivity
  refine ⟨z, seed,c.avoids,c.fresh,c.simple,c.cap,?_,?_,?_⟩
  · exact (dist_triangle _ X _).trans ((add_le_add hd b.close).trans (by exact descent_sumVBc u))
  · change _ ≤ fundVBc u s
    have he : spread t.ht z / fundVBc u s ≤ 1 :=
      ((le_add_of_nonneg_left (sq_nonneg _)).trans hz).trans (by exact descent_smallVBc u)
    exact (div_le_one hc).mp he
  · intro i β hβ axis H
    refine (movement_transferV (N := N) c i β axis).trans ?_
    have hd' : 0 ≤ dist z X := dist_nonneg
    have hmv : movementVBc t J W l i β axis z (fullVBc u) ≤ 1 / u.P ^ (9*A) := by
      exact descent_sqVBc u (movement_sqV ch hm b c hmin i β axis hβ) hd hd'
    exact motion_boundVBc u hmv hN

end OAI.NumberTheory.RFS.Arch
end
end
