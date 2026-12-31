import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part019
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part020
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part012
-- SPDX-License-Identifier: Apache-2.0

-- Dyadic
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Params.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits NSA Growth Filter

lemma Sized.dyadic_atTopBc {n j : (fixed ℕ)} {a : ℝ} (hj : Sized n j a) {P : ℕ → Prop}
    (h : ∀ᶠ k in atTop, (∃ l : ℕ, k = 2^l) → P k) : (Pin21.pred (adB1 start j) (fun ρ => P ρ.2)) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  have hl : (std (m : ℝ) : (fixed ℝ)) ≤ j := (Much.lt_of_mod hj.large (trop_std (m:ℝ)).1 (trop_hnatCast j)).le
  have hd := hj.dyadic
  (revert hl hd; refine (askSt (adB1 start j) _).use ?_; rintro ⟨_,j⟩ hl hd)
  exact hm _ (by exact_mod_cast hl) hd

end OAI.NumberTheory.RFS
end
end

-- ArchInterface
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Interface.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits NSA Pas Jets Conjectures.Bsd.SeedC03.HeckeWeil.AR Function

open Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV

namespace Jets.WorkshopVBc

variable {u : ParamV} {D : ActDataVBc u} {s : ℝ} (W : WorkshopVBc D s)

def label (N : ℕ) [NeZero N] : Arr (D.S) (fixed (Fin N)) :=
  icomp (bucket N _) (hpGet W.probe)

variable {S : Square D.script}  (t : Tape S) [t.Register]

def offset (N : ℕ) [NeZero N] := t.offset (W.label N) (tilt N)

end Jets.WorkshopVBc

namespace Arch

variable  {u : ParamV} {D : ActDataVBc u} {S : Square D.script}
    (t : Tape S) [t.Register] (m : Meter (F t.Cut)) (J : ArchKitVBc D.arena)
    {s : ℝ} (W : WorkshopVBc D s) {M : Type} (l : LayoutVBc u M)

structure SeedVBc (Y : F t.Cut) : Prop where
  source : ∃ (z : Chamber) (f : D.script.R), z.On l.y.bits ∧ t.Auto l.y.bits f ∧
    Y = warp (t.act f) (m.eval z)
  recipe_Y (r) : t.Recipe m l.y.bits (cut Y r)
  fresh_Y (r) : t.Fresh W.port (cut Y r)
  size_Y : size Y ≤ 2
  correlation : 1 ≤ Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (clip Y (-C0Bc) C0Bc) (m.f u.rbaseBc l.y)
  absorb {α : Type} (q : M → α) (hq : Balanced (q ∘ l.mark)) (a : α → u.ΓBc) :
    let H := cadd Y (m.f u.rbaseBc (q ∘ l.mark))
    dist (m.act (l.shift (a ∘ q)) H) H ≤ fogVBc u
  testF (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) (x : u.ΓBc) :
    dist (warp (t.act (W.testF J l β x)) Y)
      (m.act (l.shift (fun i => β i • x)) Y) ≤ fogVBc u

variable (N : ℕ) [NeZero N]

structure PreparedVBc (Y Z : F t.Cut) : Prop extends SeedVBc t m J W l Y where
  recipe_Z : ∃ I : Finset ℕ, Disjoint I l.mark.bits ∧ ∀ r, t.Recipe m I (cut Z r)
  fresh_Z (r) : t.Fresh W.port (cut Z r)
  simple : Simple Z
  cap : InCap (-C0Bc) C0Bc Z
  close : dist Z (clip Y (-C0Bc) C0Bc) ≤ fogVBc u
  height : spread t.ht Z ≤ s * u.L ^ 4
  testO (i : Fin u.capBc) (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) (axis : Fin u.dim) :
    let H := cadd Z (W.offset t N)
    dist (warp (t.act (W.testO J l i β axis)) H) H ≤ 1 / u.P ^ (8 * A)

end Arch

class ArchTheoryVBc  : Prop where
  prepare {u : ParamV} {D : ActDataVBc u} {S : Square D.script}
    (t : Tape S) [t.Valid] (m : Meter (F t.Cut)) (J : ArchKitVBc D.arena)
    {s : ℝ} (W : WorkshopVBc D s) {M : Type} (l : LayoutVBc u M)
    (N : ℕ) [NeZero N] :
    t.Calibrated m → u.P ^ (100 * A) ≤ N →
      ∃ Y Z, Arch.PreparedVBc t m J W l N Y Z

end OAI.NumberTheory.RFS
end
end

-- Offset
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Offset.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits NSA Pas Op Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV

namespace Jets

variable {u : ParamV} {D : ActDataVBc u} {s : ℝ}
    {S : Square D.script} (W : WorkshopVBc D s)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma WorkshopVBc.dist_offset (t : Tape S) [t.Register] (m n : ℕ) [NeZero m] [NeZero n] :
    dist (W.offset t m) (W.offset t n) ≤ Param.r0 / m + Param.r0 / n := by
  have hm : 0 ≤ Param.r0 / m := by unfold Param.r0 Param.C0; positivity
  have hn : 0 ≤ Param.r0 / n := by unfold Param.r0 Param.C0; positivity
  apply t.Ic (add_nonneg hm hn)
  unfold WorkshopVBc.label
  generalize W.probe = p
  (refine (askSt (adB1 (adB1 (adB1 start D.S) D.n) p) _).use ?_; rintro ⟨⟨⟨_,A⟩,j⟩,p⟩)
  intro x
  simp only [Function.comp_apply]
  exact abs_le.mpr (by constructor <;>
    linarith [bucketStd_tilt_bounds m (p.get x), bucketStd_tilt_bounds n (p.get x)])

variable {W} {f : D.script.R}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma TriVBc.tilt (h : TriVBc W f) (n : ℕ) [NeZero n] {x y g} (hf : f.coeff x y g ≠ 0) :
    let b := W.label n
    (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 start D.S) b) y) x) ?_; exact (fun ρ => OAI.NumberTheory.RFS.tilt n (ρ.1.1.2 ρ.1.2) ≤ OAI.NumberTheory.RFS.tilt n (ρ.1.1.2 ρ.2))) := by
  have hp := h x y g hf
  unfold WorkshopVBc.label
  generalize W.probe = p at hp ⊢
  dsimp only
  (revert hp; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) p) x) y) _).use ?_; rintro ⟨⟨⟨⟨⟨_,j⟩,A⟩,p⟩,x⟩,y⟩ hp)
  exact tilt_strictAnti.antitone (bucketStd_mono hp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma TriVBc.offset (h : TriVBc W f) (hf : f.Rat D.n) (t : Tape S) [t.Register]
    (n : ℕ) [NeZero n] :
    warp (t.act f) (W.offset t n) = W.offset t n :=
  warp_eq (t.specAction.stable_flag hf fun _ _ _ => h.tilt n)

end Jets
end OAI.NumberTheory.RFS
end
end
