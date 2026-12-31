import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part010
-- SPDX-License-Identifier: Apache-2.0

-- Pattern
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Test, ShaAV.SF.Arch.Pattern.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits
variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
def gatesVBc (B : ArenaV u K) {M : Type} (l : LayoutVBc u M) {d : ℕ} (hd : d ∣ u.D)
    (β : M → ℤ) (q : u.GridBc d) : Gate :=
  l.shift (fun m => β m • B.iso.symm (GridV.inc hd q))

end OAI.NumberTheory.RFS.Jets
end
noncomputable section

namespace OAI.NumberTheory.RFS.Photon

open OAI.NumberTheory.RankCircuits

variable {dim d m D : ℕ}

structure OrbitVBc (h : m ∣ D) (x : TapeBits → GridV dim D) : Prop where
  loc : Local x
  move (q : GridV dim m) : ∃ g : Gate, ∀ w, x (g w) = x w + GridV.inc h q

lemma OrbitVBc.mono {h : d ∣ D} {x : TapeBits → GridV dim D} (hx : OrbitVBc h x) (g : m ∣ d) :
    OrbitVBc (g.trans h) x :=
  ⟨hx.loc, fun q => hx.move (GridV.inc g q)⟩

lemma autoGridVBc (e : Xtor dim ≃+ Xtor dim) (x : GridV dim D) : e x ∈ gridV dim D := by
  rw [mem_gridV, ← map_nsmul, GridV.val_killed, map_zero]

def projectVBc (e : Xtor dim ≃+ Xtor dim) : GridV dim D ≃+ GridV dim D where
  toFun x := ⟨e x, autoGridVBc e x⟩
  invFun x := ⟨e.symm x, autoGridVBc e.symm x⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  map_add' x y := Subtype.ext (e.map_add x y)

lemma project_valVBc (e : Xtor dim ≃+ Xtor dim) (x : GridV dim D) :
    (projectVBc e x : Xtor dim) = e x := rfl

lemma project_incVBc (e : Xtor dim ≃+ Xtor dim) (h : m ∣ D) (x : GridV dim m) :
    projectVBc e (GridV.inc h x) = GridV.inc h (projectVBc e x) := rfl

lemma OrbitVBc.projected {h : m ∣ D} {x : TapeBits → GridV dim D} (hx : OrbitVBc h x) (e : Xtor dim ≃+ Xtor dim) :
    OrbitVBc h (fun w => projectVBc e (x w)) where
  loc := by
    obtain ⟨I,hI⟩ := hx.loc
    exact ⟨I, fun _ _ hxy => congrArg (projectVBc e) (hI hxy)⟩
  move q := by
    obtain ⟨q,rfl⟩ := (projectVBc e).surjective q
    obtain ⟨g,hg⟩ := hx.move q
    exact ⟨g, fun w => by rw [hg, map_add, project_incVBc]⟩

structure PatternVBc (dim : ℕ) (hd : d ∣ D) (hm : m ∣ D) where
  start : TapeBits → GridV dim D
  b : TapeBits → ℤ
  gate : GridV dim d → Gate
  orbit (z : GridV dim D) : OrbitVBc hm (fun w => start w + b w • z)
  action (q : GridV dim d) (w : TapeBits) :
    start ((gate q)⁻¹ w) = start w + b w • GridV.inc hd q
  keep (q : GridV dim d) (w : TapeBits) :
    b ((gate q)⁻¹ w) = b w

namespace PatternVBc

variable {hd : d ∣ D} {hm : m ∣ D} (p : PatternVBc dim hd hm)

def pos (z : GridV dim D) (w : TapeBits) : GridV dim D :=
  p.start w + p.b w • z

lemma pos_zero : p.pos 0 = p.start := by funext; simp [pos]

lemma gate_pos (z : GridV dim D) (q : GridV dim d) (w : TapeBits) :
    p.pos z ((p.gate q)⁻¹ w) = p.pos (GridV.inc hd q + z) w := by
  rw [pos, pos, p.action, p.keep, smul_add, add_assoc]

lemma start_orbit : OrbitVBc hm p.start := by
  rw [← pos_zero]
  exact p.orbit 0

lemma pos_dist (e : Xtor dim ≃+ Xtor dim) (z z' : GridV dim D) (w : TapeBits) :
    dist (projectVBc e (p.pos z w) : Xtor dim) (projectVBc e (p.pos z' w) : Xtor dim) ≤
      |(p.b w : ℝ)| * dist (e z) (e z') := by
  simp only [pos, project_valVBc, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, map_add, map_zsmul,
    dist_add_left]
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
  exact norm_zsmul_le ..

end PatternVBc

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
variable (B : ArenaV u K) {M : Type} (l : LayoutVBc u M)

def centerVBc (w : TapeBits) : u.GridBc u.D := B.iso (l.y w)

def offsetPosVBc (z : M → u.GridBc u.D) (w : TapeBits) : u.GridBc u.D :=
  centerVBc B l w + z (l.mark w)

lemma offset_orbitVBc (z : M → u.GridBc u.D) :
    OrbitVBc (dvd_refl u.D) (offsetPosVBc B l z) where
  loc := by
    refine ⟨l.bits, fun x y h => ?_⟩
    have hy : l.y x = l.y y := l.y.dep (fun i hi => h i (Finset.mem_union_left _ hi))
    have hm : l.mark x = l.mark y := l.mark.dep (fun i hi => h i (Finset.mem_union_right _ hi))
    simp [offsetPosVBc, centerVBc, hy, hm]
  move q := by
    refine ⟨(l.shift (fun _ => B.iso.symm q))⁻¹, fun w => ?_⟩
    change _ = offsetPosVBc B l z w + q
    simp [offsetPosVBc, centerVBc, add_right_comm]

lemma center_orbitVBc : OrbitVBc (dvd_refl u.D) (centerVBc B l) := by
  have e : offsetPosVBc B l 0 = centerVBc B l := by funext; simp [offsetPosVBc]
  rw [← e]
  exact offset_orbitVBc ..

lemma center_shiftVBc (f : M → u.ΓBc) (w : TapeBits) :
    centerVBc B l ((l.shift f)⁻¹ w) = offsetPosVBc B l (fun m => B.iso (f m)) w := by
  rw [centerVBc, offsetPosVBc, centerVBc, l.y_inv_shift, map_add]

def layoutPatternVBc (hd : d ∣ u.D) (β : M → ℤ) :
    PatternVBc u.dim hd (dvd_refl u.D) where
  start := centerVBc B l
  b w := β (l.mark w)
  gate := Jets.gatesVBc B l hd β
  orbit z := offset_orbitVBc B l (fun m => β m • z)
  action q w := by
    simp [Jets.gatesVBc, center_shiftVBc, offsetPosVBc, -zsmul_eq_mul]
  keep q w := by simp [Jets.gatesVBc]

lemma layout_posVBc (hd : d ∣ u.D) (β : M → ℤ) (t : u.ΓBc) (w : TapeBits) :
    (layoutPatternVBc B l hd β).pos (B.iso t) w =
      centerVBc B l ((l.shift (fun m => β m • t))⁻¹ w) := by
  simp [PatternVBc.pos, layoutPatternVBc, center_shiftVBc, offsetPosVBc, -zsmul_eq_mul]

end OAI.NumberTheory.RFS.Photon
end
end

-- Test
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Test.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits NSA Pas

namespace Jets

abbrev HPadVBc (dim : ℕ) (j : (fixed ℕ)) := ProdObj (HFin (j ^ (dim+1))) (HFin j)

abbrev HCoordVBc (u : ParamV) (d : ℕ) (j : (fixed ℕ)) :=
  ProdObj (fixed (u.GridBc d)) (HPadVBc u.dim j)

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]

open Classical in
scoped instance avBc011Line177 (dim : ℕ) : DecidableEq (Xtor dim) := inferInstance

def twistVBc (u : ParamV) (d : ℕ) [NeZero d] (j : (fixed ℕ)) (g : u.GridBc d → Gate) :
    Op (HCoordVBc u d j) K Gate :=
  Op.control (by refine (imB1 (adB1 start j) _).pick ?_; exact (fun ρ => fun c => g c.1))

abbrev ArchKitVBc (B : ArenaV u K) := Conjectures.Bsd.ShaAvArenaV2.Jets.ArchKitV B

namespace ArchKitVBc

variable {B : ArenaV u K} (J : ArchKitVBc B)

def torOp (d : ℕ) (j : (fixed ℕ)) (t : u.ΓBc) :
    Op (HCoordVBc u d j) K Gate :=
  Op.ofMatrix (by refine (imB1 (adB1 start j) _).pick ?_; exact (fun ρ => J.tor d ρ.2 t))

def formalOp (d : ℕ) (j k : (fixed ℕ)) (axis : Fin u.dim) :
    Op (ProdObj (HCoordVBc u d j) (HFin k)) K Gate :=
  Op.ofMatrix (by refine (imB1 (adB1 (adB1 start j) k) _).pick ?_; exact (fun ρ => J.formal d ρ.1.2 ρ.2 axis))

def torTest (d : ℕ) [NeZero d] (j : (fixed ℕ)) (t : u.ΓBc) (g : u.GridBc d → Gate) :
    Op (HCoordVBc u d j) K Gate :=
  twistVBc u d j g⁻¹ * J.torOp d j t * twistVBc u d j g

def formalTest (d : ℕ) [NeZero d] (j k : (fixed ℕ)) (axis : Fin u.dim) (g : u.GridBc d → Gate) :
    Op (ProdObj (HCoordVBc u d j) (HFin k)) K Gate :=
  Op.inflate hpFst (twistVBc u d j g⁻¹) * J.formalOp d j k axis * Op.inflate hpFst (twistVBc u d j g)

end ArchKitVBc
end Jets

open Growth

lemma SmallPort.gridVBc (u : ParamV) {d : ℕ} [NeZero d] {n : (fixed ℕ)} (hn : (Much 2 1 (n : (fixed ℝ))))
    (h : ∃ l : ℕ, d = 2^l) : SmallPort (fixed (u.GridBc d)) n := by
  obtain ⟨l, rfl⟩ := h
  refine of_std _ hn ⟨l*(2*u.dim), ?_⟩
  rw [Nat.card_eq_fintype_card, GridV.cardBc, ← pow_mul]

lemma Sized.smallPadVBc {n j : (fixed ℕ)} {x : ℝ} (h : Sized n j x) (dim : ℕ) :
    SmallPort (Jets.HPadVBc dim j) n := by
  refine SmallPort.prod ?_ h.small
  constructor <;> rw [hcard_hFin]
  · have hdy := h.dyadic
    (revert hdy; refine (askSt (adB1 start j) _).use ?_; rintro ⟨_,j⟩ hdy)
    obtain ⟨k, hk⟩ := hdy
    exact ⟨k * (dim+1), by rw [hk, pow_mul]⟩
  · refine ⟨2 * (dim+1), ?_⟩
    have hle := h.le_sq
    (revert hle; refine (askSt (adB1 (adB1 start j) n) _).use ?_; rintro ⟨⟨_,j⟩,n⟩ hle)
    rw [pow_mul]
    gcongr

instance avBc011Line230 {j : (fixed ℕ)} (d : ℕ) [h : Nonempty (HFin j)] :
    Nonempty (HFin (j ^ d)) := by
  suffices hpow : Nonempty (HFin j) → Nonempty (HFin (j ^ d)) from hpow h
  refine (askSt (adB1 start j) _).use ?_
  rintro ⟨_,j⟩ h
  have hj := Fin.pos_iff_nonempty.mpr h
  exact Fin.pos_iff_nonempty.mp (pow_pos hj d)

end OAI.NumberTheory.RFS
namespace Conjectures.Bsd.ShaAvCoarseV1.SAV
lemma ParamV.lvl_dyadicBc (u : ParamV) (i : u.IndexBc) : ∃ l : ℕ, u.lvlBc i = 2^l := by
  cases i
  · exact ⟨_, u.dF_dyadicBc⟩
  · exact ⟨_, u.D_dyadicBc⟩

end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end

-- Pool
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Pool.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2.Jets (CoordV)
noncomputable section

namespace OAI.NumberTheory.RFS.Jets

open OAI.NumberTheory.RankCircuits NSA Pas EC Growth

section
variable (u : ParamV)

def jStdVBc (n : ℕ) (s : ℝ) (i : u.IndexBc) := upDy (n * u.jScaleBc s i)

def kStdVBc (n : ℕ) (s : ℝ) := upDy (n * (s * u.L ^ 2))

abbrev RelayVBc (n : ℕ) (s : ℝ) (i : u.IndexBc) :=
  CoordV u (u.lvlBc i) (jStdVBc u n s i)

abbrev PoolStdVBc (n : ℕ) (s : ℝ) := ∀ i : u.IndexBc, RelayVBc u n s i

variable (n : (fixed ℕ)) (s : ℝ)

abbrev StationVBc (i : u.IndexBc) := HCoordVBc u (u.lvlBc i) (u.jBc n s i)

abbrev ProbeVBc := HFin (u.kBc n s)

def PoolVBc : Obj := (obj (adB1 start n) (fun ρ => PoolStdVBc u ρ.2 s))

open Classical in
instance avBc011Line288 : HIdx (PoolVBc u n s) := ⟨(by refine (imB1 (adB1 start n) _).pick ?_; exact (fun ρ => inferInstance)), (by refine (imB1 (adB1 start n) _).pick ?_; exact (fun ρ => inferInstance))⟩

def PoolVBc.port (i : u.IndexBc) : HP (PoolVBc u n s) (StationVBc u n s i) :=
  (by refine (imB1 (adB1 start n) _).pick ?_; exact (fun ρ => Port.coord (RelayVBc u ρ.2 s) i))

lemma PoolVBc.port_orth {i j : u.IndexBc} (h : i ≠ j) :
    hpOrth (PoolVBc.port u n s i) (PoolVBc.port u n s j) := by
  (refine (askSt (adB1 start n) _).use ?_; rintro ⟨_,n⟩)
  exact Port.coord_orth _ h

lemma station_smallVBc (hn : (Much 2 1 (n : (fixed ℝ)))) (hs : 0 < s) (i : u.IndexBc) :
    SmallPort (StationVBc u n s i) n := by
  exact SmallPort.prod (SmallPort.gridVBc u hn (u.lvl_dyadicBc i)) ((u.j_sizedBc hn hs i).smallPadVBc _)

private def subCountV (s' : Finset u.IndexBc) : (fixed ℕ) :=
  (by refine (imB1 (adB1 start n) _).pick ?_; exact (fun ρ => ∏ i ∈ s', Nat.card (RelayVBc u ρ.2 s i)))

lemma pool_smallVBc (hn : (Much 2 1 (n : (fixed ℝ)))) (hs : 0 < s) : SmallPort (PoolVBc u n s) n := by
  have H (t : Finset u.IndexBc) : PowTwo (subCountV u n s t) ∧
      ∃ k : ℕ, subCountV u n s t ≤ n ^ k := by
    induction t using Finset.induction with
    | empty =>
      rw [show subCountV u n s ∅ = 1 by (refine (askSt (adB1 start n) _).use ?_; rintro ⟨_,n⟩); simp]
      exact ⟨PowTwo.std (m := 1) ⟨0,rfl⟩, 0, (pow_zero _).ge⟩
    | @insert i t hi ih =>
      rw [show subCountV u n s (insert i t) =
          hcard (StationVBc u n s i) * subCountV u n s t by
        (refine (askSt (adB1 start n) _).use ?_; rintro ⟨_,n⟩); exact Finset.prod_insert hi]
      obtain ⟨a,k,hk⟩ := station_smallVBc u n s hn hs i
      obtain ⟨b,l,hl⟩ := ih
      refine ⟨a.mul b, k + l, ?_⟩
      (revert hk hl; refine (askSt (adB1 start n) _).use ?_; rintro ⟨_,n⟩ hk hl)
      rw [pow_add _ k l]
      exact Nat.mul_le_mul hk hl
  specialize H Finset.univ
  rw [show subCountV u n s Finset.univ = hcard (PoolVBc u n s) by
    (refine (askSt (adB1 start n) _).use ?_; rintro ⟨_,n⟩); exact (Nat.card_pi ..).symm] at H
  exact ⟨H.1,H.2⟩

instance avBc011Line327 : Nonempty (PoolVBc u n s) := by
  (refine (askSt (adB1 start n) _).use ?_; rintro ⟨_,n⟩)
  have hj (i : u.IndexBc) : NeZero (jStdVBc u n s i) :=
    ⟨by
      obtain ⟨⟨k,hk⟩,_⟩ := (upDySpec (n * u.jScaleBc s i)).2
      change jStdVBc u n s i = _ at hk
      rw [hk]
      positivity⟩
  infer_instance

end

variable {u : ParamV}

structure WorkshopVBc (D : ActDataVBc u) (s : ℝ) where
  pos : 0 < s
  port : HP D.S (ProdObj (PoolVBc u D.n s) (ProbeVBc u D.n s))

namespace WorkshopVBc

variable {D : ActDataVBc u} {s : ℝ} (W : WorkshopVBc D s)

def pool := hpSub W.port hpFst
def probe := hpSub W.port hpSnd
def station (i : u.IndexBc) := hpSub W.pool (PoolVBc.port u D.n s i)
def fl := hpSub (W.station none) (hpSub hpSnd hpSnd)

lemma orth : hpOrth W.pool W.probe := hpFst_orth_snd.inside W.port
lemma orth_probe (i : u.IndexBc) : hpOrth (W.station i) W.probe := W.orth.sub_left _
lemma orth_station {i j : u.IndexBc} (h : i ≠ j) : hpOrth (W.station i) (W.station j) :=
  (PoolVBc.port_orth u D.n s h).inside W.pool
lemma orth_fl : hpOrth W.fl W.probe := (W.orth_probe _).sub_left _

def both (i : u.IndexBc) := hpPair (W.station i) W.probe (W.orth_probe i)

lemma orth_both {i j : u.IndexBc} (h : i ≠ j) : hpOrth (W.station i) (W.both j) :=
  (W.orth_station h).pair (W.orth_probe i) _

lemma orth_fl_both (i : Fin u.capBc) : hpOrth W.fl (W.both (some i)) :=
  (W.orth_both (by simp)).sub_left (hpSub hpSnd hpSnd)

def gauge : Gauge D.script where
  theta := D.arena.theta
  unit := D.arena.theta_unit
  arch := D.arena.theta_arch
  J := u.kBc D.n s
  port := W.probe
  fits := (u.k_sizedBc D.large W.pos).bdd

lemma nonempty (D : ActDataVBc u) (hs : 0 < s) : Nonempty (WorkshopVBc D s) :=
  (D.room.port ((pool_smallVBc _ _ _ D.large hs).prod (u.k_sizedBc D.large hs).small)).map
    fun p ↦ ⟨hs,p⟩

variable (J : ArchKitVBc D.arena) {M : Type} (l : LayoutVBc u M)

def testF (β : M → ℤ) (t : u.ΓBc) : D.script.R :=
  Op.inflate (W.station none) (J.torTest (u.lvlBc none) _ t
    (gatesVBc D.arena l (u.lvl_dvdBc _) β))

def testO (i : Fin u.capBc) (β : M → ℤ) (e : Fin u.dim) : D.script.R :=
  Op.inflate (W.both (some i)) (J.formalTest (u.lvlBc (some i)) _ _ e
    (gatesVBc D.arena l (u.lvl_dvdBc _) β))

end WorkshopVBc
end OAI.NumberTheory.RFS.Jets
end
end
