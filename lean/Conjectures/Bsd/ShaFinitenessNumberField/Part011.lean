import Conjectures.Bsd.ShaFinitenessNumberField.Part010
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
def gatesV (B : ArenaV u K) {M : Type} (l : LayoutV u M) {d : ℕ} (hd : d ∣ u.D)
    (β : M → ℤ) (q : u.Grid d) : Gate :=
  l.shift (fun m => β m • B.iso.symm (GridV.inc hd q))

end OAI.NumberTheory.RFS.Jets
end
noncomputable section

namespace OAI.NumberTheory.RFS.Photon

open OAI.NumberTheory.RankCircuits

variable {dim d m D : ℕ}

structure OrbitV (h : m ∣ D) (x : TapeBits → GridV dim D) : Prop where
  loc : Local x
  move (q : GridV dim m) : ∃ g : Gate, ∀ w, x (g w) = x w + GridV.inc h q

lemma OrbitV.mono {h : d ∣ D} {x : TapeBits → GridV dim D} (hx : OrbitV h x) (g : m ∣ d) :
    OrbitV (g.trans h) x :=
  ⟨hx.loc, fun q => hx.move (GridV.inc g q)⟩

lemma autoGridV (e : Xtor dim ≃+ Xtor dim) (x : GridV dim D) : e x ∈ gridV dim D := by
  rw [mem_gridV, ← map_nsmul, GridV.val_killed, map_zero]

def projectV (e : Xtor dim ≃+ Xtor dim) : GridV dim D ≃+ GridV dim D where
  toFun x := ⟨e x, autoGridV e x⟩
  invFun x := ⟨e.symm x, autoGridV e.symm x⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  map_add' x y := Subtype.ext (e.map_add x y)

lemma project_valV (e : Xtor dim ≃+ Xtor dim) (x : GridV dim D) :
    (projectV e x : Xtor dim) = e x := rfl

lemma project_incV (e : Xtor dim ≃+ Xtor dim) (h : m ∣ D) (x : GridV dim m) :
    projectV e (GridV.inc h x) = GridV.inc h (projectV e x) := rfl

lemma OrbitV.projected {h : m ∣ D} {x : TapeBits → GridV dim D} (hx : OrbitV h x) (e : Xtor dim ≃+ Xtor dim) :
    OrbitV h (fun w => projectV e (x w)) where
  loc := by
    obtain ⟨I,hI⟩ := hx.loc
    exact ⟨I, fun _ _ hxy => congrArg (projectV e) (hI hxy)⟩
  move q := by
    obtain ⟨q,rfl⟩ := (projectV e).surjective q
    obtain ⟨g,hg⟩ := hx.move q
    exact ⟨g, fun w => by rw [hg, map_add, project_incV]⟩

structure PatternV (dim : ℕ) (hd : d ∣ D) (hm : m ∣ D) where
  start : TapeBits → GridV dim D
  b : TapeBits → ℤ
  gate : GridV dim d → Gate
  orbit (z : GridV dim D) : OrbitV hm (fun w => start w + b w • z)
  action (q : GridV dim d) (w : TapeBits) :
    start ((gate q)⁻¹ w) = start w + b w • GridV.inc hd q
  keep (q : GridV dim d) (w : TapeBits) :
    b ((gate q)⁻¹ w) = b w

namespace PatternV

variable {hd : d ∣ D} {hm : m ∣ D} (p : PatternV dim hd hm)

def pos (z : GridV dim D) (w : TapeBits) : GridV dim D :=
  p.start w + p.b w • z

lemma pos_zero : p.pos 0 = p.start := by funext; simp [pos]

lemma gate_pos (z : GridV dim D) (q : GridV dim d) (w : TapeBits) :
    p.pos z ((p.gate q)⁻¹ w) = p.pos (GridV.inc hd q + z) w := by
  rw [pos, pos, p.action, p.keep, smul_add, add_assoc]

lemma start_orbit : OrbitV hm p.start := by
  rw [← pos_zero]
  exact p.orbit 0

lemma pos_dist (e : Xtor dim ≃+ Xtor dim) (z z' : GridV dim D) (w : TapeBits) :
    dist (projectV e (p.pos z w) : Xtor dim) (projectV e (p.pos z' w) : Xtor dim) ≤
      |(p.b w : ℝ)| * dist (e z) (e z') := by
  simp only [pos, project_valV, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, map_add, map_zsmul,
    dist_add_left]
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
  exact norm_zsmul_le ..

end PatternV

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
variable (B : ArenaV u K) {M : Type} (l : LayoutV u M)

def centerV (w : TapeBits) : u.Grid u.D := B.iso (l.y w)

def offsetPosV (z : M → u.Grid u.D) (w : TapeBits) : u.Grid u.D :=
  centerV B l w + z (l.mark w)

lemma offset_orbitV (z : M → u.Grid u.D) :
    OrbitV (dvd_refl u.D) (offsetPosV B l z) where
  loc := by
    refine ⟨l.bits, fun x y h => ?_⟩
    have hy : l.y x = l.y y := l.y.dep (fun i hi => h i (Finset.mem_union_left _ hi))
    have hm : l.mark x = l.mark y := l.mark.dep (fun i hi => h i (Finset.mem_union_right _ hi))
    simp [offsetPosV, centerV, hy, hm]
  move q := by
    refine ⟨(l.shift (fun _ => B.iso.symm q))⁻¹, fun w => ?_⟩
    change _ = offsetPosV B l z w + q
    simp [offsetPosV, centerV, add_right_comm]

lemma center_orbitV : OrbitV (dvd_refl u.D) (centerV B l) := by
  have e : offsetPosV B l 0 = centerV B l := by funext; simp [offsetPosV]
  rw [← e]
  exact offset_orbitV ..

lemma center_shiftV (f : M → u.Γ) (w : TapeBits) :
    centerV B l ((l.shift f)⁻¹ w) = offsetPosV B l (fun m => B.iso (f m)) w := by
  rw [centerV, offsetPosV, centerV, l.y_inv_shift, map_add]

def layoutPatternV (hd : d ∣ u.D) (β : M → ℤ) :
    PatternV u.dim hd (dvd_refl u.D) where
  start := centerV B l
  b w := β (l.mark w)
  gate := Jets.gatesV B l hd β
  orbit z := offset_orbitV B l (fun m => β m • z)
  action q w := by
    simp [Jets.gatesV, center_shiftV, offsetPosV, -zsmul_eq_mul]
  keep q w := by simp [Jets.gatesV]

lemma layout_posV (hd : d ∣ u.D) (β : M → ℤ) (t : u.Γ) (w : TapeBits) :
    (layoutPatternV B l hd β).pos (B.iso t) w =
      centerV B l ((l.shift (fun m => β m • t))⁻¹ w) := by
  simp [PatternV.pos, layoutPatternV, center_shiftV, offsetPosV, -zsmul_eq_mul]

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

abbrev HPadV (dim : ℕ) (j : (fixed ℕ)) := ProdObj (HFin (j ^ (dim+1))) (HFin j)

abbrev HCoordV (u : ParamV) (d : ℕ) (j : (fixed ℕ)) :=
  ProdObj (fixed (u.Grid d)) (HPadV u.dim j)

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]

open Classical in
scoped instance (dim : ℕ) : DecidableEq (Xtor dim) := inferInstance

def twistV (u : ParamV) (d : ℕ) [NeZero d] (j : (fixed ℕ)) (g : u.Grid d → Gate) :
    Op (HCoordV u d j) K Gate :=
  Op.control (by refine (imB1 (adB1 start j) _).pick ?_; exact (fun ρ => fun c => g c.1))

abbrev ArchKitV (B : ArenaV u K) := Conjectures.Bsd.ShaAvArenaV2.Jets.ArchKitV B

namespace ArchKitV

variable {B : ArenaV u K} (J : ArchKitV B)

def torOp (d : ℕ) (j : (fixed ℕ)) (t : u.Γ) :
    Op (HCoordV u d j) K Gate :=
  Op.ofMatrix (by refine (imB1 (adB1 start j) _).pick ?_; exact (fun ρ => J.tor d ρ.2 t))

def formalOp (d : ℕ) (j k : (fixed ℕ)) (axis : Fin u.dim) :
    Op (ProdObj (HCoordV u d j) (HFin k)) K Gate :=
  Op.ofMatrix (by refine (imB1 (adB1 (adB1 start j) k) _).pick ?_; exact (fun ρ => J.formal d ρ.1.2 ρ.2 axis))

def torTest (d : ℕ) [NeZero d] (j : (fixed ℕ)) (t : u.Γ) (g : u.Grid d → Gate) :
    Op (HCoordV u d j) K Gate :=
  twistV u d j g⁻¹ * J.torOp d j t * twistV u d j g

def formalTest (d : ℕ) [NeZero d] (j k : (fixed ℕ)) (axis : Fin u.dim) (g : u.Grid d → Gate) :
    Op (ProdObj (HCoordV u d j) (HFin k)) K Gate :=
  Op.inflate hpFst (twistV u d j g⁻¹) * J.formalOp d j k axis * Op.inflate hpFst (twistV u d j g)

end ArchKitV
end Jets

open Growth

lemma SmallPort.gridV (u : ParamV) {d : ℕ} [NeZero d] {n : (fixed ℕ)} (hn : (Much 2 1 (n : (fixed ℝ))))
    (h : ∃ l : ℕ, d = 2^l) : SmallPort (fixed (u.Grid d)) n := by
  obtain ⟨l, rfl⟩ := h
  refine of_std _ hn ⟨l*(2*u.dim), ?_⟩
  rw [Nat.card_eq_fintype_card, GridV.card, ← pow_mul]

lemma Sized.smallPadV {n j : (fixed ℕ)} {x : ℝ} (h : Sized n j x) (dim : ℕ) :
    SmallPort (Jets.HPadV dim j) n := by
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

instance {j : (fixed ℕ)} (d : ℕ) [h : Nonempty (HFin j)] :
    Nonempty (HFin (j ^ d)) := by
  suffices hpow : Nonempty (HFin j) → Nonempty (HFin (j ^ d)) from hpow h
  refine (askSt (adB1 start j) _).use ?_
  rintro ⟨_,j⟩ h
  have hj := Fin.pos_iff_nonempty.mpr h
  exact Fin.pos_iff_nonempty.mp (pow_pos hj d)

end OAI.NumberTheory.RFS
namespace Conjectures.Bsd.ShaAvCoarseV1.SAV
lemma ParamV.lvl_dyadic (u : ParamV) (i : u.Index) : ∃ l : ℕ, u.lvl i = 2^l := by
  cases i
  · exact ⟨_, u.dF_dyadic⟩
  · exact ⟨_, u.D_dyadic⟩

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

def jStdV (n : ℕ) (s : ℝ) (i : u.Index) := upDy (n * u.jScale s i)

def kStdV (n : ℕ) (s : ℝ) := upDy (n * (s * u.L ^ 2))

abbrev RelayV (n : ℕ) (s : ℝ) (i : u.Index) :=
  CoordV u (u.lvl i) (jStdV u n s i)

abbrev PoolStdV (n : ℕ) (s : ℝ) := ∀ i : u.Index, RelayV u n s i

variable (n : (fixed ℕ)) (s : ℝ)

abbrev StationV (i : u.Index) := HCoordV u (u.lvl i) (u.j n s i)

abbrev ProbeV := HFin (u.k n s)

def PoolV : Obj := (obj (adB1 start n) (fun ρ => PoolStdV u ρ.2 s))

open Classical in
instance : HIdx (PoolV u n s) := ⟨(by refine (imB1 (adB1 start n) _).pick ?_; exact (fun ρ => inferInstance)), (by refine (imB1 (adB1 start n) _).pick ?_; exact (fun ρ => inferInstance))⟩

def PoolV.port (i : u.Index) : HP (PoolV u n s) (StationV u n s i) :=
  (by refine (imB1 (adB1 start n) _).pick ?_; exact (fun ρ => Port.coord (RelayV u ρ.2 s) i))

lemma PoolV.port_orth {i j : u.Index} (h : i ≠ j) :
    hpOrth (PoolV.port u n s i) (PoolV.port u n s j) := by
  (refine (askSt (adB1 start n) _).use ?_; rintro ⟨_,n⟩)
  exact Port.coord_orth _ h

lemma station_smallV (hn : (Much 2 1 (n : (fixed ℝ)))) (hs : 0 < s) (i : u.Index) :
    SmallPort (StationV u n s i) n := by
  exact SmallPort.prod (SmallPort.gridV u hn (u.lvl_dyadic i)) ((u.j_sized hn hs i).smallPadV _)

private def subCountV (s' : Finset u.Index) : (fixed ℕ) :=
  (by refine (imB1 (adB1 start n) _).pick ?_; exact (fun ρ => ∏ i ∈ s', Nat.card (RelayV u ρ.2 s i)))

lemma pool_smallV (hn : (Much 2 1 (n : (fixed ℝ)))) (hs : 0 < s) : SmallPort (PoolV u n s) n := by
  have H (t : Finset u.Index) : PowTwo (subCountV u n s t) ∧
      ∃ k : ℕ, subCountV u n s t ≤ n ^ k := by
    induction t using Finset.induction with
    | empty =>
      rw [show subCountV u n s ∅ = 1 by (refine (askSt (adB1 start n) _).use ?_; rintro ⟨_,n⟩); simp]
      exact ⟨PowTwo.std (m := 1) ⟨0,rfl⟩, 0, (pow_zero _).ge⟩
    | @insert i t hi ih =>
      rw [show subCountV u n s (insert i t) =
          hcard (StationV u n s i) * subCountV u n s t by
        (refine (askSt (adB1 start n) _).use ?_; rintro ⟨_,n⟩); exact Finset.prod_insert hi]
      obtain ⟨a,k,hk⟩ := station_smallV u n s hn hs i
      obtain ⟨b,l,hl⟩ := ih
      refine ⟨a.mul b, k + l, ?_⟩
      (revert hk hl; refine (askSt (adB1 start n) _).use ?_; rintro ⟨_,n⟩ hk hl)
      rw [pow_add _ k l]
      exact Nat.mul_le_mul hk hl
  specialize H Finset.univ
  rw [show subCountV u n s Finset.univ = hcard (PoolV u n s) by
    (refine (askSt (adB1 start n) _).use ?_; rintro ⟨_,n⟩); exact (Nat.card_pi ..).symm] at H
  exact ⟨H.1,H.2⟩

instance : Nonempty (PoolV u n s) := by
  (refine (askSt (adB1 start n) _).use ?_; rintro ⟨_,n⟩)
  have hj (i : u.Index) : NeZero (jStdV u n s i) :=
    ⟨by
      obtain ⟨⟨k,hk⟩,_⟩ := (upDySpec (n * u.jScale s i)).2
      change jStdV u n s i = _ at hk
      rw [hk]
      positivity⟩
  infer_instance

end

variable {u : ParamV}

structure WorkshopV (D : ActDataV u) (s : ℝ) where
  pos : 0 < s
  port : HP D.S (ProdObj (PoolV u D.n s) (ProbeV u D.n s))

namespace WorkshopV

variable {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)

def pool := hpSub W.port hpFst
def probe := hpSub W.port hpSnd
def station (i : u.Index) := hpSub W.pool (PoolV.port u D.n s i)
def fl := hpSub (W.station none) (hpSub hpSnd hpSnd)

lemma orth : hpOrth W.pool W.probe := hpFst_orth_snd.inside W.port
lemma orth_probe (i : u.Index) : hpOrth (W.station i) W.probe := W.orth.sub_left _
lemma orth_station {i j : u.Index} (h : i ≠ j) : hpOrth (W.station i) (W.station j) :=
  (PoolV.port_orth u D.n s h).inside W.pool
lemma orth_fl : hpOrth W.fl W.probe := (W.orth_probe _).sub_left _

def both (i : u.Index) := hpPair (W.station i) W.probe (W.orth_probe i)

lemma orth_both {i j : u.Index} (h : i ≠ j) : hpOrth (W.station i) (W.both j) :=
  (W.orth_station h).pair (W.orth_probe i) _

lemma orth_fl_both (i : Fin u.cap) : hpOrth W.fl (W.both (some i)) :=
  (W.orth_both (by simp)).sub_left (hpSub hpSnd hpSnd)

def gauge : Gauge D.script where
  theta := D.arena.theta
  unit := D.arena.theta_unit
  arch := D.arena.theta_arch
  J := u.k D.n s
  port := W.probe
  fits := (u.k_sized D.large W.pos).bdd

lemma nonempty (D : ActDataV u) (hs : 0 < s) : Nonempty (WorkshopV D s) :=
  (D.room.port ((pool_smallV _ _ _ D.large hs).prod (u.k_sized D.large hs).small)).map
    fun p ↦ ⟨hs,p⟩

variable (J : ArchKitV D.arena) {M : Type} (l : LayoutV u M)

def testF (β : M → ℤ) (t : u.Γ) : D.script.R :=
  Op.inflate (W.station none) (J.torTest (u.lvl none) _ t
    (gatesV D.arena l (u.lvl_dvd _) β))

def testO (i : Fin u.cap) (β : M → ℤ) (e : Fin u.dim) : D.script.R :=
  Op.inflate (W.both (some i)) (J.formalTest (u.lvl (some i)) _ _ e
    (gatesV D.arena l (u.lvl_dvd _) β))

end WorkshopV
end OAI.NumberTheory.RFS.Jets
end
end
