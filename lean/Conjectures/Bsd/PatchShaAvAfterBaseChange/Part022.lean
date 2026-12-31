import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part012
-- SPDX-License-Identifier: Apache-2.0

-- Frame
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Frame.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas

namespace OAI.NumberTheory.RFS.Arch
open Jets

variable {u : ParamV}

structure FrameVBc (D : ActDataVBc u) (d : ℕ) where
  point : Arr (D.S) (fixed (u.GridBc d))
  raw : Op D.S D.K Gate

variable {D : ActDataVBc u} {d : ℕ}

namespace FrameVBc

variable (F : FrameVBc D d) (g : u.GridBc d → Gate)

structure Valid (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  unit : IsUnit F.raw
  pure : F.raw.Pure
  int : F.raw.Integral
  bdd : F.raw.Bdd (D.n * std c)

def gates : Arr (D.S) (fixed Gate) := (by refine (imB1 (adB1 (adB1 start D.S) F.point) _).pick ?_; exact (fun ρ => g ∘ ρ.2))

def bend : Op D.S D.K Gate := Op.control (F.gates g)

def test := F.bend g⁻¹ * F.raw * F.bend g

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma bend_supported {s : Set Gate} (h : ∀ q, g q ∈ s) :
    (F.bend g).Supported s := by
  unfold bend gates
  rw [Op.zFm]
  (refine (askSt (adB1 (adB1 start D.S) F.point) _).use ?_; rintro ⟨⟨_,A⟩,q⟩)
  exact fun _ => h _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma bend_unit : IsUnit (F.bend g) := Op.zK3 _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma bend_cost : (F.bend g).cost D.n = 0 := Op.qqc ..

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma bend_inverse : Ring.inverse (F.bend g) = F.bend g⁻¹ := by
  rw [bend, Op.qKq, bend]
  congr 1
  unfold gates
  (refine (askSt (adB1 (adB1 start D.S) F.point) _).use ?_; rintro ⟨⟨_,A⟩,q⟩); rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma bend_commute (p : IPred D.S) : Commute (F.bend g) (Op.mask p) :=
  Op.qpV _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma coeff_test (x y : D.S) (a : Hy Gate) :
    (F.test g).coeff x y a =
    F.raw.coeff x y ((F.gates g⁻¹ x)⁻¹ * (a * (F.gates g y)⁻¹)) := by
  rw [test,bend,bend,Op.Cb,Op.GS]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma bend_good [NeZero d] : (F.bend g).Good D.n := by
  apply (Op.Ru _).good
  exact ⟨_, Set.finite_range g, F.bend_supported g (Set.mem_range_self (f := g))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma bend_twoWay [NeZero d] : TwoWay D.n (F.bend g) :=
  ⟨F.bend_unit g, (F.bend_good g).rat, by rw [bend_inverse]; exact (F.bend_good _).rat⟩

namespace Valid

variable {F} {c : ℝ} (h : F.Valid c)
include h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
private lemma aux : F.raw.Good D.n ∧ F.raw.cost D.n ≤ c := by
  apply h.bdd.good h.pure.supp h.int _ h.nonneg
  rw [mul_comm, mul_div_cancel_right₀ _ (Op.cast_pos D.large).ne']
  exact HasSt.of_std _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma good : F.raw.Good D.n := h.aux.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma cost : F.raw.cost D.n ≤ c := h.aux.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma test_supported {H : Subgroup Gate} {g : u.GridBc d → Gate}
    (hg : ∀ q, g q ∈ H) : (F.test g).Supported H := by
  have hi : (F.bend g⁻¹).Supported H := F.bend_supported _ fun q => H.inv_mem (hg q)
  exact (hi.mul_subgroup (h.pure.supported_subgroup H)).mul_subgroup (F.bend_supported _ hg)

variable [NeZero d]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma test_good : (F.test g).Good D.n :=
  ((F.bend_good _).mul h.good).mul (F.bend_good g)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma test_cost : (F.test g).cost D.n ≤ c := by
  refine (((F.bend_good _).mul h.good).cost_mul_le (F.bend_good g)).trans ?_
  rw [bend_cost, add_zero]
  refine ((F.bend_good _).cost_mul_le h.good).trans ?_
  rw [bend_cost, zero_add]
  exact h.cost

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma eligible {H : Subgroup Gate} {g : u.GridBc d → Gate}
    (hg : ∀ q, g q ∈ H) : Eligible D.n H (F.test g) where
  unit := ((F.bend_unit _).mul h.unit).mul (F.bend_unit g)
  rat := (h.test_good g).rat
  supp := h.test_supported hg
  inv_supp := (h.test_supported hg).inverse
  factor := ⟨_,_,_, F.bend_twoWay _, F.bend_twoWay _, h.good.rat, h.pure, h.unit, rfl⟩

end Valid

variable (J : ArchKitVBc D.arena) {j k : (fixed ℕ)}

def readPoint {S : Obj.{0}} (p : HP S (HCoordVBc u d j)) : Arr (S) (fixed (u.GridBc d)) :=
  (by refine (imB1 (adB1 (adB1 (adB1 start S) j) p) _).pick ?_; exact (fun ρ => fun i => (ρ.2.get i).1))

def tor (p : HP D.S (HCoordVBc u d j)) (t : u.ΓBc) : FrameVBc D d where
  point := readPoint p
  raw := Op.inflate p (J.torOp d j t)

def formal (p : HP D.S (ProdObj (HCoordVBc u d j) (HFin k))) (axis : Fin u.dim) : FrameVBc D d where
  point := readPoint (hpSub p hpFst)
  raw := Op.inflate p (J.formalOp d j k axis)

variable [NeZero d]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma inflate_twist (p : HP D.S (HCoordVBc u d j)) (hp : F.point = readPoint p) :
    Op.inflate p (twistVBc u d j g) = F.bend g := by
  obtain ⟨q,c⟩ := F
  change q = readPoint p at hp
  subst q
  rw [bend, gates, twistVBc, Op.IJ]
  congr 1
  (refine (askSt (adB1 (adB1 (adB1 start D.S) j) p) _).use ?_; rintro ⟨⟨⟨_,A⟩,j⟩,p⟩)
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma tor_eq (p : HP D.S (HCoordVBc u d j)) (t : u.ΓBc) :
    Op.inflate p (J.torTest d j t g) = (tor J p t).test g := by
  rw [ArchKitVBc.torTest, Op.inflate_mul, Op.inflate_mul,
    inflate_twist (tor J p t) _ _ rfl, inflate_twist (tor J p t) _ _ rfl]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma formal_eq (p : HP D.S (ProdObj (HCoordVBc u d j) (HFin k))) (axis : Fin u.dim) :
    Op.inflate p (J.formalTest d j k axis g) = (formal J p axis).test g := by
  rw [ArchKitVBc.formalTest, Op.inflate_mul, Op.inflate_mul, ← Op.inflate_subport,
    ← Op.inflate_subport, inflate_twist (formal J p axis) _ _ rfl,
    inflate_twist (formal J p axis) _ _ rfl]
  rfl

end FrameVBc
end OAI.NumberTheory.RFS.Arch
end
end

-- Bend
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Bend.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS.Arch

open OAI.NumberTheory.RankCircuits NSA NumberField Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Paint

variable {u : ParamV} {D : ActDataVBc u} {d : ℕ}

namespace FrameVBc

variable (F : FrameVBc D d) (g : u.GridBc d → Gate)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma bend_block (i) :
    F.bend g * Op.block F.point i = Op.gate (g i) * Op.block F.point i := by
  classical
  rw [bend, ← Op.LF, gates]
  obtain ⟨p,_⟩ := F
  dsimp only
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start D.S) (idxFin (I:=D.S))) (idxDec (I:=D.S))) p) _).use ?_; rintro ⟨⟨⟨⟨_,A⟩,fin⟩,dec⟩,p⟩; let _ := fin; let _ := dec)
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases h : p x = i <;> simp [h]

variable [NeZero d] {S : Square D.script} (t : Tape S) [t.Register]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma bend_inv :
    t.act (F.bend g) * t.act (F.bend g⁻¹) = 1 := by
  rw [← t.act_mul (F.bend_good _).rat (F.bend_good _).rat, ← bend_inverse,
    Ring.mul_inverse_cancel _ (F.bend_unit _), t.act_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma bend_bijective : Function.Bijective (t.act (F.bend g)) := by
  refine Hom.bijective_of_comp ?_ (F.bend_inv g t)
  have e := F.bend_inv g⁻¹ t
  rw [inv_inv] at e
  exact e

def twist (a : D.script.R) := F.bend g⁻¹ * a * F.bend g

omit [NeZero d] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma twist_block {ι : Type} (b : Arr (D.S) (fixed ι)) (i j) :
    F.twist g (Op.block b i * F.raw * Op.block b j) = Op.block b i * F.test g * Op.block b j := by
  have hi : Commute (F.bend g⁻¹) (Op.block b i) := F.bend_commute g⁻¹ _
  have hj : Commute (F.bend g) (Op.block b j) := F.bend_commute g _
  simp only [twist,test,mul_assoc,hi.left_comm,hj.eq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma gap_twist {a : D.script.R} (ha : a.Rat D.n) (X Y : t.Cut) :
    gap ((t.act (F.twist g a)).map X) Y =
      gap ((t.act a).map ((t.act (F.bend g)).map X)) ((t.act (F.bend g)).map Y) := by
  rw [← Hom.gap_map_eq (F.bend_bijective g t).1,twist,
    t.act_mul ((F.bend_good _).rat.mul ha) (F.bend_good _).rat,
    t.act_mul (F.bend_good _).rat ha,
    ← Hom.mul_map, ← mul_assoc, ← mul_assoc,bend_inv,one_mul,Hom.mul_map]

end FrameVBc

namespace Canvas

variable [NeZero d] {S : Square D.script} {t : Tape S} [t.Register]
    [IsTotallyComplex D.script.K] {n : ℕ} {w : ℝ} (c : Canvas t n w)
    (F : FrameVBc D d) (g : u.GridBc d → Gate)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma bend_meshVBc (z) :
    t.act (F.bend g) * (c.mesh F.point).e z =
      (c.mesh F.point).e z * t.act (Op.gate (g z.2)) := by
  rw [← (c.gate_commute_mesh ..).eq]
  have e : (c.mesh F.point).e z = t.act (Op.block F.point z.2) * c.prism.e z.1 :=
    (c.prism_commute_block F.point z.1 z.2).eq
  rw [e, ← mul_assoc, ← mul_assoc,
    ← t.act_mul (F.bend_good _).rat (Op.rat_block ..),
    F.bend_block, t.act_mul (Op.rat_gate _) (Op.rat_block ..)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma bend_glueVBc {X} (hx : ∀ v, t.Cheap (X v)) (hs : ∀ v, t.Sp (X v)) :
    (t.act (F.bend g)).map (c.prism.blocks.glue X) =
      (c.mesh F.point).blocks.glue (fun z => t.motion (g z.2) (X z.1)) := by
  have h : (c.mesh F.point).blocks.glue (fun z => X z.1) = c.prism.blocks.glue X :=
    c.prism.joint_glue _ _ (fun v => c.stable_prism (hx v) (hs v) _)
      (fun v _ => hs v (Op.good_block ..) (Op.pure_block ..))
  have he z := c.stable_mesh F.point (hx _) (hs _) z (X := X z.1)
  rw [← h, (c.mesh F.point).glue_map he, Hom.map_iSup, (c.mesh F.point).glue_map ?_]
  · refine iSup_congr fun z => ?_
    rw [← Hom.mul_map, c.bend_meshVBc, Hom.mul_map, t.motion_apply]
  · intro z
    rw [t.motion_apply]
    exact (he z).map (c.gate_commute_mesh ..).symm.eq

end Canvas
end OAI.NumberTheory.RFS.Arch
end
end

-- Match
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Match.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS.Arch.Canvas

open OAI.NumberTheory.RankCircuits NSA NumberField Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Paint

variable {u : ParamV} {D : ActDataVBc u} {d : ℕ} [NeZero d]
    {S : Square D.script} {t : Tape S} [t.Register] [IsTotallyComplex D.script.K]
    {n : ℕ} {w : ℝ} (c : Canvas t n w)
    (F : FrameVBc D d) (g : u.GridBc d → Gate)
    (r : InfinitePlace D.script.K → u.GridBc d → u.GridBc d → Prop)

def MatchVBc (X Y : t.Cut) (δ : ℝ) : Prop :=
  ∃ U V, (∀ z, t.Cheap (U z)) ∧ (∀ z, t.Sp (U z)) ∧
    (∀ v i j, r v i j → U (v,j) ≤ V (v,i)) ∧
    dist ((t.act (F.bend g)).map X) ((c.mesh F.point).blocks.glue U) ≤ δ ∧
    dist ((t.act (F.bend g)).map Y) ((c.mesh F.point).blocks.glue V) ≤ δ

variable {c F g r} {δ ε : ℝ} {X Y : t.Cut} {f : D.script.R} {m p q : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 720000 in
lemma MatchVBc.gap_taper (h : c.MatchVBc F g r X Y δ)
    (hm : m ≤ n) (hp : p ≤ q) (hq : q ≤ m)
    (hf : f.Good D.n) (hu : f.Pure) (hc : f.cost D.n ≤ c.span (q-p))
    (hs : Sharp (D:=D.script) (ι:=u.GridBc d) F.point r (wet D.script f) w ε) :
    gap ((t.act (F.twist g f)).map (c.taper m p X)) (c.taper m q Y) ≤ ε + δ + δ := by
  have eqn (k : ℕ) (hk : k ≤ n) (Z) :=
    c.map_taper (m := m) (F.bend_good g) (F.bend_cost g).le (F.bend_bijective g t) hk Z
  rw [F.gap_twist g t hf.rat, eqn _ ((hp.trans hq).trans hm), eqn _ (hq.trans hm)]
  obtain ⟨U,V,hU,hU',hUV,hX,hY⟩ := h
  refine (c.gap_taper hm hp hq hf hu hc ..).trans
    ((Hom.gap_map_dist ..).trans (add_le_add (add_le_add ?_ hX) hY))
  refine c.gap_sharp (c.rate_scaled hf hu hc) ?_ hU hU' hUV
  rw [wet_mul D.script (c.retreat_pure _) hu]
  exact hs.shrink c.q (c.span_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 720000 in
lemma MatchVBc.gap_raw (h : c.MatchVBc F g r X Y δ)
    (hm : m ≤ n) (hy : (c.back m).Stable Y)
    (hf : f.Good D.n) (hu : f.Pure) (hc : f.cost D.n ≤ c.span m)
    (hs : Sharp (D:=D.script) (ι:=u.GridBc d) F.point r (wet D.script f) w ε) :
    gap ((t.act (F.twist g f)).map X) Y ≤ ε + δ + δ + m / n + m / n := by
  refine (Hom.gap_map_dist ..).trans (add_le_add (add_le_add
    (h.gap_taper hm (Nat.zero_le m) le_rfl hf hu hc hs) ?_) ?_)
  · rw [dist_comm]
    exact c.dist_taper hm (Nat.zero_le m) (by rw [back_zero]; exact .one)
  · rw [dist_comm]
    exact c.dist_taper hm le_rfl hy

end OAI.NumberTheory.RFS.Arch.Canvas
end
end
