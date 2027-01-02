import Conjectures.Bsd.S3P761CommonSupply.M09OriSkeletonThread

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/Orientation/Skeleton/Slide.lean. -/

noncomputable section
namespace Conjectures.Bsd.S3P761CommonSupplyAux.Ori

open scoped Quaternion
open Conjectures.Bsd.SeedEcTower (Color)
open Conjectures.Bsd.SeedC03 (HMat QMat QRow)
open Conjectures.Bsd.SeedC04 (qi)
open Conjectures.Bsd.C06StageSig (Face Shape)
open Conjectures.Bsd.RadcomMegaC04C06.Eul
  (DiffOp PolyShell ux bra bra_comm bra_slide bra_neg_right bra_self ux_on)
open Conjectures.Bsd.S3P761CommonSupplyAux.OriFace
open Conjectures.Bsd.S3P761CommonSupplyAux.Loop
open Moves Shapes

section
variable (x y : QRow ℕ)

lemma bra_turn : bra (Pick.turn x) y = -bra x (Pick.turn y) := by
  unfold Pick.turn
  have hstar : star qi = -qi := by ext <;> simp [qi]
  rw [bra_slide, hstar]
  have hneg : QMat.scalar (-qi) * y = -(QMat.scalar qi * y) := by
    apply QMat.ext; intro i j
    rw [QMat.mul_apply, finsum_eq_single _ i (fun k hk => by cases i; cases k; exact (hk rfl).elim)]
    change QMat.scalar (-qi) i i * y i j = -(QMat.scalar qi * y) i j
    rw [QMat.mul_apply, finsum_eq_single _ i (fun k hk => by cases i; cases k; exact (hk rfl).elim)]
    simp [QMat.scalar]
  rw [hneg, bra_neg_right]

lemma bra_turn_turn : bra (Pick.turn x) (Pick.turn y) = bra x y := by
  rw [bra_turn, turn_turn, bra_neg_right, neg_neg]

lemma bra_self_turn : bra x (Pick.turn x) = 0 := by
  have h : bra x (Pick.turn x) = -bra x (Pick.turn x) := (bra_comm ..).trans (bra_turn ..)
  have h2 : (2 : ℝ) • bra x (Pick.turn x) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  have hinv := congrArg (fun a : DiffOp (HMat ℕ) => (2⁻¹ : ℝ) • a) h2
  rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, smul_zero] at hinv
  exact hinv

end

variable {κ : Type*} [Deck κ]

lemma lower_lit (x : Mark κ) (l : List (Mark κ)) :
    lower (x.lit :: l) = lower (x :: l) := by
  by_cases h : l = []
  · subst l; rfl
  · exact (lower_append (l := [x.lit]) h).trans (lower_append (l := [x]) h).symm

namespace Skeleton

variable {P : Page κ} (h : Skeleton P)
include h

lemma zero_single (e : Tile κ) : P [e] 0 = 0 := by
  have hd := h.diag e 0 0
  have hz : e.face.diag 0 0 = 0 := by simp [Face.diag]
  rw [hz] at hd
  linarith

lemma eval_pick (e : Tile κ) (p : Pick) :
    P [e] (p.row e.face).sq = 1 := by
  rw [p.sq]
  have a := h.diag e 1 0
  have b := h.diag e 0 1
  simp only [Face.diag, one_smul, zero_smul, add_zero, zero_add] at a b
  cases p <;> first | exact a | exact b

lemma ux_pick (e : Tile κ) (p : Pick) :
    (ux (p.row e.face) • P [e]) 0 = 1 := by
  have t := (h.shell (l := [e]) (by simp)).along' (p.tintRay e.face)
  rw [ux, t.d_eval, zero_add, h.zero_single, h.eval_pick, sub_zero]

omit [Deck κ] h in
private lemma tintRay_turn {r : QRow ℕ} (hr : r.TintRay Conjectures.Bsd.SeedC03.Color.M) :
    (Pick.turn r).TintRay Conjectures.Bsd.SeedC03.Color.M := by
  have hqi : qi ∈ Conjectures.Bsd.SeedC03.Color.M.tintCoeff := ⟨rfl, rfl⟩
  refine ⟨fun i j hij => ?_, fun i j => ?_⟩
  · have hm : (Pick.turn r) i j = qi * r i j := by
      rw [QMat.mul_apply, finsum_eq_single _ i (fun k hk => by cases i; cases k; exact (hk rfl).elim)]
      simp [QMat.scalar]
    rw [hm] at hij
    exact hr.color (right_ne_zero_of_mul hij)
  · have hm : (Pick.turn r) i j = qi * r i j := by
      rw [QMat.mul_apply, finsum_eq_single _ i (fun k hk => by cases i; cases k; exact (hk rfl).elim)]
      simp [QMat.scalar]
    rw [hm]
    exact mul_mem hqi (hr.mem i j)

private lemma slide_op (e : Tile κ) {x : Mark κ} {l} (pat : Pattern (e :: tiles (x :: l)))
    (he : (shape e.kind).src = Color.M)
    (w : Walk Color.M (x :: l) Color.M) (hp : x.pout.phased = false) :
    necklace (istep e :: x :: l) • P (e :: tiles (x :: l)) =
      (ux (Pick.ia.row e.face) * necklace (x.lit :: l)) • P (e :: tiles (x :: l)) := by
  let y := Pick.ia.row e.face
  have ye : y = Pick.turn (istep e).inRow :=
    Pick.turn_row (p := .a) (by rw [e.shape_face]; exact he) rfl
  have ue : upper (x.lit :: l) = Pick.turn (upper (x :: l)) :=
    x.turn_out (walk_cons.mp w).1.symm hp
  have hy : y.TintRay (toC03Color Color.M) := by
    have z := Pick.ia.tintRay e.face
    rw [e.shape_face] at z
    change y.TintRay (toC03Color (shape e.kind).src) at z
    rw [he] at z
    exact z
  have hu : (upper (x.lit :: l)).TintRay (toC03Color Color.M) := by
    rw [ue]
    exact tintRay_turn (upper_ray w)
  have bc : bra y (upper (x.lit :: l)) = bra (istep e).inRow (upper (x :: l)) := by
    rw [ye, ue, bra_turn_turn]
  have low : lower (istep e :: x :: l) = lower (x :: l) := lower_append
    (l := [istep e]) (by simp)
  rw [necklace, thread_cons _ (by simp), ← bc, low,
      necklace, lower_lit, thread_lit, ← mul_assoc, ← mul_assoc (ux _),
      mul_smul, mul_smul (ux _ * _)]
  exact ((h.shell pat).op _).contract (lower_ray w) hy hu

private lemma slide_mark (b : κ) (hb : (shape b).src = Color.M) {x : Mark κ} {l}
    (pat : Pattern (tiles (x :: l))) (w : Walk Color.M (x :: l) Color.M)
    (hp : x.pout.phased = false) :
    trace P (istep b :: x.blue :: blue l) = trace P (x.blue.lit :: blue l) := by
  obtain ⟨e, rfl, d⟩ := Tile.fresh b (foot (tiles (x :: l)))
  have pt := pattern_cons.mpr ⟨d, pat⟩
  change trace P (blue (istep e :: x :: l)) = trace P (blue (x.lit :: l))
  rw [h.trace_eq (l := istep e :: x :: l) pt, h.trace_eq (l := x.lit :: l) pat,
      readout_eq _ (by simp), readout_eq _ (by simp)]
  have on : (ux (Pick.ia.row e.face)).On (foot [e]) := by
    simpa using ux_on (Pick.ia.cols e.face)
  have t := h.split_eval (x := [e]) pt on (necklace_on (x.lit :: l))
  change -((necklace (istep e :: x :: l) • P (e :: tiles (x :: l))) 0) = _
  rw [h.slide_op e pt hb w hp]
  have ht : tiles (x.lit :: l) = x.edge :: List.map Move.edge l := rfl
  rw [show e :: tiles (x :: l) = [e] ++ x.edge :: List.map Move.edge l from rfl, t,
    h.ux_pick, one_mul, ht]

lemma slide {b : κ} (hb : (shape b).src = Color.M) {x : Move κ} {u}
    (w : Walk Color.M (x :: u) Color.M) (hp : x.pout.phased = false) :
    trace P (istep b :: x :: u) = trace P (x.lit :: u) := by
  obtain ⟨_ | ⟨m, l⟩, e, p, _⟩ := exists_fresh (x :: u) ∅
  · cases e
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  exact h.slide_mark b hb p (walk_blue.mp w) hp

lemma trace_rev (u) : trace P (rev u) = trace P u := by
  obtain ⟨l, rfl, p, _⟩ := exists_fresh u ∅
  rw [← blue_rev, h.trace_eq p, h.trace_eq]
  · exact h.read_rev p
  rw [tiles_rev]
  exact p.perm (List.reverse_perm _).symm

lemma trace_cyc (u v) : trace P (u ++ v) = trace P (v ++ u) := by
  obtain ⟨l, m, rfl, rfl, q⟩ := mark_pair u v
  rw [← blue_append, ← blue_append, h.trace_eq q, h.trace_eq q.rot]
  exact h.read_cyc q

lemma trace_one (m : Mark κ) :
    trace P [m.blue] = -((bra m.inRow m.outRow • P [m.edge]) 0) := by
  change trace P (blue [m]) = _
  rw [h.trace_eq (by simp [tiles]), readout_eq _ (by simp)]
  have htr : thread [m] = 1 := by simp [thread]
  have hlow : lower [m] = m.inRow := rfl
  have hup : upper [m] = m.outRow := rfl
  rw [necklace, htr, hlow, hup, mul_one]
  rfl

lemma trace_axis (b : κ) (p : Pick) : trace P [⟨b, p, p⟩] = 2 := by
  obtain ⟨e, rfl, _⟩ := Tile.fresh b ∅
  rw [← Move.blue_mk, h.trace_one, Move.inRow_mk, Move.outRow_mk,
      bra_self, two_mul, neg_smul, add_smul,
      Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.neg_apply,
      Conjectures.Bsd.RadcomMegaC04C06.Eul.Poly.add_apply,
      h.ux_pick]
  norm_num

lemma trace_i {b : κ} (hb : (shape b).src = Color.M) :
    trace P [istep b] = 0 := by
  obtain ⟨e, rfl, _⟩ := Tile.fresh b ∅
  unfold istep
  rw [← Move.blue_mk, h.trace_one, Move.inRow_mk, Move.outRow_mk,
      Pick.row_a, Pick.row_ia (by simpa), bra_self_turn]
  simp

lemma trace_i_back {b : κ} (hb : (shape b).src = Color.M) :
    trace P [rv (istep b), istep b] = 2 := by
  calc
    _ = trace P [istep b, rv (istep b)] := h.trace_cyc [_] [_]
    _ = trace P [⟨b, .ia, .ia⟩] := h.slide hb (by simp [istep, hb]) rfl
    _ = 2 := h.trace_axis ..

/-- Eliminate both `i` steps in a twisted backtrack. -/
lemma trace_twist {b i x : κ}
    (hb : shape b = ⟨Color.M, Color.M⟩) (hi : (shape i).src = Color.M)
    (hx : shape x = ⟨Color.M, Color.M⟩) :
    trace P [rv (fwd x), istep i, fwd b, rv (istep i)] =
      trace P [rv (fwd x), ⟨b, .ia, .ib⟩] := by
  calc
    _ = trace P [istep i, fwd b, rv (istep i), rv (fwd x)] :=
      h.trace_cyc [_] [_, _, _]
    _ = trace P [⟨b, .a, .ib⟩, rv (istep i), rv (fwd x)] :=
      h.slide hi (by simp [fwd, istep, hb, hi, hx]) rfl
    _ = trace P [fwd x, istep i, ⟨b, .ib, .a⟩] :=
      h.trace_rev [fwd x, istep i, ⟨b, .ib, .a⟩]
    _ = trace P [istep i, ⟨b, .ib, .a⟩, fwd x] := h.trace_cyc [_] [_, _]
    _ = trace P [⟨b, .ib, .ia⟩, fwd x] :=
      h.slide hi (by simp [fwd, hb, hx]) rfl
    _ = _ := h.trace_rev [rv (fwd x), ⟨b, .ia, .ib⟩]

lemma trace_two (x y : Mark κ) (d : Disjoint x.edge.supp y.edge.supp) :
    trace P [x.blue, y.blue] =
      -(((bra y.inRow x.outRow * bra x.inRow y.outRow) • P [x.edge, y.edge]) 0) := by
  change trace P (blue [x, y]) = _
  rw [h.trace_eq (by simp [tiles, d]), readout_eq _ (by simp)]
  rw [necklace, thread_cons _ (by simp)]
  have e : thread [y] = 1 := by simp [thread]
  rw [e, mul_one]
  rfl

lemma trace_three (x y z : Mark κ) (p : Pattern [x.edge, y.edge, z.edge]) :
    trace P [x.blue, y.blue, z.blue] =
      -(((bra z.inRow x.outRow *
        (bra x.inRow y.outRow * bra y.inRow z.outRow)) • P [x.edge, y.edge, z.edge]) 0) := by
  change trace P (blue [x, y, z]) = _
  rw [h.trace_eq (l := [x, y, z]) p, readout_eq _ (by simp)]
  rw [necklace, thread_cons _ (by simp), thread_cons _ (by simp)]
  have e : thread [z] = 1 := by simp [thread]
  rw [e, mul_one]
  rfl

lemma trace_four (x y z w : Mark κ) (p : Pattern [x.edge, y.edge, z.edge, w.edge]) :
    trace P [x.blue, y.blue, z.blue, w.blue] =
      -(((bra w.inRow x.outRow *
        (bra x.inRow y.outRow * (bra y.inRow z.outRow * bra z.inRow w.outRow))) •
          P [x.edge, y.edge, z.edge, w.edge]) 0) := by
  change trace P (blue [x, y, z, w]) = _
  rw [h.trace_eq (l := [x, y, z, w]) p, readout_eq _ (by simp)]
  rw [necklace, thread_cons _ (by simp), thread_cons _ (by simp), thread_cons _ (by simp)]
  have e : thread [w] = 1 := by simp [thread]
  rw [e, mul_one]
  rfl

end Skeleton
end Conjectures.Bsd.S3P761CommonSupplyAux.Ori
