import Conjectures.Bsd.S3P761CommonSupply.M03OriSkeleton

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/Orientation/Skeleton/Slide.lean (turn & lit calculus). -/

noncomputable section
namespace Conjectures.Bsd.S3P761CommonSupplyAux.Ori

open Conjectures.Bsd.SeedEcTower (Color color)
open Conjectures.Bsd.SeedC03 (HMat QMat QRow)
open Conjectures.Bsd.SeedC04 (qi)
open Conjectures.Bsd.C06StageSig (Face Shape)
open Conjectures.Bsd.RadcomMegaC04C06.Eul (ux bra)
open Conjectures.Bsd.S3P761CommonSupplyAux.Loop

section
variable (x : QRow ℕ)

lemma turn_turn : Pick.turn (Pick.turn x) = -x := by
  apply QMat.ext
  intro i j
  have hqi : qi * qi = -1 := by
    ext <;> simp [qi]
  simp [Pick.turn, QMat.mul_apply_fintype, QMat.scalar_apply, ← mul_assoc, hqi]

lemma turn_sq : (Pick.turn x).sq = x.sq := by
  apply HMat.ext
  apply QMat.ext
  intro i j
  have hqi : star qi * qi = 1 := by
    ext <;> simp [qi]
  simp [HMat.mat_sq, Pick.turn, QMat.mul_apply_fintype, QMat.adj_apply,
    QMat.scalar_apply, ← mul_assoc]
  rw [mul_assoc (star (x PUnit.unit i)) (star qi) qi, hqi, mul_one]
  exact Or.inl rfl

lemma ux_turn : ux (Pick.turn x) = ux x := by
  rw [ux, ux, turn_sq]

end

lemma Pick.sq (p : Pick) (e : Face) :
    (p.row e).sq = HMat.diagId {p.axis e} := by
  have hunit : ∀ k : ℕ, (QMat.unitRow k).sq = HMat.diagId {k} := by
    intro k
    apply HMat.ext
    apply QMat.ext
    intro i j
    simp only [HMat.mat_sq, QMat.mul_apply_fintype, Fintype.sum_unique, QMat.adj_apply,
      QMat.unitRow, QMat.single_apply, HMat.diagId, QMat.diagId_apply, Finset.mem_singleton]
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj, Ne.symm]
  unfold Pick.row
  split
  · rw [turn_sq, hunit]
  · rw [hunit]

def Pick.lit : Pick → Pick
  | .a | .ia => .ia
  | .b | .ib => .ib

@[simp] lemma Pick.lit_axis (p : Pick) (e : Face) : p.lit.axis e = p.axis e := by
  cases p <;> rfl

lemma Pick.lit_phased (p : Pick) : p.lit.phased = true := by
  cases p <;> rfl

lemma Pick.turn_row {p : Pick} {e : Face} (h : p.col e.shape = Color.M)
    (hp : p.phased = false) : p.lit.row e = Pick.turn (p.row e) := by
  rw [Pick.row, Pick.row, Pick.lit_axis, Pick.lit_phased, hp, Pick.axis_color, h]
  rfl

variable {κ : Type*}

/-- Add phase at output (used if output is `M` and unphased). -/
def Move.lit (x : Move κ) : Move κ := ⟨x.edge, x.pin, x.pout.lit⟩

@[simp] lemma Move.lit_mk (k : κ) (i o : Pick) : (Move.mk k i o).lit = Move.mk k i o.lit := rfl

section
variable [Deck κ]

lemma Move.turn_out {x : Mark κ} (h : Moves.tgt x = Color.M) (hp : x.pout.phased = false) :
    x.lit.outRow = Pick.turn x.outRow :=
  Pick.turn_row (e := x.edge.face) (by rw [x.edge.shape_face]; exact h) hp

lemma thread_lit (x : Mark κ) (l : List (Mark κ)) :
    thread (x.lit :: l) = thread (x :: l) := by
  rw [thread, thread]
  rfl

end

end Conjectures.Bsd.S3P761CommonSupplyAux.Ori
