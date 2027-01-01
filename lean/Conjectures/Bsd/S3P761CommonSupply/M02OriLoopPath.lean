import Conjectures.Bsd.S3P761CommonSupply.M01OriFace

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/Loop/Path.lean. -/

noncomputable section
namespace Conjectures.Bsd.S3P761CommonSupplyAux.Loop

open Conjectures.Bsd.SeedEcTower (Color)

class Moves (α : Type*) where
  src : α → Color
  tgt : α → Color
  rv : α → α
  rv_rv (x) : rv (rv x) = x
  src_rv (x) : src (rv x) = tgt x
  tgt_rv (x) : tgt (rv x) = src x

attribute [simp] Moves.rv_rv Moves.src_rv Moves.tgt_rv

open Moves
variable {α : Type*} [Moves α]
variable {u v : List α} {a b c : Color}

/-- Reversed traversal. -/
def rev (w : List α) : List α := w.reverse.map rv

@[simp] theorem rev_rev (w : List α) : rev (rev w) = w := by
  simp [rev, ← List.map_reverse, Function.comp_def]
@[simp] theorem rev_nil : rev ([] : List α) = [] := rfl
@[simp] theorem rev_append (u v : List α) : rev (u ++ v) = rev v ++ rev u := by simp [rev]
@[simp] theorem rev_cons (x : α) (w : List α) : rev (x :: w) = rev w ++ [rv x] := by simp [rev]

/-- `Walk b w a` if `w` goes from `a` to `b` (last step first). -/
def Walk (b : Color) (w : List α) (a : Color) : Prop :=
  match w with
  | [] => b = a
  | x :: u => b = tgt x ∧ Walk (src x) u a

@[simp] theorem walk_nil : Walk b ([] : List α) a ↔ b = a := Iff.rfl
@[simp] theorem walk_cons {x : α} : Walk b (x :: u) a ↔ b = tgt x ∧ Walk (src x) u a := Iff.rfl

theorem Walk.nil (a : Color) : Walk a ([] : List α) a := rfl
theorem Walk.one (x : α) : Walk (tgt x) [x] (src x) := by simp

theorem walk_append : Walk c (u ++ v) a ↔ ∃ b, Walk c u b ∧ Walk b v a := by
  induction u generalizing c with
  | nil => simp
  | cons x u ih => simp only [List.cons_append, walk_cons, ih, and_assoc, ← exists_and_left]

theorem Walk.append (hu : Walk c u b) (hv : Walk b v a) : Walk c (u ++ v) a :=
  walk_append.mpr ⟨_, hu, hv⟩

theorem Walk.rev (hu : Walk b u a) : Walk a (rev u) b := by
  induction u generalizing b with
  | nil => exact (show b = a from hu).symm
  | cons x u ih =>
    obtain ⟨rfl, hv⟩ := walk_cons.mp hu
    rw [rev_cons]
    exact (ih hv).append (by simp)

structure IsTrace (t : List α → ℝ) : Prop where
  nil : t [] = 2
  cyc : ∀ {a b u v}, Walk b u a → Walk a v b → t (u ++ v) = t (v ++ u)
  skein : ∀ {a u v}, Walk a u a → Walk a v a →
    t (u ++ v) + t (u ++ rev v) = t u * t v

/-- Anchors including the `M` phase step. -/
structure Token (α : Type*) [Moves α] where
  i : α
  b : α
  x : α
  src_i : src i = Color.M
  tgt_i : tgt i = Color.M
  src_b : src b = Color.M
  tgt_b : tgt b = Color.M
  src_x : src x = Color.E
  tgt_x : tgt x = Color.M

attribute [simp] Token.src_i Token.tgt_i Token.src_b Token.tgt_b Token.src_x Token.tgt_x

namespace Token

def τ (S : Token α) (t : List α → ℝ) : ℝ := t [rv S.b, S.i, S.b, rv S.i]

structure Live (S : Token α) (t : List α → ℝ) : Prop extends IsTrace t where
  i_re : t [S.i] = 0
  b_noncom : τ S t < 2

end Token

end Conjectures.Bsd.S3P761CommonSupplyAux.Loop
