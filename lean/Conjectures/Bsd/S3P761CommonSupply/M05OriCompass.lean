import Conjectures.Bsd.S3P761CommonSupply.M04OriTurnLit

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/Orientation/Skeleton/Gap.lean (Compass & Probes). -/

noncomputable section
namespace Conjectures.Bsd.S3P761CommonSupplyAux.Ori

open scoped Quaternion
open Conjectures.Bsd.SeedEcTower (Color color)
open Conjectures.Bsd.SeedC03 (HMat)
open Conjectures.Bsd.C06StageSig (Face Shape sfGap)
open Conjectures.Bsd.S3P761CommonSupplyAux.Loop

/-- Gap test on a pair of faces. -/
abbrev faceTest (x y : Face) (q : ℍ) (f : HMat ℕ → ℝ) : ℝ :=
  sfGap f x.b y.b x.a y.a q

/-- Selection of anchor kinds. -/
structure Compass (κ : Type*) [Shapes κ] where
  pick : Color → κ
  shape_pick (c) : Shapes.shape (pick c) = ⟨c, Color.M⟩

attribute [simp] Compass.shape_pick

/-- Token constructed from anchors. -/
def Compass.token {κ : Type*} [Shapes κ] (a : Compass κ) : Token (Move κ) where
  i := istep (a.pick Color.M)
  b := fwd (a.pick Color.M)
  x := fwd (a.pick Color.E)
  src_i := by simp [istep]
  tgt_i := by simp [istep]
  src_b := by simp [fwd]
  tgt_b := by simp [fwd]
  src_x := by simp [fwd]
  tgt_x := by simp [fwd]

/-- Pin pair on the `M` anchor of a compass. -/
abbrev Compass.pins {κ : Type*} [Shapes κ] (a : Compass κ) (i j : Pick) : Move κ :=
  ⟨a.pick Color.M, i, j⟩

lemma Compass.pins_src {κ : Type*} [Shapes κ] (a : Compass κ) (i j : Pick) :
    Moves.src (a.pins i j) = Color.M := by
  simp only [Compass.pins, Move.src_mk, Compass.shape_pick]
  cases i <;> rfl

lemma Compass.pins_tgt {κ : Type*} [Shapes κ] (a : Compass κ) (i j : Pick) :
    Moves.tgt (a.pins i j) = Color.M :=
  a.pins_src j i

/-- Function agrees with pattern polynomial, shifted, at least on PSD widths. -/
def TestsPair {κ : Type*} [Deck κ] (P : Page κ) (x y : Tile κ) (f : HMat ℕ → ℝ) : Prop :=
  ∃ U : HMat ℕ, ∀ W : HMat ℕ, W.Width (x.supp ∪ y.supp) → 0 ≤ W → f W = P [x, y] (U + W)

end Conjectures.Bsd.S3P761CommonSupplyAux.Ori
