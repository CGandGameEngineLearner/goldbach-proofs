import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Plates

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.PP.Goal -/
noncomputable section FromC02PPGoal

section
noncomputable section

namespace Conjectures.Bsd.BookModel.PP

open Conjectures.Bsd.SeedC03.HeckeWeil.G Conjectures.Bsd.SeedC03.HeckeWeil.AR Mark Layout Filter

variable {ι : Type 1} {τ : Type}
variable {X : Tile ι τ}

abbrev arrayRows (I : Slots) (A : Rows ι) : Rows ι :=
  (Rows.copy ι I).prod A

def Mat.slot (I : Slots) (j : I) {A : Rows ι} : Mat A (arrayRows I A) :=
  .send fun _ a => (j,a)

open scoped Classical in

def coeff (I : Slots) (g : I.GLQ) : Matrix I I ℚ :=
  Matrix.of fun i j => g (Pi.single j 1) i

theorem coeff_apply (I : Slots) (g : I.GLQ) [d : DecidableEq I] (i j) :
    coeff I g i j = g (Pi.single j 1) i := by
  cases Subsingleton.elim d (Classical.typeDecidableEq I)
  rfl

def Mat.mix (I : Slots) (g : I.GLQ) {A : Rows ι} : Mat (arrayRows I A) (arrayRows I A) :=
  (Mat.prod (Mat.const ι (coeff I g)) Mat.id)

def Tile.stack (X : Tile ι τ) (I : Slots) {A L} (x : I → X A L) : X (arrayRows I A) L :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => X.push (.slot I j) (x j))

def Tile.mix (X : Tile ι τ) (I : Slots) (g : I.GLQ) {A L} (x : X (arrayRows I A) L) :=
  X.push (.mix I g) x

variable [Nonempty ι]

abbrev realm (ι : Type 1) [Nonempty ι] (τ : Type) : Frame :=
  Mark.frame (Rows.frame ι) τ

abbrev row (A : Rows ι) (L : Layout τ) : realm ι τ := (A, L)

abbrev changeGate {A B : Rows ι} {L M : Layout τ} (g : A.Gate B) (r : L.Hom M) :
    (Frame.Gate _ (row A L) (row B M)) := (g,r)

abbrev Realizer (X : Tile ι τ) (W : Web (realm ι τ)) :=
  ∀ ⦃A L⦄, X A L → W (row A L)

abbrev Grading (W : Web (realm ι τ)) [Lat W] :=
  ∀ ⦃A B⦄, Bal A B → ∀ L, Moment.Split W (row (A.sum B) L) (row A L) (row B L)

variable (E : Env X)
variable {W : Web (realm ι τ)}

section
variable [Lat W]
variable (pt : Realizer X W) (s : Grading W)

def Shadow {A L} (y : W (row A L)) : Prop :=
  ∃ B, ∃ h : Bal A B, ∃ x : X (A.sum B) L, E.Gen x ∧ y = (s h L).proj (pt x)

def Packed {A L} (z : W (row A L)) : Prop :=
  ∃ C, ∃ h : Bal C A, ∃ y : W (row (C.sum A) L),
    z = (s h L).ker y ∧ Shadow E pt s y ∧ Shadow E pt s ((s h L).proj y)

structure Graded (s : Grading W) : Prop where
  sum {A B L} (h : Bal A B) {x : X A L} {y : X B L} (hx : E.Gen x) (hy : E.Gen y) :
    pt (X.sum x y) = (s h L).stack (pt x) (pt y)
  dense (A L) : Dense {z : W (row A L) | Packed E pt s z}

end

structure Aux (d : ∀ ⦃A L⦄, X A L → X A L → ℝ) : Prop where
  nonneg {A L} {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) : 0 ≤ d x y
  quad {A L} {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    d (X.ten x x) (X.ten y y) ^ 2 + d (X.ten x y) (X.ten y x) ^ 2 ≤ 4 * d x y ^ 2
  bound : ∃ K, 0 ≤ K ∧ ∀ ⦃A L⦄ ⦃x y : X A L⦄, E.Gen x → E.Gen y →
    E.rawHalf x y ≤ (d x y + K) ^ 2 / 2

def Controlled (pt : Realizer X W) : Prop :=
  ∀ ⦃A B Z L M N⦄ ⦃y : X B M⦄ ⦃z : X Z N⦄, E.Gen y → E.Boost z →
    ∀ (h g : (A.prod B).Gate (A.prod B)) ⦃k⦄,
      Simulation Z (fun f => X.push (.gate f) (X.ten y z) = X.ten y z) h g k →
      ∀ x : W (row A L),
        dist ((Web.ten _ x (pt y))) ((Web.act _ (changeGate g (.refl ((Layout.append L M)))) (((Web.ten _ x (pt y)))))) ≤
        k * dist ((Web.ten _ x (pt y))) ((Web.act _ (changeGate h (.refl ((Layout.append L M)))) (((Web.ten _ x (pt y))))))

def ActsThrough (X : Tile ι τ) (W : Web (realm ι τ)) : Prop :=
  ∀ (u : Filter ι) (L),
    (∀ {A B : Rows ι} (g h : A.Gate B), (∀ᶠ i in u, g i = h i) →
      ∀ x : X A L, X.push (.gate g) x = X.push (.gate h) x) →
    ∀ {A B : Rows ι} {M : Layout τ} (g h : A.Gate B), (∀ᶠ i in u, g i = h i) →
      ∀ (r : L.Hom M) (x : W (row A L)), (Web.act _ (changeGate g r) x) = (Web.act _ (changeGate h r) x)

structure Works [Lat W] [LooseData W] (pt : Realizer X W) : Prop where
  window : LooseWindow W
  fuseMix : FuseMix W
  actsThrough : ActsThrough X W

  origin (A L) : pt (X A L).o = 0
  mono {A L} {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) (h : x ≤ y) : pt x ≤ pt y
  lift {A L} {x : X A L} (hx : E.Gen x) (t) : pt (X.lift x t) = shift (pt x) t
  ten {A B L M} {x : X A L} {y : X B M} (hx : E.Gen x) (hy : E.Gen y) :
    pt (X.ten x y) = (Web.ten _ (pt x) (pt y))
  gate {A B L M} (g : Rows.Gate A B) (r : Hom L M) {x : X A L} (hx : E.Gen x) :
    pt (X.rel r (X.push (.gate g) x)) = (Web.act _ (changeGate g r) (pt x))
  gen_stack (I : Slots) {A L} (x : I → X A L) (hx : ∀ j, E.Gen (x j)) :
    E.Gen (X.stack I x)
  stack (I : Slots) {A L} (x : I → X A L) (hx : ∀ j, E.Gen (x j)) :
    pt (X.stack I x) = lstk I (fun j => pt (x j))
  gen_mix (I : Slots) {A L} (g : I.GLQ) {x : X (arrayRows I A) L} (hx : E.Gen x) :
    E.Gen (X.mix I g x)
  mix (I : Slots) {A L} (g : I.GLQ) {x : X (arrayRows I A) L} (hx : E.Gen x) :
    pt (X.mix I g x) = lmix I (A := row A L) g (pt x)

  length {A L} {x : X A L} (hx : E.Gen x) : len (pt x) = E.v x
  gap {A L} {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) (t) :
    call (pt x) (pt y) t ≤ E.rawCall x y t

  approx {A L} {x y : X A L} (hx : E.Gen x) (hy : E.Gen y)
      {r} (hr : dist (pt x) (pt y) ^ 2 / 2 < r) :
    ∃ d, Aux E d ∧ d x y ^ 2 / 2 < r
  graded : ∃ s : Grading W, Graded E pt s
  controlled : Controlled E pt

end Conjectures.Bsd.BookModel.PP

namespace Conjectures.Bsd.BookModel.PP
open Conjectures.Bsd.SeedC03.HeckeWeil.G Mark

class Goal : Prop where
  realizes {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ} (E : Env X) [E.Laws] :
    ∃ (W : Web (realm ι τ)) (_ : Lat W) (_ : AllTight W) (_ : Loose W),
      ∃ pt : Realizer X W, Works E pt

end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPGoal
