import Mathlib

/-!
Faithful plain-term signature export for RADCOM MRP root core
(MRP/{Amp,Bit,Catalytic,CatalyticMap,CatalyticUP,Correction,Fee,Gain,Grow,
Kernel,LowRank,Match,Pack,PackAPI,Projection,RightCost,Shear,SmallRank,Table}.lean;
19 root files, 3,376 lines).
Uses a disjoint MegaEcMrp.Sheet carrier so zero Arr.src_into or Sheet.Stack.plus
collision can occur with C04-C15 modules.
-/

noncomputable section

namespace Conjectures.Bsd.MegaEcMrp

universe u v

/-- Minimal faithful coherent sheet category interface for MRP. -/
structure MrpSheet where
  Ob : Type
  Arr : Type
  Cut : Type
  [lat : Lattice Cut]
  [bot : OrderBot Cut]
  src : Arr → Ob
  tgt : Arr → Ob
  idArr : Ob → Arr
  comp : Arr → Arr → Arr
  zeroArr : Ob → Ob → Arr
  addArr : Arr → Arr → Arr
  subArr : Arr → Arr → Arr
  mulOb : Ob → Ob → Ob
  unitOb : Ob
  mulArr : Arr → Arr → Arr
  full : Ob → Cut
  mulCut : Cut → Cut → Cut
  cross : Ob → Ob → Cut → Cut → Cut
  rk : Ob → ℝ
  lenArr : Arr → ℝ
  lenCut : Cut → ℝ
  im : Arr → Cut
  mapCut : Arr → Cut → Cut
  comapCut : Arr → Cut → Cut
  Iso : Arr → Prop
  Mono : Arr → Prop
  Epi : Arr → Prop
  ProjOn : Arr → Ob → Cut → Prop
  Proj : Arr → Ob → Prop
  sign : Arr → Arr
  Ab : Prop
  Tensor : Prop
  Rectangle : Prop
  Biexact : Prop
  Length : Prop
  Ranked : Prop
  Complete : Prop
  Reg : Prop
  PureRects : Prop
  ProductLength : Prop
  Linear : Prop
  Compatible : Prop
  Halves : Prop

namespace MrpSheet

variable (C : MrpSheet)

/-- Typed morphism predicate. -/
def Hom (f : C.Arr) (X Y : C.Ob) : Prop := C.src f = X ∧ C.tgt f = Y

/-- Catalytic amplification property (mirrors OAI MRP/Catalytic.lean). -/
def Catalytic : Prop :=
  ∀ a b : C.Arr, C.lenArr a = C.lenArr b →
    ∃ W : C.Ob, 0 < C.rk W ∧
      ∃ f : C.Arr, C.Hom f (C.mulOb (C.tgt a) W) (C.mulOb (C.src b) W) ∧
        C.lenArr (C.comp (C.mulArr b (C.idArr W)) (C.comp f (C.mulArr a (C.idArr W)))) =
          C.lenArr a * C.rk W

/-- Invertibility of two on every object (mirrors OAI MRP/Fee.lean class Halves). -/
def HalvesLaw : Prop :=
  ∀ X : C.Ob, ∃ h : C.Arr, C.Hom h X X ∧ C.addArr h h = C.idArr X

/-- Finite stack of summand objects with inclusion and projection arrows. -/
structure Stack (Λ : Type) where
  part : Λ → C.Ob
  total : C.Ob
  inc : Λ → C.Arr
  pr : Λ → C.Arr
  inc_hom (s : Λ) : C.Hom (inc s) (part s) total
  pr_hom (s : Λ) : C.Hom (pr s) total (part s)

/-- Slice presentation of a record subquotient. -/
structure Slice where
  host : C.Ob
  mid : C.Ob
  obj : C.Ob
  i : C.Arr
  p : C.Arr

/-- Slice validity predicate. -/
def Slice.Valid (S : C.Slice) : Prop :=
  C.Hom S.i S.mid S.host ∧ C.Hom S.p S.mid S.obj ∧ C.Mono S.i ∧ C.Epi S.p

/-- Upper cut of a slice. -/
def Slice.hi (S : C.Slice) : C.Cut := C.im S.i

/-- Lower cut of a slice (image of kernel of p). -/
def Slice.lo (S : C.Slice) : C.Cut := C.mapCut S.i (C.comapCut S.p (C.bot.bot))

/-- Pushforward of a cut through a slice. -/
def Slice.push (S : C.Slice) (U : C.Cut) : C.Cut := C.mapCut S.p (C.comapCut S.i U)

/-- External flag over an object. -/
structure Flag (X : C.Ob) where
  atCut : ℝ → C.Cut
  mono : letI := C.lat; Monotone atCut
  le_full (a : ℝ) : @LE.le C.Cut C.lat.toLE (atCut a) (C.full X)

end MrpSheet

namespace MRP

/-- Site pack pairing left and right objects (mirrors OAI MRP/Pack.lean). -/
structure Pack (C : MrpSheet) (I : Type u) (J : Type u := I) where
  l : I → C.Ob
  r : J → C.Ob

namespace Pack

variable {C : MrpSheet} {I J : Type u}

structure Live (P : Pack C I J) : Prop where
  l (i : I) : 0 < C.rk (P.l i)
  r (j : J) : 0 < C.rk (P.r j)

def mul (P Q : Pack C I J) : Pack C I J :=
  ⟨fun i => C.mulOb (P.l i) (Q.l i), fun j => C.mulOb (P.r j) (Q.r j)⟩

def obj (P : Pack C I J) (i : I) (j : J) : C.Ob := C.mulOb (P.l i) (P.r j)
def full (P : Pack C I J) (i : I) (j : J) : C.Cut := C.full (P.obj i j)

def cross (P : Pack C I J) (X : I → C.Cut) (Y : J → C.Cut) (i : I) (j : J) : C.Cut :=
  C.cross (P.l i) (P.r j) (X i) (Y j)

def leCut (_P : Pack C I J) (U V : I → J → C.Cut) : Prop :=
  ∀ i j, @LE.le C.Cut C.lat.toLE (U i j) (V i j)

def infCut (_P : Pack C I J) (U V : I → J → C.Cut) (i : I) (j : J) : C.Cut :=
  @Min.min C.Cut C.lat.toMin (U i j) (V i j)

/-- Intersection of at most `m` rectangle arrays. -/
inductive Simple (P : Pack C I J) : ℕ → (I → J → C.Cut) → Prop
  | full (m : ℕ) : Simple P m P.full
  | step {m : ℕ} {U : I → J → C.Cut} (h : Simple P m U)
      {X : I → C.Cut} {Y : J → C.Cut}
      (hx : ∀ i, @LE.le C.Cut C.lat.toLE (X i) (C.full (P.l i)))
      (hy : ∀ j, @LE.le C.Cut C.lat.toLE (Y j) (C.full (P.r j))) :
      Simple P (m + 1) (P.infCut U (P.cross X Y))

/-- Uniform relative approximation from above. -/
def Approx (P : Pack C I J) (m : ℕ) (δ : ℝ) (U : I → J → C.Cut) : Prop :=
  ∃ V, P.Simple m V ∧ P.leCut U V ∧
    ∀ i j, C.lenCut (V i j) ≤ C.lenCut (U i j) + δ * C.rk (P.obj i j)

/-- Array of automorphisms on all pair objects of a pack. -/
structure Auto (P : Pack C I I) (x : I → I → C.Arr) : Prop where
  typed (i j : I) : C.Hom (x i j) (P.obj i j) (P.obj i j)
  iso (i j : I) : C.Iso (x i j)

/-- Amplification of a cut array by a secondary pack `Q`. -/
def amp (_P Q : Pack C I I) (U : I → I → C.Cut) (i j : I) : C.Cut :=
  C.mulCut (U i j) (Q.full i j)

end Pack

/-- Array fee with communication bound `b` (mirrors OAI MRP/Fee.lean). -/
structure Fee (C : MrpSheet) (I : Type u) [Fintype I] (b : ℝ) where
  val : Pack C I I → (I → I → C.Arr) → ℝ
  bit : Pack C I I
  link (P Q : Pack C I I) (i j : I) : C.Arr
  i0 (P : Pack C I I) (i j : I) : C.Arr
  p1 (P : Pack C I I) (i j : I) : C.Arr
  nonneg {P : Pack C I I} {x} : P.Live → P.Auto x → 0 ≤ val P x
  triangle {P : Pack C I I} {x y} : P.Live → P.Auto x → P.Auto y →
    val P (fun i j => C.comp (x i j) (y i j)) ≤ val P x + val P y
  left {P : Pack C I I} {u : I → C.Arr} : P.Live →
    (∀ i, C.Hom (u i) (P.l i) (P.l i)) → (∀ i, C.Iso (u i)) →
    val P (fun i j => C.mulArr (u i) (C.idArr (P.r j))) = 0
  quadr {P : Pack C I I} {x y y'} : P.Live → P.Auto x → P.Auto y → P.Auto y' →
    (∀ i j, C.comp (y i j) (x i j) = C.comp (x i j) (y i j)) →
    (∀ i j, C.comp (y' i j) (y i j) = C.idArr (P.obj i j)) →
    (val P (fun i j => C.comp (x i j) (y i j))) ^ 2 +
      (val P (fun i j => C.comp (x i j) (y' i j))) ^ 2 ≤
      2 * (val P x ^ 2 + val P y ^ 2)
  amplify {P Q : Pack C I I} {x y} : P.Live → Q.Live → P.Auto x → (P.mul Q).Auto y →
    (∀ i j, C.comp (y i j) (link P Q i j) =
      C.comp (link P Q i j) (C.mulArr (x i j) (C.idArr (Q.obj i j)))) →
    val (P.mul Q) y = val P x
  triangular {P : Pack C I I} {x y} : P.Live → P.Auto x → (P.mul bit).Auto y →
    (∀ i j, C.comp (y i j) (i0 P i j) = C.comp (i0 P i j) (x i j)) →
    (∀ i j, C.comp (p1 P i j) (y i j) = C.comp (x i j) (p1 P i j)) →
    val P x ≤ val (P.mul bit) y
  row {P : Pack C I I} {x} (i0Idx : I) {δ : ℝ} : P.Live → P.Auto x → 0 ≤ δ →
    (∀ i, i ≠ i0Idx → ∀ j, x i j = C.idArr (P.obj i j)) →
    (∀ j, C.lenArr (C.subArr (x i0Idx j) (C.idArr (P.obj i0Idx j))) ≤ δ * C.rk (P.obj i0Idx j)) →
    val P x ^ 2 ≤ δ / Fintype.card I
  controlled {P : Pack C I I} {p q : I → C.Arr} : P.Live →
    (∀ i, C.Proj (p i) (P.l i)) → (∀ j, C.Proj (q j) (P.r j)) →
    val P (fun i j => C.sign (C.mulArr (p i) (q j))) ≤ b

/-- Sign fees for masking a projector by arbitrary bits on either side. -/
structure Fee.Light {C : MrpSheet} {I : Type u} [Fintype I] {b : ℝ}
    (F : Fee C I b) (P : Pack C I I) (p : I → I → C.Arr) (ε : ℝ) : Prop where
  l (u : I → Bool) :
    F.val P (fun i j => if u i then C.sign (p i j) else C.idArr (P.obj i j)) ≤ ε
  r (u : I → Bool) :
    F.val P (fun i j => if u j then C.sign (p i j) else C.idArr (P.obj i j)) ≤ ε

/-- Relative small-rank predicate on a pair array (MRP/SmallRank.lean). -/
def SmallRank {C : MrpSheet} {I : Type u} (P : Pack C I I) (x : I → I → C.Arr) (δ : ℝ) : Prop :=
  ∀ i j, C.lenArr (x i j) ≤ δ * C.rk (P.obj i j)

/-- Small-rank shear sign-fee bound stage (MRP/{SmallRank,Shear,Gain,Grow,Kernel}.lean). -/
class SmallRankLaws : Prop where
  shear_bound {C : MrpSheet} {I : Type u} [Fintype I] {b : ℝ}
      (F : Fee C I b) {P : Pack C I I} {x y : I → I → C.Arr} {δ : ℝ} :
      C.Length → C.Rectangle → C.ProductLength →
      P.Live → 0 ≤ δ → SmallRank P x δ → (P.mul F.bit).Auto y →
      (∀ i j, C.lenArr (C.subArr (y i j) (C.idArr ((P.mul F.bit).obj i j))) = C.lenArr (x i j)) →
      F.val (P.mul F.bit) y ≤ Real.sqrt δ

/-- Low-rank matching and right-cost reduction stage (MRP/{LowRank,Match,RightCost,Correction,Table}.lean). -/
class LowRankLaws : Prop where
  match_approx (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ,
      ∃ b : ℝ, 0 < b ∧
        ∀ (C : MrpSheet), C.Ab → C.Tensor → C.Rectangle → C.Biexact →
          C.Length → C.Ranked → C.ProductLength → C.Catalytic → C.HalvesLaw →
          ∀ {I : Type u} [Fintype I] [Nonempty I]
            (_F : Fee C I b) {P : Pack C I I} {U V : I → I → C.Cut},
            P.Live → P.leCut U V → P.Approx m δ U → P.Approx m δ V →
            ∃ Q : Pack C I I, Q.Live ∧
              ∃ p q : I → I → C.Arr,
                (∀ i j, C.ProjOn (p i j) ((P.mul Q).obj i j) (P.amp Q U i j)) ∧
                (∀ i j, C.ProjOn (q i j) ((P.mul Q).obj i j) (P.amp Q V i j))

/-- Record projector sign estimate (mirrors OAI MRP/Fee.lean def Projection). -/
def Projection : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ,
      ∃ b : ℝ, 0 < b ∧
      ∀ (C : MrpSheet), C.Ab → C.Tensor → C.Rectangle → C.Biexact →
        C.Length → C.Ranked → C.ProductLength → C.Catalytic → C.HalvesLaw →
        ∀ {I : Type u} [Fintype I] [Nonempty I]
          (F : Fee C I b) {P : Pack C I I} {U V : I → I → C.Cut},
          P.Live → P.leCut U V → P.Approx m δ U → P.Approx m δ V →
          ∃ Q : Pack C I I, Q.Live ∧
            ∃ p q : I → I → C.Arr,
              (∀ i j, C.ProjOn (p i j) ((P.mul Q).obj i j) (P.amp Q U i j)) ∧
              (∀ i j, C.ProjOn (q i j) ((P.mul Q).obj i j) (P.amp Q V i j)) ∧
              (∀ i j, C.comp (p i j) (q i j) = p i j) ∧
              F.Light (P.mul Q) p ε ∧ F.Light (P.mul Q) q ε

/-- Class wrapper for MRP projection milestone. -/
class ProjectionStage : Prop where
  projection : Projection.{u}

end MRP

end Conjectures.Bsd.MegaEcMrp
