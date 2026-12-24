import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H01_Common

/-!
Faithful explicit signature export for `Sheet.AbelTheory`, `Carpet.SimulationTheory`,
and `Carpet.RealizationTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`Cat/Abel/Spec.lean`, `Cat/Builder/{SeedBasic,PreaddPlus,Seed,Display,Wires,Relates,Whiskering}.lean`,
`C03/Carpet/{Defs,Standard,Render,Simulate/Spec,Realization}.lean`.
-/
noncomputable section
universe u v w
namespace Conjectures.Bsd.RadcomMegaC09C10
open Filter Set Topology
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomMegaC09C10.SheetMap

namespace SheetAbel

/-- Existence and universal properties of abelizations of sheets (`Cat/Abel/Spec.lean:11`). -/
class AbelTheory : Prop where
  abel (C : Sheet) :
    ∃ (D : Sheet) (_ : D.Ab) (j : C.Map D) (_ : j.Total) (_ : j.PP),
      j.Embeds ∧ Spans j ∧ j.StrictAdd ∧ Function.Injective j.ob
  tensor (C : Sheet) [C.Tensor] [C.Rectangle] [C.FlatRects] :
    ∃ (D : Sheet) (_ : D.Ab) (_ : D.Tensor) (_ : D.Rectangle)
      (_ : D.RightExact) (j : C.Map D) (_ : j.Total) (_ : j.PP) (_ : j.Sym),
      j.Embeds ∧ Spans j ∧ j.StrictAdd ∧ j.StrictMul ∧ j.Rect ∧
      FlatImage j ∧ Function.Injective j.ob ∧ (C.PureRects → D.Biexact)
  extend {C D E : Sheet} [D.Ab] [E.Ab]
      (j : C.Map D) [j.PP] [j.Embeds] [Spans j] (F : C.Map E) [F.PP]
      (inj : Set.InjOn j.ob {X | j.Dom X})
      (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X) :
    ∃ (H : D.Map E) (_ : H.Total) (_ : H.PP), ExtendsAlong H j F
  extend_sym {C D E : Sheet} [C.Tensor] [C.Rectangle]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.RightExact]
      [E.Ab] [E.Tensor] [E.Rectangle] [E.RightExact]
      {j : C.Map D} [j.PP] [j.Embeds] [Spans j] [j.Sym] [j.Rect] [FlatImage j]
      {F : C.Map E} [F.PP] [F.Sym] [F.Rect] [FlatImage F]
      {H : D.Map E} [H.Total] [H.PP] (h : ExtendsAlong H j F) :
    ∃ (_ : H.Sym), ExtendsSymAlong H j F
  extend_iso {C D E : Sheet} [D.Ab] [E.Ab]
      {j : C.Map D} [j.PP] [j.Embeds] [Spans j]
      {H K : D.Map E} [H.Total] [H.PP] [K.Total] [K.PP]
      {a : C.Ob → E.Arr} (h : GeneratorIso j H K a) :
    ∃ η : H.Trans K, η.IsIso ∧ ∀ X, j.Dom X → η.app (j.ob X) = a X
  trans_ext {C D E : Sheet}
      (j : C.Map D) [Spans j]
      {H K : D.Map E} [H.Total] [H.PP] [K.Total] [K.PP]
      {η θ : H.Trans K}
      (h : ∀ X, j.Dom X → η.app (j.ob X) = θ.app (j.ob X)) : η = θ
  monoidal {C D E : Sheet}
      [D.Tensor] [D.RightExact] [E.Tensor]
      (j : C.Map D) [Spans j] [FlatImage j]
      {H K : D.Map E} [H.Total] [H.PP] [H.Sym] [K.Total] [K.PP] [K.Sym]
      (η : H.Trans K)
      (unit : Arr.comp K.unit (η.app 1) = H.unit)
      (split : ∀ X Y, j.Dom X → j.Dom Y →
        Arr.comp (K.split (j.ob X) (j.ob Y)) (η.app (j.ob X * j.ob Y)) =
        Arr.comp (η.app (j.ob X) * η.app (j.ob Y)) (H.split (j.ob X) (j.ob Y))) :
    η.Monoidal
  charge {C D : Sheet} [D.Ab]
      (j : C.Map D) [j.PP] [j.Embeds] [Spans j] (q : C.Charge) :
    ∃! r : D.Charge, j.Preserves q r
  length {C D : Sheet} [D.Ab] [C.Length]
      (j : C.Map D) [j.PP] [j.Embeds] [Spans j] :
    ∃ (_ : D.Length), j.LengthPreserving
  ranked {C D : Sheet} [D.Ab] [C.Length] [D.Length]
      (j : C.Map D) [j.PP] [j.Embeds] [Spans j] [j.LengthPreserving]
      [C.Ranked] : D.Ranked
  complete {C D : Sheet} [D.Ab] [C.Length] [D.Length]
      (j : C.Map D) [j.PP] [j.Embeds] [Spans j] [j.LengthPreserving]
      [C.Complete] : D.Complete
  product_length {C D : Sheet} [D.Ab]
      [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
      [D.Tensor] [D.Rectangle] [D.Length] [D.Biexact]
      (j : C.Map D) [j.PP] [j.Embeds] [Spans j]
      [j.Sym] [j.Rect] [j.LengthPreserving] :
    D.ProductLength

end SheetAbel

namespace Builder

/-- Preadditive category with chosen biproducts (`Cat/Builder/SeedBasic.lean`). -/
structure Preadd (O : Type u) (Hom : O → O → Type v) [∀ A B, AddCommGroup (Hom A B)] where
  id (A : O) : Hom A A
  comp {A B C : O} : Hom B C → Hom A B → Hom A C
  plus : O → O → O
  inl (A B : O) : Hom A (plus A B)
  inr (A B : O) : Hom B (plus A B)
  fst (A B : O) : Hom (plus A B) A
  snd (A B : O) : Hom (plus A B) B
  id_comp {A B} (f : Hom A B) : comp (id B) f = f
  comp_id {A B} (f : Hom A B) : comp f (id A) = f
  comp_assoc {A B C D} (f : Hom C D) (g : Hom B C) (h : Hom A B) :
    comp (comp f g) h = comp f (comp g h)
  comp_add {A B C} (h : Hom B C) (f g : Hom A B) : comp h (f + g) = comp h f + comp h g
  compose_sum {A B C} (f g : Hom B C) (h : Hom A B) : comp (f + g) h = comp f h + comp g h
  fst_inl (A B) : comp (fst A B) (inl A B) = id A
  fst_inr (A B) : comp (fst A B) (inr A B) = 0
  snd_inl (A B) : comp (snd A B) (inl A B) = 0
  snd_inr (A B) : comp (snd A B) (inr A B) = id B
  biprod (A B) : comp (inl A B) (fst A B) + comp (inr A B) (snd A B) = id (plus A B)

namespace Preadd
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)] (P : Preadd O Hom)
variable {A B C D : O}

def pair (f : Hom C A) (g : Hom C B) : Hom C (P.plus A B) :=
  P.comp (P.inl A B) f + P.comp (P.inr A B) g

def copair (f : Hom A C) (g : Hom B C) : Hom (P.plus A B) C :=
  P.comp f (P.fst A B) + P.comp g (P.snd A B)

def plusMap (f : Hom A C) (g : Hom B D) : Hom (P.plus A B) (P.plus C D) :=
  P.pair (P.comp f (P.fst A B)) (P.comp g (P.snd A B))

def transport {A B : O} (h : A = B) : Hom A B := h ▸ P.id A

end Preadd

/-- Modular-lattice action of a preadditive wiring category (`Cat/Builder/Seed.lean`). -/
structure Seed {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
    (P : Preadd O Hom) (Cut : O → Type w) [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)] where
  map {A B} : Hom A B → Cut A → Cut B
  comap {A B} : Hom A B → Cut B → Cut A
  map_id {A} (u : Cut A) : map (P.id A) u = u
  map_comp {A B D} (g : Hom B D) (f : Hom A B) (u : Cut A) :
    map (P.comp g f) u = map g (map f u)
  comap_comp {A B D} (g : Hom B D) (f : Hom A B) (v : Cut D) :
    comap (P.comp g f) v = comap f (comap g v)
  map_bot {A B} (f : Hom A B) : map f ⊥ = ⊥
  map_sup {A B} (f : Hom A B) (u v : Cut A) : map f (u ⊔ v) = map f u ⊔ map f v
  comap_top {A B} (f : Hom A B) : comap f ⊤ = ⊤
  comap_inf {A B} (f : Hom A B) (u v : Cut B) : comap f (u ⊓ v) = comap f u ⊓ comap f v
  galois {A B} (f : Hom A B) (u : Cut A) (v : Cut B) : map f u ≤ v ↔ u ≤ comap f v
  map_comap {A B} (f : Hom A B) (v : Cut B) : map f (comap f v) = v ⊓ map f ⊤
  comap_map {A B} (f : Hom A B) (u : Cut A) : comap f (map f u) = u ⊔ comap f ⊥
  map_add_le {A B} (f g : Hom A B) (u : Cut A) : map (f + g) u ≤ map f u ⊔ map g u
  map_neg {A B} (f : Hom A B) (u : Cut A) : map (-f) u = map f u
  map_zero {A B} (u : Cut A) : map (0 : Hom A B) u = ⊥
  comap_zero {A B} (v : Cut B) : comap (0 : Hom A B) v = ⊤
  map_inl_top (A B) : map (P.inl A B) ⊤ = comap (P.snd A B) ⊥
  map_inr_top (A B) : map (P.inr A B) ⊤ = comap (P.fst A B) ⊥
  comap_inl_bot (A B) : comap (P.inl A B) ⊥ = ⊥
  comap_inr_bot (A B) : comap (P.inr A B) ⊥ = ⊥
  map_fst_top (A B) : map (P.fst A B) ⊤ = ⊤
  map_snd_top (A B) : map (P.snd A B) ⊤ = ⊤

namespace Seed

/-- Exact action of a seed on a sheet (`Cat/Builder/Display.lean:29`). -/
structure Display {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
    {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
    (s : Seed P Cut) (C : Sheet) where
  obj : O → C.Ob
  arr {A B} : Hom A B → C.Arr
  cut {A} : Cut A → C.Cut
  arr_on {A B} (f : Hom A B) : Arr.On (arr f) (obj A) (obj B)
  arr_id (A) : arr (P.id A) = (obj A).id
  arr_comp {A B D} (g : Hom B D) (f : Hom A B) : arr (P.comp g f) = Arr.comp (arr g) (arr f)
  arr_add {A B} (f g : Hom A B) : arr (f + g) = arr f + arr g
  cut_top (A) : cut (⊤ : Cut A) = (obj A).full
  cut_bot (A) : cut (⊥ : Cut A) = ⊥
  cut_inf {A} (u v : Cut A) : cut (u ⊓ v) = cut u ⊓ cut v
  cut_map {A B} (f : Hom A B) (u) : cut (s.map f u) = (arr f).map (cut u)
  cut_comap {A B} (f : Hom A B) (v) : cut (s.comap f v) = (arr f).comap (cut v)

namespace Display
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut} {C D : Sheet} (F : Display s C) (G : Display s D)

structure Strict : Prop where
  obj_plus (A B) : F.obj (P.plus A B) = Ob.plus (F.obj A) (F.obj B)
  arr_inl (A B) : F.arr (P.inl A B) = (F.obj A).inl (F.obj B)
  arr_inr (A B) : F.arr (P.inr A B) = (F.obj A).inr (F.obj B)
  arr_fst (A B) : F.arr (P.fst A B) = (F.obj A).fst (F.obj B)
  arr_snd (A B) : F.arr (P.snd A B) = (F.obj A).snd (F.obj B)

structure ExactCopy : Prop where
  cut_le {A} (u v : Cut A) : F.cut u ≤ F.cut v ↔ u ≤ v
  cut_surj {A} {U} (h : U ≤ (F.obj A).full) : ∃ u : Cut A, F.cut u = U

structure Simulation : Prop extends F.Strict, F.ExactCopy where
  obj_bij : Function.Bijective F.obj

/-- Comparison of displays via a PP map (`Cat/Builder/Relates.lean:25`). -/
structure Relates (H : C.Map D) [H.PP] : Prop where
  ob (A) : H.ob (F.obj A) = G.obj A
  arr {A B} (f : Hom A B) : H.arr (F.arr f) = G.arr f
  cut {A} (u : Cut A) : H.cut (F.cut u) = G.cut u

end Display
end Seed
end Builder

/-- Underlying data of a strict symmetric monoidal additive studio (`C03/Carpet/Defs.lean:12`). -/
structure StudioData where
  Obj : Type 1
  objMonoid : Monoid Obj
  Hom : Obj → Obj → Type 1
  homGroup : ∀ A B, AddCommGroup (Hom A B)

local instance (S : StudioData) : Monoid S.Obj := S.objMonoid
local instance (S : StudioData) (A B : S.Obj) : AddCommGroup (S.Hom A B) := S.homGroup A B

/-- Strict symmetric monoidal additive category (`C03/Carpet/Defs.lean:22`). -/
structure Studio extends StudioData, Builder.Preadd Obj Hom where
  zero : Obj
  tensor {A B C D} : Hom A C → Hom B D → Hom (A * B) (C * D)
  braid (A B) : Hom (A * B) (B * A)
  id_zero : id zero = 0
  tensor_id (A B) : tensor (id A) (id B) = id (A * B)
  tensor_comp {A B C D E F}
      (f : Hom C E) (g : Hom D F) (h : Hom A C) (k : Hom B D) :
    tensor (comp f h) (comp g k) = comp (tensor f g) (tensor h k)
  tensor_add {A B C D} (f : Hom A C) (g h : Hom B D) :
    tensor f (g + h) = tensor f g + tensor f h
  tensor_one {A B} (f : Hom A B) :
    comp (toPreadd.transport (mul_one B)) (tensor f (id 1)) =
      comp f (toPreadd.transport (mul_one A))
  one_tensor {A B} (f : Hom A B) :
    comp (toPreadd.transport (one_mul B)) (tensor (id 1) f) =
      comp f (toPreadd.transport (one_mul A))
  tensor_assoc {A B C D E F} (f : Hom A D) (g : Hom B E) (h : Hom C F) :
    comp (toPreadd.transport (mul_assoc D E F)) (tensor (tensor f g) h) =
      comp (tensor f (tensor g h)) (toPreadd.transport (mul_assoc A B C))
  braid_braid (A B) : comp (braid B A) (braid A B) = id (A * B)
  braid_nat {A B C D} (f : Hom A C) (g : Hom B D) :
    comp (braid C D) (tensor f g) = comp (tensor g f) (braid A B)
  braid_mul (A B C) :
    braid (A * B) C =
      comp (toPreadd.transport (mul_assoc C A B))
        (comp (tensor (braid A C) (id B))
          (comp (toPreadd.transport (mul_assoc A C B).symm)
            (comp (tensor (id A) (braid B C))
              (toPreadd.transport (mul_assoc A B C)))))

namespace Studio
variable (S : Studio) {A B C : S.Obj}
def whisker (H : S.Obj) (f : S.Hom A B) := S.tensor (S.id H) f
def IsIso (f : S.Hom A B) : Prop :=
  ∃ g, S.comp g f = S.id A ∧ S.comp f g = S.id B
def flip (A B : S.Obj) : S.Hom (S.plus A B) (S.plus B A) :=
  S.copair (S.inr B A) (S.inl B A)
def plusAssoc (A B C : S.Obj) : S.Hom (S.plus (S.plus A B) C) (S.plus A (S.plus B C)) :=
  S.copair
    (S.copair (S.inl _ _) (S.comp (S.inr _ _) (S.inl _ _)))
    (S.comp (S.inr _ _) (S.inr _ _))
def tailFlip (A B C : S.Obj) : S.Hom (S.plus A (S.plus B C)) (S.plus A (S.plus C B)) :=
  S.plusMap (S.id A) (S.flip B C)
def disLeft (A B C : S.Obj) : S.Hom (S.plus (A * B) (A * C)) (A * S.plus B C) :=
  S.copair (S.whisker A (S.inl B C)) (S.whisker A (S.inr B C))
def disRight (A B C : S.Obj) : S.Hom (S.plus (A * C) (B * C)) (S.plus A B * C) :=
  S.copair (S.tensor (S.inl A B) (S.id C)) (S.tensor (S.inr A B) (S.id C))
end Studio

/-- Ranked modular lattice bundle on a studio (`C03/Carpet/Defs.lean:64`). -/
class RankLat (L : Type*) extends Lattice L, BoundedOrder L, Len L, MetricSpace L where
  len_bot : len (⊥ : L) = 0
  len_mono {x y : L} : x ≤ y → len x ≤ len y
  len_mod (x y : L) : len (x ⊔ y) + len (x ⊓ y) = len x + len y
  dist_eq (x y : L) : dist x y = (len (x ⊔ y) - len x) + (len (x ⊔ y) - len y)

structure CarpetData (S : Studio) where
  Cut : S.Obj → Type 1
  rankLat : ∀ A, RankLat (Cut A)

local instance (S : Studio) (P : CarpetData S) (A : S.Obj) : RankLat (P.Cut A) := P.rankLat A

/-- Lattices with degree and an action of the wiring category (`C03/Carpet/Defs.lean:71`). -/
structure Carpet (S : Studio) extends CarpetData S, Builder.Seed S.toPreadd Cut where
  right {A} (x : Cut A) (B : S.Obj) : Cut (A * B)
  D (A) : Deg (Cut A) ℝ
  full (A) : (D A).Full
  rank_nullity {A B} (f : S.Hom A B) (x y) :
    len x - len (x ⊓ comap f y) = len (map f x) - len (map f x ⊓ y)
  rk_one : len (⊤ : Cut 1) = 1
  len_right {A} (x : Cut A) (B) : len (right x B) = len x * len (⊤ : Cut B)
  right_top (A B) : right (⊤ : Cut A) B = ⊤
  right_sup {A} (x y : Cut A) (B) : right (x ⊔ y) B = right x B ⊔ right y B
  right_one {A} (x : Cut A) : map (S.transport (mul_one A)) (right x 1) = x
  right_mul {A} (x : Cut A) (B C) :
    map (S.transport (mul_assoc A B C)) (right (right x B) C) = right x (B * C)
  right_map {A B} (f : S.Hom A B) (x) (C) :
    right (map f x) C = map (S.tensor f (S.id C)) (right x C)
  map_whisker_right_le {A B C} (x : Cut A) (g : S.Hom B C) :
    map (S.whisker A g) (right x B) ≤ right x C

namespace Carpet
variable {S : Studio} (P : Carpet S)

abbrev Reg {A} (x : P.Cut A) := (P.D A).Reg x
abbrev deg {A} (x : P.Cut A) := (P.D A).deg x
abbrev rk (A : S.Obj) := len (⊤ : P.Cut A)
abbrev total (A : S.Obj) := P.deg (⊤ : P.Cut A)

def graph {A B} (f : S.Hom A B) : P.Cut (S.plus A B) :=
  P.map (S.pair (S.id A) f) ⊤
def block {A B C} (i : S.Hom A C) (j : S.Hom B C) (x : P.Cut A) (y : P.Cut B) :=
  P.map i x ⊔ P.map j y
def left (A : S.Obj) {B} (y : P.Cut B) := P.map (S.braid B A) (P.right y A)
def box {A B} (x : P.Cut A) (y : P.Cut B) := P.right x B ⊓ P.left A y

structure Split {A B C} (i : S.Hom A C) (j : S.Hom B C) : Prop where
  reg (x y) : P.Reg (P.block i j x y) ↔ P.Reg x ∧ P.Reg y
  deg {x : P.Cut A} {y : P.Cut B} : P.Reg x → P.Reg y →
    P.deg (P.block i j x y) = P.deg x + P.deg y

structure Pure : Prop where
  len_box {A B} (x : P.Cut A) (y : P.Cut B) :
    len (P.box x y) = len x * len y

structure Grid : Prop where
  reg_box {A B} {x : P.Cut A} {y : P.Cut B} :
    P.Reg x → P.Reg y → P.Reg (P.box x y)
  deg_box {A B} {x : P.Cut A} {y : P.Cut B} :
    P.Reg x → P.Reg y → P.deg (P.box x y) = P.deg x * len y + len x * P.deg y
  deg_cylinders {A B} {x : P.Cut A} {y : P.Cut B} :
    P.Reg x → P.Reg y →
    P.deg (P.right x B ⊔ P.left A y) =
      P.deg (P.right x B) + P.deg (P.left A y) - P.deg (P.box x y)

def elbow {A B} (x x' : P.Cut A) (y y' : P.Cut B) :=
  P.box x y' ⊔ P.box x' y
local instance {A} (x y : P.Cut A) : Len (Set.Icc x y) := ⟨fun z => len z.val - len x⟩
abbrev slopes {A} (x y : P.Cut A) : SeedC03.SLaw := ((P.D A).interval x y).slope

structure Upper : Prop where
  convol {A B} {x x' : P.Cut A} {y y' : P.Cut B} :
    P.Reg x → P.Reg x' → x ≤ x' → P.Reg y → P.Reg y' → y ≤ y' →
    (P.slopes (P.elbow x x' y y') (P.box x' y')).CallLE
      (P.slopes x x' * P.slopes y y')

/-- Realizing a carpet by a tensor-compatible display (`C03/Carpet/Simulate/Spec.lean:18`). -/
structure Realizes {C : Sheet} (F : P.toSeed.Display C) [C.Tensor] [C.Rectangle] : Prop where
  obj_one : F.obj 1 = 1
  obj_mul (A B) : F.obj (A * B) = F.obj A * F.obj B
  arr_braid (A B) : F.arr (S.braid A B) = (F.obj A).swap (F.obj B)
  arr_tensor {A B C D} (f : S.Hom A B) (g : S.Hom C D) :
    F.arr (S.tensor f g) = F.arr f * F.arr g
  cut_right {A} (x : P.Cut A) (B) :
    F.cut (P.right x B) = F.cut x * (F.obj B).full

def PreservesLen {C : Sheet} (F : P.toSeed.Display C) [C.Length] : Prop :=
  ∀ ⦃A⦄ (x : P.Cut A), len (F.cut x) = len x

def HasSimulation : Prop :=
  ∃ (C : Sheet) (_ : C.Tensor) (_ : C.Rectangle) (_ : C.Length)
    (F : P.toSeed.Display C),
    C.PureRects ∧ C.Complete ∧ C.ProductLength ∧
    F.Simulation ∧ F.obj S.zero = 0 ∧ P.Realizes F ∧ P.PreservesLen F

def Universal : Prop :=
  ∀ {C D : Sheet}
    [C.Tensor] [C.Rectangle] [C.PureRects] [D.Tensor] [D.Rectangle] [D.PureRects]
    (F : P.toSeed.Display C) (G : P.toSeed.Display D),
    F.Simulation → P.Realizes F → P.Realizes G →
      ∃ (H : C.Map D) (_ : H.PP) (_ : H.Sym),
        H.Total ∧ H.StrictMul ∧ H.Rect ∧ F.Relates G H

/-- Carpet simulation theory (`C03/Carpet/Simulate/Spec.lean:48`). -/
class SimulationTheory : Prop where
  simulation {S : Studio} (P : Carpet S) : P.Pure → P.HasSimulation
  universal {S : Studio} (P : Carpet S) : P.Universal

/-- Integral wire test (`C03/Carpet/Standard.lean:39`). -/
structure Integral {A B} (f : S.Hom A B) : Prop where
  reg : P.Reg (P.graph f)
  le : P.total A ≤ P.deg (P.graph f)

structure Standard : Prop where
  id (A) : P.Integral (S.id A)
  flip (A B) : P.Integral (S.flip A B)
  plusAssoc (A B C) : P.Integral (S.plusAssoc A B C)
  tailFlip (A B C) : P.Integral (S.tailFlip A B C)
  braid (A B) : P.Integral (S.braid A B)
  disLeft (A B C) : P.Integral (S.disLeft A B C)
  disRight (A B C) : P.Integral (S.disRight A B C)

structure Ready : Prop extends P.Pure, P.Grid, P.Standard where
  split (A B) : P.Split (S.inl A B) (S.inr A B)
  dense (A) : Dense {x : P.Cut A | P.Reg x}

/-- Generic fibers of a carpet realization (`C03/Carpet/Render.lean:20`). -/
structure Render (P : Carpet S) (G : Sheet) [G.Tensor] [G.Rectangle] [G.Length] where
  Link : S.Obj → Type 1
  ob {A} : Link A → G.Ob
  arr {A B} : Link A → Link B → S.Hom A B → G.Arr
  cut {A} : Link A → P.Cut A → G.Cut
  pick (A) : Link A
  zero : Link S.zero
  one : Link 1
  plus {A B} : Link A → Link B → Link (S.plus A B)
  mul {A B} : Link A → Link B → Link (A * B)
  ob_zero : ob zero = 0
  ob_one : ob one = 1
  ob_plus {A B} (l : Link A) (m : Link B) : ob (plus l m) = Ob.plus (ob l) (ob m)
  ob_mul {A B} (l : Link A) (m : Link B) : ob (mul l m) = ob l * ob m
  ext_link {A} {l m : Link A} : arr l m (S.id A) = (ob l).id → l = m
  lift_iso {A} (l : Link A) (g : G.Arr) :
    g.Iso → g.src = ob l → ∃ m, arr l m (S.id A) = g
  arr_on {A B} (l : Link A) (m : Link B) (f) : Arr.On (arr l m f) (ob l) (ob m)
  arr_id {A} (l : Link A) : arr l l (S.id A) = (ob l).id
  arr_comp {A B C} (m : Link B) (l : Link A) (n : Link C)
      (g : S.Hom B C) (f : S.Hom A B) :
    arr l n (S.comp g f) = Arr.comp (arr m n g) (arr l m f)
  arr_add {A B} (l : Link A) (m : Link B) (f g) :
    arr l m (f + g) = arr l m f + arr l m g
  arr_inl {A B} (l : Link A) (m : Link B) :
    arr l (plus l m) (S.inl A B) = (ob l).inl (ob m)
  arr_inr {A B} (l : Link A) (m : Link B) :
    arr m (plus l m) (S.inr A B) = (ob l).inr (ob m)
  arr_tensor {A B C D} (l : Link A) (m : Link B) (n : Link C) (p : Link D) (f g) :
    arr (mul l m) (mul n p) (S.tensor f g) = arr l n f * arr m p g
  arr_braid {A B} (l : Link A) (m : Link B) :
    arr (mul l m) (mul m l) (S.braid A B) = (ob l).swap (ob m)
  coherence_one_mul {A} (l : Link A) :
    arr (mul one l) l (S.transport (one_mul A)) = (ob l).id
  coherence_mul_one {A} (l : Link A) :
    arr (mul l one) l (S.transport (mul_one A)) = (ob l).id
  coherence_mul_assoc {A B C} (l : Link A) (m : Link B) (n : Link C) :
    arr (mul (mul l m) n) (mul l (mul m n)) (S.transport (mul_assoc A B C)) =
      (ob l * ob m * ob n).id
  cut_top {A} (l : Link A) : cut l ⊤ = (ob l).full
  cut_le_cut {A} (l : Link A) (x y) : cut l x ≤ cut l y ↔ x ≤ y
  cut_surj {A} (l : Link A) {u} : u ≤ (ob l).full → ∃ x, cut l x = u
  len_cut {A} (l : Link A) (x) : len (cut l x) = len x
  cut_map {A B} (l : Link A) (m : Link B) (f : S.Hom A B) (x) :
    cut m (P.map f x) = (arr l m f).map (cut l x)
  cut_box {A B} (l : Link A) (m : Link B) (x y) :
    cut (mul l m) (P.box x y) = cut l x * cut m y

/-- Coherent realization of a carpet (`C03/Carpet/Realization.lean:13`). -/
structure Realization (P : Carpet S) (W : SeedC03.Coh) extends Render P W.G where
  bun {A} : Link A → W.C.Ob
  bundle {A} (l : Link A) : W.Bundle (bun l)
  eta {A} (l : Link A) : W.η.ob (bun l) = ob l
  bun_zero : bun zero = 0
  bun_one : bun one = 1
  bun_plus {A B} (l : Link A) (m : Link B) : bun (plus l m) = Ob.plus (bun l) (bun m)
  bun_mul {A B} (l : Link A) (m : Link B) : bun (mul l m) = bun l * bun m
  d {A} (l : Link A) : W.d (bun l) = P.total A
  reg {A} (l : Link A) (x) : W.Reg (bun l) (cut l x) ↔ P.Reg x
  deg {A} (l : Link A) {x} : P.Reg x → W.deg (bun l) (cut l x) = P.deg x
  integral {A B} (l : Link A) (m : Link B) (f) :
    W.Integral (bun l) (bun m) (arr l m f) ↔ P.Integral f

def Render.Generated {P : Carpet S} {G : Sheet} [G.Ab] [G.Tensor] [G.Rectangle] [G.Length]
    (R : P.Render G) : Prop :=
  ∀ X : G.Ob, ∃ A, ∃ (l : R.Link A), ∃ lo hi f, lo ≤ hi ∧ hi ≤ (R.ob l).full ∧
    Arr.On f ((R.ob l).cell lo hi) X ∧ f.Iso

def Realization.Spans {P : Carpet S} {W : SeedC03.Coh} (R : P.Realization W) : Prop :=
  ∀ ⦃B⦄, W.Bundle B → ∃ A, ∃ (l : R.Link A) (K : W.C.Ob) (i p : W.C.Arr),
    W.Bundle K ∧ Arr.On i K (R.bun l) ∧ i.Mono ∧ W.Saturated (R.bun l) i.im ∧
    Arr.On p K B ∧ p.Epi

/-- Carpet realization theory (`C03/Carpet/Realization.lean:41`). -/
class RealizationTheory : Prop where
  realize {S : Studio} {P : Carpet S} : P.Ready →
    ∃ (W : SeedC03.Coh) (_ : W.Strict), W.Metric ∧ W.Dense ∧ W.Trimmed ∧ W.G.FreeShape ∧
      (P.Upper → W.TensorCompat) ∧ ∃ R : P.Realization W, R.Generated ∧ R.Spans

end Carpet
end Conjectures.Bsd.RadcomMegaC09C10
