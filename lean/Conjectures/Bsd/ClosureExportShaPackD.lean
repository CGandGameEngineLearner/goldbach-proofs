import Mathlib
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

/-!
Signature-only reserve export (Pack D) for ShaFiniteness Bundle.StagePortal Pack 1:
Stage, Stage.Obj (Cut, IsCut, IsHom, Hom, Iso, prod, pi, transport, sub, quot, vol),
Stage.{Strict, Full, Bounded, Motion, trivialMotion}, Drift.{Common, Stable, Conserves,
Mark, DriftTheory}, and Presentation / PresentationTheory (zero RankCircuits/NSA).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section
namespace Conjectures.Bsd.ShaPackD
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

structure Stage where
  Mark : (α : Type 1) → [AddCommGroup α] → Type 2
  adm {α : Type 1} [AddCommGroup α] (X : Mark α) : AddSubgroup α → Prop
  wt {α : Type 1} [AddCommGroup α] (X : Mark α) : AddSubgroup α → ℝ
  wire {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) : AddSubgroup (α →+ β)
  mp {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) : Mark (α × β)
  mPi {ι : Type} [Finite ι] {α : ι → Type 1} [∀ i, AddCommGroup (α i)] (X : ∀ i, Mark (α i)) : Mark (∀ i, α i)
  ms {α : Type 1} [AddCommGroup α] (X : Mark α) (U : AddSubgroup α) : adm X U → Mark U
  mq {α : Type 1} [AddCommGroup α] (X : Mark α) (U : AddSubgroup α) : adm X U → Mark (α ⧸ U)
  mt {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) : (α ≃+ β) → Mark β
  adm_bot {α : Type 1} [AddCommGroup α] (X : Mark α) : adm X ⊥
  adm_top {α : Type 1} [AddCommGroup α] (X : Mark α) : adm X ⊤
  adm_inf {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} : adm X U → adm X V → adm X (U ⊓ V)
  adm_sup {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} : adm X U → adm X V → adm X (U ⊔ V)
  wt_bot {α : Type 1} [AddCommGroup α] (X : Mark α) : wt X ⊥ = 0
  wt_mono {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} : adm X U → adm X V → U ≤ V → wt X U ≤ wt X V
  wt_val {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} : adm X U → adm X V → wt X (U ⊓ V) + wt X (U ⊔ V) = wt X U + wt X V
  adm_map {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {X : Mark α} {Y : Mark β} {f : α →+ β} {U} : f ∈ wire X Y → adm X U → adm Y (U.map f)
  adm_comap {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {X : Mark α} {Y : Mark β} {f : α →+ β} {V} : f ∈ wire X Y → adm Y V → adm X (V.comap f)
  wt_map {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {X : Mark α} {Y : Mark β} {f : α →+ β} {U} : f ∈ wire X Y → adm X U → wt Y (U.map f) + wt X (U ⊓ f.ker) = wt X U
  wid {α : Type 1} [AddCommGroup α] (X : Mark α) : AddMonoidHom.id α ∈ wire X X
  wcomp {α β γ : Type 1} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ] {X : Mark α} {Y : Mark β} {Z : Mark γ} {f : β →+ γ} {g : α →+ β} : f ∈ wire Y Z → g ∈ wire X Y → f.comp g ∈ wire X Z
  wpair {α β γ : Type 1} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ] {X : Mark α} {Y : Mark β} {Z : Mark γ} {f : α →+ β} {g : α →+ γ} : f ∈ wire X Y → g ∈ wire X Z → f.prod g ∈ wire X (mp Y Z)
  wfst {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) : AddMonoidHom.fst α β ∈ wire (mp X Y) X
  wsnd {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) : AddMonoidHom.snd α β ∈ wire (mp X Y) Y
  weval {ι : Type} [Finite ι] {α : ι → Type 1} [∀ i, AddCommGroup (α i)] (X : ∀ i, Mark (α i)) (i : ι) : Pi.evalAddMonoidHom α i ∈ wire (mPi X) (X i)
  wincl {α : Type 1} [AddCommGroup α] (X : Mark α) (U : AddSubgroup α) (h : adm X U) : U.subtype ∈ wire (ms X U h) X
  wproj {α : Type 1} [AddCommGroup α] (X : Mark α) (U : AddSubgroup α) (h : adm X U) : QuotientAddGroup.mk' U ∈ wire X (mq X U h)
  wtrans {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (e : α ≃+ β) : e.toAddMonoidHom ∈ wire X (mt X e)

namespace Stage
structure Obj (C : Stage) where
  α : Type 1
  [group : AddCommGroup α]
  mark : C.Mark α
instance instObjGroup {C : Stage} (X : C.Obj) : AddCommGroup X.α := X.group
instance instObjCoeSort {C : Stage} : CoeSort C.Obj (Type 1) := ⟨Obj.α⟩
variable {C : Stage}
def pi (C : Stage) {ι : Type} [Finite ι] (X : ι → C.Obj) : C.Obj := ⟨∀ i, X i, C.mPi fun i => (X i).mark⟩
namespace Obj
def prod (X Y : C.Obj) : C.Obj := ⟨X × Y, C.mp X.mark Y.mark⟩
def transport (X : C.Obj) {β : Type 1} [AddCommGroup β] (e : X ≃+ β) : C.Obj := ⟨β, C.mt X.mark e⟩
structure Cut (X : C.Obj) where
  sg : AddSubgroup X
  adm : C.adm X.mark sg
variable {X Y Z : C.Obj}
namespace Cut
theorem sg_injective : Function.Injective (sg : X.Cut → _) := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl
instance : Membership X X.Cut := ⟨fun U x => x ∈ U.sg⟩
theorem ext {U V : X.Cut} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := sg_injective (SetLike.ext h)
@[simp] theorem mem_sg {U : X.Cut} {x : X} : x ∈ U.sg ↔ x ∈ U := Iff.rfl
instance : ValLat X.Cut where
  le U V := ∀ ⦃x : X⦄, x ∈ U → x ∈ V
  le_refl _ _ hx := hx
  le_trans _ _ _ h k _ hx := k (h hx)
  le_antisymm _ _ h k := ext fun _ => ⟨fun hx => h hx, fun hx => k hx⟩
  inf U V := ⟨_, C.adm_inf _ U.adm V.adm⟩
  sup U V := ⟨_, C.adm_sup _ U.adm V.adm⟩
  inf_le_left U V := inf_le_left (a := U.sg) (b := V.sg)
  inf_le_right U V := inf_le_right (a := U.sg) (b := V.sg)
  le_inf _ _ _ h k := show _ ≤ (_ : AddSubgroup X) ⊓ _ from le_inf h k
  le_sup_left U V := le_sup_left (a := U.sg) (b := V.sg)
  le_sup_right U V := le_sup_right (a := U.sg) (b := V.sg)
  sup_le _ _ _ h k := show (_ : AddSubgroup X) ⊔ _ ≤ _ from sup_le h k
  len U := C.wt X.mark U.sg
  len_mono := fun {U V} => C.wt_mono _ U.adm V.adm
  len_val U V := C.wt_val _ U.adm V.adm
instance : BoundedOrder X.Cut where
  bot := ⟨_, C.adm_bot _⟩
  top := ⟨_, C.adm_top _⟩
  bot_le U := bot_le (a := U.sg)
  le_top U := le_top (a := U.sg)
@[simp] theorem len_bot : len (⊥ : X.Cut) = 0 := C.wt_bot _
def sub (U : X.Cut) : C.Obj := ⟨U.sg, C.ms _ _ U.adm⟩
def quot (U : X.Cut) : C.Obj := ⟨X ⧸ U.sg, C.mq _ _ U.adm⟩
end Cut
def vol (X : C.Obj) : ℝ := len (⊤ : X.Cut)
def IsCut (X : C.Obj) (P : X → Prop) : Prop := ∃ U : X.Cut, ∀ x, x ∈ U ↔ P x
def IsHom (X Y : C.Obj) (f : X → Y) : Prop := (prod X Y).IsCut fun p => f p.1 = p.2
structure Hom (X Y : C.Obj) where
  toFun : X → Y
  ok : IsHom X Y toFun
namespace IsCut
def cut {P : X → Prop} (h : X.IsCut P) : X.Cut :=
  let s := h.choose.sg
  have he : {x | P x} = (s : Set X) := Set.ext fun x => (h.choose_spec x).symm
  ⟨s.copy _ he, (s.copy_eq _ he).symm ▸ h.choose.adm⟩
theorem wire {P : X → Prop} {f : Y →+ X} (h : X.IsCut P) (hf : f ∈ C.wire Y.mark X.mark) : Y.IsCut (fun y => P (f y)) :=
  ⟨⟨_, C.adm_comap hf h.cut.adm⟩, fun _ => .rfl⟩
theorem adm {U : AddSubgroup X} (h : X.IsCut (· ∈ U)) : C.adm X.mark U :=
  (SetLike.ext fun _ => Iff.rfl : U = h.cut.sg).symm ▸ h.cut.adm
theorem ex {P : X → Y → Prop} (h : (prod X Y).IsCut fun x => P x.1 x.2) : X.IsCut (fun x => ∃ y, P x y) :=
  ⟨⟨_, C.adm_map (C.wfst _ _) h.cut.adm⟩, fun x => AddSubgroup.mem_map.trans
    ⟨fun ⟨⟨_, y⟩, hxy, rfl⟩ => ⟨y, hxy⟩, fun ⟨y, hxy⟩ => ⟨(x, y), hxy, rfl⟩⟩⟩
theorem congr {P Q : X → Prop} (h : X.IsCut P) (hp : ∀ x, P x ↔ Q x) : X.IsCut Q :=
  let ⟨U, hU⟩ := h; ⟨U, fun x => (hU x).trans (hp x)⟩
end IsCut
namespace Hom
instance : FunLike (Hom X Y) X Y := ⟨toFun, by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl⟩
instance : AddMonoidHomClass (Hom X Y) X Y where
  map_zero f := by obtain ⟨U, hU⟩ := f.ok; exact (hU (0, 0)).mp U.sg.zero_mem
  map_add f x y := by
    obtain ⟨U, hU⟩ := f.ok
    exact (hU (x + y, f x + f y)).mp (U.sg.add_mem ((hU (x, f x)).mpr rfl) ((hU (y, f y)).mpr rfl))
def toAdd (f : Hom X Y) : X →+ Y := f
def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z :=
  ⟨fun x => g (f x), (IsCut.ex (X := prod X Z) (Y := Y) (P := fun p y => f p.1 = y ∧ g y = p.2)
    ⟨(f.ok.wire (Y := prod (prod X Z) Y) (C.wpair (C.wcomp (C.wfst _ _) (C.wfst _ _)) (C.wsnd _ _))).cut ⊓
      (g.ok.wire (Y := prod (prod X Z) Y) (C.wpair (C.wsnd _ _) (C.wcomp (C.wsnd _ _) (C.wfst _ _)))).cut,
      fun _ => Iff.rfl⟩).congr fun _ => ⟨fun ⟨_, h1, h2⟩ => (congrArg g h1).trans h2, fun h => ⟨f _, rfl, h⟩⟩⟩
def comap (f : Hom X Y) (V : Y.Cut) : X.Cut :=
  ⟨V.sg.comap f.toAdd, (IsCut.ex (X := X) (Y := Y) (P := fun x y => f x = y ∧ y ∈ V)
    ⟨f.ok.cut ⊓ ⟨V.sg.comap (AddMonoidHom.snd X Y), C.adm_comap (C.wsnd _ _) V.adm⟩, fun _ => Iff.rfl⟩).congr
    (fun x => ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨f x, rfl, h⟩⟩) |>.adm⟩
def map (f : Hom X Y) (U : X.Cut) : Y.Cut :=
  ⟨U.sg.map f.toAdd, (IsCut.ex (X := Y) (Y := X) (P := fun y x => x ∈ U ∧ f x = y)
    ⟨⟨U.sg.comap (AddMonoidHom.snd Y X), C.adm_comap (C.wsnd _ _) U.adm⟩ ⊓
      (f.ok.wire (Y := prod Y X) (C.wpair (C.wsnd _ _) (C.wfst _ _))).cut, fun _ => Iff.rfl⟩).congr
    (fun _ => ⟨fun ⟨x, hx, hfx⟩ => AddSubgroup.mem_map.mpr ⟨x, hx, hfx⟩,
      fun h => let ⟨x, hx, hfx⟩ := AddSubgroup.mem_map.mp h; ⟨x, hx, hfx⟩⟩) |>.adm⟩
def ker (f : Hom X Y) : X.Cut := f.comap ⊥
def range (f : Hom X Y) : Y.Cut := f.map ⊤
end Hom
def id (X : C.Obj) : Hom X X :=
  ⟨fun x => x, (IsCut.wire (⟨⟨⊥, C.adm_bot _⟩, fun _ => Iff.rfl⟩ : X.IsCut (· ∈ (⊥ : X.Cut)))
    ((C.wire _ _).sub_mem (C.wfst X.mark X.mark) (C.wsnd X.mark X.mark))).congr fun _ => sub_eq_zero⟩
structure Iso (X Y : C.Obj) extends hom : Hom X Y where
  bijective : Function.Bijective hom
namespace Iso
def refl (X : C.Obj) : Iso X X := ⟨Obj.id X, Function.bijective_id⟩
def toEquiv (e : Iso X Y) : X ≃+ Y := AddEquiv.ofBijective e.hom.toAdd e.bijective
def symm (e : Iso X Y) : Iso Y X := ⟨⟨e.toEquiv.symm, (e.hom.ok.wire (Y := prod Y X) (C.wpair (C.wsnd _ _) (C.wfst _ _))).congr fun _ => ⟨fun hp => e.toEquiv.symm_apply_eq.mpr hp.symm, fun hp => (e.toEquiv.symm_apply_eq.mp hp).symm⟩⟩, e.toEquiv.symm.bijective⟩
def trans (e : Iso X Y) (f : Iso Y Z) : Iso X Z := ⟨f.hom.comp e.hom, by change Function.Bijective (f.hom ∘ e.hom); exact f.bijective.comp e.bijective⟩
end Iso
end Obj
class Strict (C : Stage) : Prop where cuts (X : C.Obj) : Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strict X.Cut
instance instStrictCuts [C.Strict] (X : C.Obj) : Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strict X.Cut := Strict.cuts X
instance instCutMetric [C.Strict] (X : C.Obj) : MetricSpace X.Cut := rankMetric _
class Full (C : Stage) : Prop extends C.Strict where complete (X : C.Obj) : CompleteSpace X.Cut
instance instCutRankLat [C.Full] (X : C.Obj) : RankLat X.Cut :=
  letI := Full.complete X; RankLat.of X.Cut Obj.Cut.len_bot fun _ _ => rfl
class Bounded (C : Stage) : Prop where skeleton : ∃ (ι : Type 1) (Y : ι → C.Obj), ∀ X, ∃ i, Nonempty (Obj.Iso X (Y i))
structure Motion (H : Stage) where
  unit : ℝ
  pos : 0 < unit
  Semi : ℝ → (X Y : H.Obj) → (X → Y) → Prop
  zero {X Y f} : Semi 0 X Y f ↔ Obj.IsHom X Y f
  comp {s t X Y Z f g} : Semi s X Y f → Semi t Y Z g → Semi (s + t) X Z (fun x => g (f x))
  tw (s : ℝ) (X : H.Obj) : H.Mark X
  push (s) (X) : Semi s X ⟨_, tw s X⟩ (fun x => x)
  pull (s) (X) : Semi (-s) ⟨_, tw s X⟩ X (fun x => x)
  tw_adm (s) (X) (U) : H.adm (tw s X) U ↔ H.adm X.mark U
  tw_wt (s) (X) : H.wt (tw s X) ⊤ = X.vol
def trivialMotion (H : Stage) (u : ℝ) (hu : 0 < u) : H.Motion :=
  ⟨u, hu, fun _ X Y => Obj.IsHom X Y, .rfl, fun hf hg => by exact (Obj.Hom.comp ⟨_, hg⟩ ⟨_, hf⟩).ok, fun _ X => X.mark, fun _ X => (Obj.id X).ok, fun _ X => (Obj.id X).ok, fun _ _ _ => .rfl, fun _ _ => rfl⟩
namespace Drift
def Common {α : Type 1} [AddCommGroup α] (X : ℝ → C.Mark α) (U : AddSubgroup α) : Prop := ∀ t, C.adm (X t) U
def Stable {α : Type 1} [AddCommGroup α] (X : ℝ → C.Mark α) (U : AddSubgroup α) : Prop := ∀ t s, C.wt (X t) U = C.wt (X s) U
def Conserves {α : Type 1} [AddCommGroup α] (X : ℝ → C.Mark α) : Prop := ∀ U, Common X U → Stable X U
structure Mark (C : Stage) (α : Type 1) [AddCommGroup α] where
  look : ℝ → C.Mark α
  conserves : Conserves look
end Drift
class DriftTheory : Prop where
  conserves_prod {C : Stage} {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (x : Drift.Mark C α) (y : Drift.Mark C β) : Drift.Conserves (fun t => C.mp (x.look t) (y.look t))
  conserves_pi {C : Stage} {ι : Type} [Finite ι] {A : ι → Type 1} [∀ i, AddCommGroup (A i)] (m : ∀ i, Drift.Mark C (A i)) : Drift.Conserves (fun t => C.mPi (fun i => (m i).look t))
  conserves_inj {C : Stage} {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {X : ℝ → C.Mark α} {Y : ℝ → C.Mark β} (hY : Drift.Conserves Y) (f : α →+ β) (hf : ∀ t, f ∈ C.wire (X t) (Y t)) (inj : Function.Injective f) : Drift.Conserves X
  conserves_surj {C : Stage} {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {X : ℝ → C.Mark α} {Y : ℝ → C.Mark β} (hX : Drift.Conserves X) (f : α →+ β) (hf : ∀ t, f ∈ C.wire (X t) (Y t)) (surj : Function.Surjective f) : Drift.Conserves Y
  exists_drift_stage (C : Stage) [C.Bounded] :
    ∃ (D : Stage) (M : D.Motion) (mk : ∀ {α : Type 1} [AddCommGroup α], Drift.Mark C α → D.Mark α),
      D.Bounded ∧ M.unit = 1 ∧
      (∀ {α : Type 1} [AddCommGroup α] (x : Drift.Mark C α) (U : AddSubgroup α), D.adm (mk x) U ↔ Drift.Common x.look U) ∧
      (∀ {α : Type 1} [AddCommGroup α] (x : Drift.Mark C α) (U : AddSubgroup α), D.wt (mk x) U = C.wt (x.look 0) U) ∧
      (∀ {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (x : Drift.Mark C α) (y : Drift.Mark C β) (f : α →+ β), f ∈ D.wire (mk x) (mk y) ↔ ∀ t, f ∈ C.wire (x.look t) (y.look t)) ∧
      (∀ (s : ℝ) {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (x : Drift.Mark C α) (y : Drift.Mark C β) (f : α → β), M.Semi s ⟨α, mk x⟩ ⟨β, mk y⟩ f ↔ ∀ t, Obj.IsHom ⟨α, x.look (t + s)⟩ ⟨β, y.look t⟩ f)
structure Presentation {A : Type 2} (T : A → Type 1) [∀ i, AddCommGroup (T i)] where
  adm (i) : AddSubgroup (T i) → Prop
  wt (i) : AddSubgroup (T i) → ℝ
  wire (i j) : AddSubgroup (T i →+ T j)
  id (i) : AddMonoidHom.id _ ∈ wire i i
  comp {i j k} {f g} : g ∈ wire j k → f ∈ wire i j → g.comp f ∈ wire i k
  adm_bot (i) : adm i ⊥
  adm_top (i) : adm i ⊤
  adm_inf {i U V} : adm i U → adm i V → adm i (U ⊓ V)
  adm_sup {i U V} : adm i U → adm i V → adm i (U ⊔ V)
  wt_bot (i) : wt i ⊥ = 0
  wt_mono {i U V} : adm i U → adm i V → U ≤ V → wt i U ≤ wt i V
  wt_val {i U V} : adm i U → adm i V → wt i (U ⊓ V) + wt i (U ⊔ V) = wt i U + wt i V
  adm_map {i j f U} : f ∈ wire i j → adm i U → adm j (U.map f)
  adm_comap {i j f V} : f ∈ wire i j → adm j V → adm i (V.comap f)
  wt_map {i j f U} : f ∈ wire i j → adm i U → wt j (U.map f) + wt i (U ⊓ f.ker) = wt i U
  has : Nonempty A
  sub {i U} : adm i U → ∃ j, ∃ f ∈ wire j i, Function.Injective f ∧ f.range = U
  quo {i U} : adm i U → ∃ j, ∃ f ∈ wire i j, Function.Surjective f ∧ f.ker = U
  prod (i j) : ∃ k, ∃ p ∈ wire k i, ∃ q ∈ wire k j, ∃ l ∈ wire i k, ∃ r ∈ wire j k, (∀ x y, p (l x + r y) = x ∧ q (l x + r y) = y) ∧ ∀ z, l (p z) + r (q z) = z
class PresentationTheory : Prop where
  present {A : Type 2} {T : A → Type 1} [∀ i, AddCommGroup (T i)] (P : Presentation T) :
    ∃ (D : Stage) (mk : ∀ i, D.Mark (T i)),
      (∀ i (U : AddSubgroup (T i)), D.adm (mk i) U ↔ P.adm i U) ∧
      (∀ i (U : AddSubgroup (T i)), D.wt (mk i) U = P.wt i U) ∧
      (∀ i j (f : T i →+ T j), f ∈ D.wire (mk i) (mk j) ↔ f ∈ P.wire i j) ∧
      (∀ X : D.Obj, ∃ i, Nonempty (Obj.Iso ⟨T i, mk i⟩ X))
end Stage
end Conjectures.Bsd.ShaPackD

theorem Conjectures.Bsd.ClosureExportShaPackD (n : ℕ) : 61 ∣ n ^ 61 - n := by
  have : Fact (Nat.Prime 61) := ⟨by decide⟩
  have hle : n ≤ n ^ 61 := by
    cases n with
    | zero => simp
    | succ k => exact (show k + 1 = (k + 1) ^ 1 by simp).trans_le (Nat.pow_le_pow_right (Nat.succ_pos k) (by decide))
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
