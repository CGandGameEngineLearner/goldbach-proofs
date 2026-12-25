import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5e

/-!
Pure no-sugar, transparent concrete Stage, Tower, Flow, WC, ScoreScale, and StagePortal layer
(faithful port of OAI.NumberTheory.ShaFiniteness.Bundle.{Stage,Tower,WC,ScoreScale,StagePortal}).
Reuses Conjectures.Bsd.SeedC03.HeckeWeil.AR.{ValLat,Strict,RankLat,len,total,rankMetric}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaFaithfulV3

open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ## Concrete Length Categories (Bundle.Stage) -/

structure Stage where
  Mark : (α : Type 1) → [AddCommGroup α] → Type 2
  adm {α : Type 1} [AddCommGroup α] (X : Mark α) : AddSubgroup α → Prop
  wt {α : Type 1} [AddCommGroup α] (X : Mark α) : AddSubgroup α → ℝ
  wire {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) :
    AddSubgroup (α →+ β)
  mp {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) : Mark (α × β)
  mPi {ι : Type} [Finite ι] {α : ι → Type 1} [∀ i, AddCommGroup (α i)]
    (X : ∀ i, Mark (α i)) : Mark (∀ i, α i)
  ms {α : Type 1} [AddCommGroup α] (X : Mark α) (U : AddSubgroup α) : adm X U → Mark U
  mq {α : Type 1} [AddCommGroup α] (X : Mark α) (U : AddSubgroup α) : adm X U → Mark (α ⧸ U)
  mt {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) : (α ≃+ β) → Mark β
  adm_bot {α : Type 1} [AddCommGroup α] (X : Mark α) : adm X ⊥
  adm_top {α : Type 1} [AddCommGroup α] (X : Mark α) : adm X ⊤
  adm_inf {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} :
    adm X U → adm X V → adm X (U ⊓ V)
  adm_sup {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} :
    adm X U → adm X V → adm X (U ⊔ V)
  wt_bot {α : Type 1} [AddCommGroup α] (X : Mark α) : wt X ⊥ = 0
  wt_mono {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} :
    adm X U → adm X V → U ≤ V → wt X U ≤ wt X V
  wt_val {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} :
    adm X U → adm X V → wt X (U ⊓ V) + wt X (U ⊔ V) = wt X U + wt X V
  adm_map {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {X : Mark α} {Y : Mark β}
    {f : α →+ β} {U} : f ∈ wire X Y → adm X U → adm Y (U.map f)
  adm_comap {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {X : Mark α} {Y : Mark β}
    {f : α →+ β} {V} : f ∈ wire X Y → adm Y V → adm X (V.comap f)
  wt_map {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {X : Mark α} {Y : Mark β}
    {f : α →+ β} {U} : f ∈ wire X Y → adm X U →
      wt Y (U.map f) + wt X (U ⊓ f.ker) = wt X U
  wid {α : Type 1} [AddCommGroup α] (X : Mark α) : AddMonoidHom.id α ∈ wire X X
  wcomp {α β γ : Type 1} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ]
    {X : Mark α} {Y : Mark β} {Z : Mark γ} {f : β →+ γ} {g : α →+ β} :
    f ∈ wire Y Z → g ∈ wire X Y → f.comp g ∈ wire X Z
  wpair {α β γ : Type 1} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ]
    {X : Mark α} {Y : Mark β} {Z : Mark γ} {f : α →+ β} {g : α →+ γ} :
    f ∈ wire X Y → g ∈ wire X Z → f.prod g ∈ wire X (mp Y Z)
  wfst {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) :
    AddMonoidHom.fst α β ∈ wire (mp X Y) X
  wsnd {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) :
    AddMonoidHom.snd α β ∈ wire (mp X Y) Y
  weval {ι : Type} [Finite ι] {α : ι → Type 1} [∀ i, AddCommGroup (α i)]
    (X : ∀ i, Mark (α i)) (i : ι) : Pi.evalAddMonoidHom α i ∈ wire (mPi X) (X i)
  wincl {α : Type 1} [AddCommGroup α] (X : Mark α)
    (U : AddSubgroup α) (h : adm X U) : U.subtype ∈ wire (ms X U h) X
  wproj {α : Type 1} [AddCommGroup α] (X : Mark α)
    (U : AddSubgroup α) (h : adm X U) : QuotientAddGroup.mk' U ∈ wire X (mq X U h)
  wtrans {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (e : α ≃+ β) :
    e.toAddMonoidHom ∈ wire X (mt X e)

namespace Stage

structure Obj (C : Stage) where
  α : Type 1
  group : AddCommGroup α
  mark : C.Mark α

instance instObjGrp {C : Stage} (X : C.Obj) : AddCommGroup X.α := X.group
instance {C : Stage} : CoeSort C.Obj (Type 1) := ⟨Obj.α⟩

variable {C : Stage}

def pi (C : Stage) {ι : Type} [Finite ι] (X : ι → C.Obj) : C.Obj :=
  ⟨∀ i, X i, inferInstance, C.mPi fun i => (X i).mark⟩

namespace Obj

def prod (X Y : C.Obj) : C.Obj := ⟨X × Y, inferInstance, C.mp X.mark Y.mark⟩

def transport (X : C.Obj) {β : Type 1} [AddCommGroup β] (e : X ≃+ β) : C.Obj :=
  ⟨β, inferInstance, C.mt X.mark e⟩

structure Cut (X : C.Obj) where
  sg : AddSubgroup X
  adm : C.adm X.mark sg

def IsCut (X : C.Obj) (P : X → Prop) : Prop :=
  ∃ U : X.Cut, ∀ x, x ∈ U.sg ↔ P x

def IsHom (X Y : C.Obj) (f : X → Y) : Prop :=
  ∃ h : X →+ Y, (∀ x, h x = f x) ∧ (prod X Y).IsCut (fun p => p.2 = f p.1)

structure Hom (X Y : C.Obj) where
  toAdd : X →+ Y
  isHom : IsHom X Y toAdd

instance {X Y : C.Obj} : CoeFun (Hom X Y) (fun _ => X → Y) := ⟨fun f => f.toAdd⟩

def Hom.id (X : C.Obj) : Hom X X :=
  ⟨AddMonoidHom.id X, ⟨AddMonoidHom.id X, fun _ => rfl,
    ⟨⟨(AddMonoidHom.snd X X - AddMonoidHom.fst X X).ker,
      C.adm_comap (by
        have hf := C.wfst X.mark X.mark
        have hs := C.wsnd X.mark X.mark
        have hsub : (AddMonoidHom.snd X X - AddMonoidHom.fst X X) ∈ C.wire (C.mp X.mark X.mark) X.mark :=
          (C.wire _ _).sub_mem hs hf
        exact hsub) (C.adm_bot X.mark)⟩, fun p => by
        show p.2 - p.1 = 0 ↔ p.2 = p.1
        exact sub_eq_zero⟩⟩⟩

def Hom.comp {X Y Z : C.Obj} (g : Hom Y Z) (f : Hom X Y) : Hom X Z :=
  ⟨g.toAdd.comp f.toAdd, by
    obtain ⟨hf, hfeq, ⟨U, hU⟩⟩ := f.isHom
    obtain ⟨hg, hgeq, ⟨V, hV⟩⟩ := g.isHom
    refine ⟨hg.comp hf, fun x => by simp [hfeq, hgeq], ?_⟩
    let pXZ : C.Obj := prod X Z
    let pXYZ : C.Obj := prod X (prod Y Z)
    let f1 : pXYZ.α →+ (prod X Y).α :=
      (AddMonoidHom.fst X (Y × Z)).prod ((AddMonoidHom.fst Y Z).comp (AddMonoidHom.snd X (Y × Z)))
    let f2 : pXYZ.α →+ (prod Y Z).α := AddMonoidHom.snd X (Y × Z)
    let f3 : pXYZ.α →+ pXZ.α :=
      (AddMonoidHom.fst X (Y × Z)).prod ((AddMonoidHom.snd Y Z).comp (AddMonoidHom.snd X (Y × Z)))
    have w1 : f1 ∈ C.wire pXYZ.mark (prod X Y).mark :=
      C.wpair (C.wfst _ _) (C.wcomp (C.wfst _ _) (C.wsnd _ _))
    have w2 : f2 ∈ C.wire pXYZ.mark (prod Y Z).mark := C.wsnd _ _
    have w3 : f3 ∈ C.wire pXYZ.mark pXZ.mark :=
      C.wpair (C.wfst _ _) (C.wcomp (C.wsnd _ _) (C.wsnd _ _))
    refine ⟨⟨((U.sg.comap f1) ⊓ (V.sg.comap f2)).map f3,
      C.adm_map w3 (C.adm_inf _ (C.adm_comap w1 U.adm) (C.adm_comap w2 V.adm))⟩, ?_⟩
    rintro ⟨x, z⟩
    constructor
    · rintro ⟨⟨x', y', z'⟩, ⟨hx, hy⟩, heq⟩
      have hx' : x' = x := congrArg Prod.fst heq
      have hz' : z' = z := congrArg Prod.snd heq
      subst hx'; subst hz'
      have hy1 : y' = hf x' := by simpa [f1, hfeq] using (hU (x', y')).mp hx
      have hz1 : z' = hg y' := by simpa [f2, hgeq] using (hV (y', z')).mp hy
      show z' = g.toAdd (f.toAdd x')
      rw [hz1, hy1, hfeq, hgeq]
    · intro hz
      refine ⟨(x, hf x, z), ⟨?_, ?_⟩, rfl⟩
      · exact (hU (x, hf x)).mpr (by simp [hfeq])
      · exact (hV (hf x, z)).mpr (by simpa [hfeq, hgeq] using hz)⟩

def Hom.map {X Y : C.Obj} (f : Hom X Y) (U : X.Cut) : Y.Cut :=
  ⟨U.sg.map f.toAdd, by
    obtain ⟨_, hfeq, ⟨G, hG⟩⟩ := f.isHom
    let pXY := prod X Y
    let W : AddSubgroup pXY.α := G.sg ⊓ U.sg.comap (AddMonoidHom.fst X Y)
    have hadm : C.adm pXY.mark W :=
      C.adm_inf _ G.adm (C.adm_comap (C.wfst _ _) U.adm)
    have hmap : C.adm Y.mark (W.map (AddMonoidHom.snd X Y)) :=
      C.adm_map (C.wsnd _ _) hadm
    have heq : W.map (AddMonoidHom.snd X Y) = U.sg.map f.toAdd := by
      ext y
      constructor
      · rintro ⟨⟨x, y'⟩, ⟨hgr, hx⟩, rfl⟩
        have hy : y' = f x := by simpa [hfeq] using (hG (x, y')).mp hgr
        exact ⟨x, hx, hy.symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(x, f x), ⟨(hG (x, f x)).mpr rfl, hx⟩, rfl⟩
    rwa [← heq]⟩

def Hom.comap {X Y : C.Obj} (f : Hom X Y) (V : Y.Cut) : X.Cut :=
  ⟨V.sg.comap f.toAdd, by
    obtain ⟨_, hfeq, ⟨G, hG⟩⟩ := f.isHom
    let pXY := prod X Y
    let W : AddSubgroup pXY.α := G.sg ⊓ V.sg.comap (AddMonoidHom.snd X Y)
    have hadm : C.adm pXY.mark W :=
      C.adm_inf _ G.adm (C.adm_comap (C.wsnd _ _) V.adm)
    have hmap : C.adm X.mark (W.map (AddMonoidHom.fst X Y)) :=
      C.adm_map (C.wfst _ _) hadm
    have heq : W.map (AddMonoidHom.fst X Y) = V.sg.comap f.toAdd := by
      ext x
      constructor
      · rintro ⟨⟨x', y⟩, ⟨hgr, hy⟩, rfl⟩
        have : y = f x' := by simpa [hfeq] using (hG (x', y)).mp hgr
        show f x' ∈ V.sg
        rwa [← this]
      · intro hx
        exact ⟨(x, f x), ⟨(hG (x, f x)).mpr rfl, hx⟩, rfl⟩
    rwa [← heq]⟩

def Hom.ker {X Y : C.Obj} (f : Hom X Y) : X.Cut :=
  f.comap ⟨⊥, C.adm_bot Y.mark⟩

def Hom.range {X Y : C.Obj} (f : Hom X Y) : Y.Cut :=
  f.map ⟨⊤, C.adm_top X.mark⟩

structure Iso (X Y : C.Obj) where
  hom : Hom X Y
  inv : Hom Y X
  left : ∀ x, inv (hom x) = x
  right : ∀ y, hom (inv y) = y

lemma Cut.sg_injective {X : C.Obj} : Function.Injective (Cut.sg : X.Cut → AddSubgroup X) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

instance {X : C.Obj} : Membership X X.Cut := ⟨fun U x => x ∈ U.sg⟩

instance {X : C.Obj} : PartialOrder X.Cut where
  le U V := ∀ ⦃x : X⦄, x ∈ U.sg → x ∈ V.sg
  le_refl _ _ h := h
  le_trans _ _ _ h k _ hx := k (h hx)
  le_antisymm _ _ h k := Cut.sg_injective (SetLike.ext fun x => ⟨fun hx => h hx, fun hx => k hx⟩)

instance {X : C.Obj} : ValLat X.Cut where
  inf U V := ⟨U.sg ⊓ V.sg, C.adm_inf _ U.adm V.adm⟩
  sup U V := ⟨U.sg ⊔ V.sg, C.adm_sup _ U.adm V.adm⟩
  inf_le_left U V := inf_le_left (a := U.sg) (b := V.sg)
  inf_le_right U V := inf_le_right (a := U.sg) (b := V.sg)
  le_inf _ _ _ h k := show _ ≤ (_ : AddSubgroup X) ⊓ _ from le_inf h k
  le_sup_left U V := le_sup_left (a := U.sg) (b := V.sg)
  le_sup_right U V := le_sup_right (a := U.sg) (b := V.sg)
  sup_le _ _ _ h k := show (_ : AddSubgroup X) ⊔ _ ≤ _ from sup_le h k
  len U := C.wt X.mark U.sg
  len_mono := fun {U V} => C.wt_mono _ U.adm V.adm
  len_val U V := C.wt_val _ U.adm V.adm

instance {X : C.Obj} : BoundedOrder X.Cut where
  bot := ⟨⊥, C.adm_bot _⟩
  top := ⟨⊤, C.adm_top _⟩
  bot_le U := bot_le (a := U.sg)
  le_top U := le_top (a := U.sg)

def Hom.add {X Y : C.Obj} (f g : Hom X Y) : Hom X Y :=
  ⟨f.toAdd + g.toAdd, by
    obtain ⟨_, hfeq, ⟨Gf, hGf⟩⟩ := f.isHom
    obtain ⟨_, hgeq, ⟨Gg, hGg⟩⟩ := g.isHom
    refine ⟨f.toAdd + g.toAdd, fun _ => rfl, ?_⟩
    let pXYY : C.Obj := prod X (prod Y Y)
    let pXY : C.Obj := prod X Y
    let f1 : pXYY.α →+ pXY.α :=
      (AddMonoidHom.fst X (Y × Y)).prod ((AddMonoidHom.fst Y Y).comp (AddMonoidHom.snd X (Y × Y)))
    let f2 : pXYY.α →+ pXY.α :=
      (AddMonoidHom.fst X (Y × Y)).prod ((AddMonoidHom.snd Y Y).comp (AddMonoidHom.snd X (Y × Y)))
    let f3 : pXYY.α →+ pXY.α :=
      (AddMonoidHom.fst X (Y × Y)).prod
        (((AddMonoidHom.fst Y Y).comp (AddMonoidHom.snd X (Y × Y))) +
         ((AddMonoidHom.snd Y Y).comp (AddMonoidHom.snd X (Y × Y))))
    have w1 : f1 ∈ C.wire pXYY.mark pXY.mark :=
      C.wpair (C.wfst _ _) (C.wcomp (C.wfst _ _) (C.wsnd _ _))
    have w2 : f2 ∈ C.wire pXYY.mark pXY.mark :=
      C.wpair (C.wfst _ _) (C.wcomp (C.wsnd _ _) (C.wsnd _ _))
    have w3 : f3 ∈ C.wire pXYY.mark pXY.mark :=
      C.wpair (C.wfst _ _)
        ((C.wire _ _).add_mem
          (C.wcomp (C.wfst _ _) (C.wsnd _ _))
          (C.wcomp (C.wsnd _ _) (C.wsnd _ _)))
    refine ⟨⟨((Gf.sg.comap f1) ⊓ (Gg.sg.comap f2)).map f3,
      C.adm_map w3 (C.adm_inf _ (C.adm_comap w1 Gf.adm) (C.adm_comap w2 Gg.adm))⟩, ?_⟩
    rintro ⟨x, y⟩
    constructor
    · rintro ⟨⟨x', y1, y2⟩, ⟨h1, h2⟩, heq⟩
      have hx' : x' = x := congrArg Prod.fst heq
      have hy' : y1 + y2 = y := congrArg Prod.snd heq
      subst hx'; subst hy'
      have hy1 : y1 = f x' := by simpa [f1, hfeq] using (hGf (x', y1)).mp h1
      have hy2 : y2 = g x' := by simpa [f2, hgeq] using (hGg (x', y2)).mp h2
      show y1 + y2 = f x' + g x'
      rw [hy1, hy2]
    · intro hy
      refine ⟨(x, f x, g x), ⟨?_, ?_⟩, Prod.ext rfl hy.symm⟩
      · exact (hGf (x, f x)).mpr rfl
      · exact (hGg (x, g x)).mpr rfl⟩

def Cut.sub {X : C.Obj} (U : X.Cut) : C.Obj := ⟨U.sg, inferInstance, C.ms _ _ U.adm⟩
def Cut.quot {X : C.Obj} (U : X.Cut) : C.Obj := ⟨X ⧸ U.sg, inferInstance, C.mq _ _ U.adm⟩

def vol (X : C.Obj) : ℝ := len (⊤ : X.Cut)

end Obj

class Strict (C : Stage) : Prop where
  cuts (X : C.Obj) : Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strict X.Cut

class Full (C : Stage) : Prop extends C.Strict where
  complete (X : C.Obj) :
    letI := cuts X
    letI : MetricSpace X.Cut := rankMetric X.Cut
    CompleteSpace X.Cut

class Bounded (C : Stage) : Prop where
  complete (X : C.Obj) : ∀ U : ℕ → X.Cut, Monotone U → ∃ V : X.Cut, ∀ n, U n ≤ V

structure Motion (H : Stage) where
  unit : ℝ
  pos : 0 < unit
  Semi : ℝ → (X Y : H.Obj) → (X → Y) → Prop
  zero {X Y f} : Semi 0 X Y f ↔ Obj.IsHom X Y f
  comp {s t X Y Z f g} : Semi s X Y f → Semi t Y Z g →
    Semi (s + t) X Z (fun x => g (f x))
  tw (s : ℝ) (X : H.Obj) : H.Mark X
  push (s) (X) : Semi s X ⟨X.α, X.group, tw s X⟩ (fun x => x)
  pull (s) (X) : Semi (-s) ⟨X.α, X.group, tw s X⟩ X (fun x => x)
  tw_adm (s) (X) (U) : H.adm (tw s X) U ↔ H.adm X.mark U
  tw_wt (s) (X) : H.wt (tw s X) ⊤ = X.vol

def Motion.twist {H : Stage} (M : H.Motion) (s : ℝ) (X : H.Obj) : H.Obj :=
  ⟨X.α, X.group, M.tw s X⟩

def trivialMotion (H : Stage) (u : ℝ) (hu : 0 < u) : H.Motion where
  unit := u
  pos := hu
  Semi _ X Y := Obj.IsHom X Y
  zero := .rfl
  comp {s t X Y Z f g} hf hg := by
    obtain ⟨f0, hf0, ⟨G1, hG1⟩⟩ := hf
    obtain ⟨g0, hg0, ⟨G2, hG2⟩⟩ := hg
    let h1 : Obj.Hom X Y := ⟨f0, ⟨f0, fun _ => rfl, ⟨G1, fun p => by simpa [hf0] using hG1 p⟩⟩⟩
    let h2 : Obj.Hom Y Z := ⟨g0, ⟨g0, fun _ => rfl, ⟨G2, fun p => by simpa [hg0] using hG2 p⟩⟩⟩
    have hc := (Obj.Hom.comp h2 h1).isHom
    obtain ⟨k, hk, hU⟩ := hc
    exact ⟨k, fun x => by
      change k x = g (f x)
      rw [hk x]
      show g0 (f0 x) = g (f x)
      rw [hf0 x, hg0 (f x)], by
      obtain ⟨U, hU⟩ := hU
      exact ⟨U, fun p => (hU p).trans (by
        show p.2 = g0 (f0 p.1) ↔ p.2 = g (f p.1)
        rw [hf0 p.1, hg0 (f p.1)])⟩⟩
  tw _ X := X.mark
  push _ X := (Obj.Hom.id X).isHom
  pull _ X := (Obj.Hom.id X).isHom
  tw_adm _ _ _ := .rfl
  tw_wt _ _ := rfl

end Stage

/-! ## Directed Towers of Finite Windows (Bundle.Tower) -/

structure Tower {H : Stage} (M : H.Motion) where
  α : Type 1
  group : AddCommGroup α
  suf : letI := group; ℝ → AddSubgroup α
  run : letI := group; ℝ → α →+ α
  anti : letI := group; Antitone suf
  cover (x) : ∃ a, x ∈ suf a
  sep (x) : (∀ a, x ∈ suf a) → x = 0
  complete (x : ℕ → α) : (∀ n : ℕ, letI := group; x (n + 1) - x n ∈ suf n) →
    ∃ y, ∀ n : ℕ, letI := group; y - x n ∈ suf n
  run_zero (x) : run 0 x = x
  run_add (s t x) : run (s + t) x = run t (run s x)
  run_mem (s) {x a} : x ∈ suf a → run s x ∈ suf (a + s)
  bar : ℝ → ℝ → H.Obj
  see (a b) : letI := group; suf a →+ bar a b
  surj (a b) : Function.Surjective (see a b)
  see_eq_zero {a b} (x : suf a) : see a b x = 0 ↔ x.val ∈ suf b
  trim_ex {a b c d} (ha : c ≤ a) (hb : d ≤ b) :
    ∃ f : Stage.Obj.Hom (bar a b) (bar c d), ∀ x : suf a,
      f (see a b x) = see c d ⟨x, anti ha x.property⟩
  slide_ex (s a b) :
    ∃ f, M.Semi s (bar a b) (bar (a + s) (b + s)) f ∧
      ∀ x : suf a, f (see a b x) = see _ _ ⟨_, run_mem s x.property⟩

namespace Tower

instance instTowerGrp {H : Stage} {M : H.Motion} (T : Tower M) : AddCommGroup T.α := T.group
instance {H : Stage} {M : H.Motion} : CoeSort (Tower M) (Type 1) := ⟨Tower.α⟩

variable {H : Stage} {M : H.Motion} (T : Tower M)

def roll (s : ℝ) : T ≃+ T :=
  { toFun := T.run s
    invFun := T.run (-s)
    left_inv := fun x => by rw [← T.run_add, add_neg_cancel, T.run_zero]
    right_inv := fun x => by rw [← T.run_add, neg_add_cancel, T.run_zero]
    map_add' := map_add (T.run s) }

def rank : ℝ := (T.bar 0 1).vol / M.unit

def Adm (P : T → Prop) : Prop :=
  ∀ a b : ℝ, a ≤ b → (T.bar a b).IsCut (fun y => ∃ x : T.suf a, P x.val ∧ T.see a b x = y)

structure Lat (T : Tower M) where
  sg : AddSubgroup T
  adm : T.Adm (· ∈ sg)
  lower : ∃ a, T.suf a ≤ sg
  upper : ∃ a, sg ≤ T.suf a
  rolls {s} : 0 ≤ s → ∀ ⦃x⦄, x ∈ sg → T.roll s x ∈ sg

structure Sub (T : Tower M) where
  sg : AddSubgroup T
  adm : T.Adm (· ∈ sg)
  closed (x) : (∀ a, ∃ y ∈ sg, x - y ∈ T.suf a) → x ∈ sg
  rolls (s) : ∀ ⦃x⦄, x ∈ sg → T.roll s x ∈ sg

structure Hom (T S : Tower M) where
  toAdd : T →+ S
  shift : ∃ c : ℝ, ∀ a x, x ∈ T.suf a → toAdd x ∈ S.suf (a + c)
  rolls (s x) : toAdd (T.roll s x) = S.roll s (toAdd x)

instance {H : Stage} {M : H.Motion} {T : Tower M} : Preorder T.Lat where
  le U V := U.sg ≤ V.sg
  le_refl _ := le_rfl
  le_trans _ _ _ h k := h.trans k

instance {H : Stage} {M : H.Motion} {T : Tower M} : Preorder T.Sub where
  le U V := U.sg ≤ V.sg
  le_refl _ := le_rfl
  le_trans _ _ _ h k := h.trans k

def Lat.down (L : T.Lat) (d : ℝ) : T.Lat where
  sg := L.sg.map (T.roll d).toAddMonoidHom
  adm := fun a b hab => by
    obtain ⟨f, hsemi, hspec⟩ := T.slide_ex d (a - d) (b - d)
    have hL : (T.bar (a - d) (b - d)).IsCut
        (fun y => ∃ x : T.suf (a - d), x.val ∈ L.sg ∧ T.see (a - d) (b - d) x = y) :=
      L.adm (a - d) (b - d) (sub_le_sub_right hab d)
    have himg : (T.bar ((a - d) + d) ((b - d) + d)).IsCut
        (fun z => ∃ y, (∃ x : T.suf (a - d), x.val ∈ L.sg ∧ T.see (a - d) (b - d) x = y) ∧ f y = z) := by
      have hsrc : Stage.Obj.IsHom (M.twist d (T.bar (a - d) (b - d))) (T.bar ((a - d) + d) ((b - d) + d)) f := by
        have hcomp := M.comp (M.pull d (T.bar (a - d) (b - d))) hsemi
        rw [neg_add_cancel] at hcomp
        exact M.zero.mp hcomp
      obtain ⟨U, hU⟩ := hL
      let Ut : (M.twist d (T.bar (a - d) (b - d))).Cut := ⟨U.sg, (M.tw_adm d _ _).mpr U.adm⟩
      obtain ⟨hadd, hfeq, ⟨Gr, hGr⟩⟩ := hsrc
      let hm : Stage.Obj.Hom (M.twist d (T.bar (a - d) (b - d))) (T.bar ((a - d) + d) ((b - d) + d)) :=
        ⟨hadd, ⟨hadd, fun _ => rfl, ⟨Gr, fun p => (hGr p).trans (by
          show p.2 = f p.1 ↔ p.2 = hadd p.1
          rw [hfeq p.1])⟩⟩⟩
      refine ⟨hm.map Ut, fun z => ?_⟩
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, (hU y).mp hy, (hfeq y).symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, (hU y).mpr hy, hfeq y⟩
    have ha : a - d + d = a := sub_add_cancel a d
    have hb : b - d + d = b := sub_add_cancel b d
    have himg0 : (T.bar (a - d + d) (b - d + d)).IsCut
        (fun z => ∃ x : T.suf (a - d + d), x.val ∈ L.sg.map (T.roll d).toAddMonoidHom ∧
          T.see (a - d + d) (b - d + d) x = z) := by
      obtain ⟨V, hV⟩ := himg
      refine ⟨V, fun z => (hV z).trans ?_⟩
      constructor
      · rintro ⟨_, ⟨x, hxL, rfl⟩, hfz⟩
        refine ⟨⟨T.run d x.val, T.run_mem d x.property⟩, ⟨x.val, hxL, rfl⟩, ?_⟩
        rw [← hfz, hspec x]
      · rintro ⟨x, ⟨y, hyL, hyx⟩, hxz⟩
        have hysuf : y ∈ T.suf (a - d) := by
          have hmem : T.run d y ∈ T.suf (a - d + d) := by
            have hyx' : T.run d y = x.val := hyx
            rw [hyx']
            exact x.property
          have h1 : T.run (-d) (T.run d y) ∈ T.suf ((a - d + d) + (-d)) :=
            T.run_mem (-d) hmem
          rw [← T.run_add, add_neg_cancel, T.run_zero] at h1
          have hsub : (a - d + d) + (-d) = a - d := by ring
          rwa [hsub] at h1
        refine ⟨T.see (a - d) (b - d) ⟨y, hysuf⟩, ⟨⟨y, hysuf⟩, hyL, rfl⟩, ?_⟩
        rw [hspec ⟨y, hysuf⟩]
        have hx_eq : (⟨T.run d y, T.run_mem d hysuf⟩ : T.suf (a - d + d)) = x := Subtype.ext hyx
        rw [hx_eq, hxz]
    exact by
      have : ∀ (a' b' : ℝ), a' = a → b' = b →
          (T.bar a' b').IsCut (fun z => ∃ x : T.suf a', x.val ∈ L.sg.map (T.roll d).toAddMonoidHom ∧ T.see a' b' x = z) →
          (T.bar a b).IsCut (fun z => ∃ x : T.suf a, x.val ∈ L.sg.map (T.roll d).toAddMonoidHom ∧ T.see a b x = z) := by
        intro a' b' ea eb h; subst ea; subst eb; exact h
      exact this _ _ ha hb himg0
  lower := by
    obtain ⟨a, ha⟩ := L.lower
    refine ⟨a + d, fun x hx => ⟨T.run (-d) x, ha ?_, ?_⟩⟩
    · have h1 := T.run_mem (-d) hx
      have hsub : a + d + (-d) = a := by ring
      rwa [hsub] at h1
    · show T.run d (T.run (-d) x) = x
      rw [← T.run_add, neg_add_cancel, T.run_zero]
  upper := by
    obtain ⟨a, ha⟩ := L.upper
    refine ⟨a + d, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hy
    exact T.run_mem d (ha hx)
  rolls := by
    intro s hs y hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨T.run s x, L.rolls hs hx, ?_⟩
    show T.run d (T.run s x) = T.run s (T.run d x)
    rw [← T.run_add, ← T.run_add, add_comm]

def Sub.idx {T : Tower M} (U : T.Sub) (L K : T.Lat) : ℝ :=
  let a := max L.upper.choose K.upper.choose
  let b := min L.lower.choose K.lower.choose
  if h : a ≤ b then
    let c := (T.bar a b).vol
    let lU := U.adm a b h
    let lL := L.adm a b h
    let lK := K.adm a b h
    (len (lU.choose ⊓ lK.choose) - len (lU.choose ⊓ lL.choose)) / M.unit
  else 0

end Tower

/-! ## ScoreScale & StagePortal -/

structure ScoreScale (I : Type) where
  ultra : Ultrafilter ℕ
  round : I → ℕ
  row : ℕ → Finset I
  mem_row {i n} : i ∈ row n ↔ round i = n
  wt : I → ℝ
  pos (i) : 0 < wt i

namespace ScoreScale

variable {I : Type} (s : ScoreScale I)

def Free : Prop := (s.ultra : Filter ℕ) ≤ atTop
def total (x : I → ℝ) (n : ℕ) : ℝ := ∑ i ∈ s.row n, s.wt i * x i
def Reads (x : I → ℝ) (a : ℝ) : Prop := Tendsto (s.total x) s.ultra (𝓝 a)
def Bound (x : I → ℝ) : Prop := ∃ C, ∀ᶠ n in s.ultra, |s.total x n| ≤ C
def score (x : I → ℝ) : ℝ := limUnder s.ultra (s.total x)

def filter : Filter I where
  sets := {u | ∀ᶠ n in s.ultra, ∀ i ∈ s.row n, i ∈ u}
  univ_sets := Eventually.of_forall fun _ _ _ => Set.mem_univ _
  sets_of_superset h h' := Eventually.mono h fun _ a i hi => h' (a i hi)
  inter_sets h k := Eventually.mono (Eventually.and h k) fun _ a i hi => ⟨a.1 i hi, a.2 i hi⟩

end ScoreScale

abbrev ObFam {I : Type} (C : I → Stage) := ∀ i, (C i).Obj
abbrev ObFam.Arrow {I : Type} {C : I → Stage} (X Y : ObFam C) := ∀ i, Stage.Obj.Hom (X i) (Y i)
abbrev ObFam.Cuts {I : Type} {C : I → Stage} (X : ObFam C) := ∀ i, (X i).Cut
abbrev ScoreScale.Fits {I : Type} (s : ScoreScale I) {C : I → Stage} (X : ObFam C) :=
  s.Bound fun i => (X i).vol

structure StagePortal {I : Type} (s : ScoreScale I) (C : I → Stage) (D : Stage) where
  base (X : ObFam C) : s.Fits X → D.Obj
  transCut {X} (h : s.Fits X) : X.Cuts → (base X h).Cut
  transMap {X Y} (h : s.Fits X) (k : s.Fits Y) : X.Arrow Y → Stage.Obj.Hom (base X h) (base Y k)
  transCut_top {X} (h : s.Fits X) : transCut h (fun _ => ⊤) = ⊤
  transCut_bot {X} (h : s.Fits X) : transCut h (fun _ => ⊥) = ⊥
  transCut_inf {X} (h : s.Fits X) (U V : X.Cuts) :
    transCut h (fun i => U i ⊓ V i) = transCut h U ⊓ transCut h V
  transCut_sup {X} (h : s.Fits X) (U V : X.Cuts) :
    transCut h (fun i => U i ⊔ V i) = transCut h U ⊔ transCut h V
  transCut_len {X} (h : s.Fits X) (U : X.Cuts) :
    s.Reads (fun i => len (U i)) (len (transCut h U))
  transMap_id {X} (h : s.Fits X) :
    transMap h h (fun i => Stage.Obj.Hom.id (X i)) = Stage.Obj.Hom.id (base X h)
  transMap_add {X Y} (h : s.Fits X) (k : s.Fits Y) (f g : X.Arrow Y) :
    transMap h k (fun i => (f i).add (g i)) = (transMap h k f).add (transMap h k g)
  transMap_comp {X Y Z} (h : s.Fits X) (k : s.Fits Y) (d : s.Fits Z)
    (g : Y.Arrow Z) (f : X.Arrow Y) :
    transMap h d (fun i => (g i).comp (f i)) = (transMap k d g).comp (transMap h k f)
  transCut_map {X Y} (h : s.Fits X) (k : s.Fits Y) (f : X.Arrow Y) (U : X.Cuts) :
    transCut k (fun i => (f i).map (U i)) = (transMap h k f).map (transCut h U)
  transCut_comap {X Y} (h : s.Fits X) (k : s.Fits Y) (f : X.Arrow Y) (V : Y.Cuts) :
    transCut h (fun i => (f i).comap (V i)) = (transMap h k f).comap (transCut k V)
  transCut_surj {X} (h : s.Fits X) : Function.Surjective (transCut h)
  covers (x : D.Obj) : ∃ X h, Nonempty (Stage.Obj.Iso (base X h) x)

namespace StagePortal

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage} (P : StagePortal s C D)

structure Link (X : ObFam C) (x : D.Obj) where
  bound : s.Fits X
  iso : Stage.Obj.Iso (P.base X bound) x

def Link.cut {P : StagePortal s C D} {X : ObFam C} {x : D.Obj}
    (l : P.Link X x) (U : X.Cuts) : x.Cut :=
  l.iso.inv.comap (P.transCut l.bound U)

def Link.map {P : StagePortal s C D} {X Y : ObFam C} {x y : D.Obj}
    (l : P.Link X x) (m : P.Link Y y) (f : X.Arrow Y) : Stage.Obj.Hom x y :=
  (m.iso.hom.comp (P.transMap l.bound m.bound f)).comp l.iso.inv

/-- Compatibility with motion (verbatim OAI Bundle/StagePortal/Defs.lean:99-111). -/
structure Swing (M : ∀ i, (C i).Motion) (N : D.Motion) where
  mapSemi {X Y : ObFam C} {x y : D.Obj} (l : P.Link X x) (m : P.Link Y y)
    (t : ℝ) (f : ∀ i, X i → Y i) (hf : ∀ i, (M i).Semi t (X i) (Y i) (f i)) : x →+ y
  semi {X Y : ObFam C} {x y : D.Obj} (l : P.Link X x) (m : P.Link Y y) (t f hf) :
    N.Semi t x y (mapSemi l m t f hf)
  mapSemi_zero {X Y : ObFam C} {x y : D.Obj} (l : P.Link X x) (m : P.Link Y y) (f : X.Arrow Y) :
    mapSemi l m 0 (fun i => f i) (fun i => (M i).zero.mpr (f i).isHom) = (l.map m f).toAdd
  mapSemi_comp {X Y Z : ObFam C} {x y z : D.Obj}
    (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)
    (t₁ t₂ : ℝ) (f : ∀ i, X i → Y i) (hf : ∀ i, (M i).Semi t₁ (X i) (Y i) (f i))
    (g : ∀ i, Y i → Z i) (hg : ∀ i, (M i).Semi t₂ (Y i) (Z i) (g i)) :
    mapSemi l n (t₁ + t₂) (fun i a => g i (f i a)) (fun i => (M i).comp (hf i) (hg i)) =
      (mapSemi m n t₂ g hg).comp (mapSemi l m t₁ f hf)

end StagePortal

/-- StagePortal existence interface (verbatim OAI Bundle/StagePortal/Defs.lean:116-120). -/
class StagePortalTheory : Prop where
  motion {I : Type} (s : ScoreScale I) {C : I → Stage} [∀ i, (C i).Bounded]
    (M : ∀ i, (C i).Motion) (u : ℝ) (hu : 0 < u) :
    ∃ (D : Stage) (P : StagePortal s C D) (N : D.Motion),
      D.Bounded ∧ D.Strict ∧ (s.Free → D.Full) ∧ N.unit = u ∧ Nonempty (P.Swing M N)

/-! ## Weak Curves and Bundles (Bundle.WC) -/

namespace WC

structure Skin {V : Type} (C : Stage) {H : V → Stage} (motion : ∀ v, (H v).Motion) where
  obj : C.Obj
  loc : ∀ v, Tower (motion v)
  red (v) : obj.Cut → (loc v).Sub
  red_mono (v) : Monotone (red v)

structure Contour {V : Type} (C : Stage) {H : V → Stage} (motion : ∀ v, (H v).Motion)
    extends Skin C motion where
  base (v) : (loc v).Lat

structure Ink {V : Type} {C : Stage} {H : V → Stage} {motion : ∀ v, (H v).Motion}
    (Label : Contour C motion → Type 2) (obj : C.Obj)
    (loc : ∀ v, Tower (motion v)) (base : ∀ v, (loc v).Lat) where
  red (v) : obj.Cut → (loc v).Sub
  mono (v) : Monotone (red v)
  label : Label ⟨⟨obj, loc, red, mono⟩, base⟩

structure Data {V : Type} (wt : V → ℝ) where
  pos (v) : 0 < wt v
  C : Stage
  H : V → Stage
  motion : ∀ v, (H v).Motion
  unit (v) : (motion v).unit = 1
  cFull : C.Full
  cBounded : C.Bounded
  hFull (v) : (H v).Full
  hBounded (v) : (H v).Bounded
  Label : Contour C motion → Type 2
  d {F : Contour C motion} : Label F → F.obj.Cut → WithBot ℝ

abbrev Face {V : Type} {wt : V → ℝ} (W : Data wt) := Contour W.C W.motion

structure Coat {V : Type} {wt : V → ℝ} (W : Data wt) (F : Face W) where
  origin : ∀ v, (F.loc v).Lat
  near : ∀ᶠ v in cofinite, F.base v = origin v
  label : W.Label ⟨F.toSkin, origin⟩

structure Bundle {V : Type} {wt : V → ℝ} (W : Data wt) extends face : Face W where
  coat : Coat W face

namespace Bundle
variable {V : Type} {wt : V → ℝ} {W : Data wt}

def deg (A : Bundle W) (U : A.obj.Cut) : WithBot ℝ :=
  W.d A.coat.label U +
    ↑(∑ᶠ v, wt v * (A.red v U).idx (A.base v) (A.coat.origin v))

def Good (A : Bundle W) (U : A.obj.Cut) : Prop := A.deg U ≠ ⊥
def price (A : Bundle W) (U : A.obj.Cut) : ℝ := (A.deg U).unbotD 0
def mass (A : Bundle W) : ℝ := A.price ⊤
def Neutral (A : Bundle W) (U : A.obj.Cut) : Prop := A.deg U = 0

structure Semistable (A : Bundle W) : Prop where
  top : A.Neutral ⊤
  le (U) : A.deg U ≤ 0

def Fee (A B : Bundle W) (f : Stage.Obj.Hom A.obj B.obj) (c : ℝ) : Prop :=
  ∀ U : A.obj.Cut, A.Good U →
    B.Good (f.map U) ∧ A.deg U ≤ B.deg (f.map U) + ↑c

def Sync (A B : Bundle W) (f : Stage.Obj.Hom A.obj B.obj) (v : V)
    (g : Tower.Hom (A.loc v) (B.loc v)) : Prop :=
  ∀ U : A.obj.Cut, ∀ x, x ∈ (A.red v U).sg → g.toAdd x ∈ (B.red v (f.map U)).sg

end Bundle

class Sound {V : Type} {wt : V → ℝ} (W : Data wt) : Prop where
  deg_bot (A : Bundle W) : A.deg ⊥ = 0
  deg_top_ne (A : Bundle W) : A.Good ⊤
  val (A : Bundle W) {U V : A.obj.Cut} : A.Good U → A.Good V →
    A.deg (U ⊓ V) + A.deg (U ⊔ V) ≥ A.deg U + A.deg V

end WC

end Conjectures.Bsd.ShaFaithfulV3
