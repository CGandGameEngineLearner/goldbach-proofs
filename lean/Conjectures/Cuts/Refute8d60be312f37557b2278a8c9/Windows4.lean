import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Stacks
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows3

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Window.Transfer -/
noncomputable section FromC02WindowTransfer

section
noncomputable section

namespace Conjectures.Bsd.BookModel.C02.Cell
open Conjectures.Bsd.SeedC03.HeckeWeil.G SlotsLA

variable {Pt : Slots → Type*} (c : Cell Pt) [∀ I, Lattice (Pt I)]
  (lo hi : ∀ I, Pt I)
variable {α : Type*} {Q : α → Slots → Type*}
  (d : ∀ a, Cell (Q a)) [∀ a I, Lattice (Q a I)]
  (bot top : ∀ a I, Q a I)

structure Sim where
  rel {I} : Pt I → (∀ a, Q a I) → Prop
  total {I} (x : Pt I) : lo I ≤ x → x ≤ hi I → ∃ z, rel x z
  uniq {I} {x y : Pt I} {z} : rel x z → rel y z → x = y
  bot (I) : rel (lo I) (fun a => bot a I)
  top (I) : rel (hi I) (fun a => top a I)
  inf {I} {x y : Pt I} {z w} : rel x z → rel y w → rel (x ⊓ y) (z ⊓ w)
  sup {I} {x y : Pt I} {z w} : rel x z → rel y w → rel (x ⊔ y) (z ⊔ w)
  stack (K I : Slots) {x : K → Pt I} {z : K → ∀ a, Q a I} : (∀ i, rel (x i) (z i)) →
    rel (c.stack K I x) (fun a => (d a).stack K I fun i => z i a)
  perm (I J : Slots) (e : I ≃ J) {x z} : rel x z →
    rel (c.perm I J e x) (fun a => (d a).perm I J e (z a))
  mix (I : Slots) (g : I.GLQ) {x z} : rel x z →
    rel (c.mix I g x) (fun a => (d a).mix I g (z a))

end Conjectures.Bsd.BookModel.C02.Cell
end
end
noncomputable section
namespace Conjectures.Bsd.BookModel.C02.Cell
open Conjectures.Bsd.SeedC03.HeckeWeil.G SlotsLA

variable {α : Type*} {V : α → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module ℚ (V a)]

section Product
variable {W : Type*} [AddCommGroup W] [Module ℚ W] (e : W ≃ₗ[ℚ] ∀ a, V a)
  {ι κ : Type*}

private def proj (x : ι → W) (a : α) : ι → V a :=
  fun i => e (x i) a

private theorem proj_surj : Function.Surjective (proj e (ι := ι)) := by
  intro y
  refine ⟨fun i => e.symm fun a => y a i, ?_⟩
  funext a i
  simp only [proj, LinearEquiv.apply_symm_apply]

private theorem proj_ext {x y : ι → W}
    (h : ∀ a, proj e x a = proj e y a) : x = y :=
  funext fun i => e.injective (funext fun a => congrFun (h a) i)

@[simp] private theorem proj_zero (a : α) : proj e (0 : ι → W) a = 0 := by
  funext; simp [proj]

@[simp] private theorem proj_add (x y : ι → W) (a : α) :
    proj e (x + y) a = proj e x a + proj e y a := by funext; simp [proj]

@[simp] private theorem proj_smul (r : ℚ) (x : ι → W) (a : α) :
    proj e (r • x) a = r • proj e x a := by funext; simp [proj]

variable (B D : ∀ a, Submodule ℚ (ι → V a))

private def product : Submodule ℚ (ι → W) :=
  { add_mem' hx hy a := by rw [proj_add]; exact (B a).add_mem (hx a) (hy a)
    carrier := {x | ∀ a, proj e x a ∈ B a}
    zero_mem' a := by simp
    smul_mem' r _ hx a := by rw [proj_smul]; exact (B a).smul_mem _ (hx a) }
@[simp] private theorem mem_product (x : ι → W) :
    x ∈ product e B ↔ ∀ a, proj e x a ∈ B a := Iff.rfl

private theorem product_order_reflect (h : product e B ≤ product e D) : B ≤ D := by
  classical
  intro a v hv
  obtain ⟨x, hx⟩ := proj_surj e (Pi.single a v)
  have xB : x ∈ product e B := by
    rw [mem_product, hx]
    intro b
    by_cases hb : b = a
    · subst b; simpa using hv
    · rw [Pi.single_eq_of_ne hb]; exact (B b).zero_mem
  have := (mem_product ..).mp (h xB) a
  rwa [hx, Pi.single_eq_same] at this

private theorem product_bot :
    product e (fun a => (⊥ : Submodule ℚ (ι → V a))) = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  rw [Submodule.mem_bot ℚ]
  refine proj_ext e fun a => ?_
  rw [proj_zero]
  exact (Submodule.mem_bot ..).mp ((mem_product ..).mp hx a)

private theorem product_top :
    product e (fun a => (⊤ : Submodule ℚ (ι → V a))) = ⊤ := by
  ext x; simp

private theorem product_inf :
    product e (fun a => B a ⊓ D a) = product e B ⊓ product e D := by
  ext x
  simp only [Submodule.mem_inf, mem_product, forall_and]

private theorem product_sup :
    product e (fun a => B a ⊔ D a) = product e B ⊔ product e D := by
  ext z
  simp only [mem_product, Submodule.mem_sup]
  constructor
  · intro h
    choose b hb d hd eq using h
    obtain ⟨x, hx⟩ := proj_surj e b
    obtain ⟨y, hy⟩ := proj_surj e d
    subst b; subst d
    refine ⟨x, hb, y, hd, proj_ext e fun a => ?_⟩
    rw [proj_add]
    exact eq a
  · rintro ⟨x, hx, y, hy, rfl⟩ a
    exact ⟨_, hx a, _, hy a, (proj_add ..).symm⟩

private theorem product_striped (b : κ → ∀ a, Submodule ℚ (ι → V a)) :
    product e (fun a => striped _ fun i => b i a) = striped _ (fun i => product e (b i)) := by
  ext z
  simp only [mem_product, mem_striped]
  exact forall_comm

private theorem product_map_expand [Fintype ι] (g : (ι → ℚ) →ₗ[ℚ] κ → ℚ) :
    product e (fun a => (B a).map (expand _ g)) = (product e B).map (expand _ g) := by
  have eq (x : ι → W) (a) : proj e (expand W g x) a = expand (V a) g (proj e x a) :=
    funext fun j => map_expand ((LinearMap.proj a).comp e.toLinearMap) g x j
  ext y
  simp only [mem_product, Submodule.mem_map]
  constructor
  · intro h
    choose b hb eqb using h
    obtain ⟨x, rfl⟩ := proj_surj e b
    refine ⟨x, hb, proj_ext e fun a => ?_⟩
    rw [eq, eqb]
  · rintro ⟨x, hx, rfl⟩ a
    exact ⟨_, hx a, (eq ..).symm⟩

private theorem product_map_relabel [Fintype ι] (p : ι ≃ κ) :
    product e (fun a => (B a).map (relabel _ p).toLinearMap) =
      (product e B).map (relabel _ p).toLinearMap := by
  simpa only [expand_relabel] using product_map_expand e B (relabel ℚ p).toLinearMap

end Product

variable {Pt : Slots → Type*} {c : Cell Pt} [∀ I, Lattice (Pt I)]
  {lo hi : ∀ I, Pt I}
variable {Q : α → Slots → Type*}
  {d : ∀ a, Cell (Q a)} [∀ a I, Lattice (Q a I)]
  {bot top : ∀ a I, Q a I}

private theorem win_of_sim_covers [Small.{1} (∀ a, V a)]
    (s : Sim c lo hi d bot top)
    (C : ∀ a, (d a).Cover (bot a) (top a) (V a)) :
    c.Win lo hi := by
  let W := Shrink.{1} (∀ a, V a)
  let k : W ≃ ∀ a, V a := (equivShrink _).symm
  let : AddCommGroup W := k.addCommGroup
  let : Module ℚ W := k.addEquiv.module ℚ
  let e : W ≃ₗ[ℚ] ∀ a, V a := k.addEquiv.linearEquiv ℚ
  apply win_of_cover _ _ _ W
  refine {
    rel := fun x U => ∃ z B, s.rel x z ∧ (∀ a, (C a).rel (z a) (B a)) ∧ U = product e B
    total := ?_
    uniq := ?_
    bot := fun I => ⟨_, _, s.bot _, fun a => (C a).bot I, (product_bot e).symm⟩
    top := fun I => ⟨_, _, s.top _, fun a => (C a).top I, (product_top e).symm⟩
    inf := ?_
    sup := ?_
    stack := ?_
    perm := ?_
    mix := ?_
  }
  · intro I x loX xHi
    obtain ⟨z, hx⟩ := s.total x loX xHi
    let w : ∀ a, Q a I := fun a => bot a I ⊔ z a ⊓ top a I
    have hw : s.rel x w := by
      have := s.sup (s.bot I) (s.inf hx (s.top I))
      rwa [inf_eq_left.mpr xHi, sup_eq_right.mpr loX] at this
    have cover (a) := (C a).total (w a) le_sup_left
      (sup_le ((C a).bounds ((C a).top _)).1 inf_le_right)
    choose B h using cover
    exact ⟨_, _, _, hw, h, rfl⟩
  · rintro I x y _ ⟨z, B, hx, hz, rfl⟩ ⟨w, D, hy, hw, eq⟩
    obtain rfl : B = D := le_antisymm
      (product_order_reflect _ _ _ eq.le) (product_order_reflect _ _ _ eq.ge)
    obtain rfl : z = w := funext fun a => (C a).uniq (hz a) (hw a)
    exact s.uniq hx hy
  · rintro I x y _ _ ⟨z, B, hx, hz, rfl⟩ ⟨w, D, hy, hw, rfl⟩
    exact ⟨_, _, s.inf hx hy, fun a => (C a).inf (hz a) (hw a), (product_inf e B D).symm⟩
  · rintro I x y _ _ ⟨z, B, hx, hz, rfl⟩ ⟨w, D, hy, hw, rfl⟩
    exact ⟨_, _, s.sup hx hy, fun a => (C a).sup (hz a) (hw a), (product_sup e B D).symm⟩
  · intro K I x U h
    choose z B hx hz eq using h
    rw [funext eq]
    exact ⟨_, _, s.stack K I hx, fun a => (C a).stack K I fun i => hz i a,
      (product_striped e B).symm⟩
  · rintro I J p x _ ⟨z, B, hx, hz, rfl⟩
    exact ⟨_, _, s.perm I J p hx, fun a => (C a).perm I J p (hz a),
      (product_map_relabel e B p).symm⟩
  · rintro I g x _ ⟨z, B, hx, hz, rfl⟩
    exact ⟨_, _, s.mix I g hx, fun a => (C a).mix I g (hz a),
      (product_map_expand e B g.toLinearMap).symm⟩

theorem Win.of_sim [Small.{1} α]
    (hu : ∀ a, (d a).Win (bot a) (top a))
    (s : Sim c lo hi d bot top) :
    c.Win lo hi := by
  choose V add mod cov using hu
  exact win_of_sim_covers s fun a => (cov a).some

theorem Cover.win {W : Type*} [AddCommGroup W] [Module ℚ W] [Small.{1} W]
    (C : c.Cover lo hi W) : c.Win lo hi := by
  refine win_of_sim_covers (α := Unit) ?_ (fun _ => C)
  exact {
    rel := fun x z => x = z ()
    total := fun x _ _ => ⟨fun _ => x, rfl⟩
    uniq := fun h g => h.trans g.symm
    bot := fun _ => rfl
    top := fun _ => rfl
    inf := fun h g => congrArg₂ _ h g
    sup := fun h g => congrArg₂ _ h g
    stack := fun _ _ {_ _} h => congrArg _ (funext h)
    perm := fun _ _ _ {_ _} h => congrArg _ h
    mix := fun _ _ {_ _} h => congrArg _ h
  }

theorem Win.of_injective
    {Q : Slots → Type*} {e : Cell Q} [∀ I, Lattice (Q I)]
    (f : ∀ I, Pt I → Q I)
    (win : e.Win (fun I => f I (lo I)) (fun I => f I (hi I)))
    (inj : ∀ I, Function.Injective (f I))
    (inf : ∀ I x y, f I (x ⊓ y) = f I x ⊓ f I y)
    (sup : ∀ I x y, f I (x ⊔ y) = f I x ⊔ f I y)
    (stack : ∀ K I x, f _ (c.stack K I x) = e.stack K I fun i => f I (x i))
    (perm : ∀ I J p x, f J (c.perm I J p x) = e.perm I J p (f I x))
    (mix : ∀ I g x, f I (c.mix I g x) = e.mix I g (f I x)) :
    c.Win lo hi :=
  Win.of_sim (fun _ : Unit => win) {
    rel := fun x z => f _ x = z ()
    total := fun x _ _ => ⟨fun _ => f _ x, rfl⟩
    uniq := fun h g => inj _ (h.trans g.symm)
    bot := fun _ => rfl
    top := fun _ => rfl
    inf := fun h g => (inf ..).trans (congrArg₂ _ h g)
    sup := fun h g => (sup ..).trans (congrArg₂ _ h g)
    stack := fun _ _ {_ _} h => (stack ..).trans (congrArg _ (funext h))
    perm := fun _ _ _ {_ _} h => (perm ..).trans (congrArg _ h)
    mix := fun _ _ {_ _} h => (mix ..).trans (congrArg _ h)
  }

end Conjectures.Bsd.BookModel.C02.Cell

end
end FromC02WindowTransfer

/- C02.Window.Concrete -/
noncomputable section FromC02WindowConcrete

noncomputable section
namespace Conjectures.Bsd.BookModel.C02.Cell
open Conjectures.Bsd.SeedC03.HeckeWeil.G SlotsLA

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

section

def concrete : Cell (fun I => Submodule ℚ (I → V)) where
  stack _ _ := striped V
  perm _ _ p x := x.map (relabel V p).toLinearMap
  mix _ g x := x.map (expand V g.toLinearMap)

variable {V}

def boxed (I : Slots) (M : Submodule ℚ V) : Submodule ℚ (I → V) :=
  Submodule.pi Set.univ fun _ => M

@[simp]
theorem mem_boxed {I : Slots} {M : Submodule ℚ V} {x : I → V} :
    x ∈ boxed I M ↔ ∀ i, x i ∈ M := by simp [boxed, Submodule.mem_pi]

end

variable {V}
variable {M N : Submodule ℚ V}
  {W : Type*} [AddCommGroup W] [Module ℚ W]

private theorem preimage_sup (f : V →ₗ[ℚ] W) (hf : Function.Surjective f)
    (x y : Submodule ℚ W) :
    (x ⊔ y).comap f = x.comap f ⊔ y.comap f := by
  ext v
  simp only [Submodule.mem_comap, Submodule.mem_sup]
  constructor
  · rintro ⟨x', hx, y', hy, h⟩
    obtain ⟨a, rfl⟩ := hf x'
    refine ⟨a, hx, v - a, ?_, by abel⟩
    rwa [map_sub, ← h, add_sub_cancel_left]
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, ha, _, hb, (map_add f a b).symm⟩

private def cols (I : Slots) (f : V →ₗ[ℚ] W) : (I → V) →ₗ[ℚ] (I → W) where
  toFun x i := f (x i)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' _ _ := funext fun _ => map_smul ..

private theorem cols_expand (I J : Slots) (f : V →ₗ[ℚ] W)
    (g : (I → ℚ) →ₗ[ℚ] J → ℚ) (x : I → V) :
    cols J f (expand V g x) = expand W g (cols I f x) :=
  funext fun j => map_expand f g x j

variable (q : N →ₗ[ℚ] W)

private def window (I : Slots) (x : Submodule ℚ (I → W)) : Submodule ℚ (I → V) :=
  (x.comap (cols I q)).map (cols I N.subtype)

private theorem mem_window (I : Slots) (x : Submodule ℚ (I → W)) (v : I → V) :
    v ∈ window q I x ↔ ∃ y, cols I q y ∈ x ∧ cols I N.subtype y = v := by
  rw [window, Submodule.mem_map]
  simp only [Submodule.mem_comap]

private theorem window_stack (K I : Slots) (x : K → Submodule ℚ (I → W)) :
    striped _ (fun k => window q I (x k)) = window q (K.prod I) (striped _ x) := by
  ext v
  rw [mem_window]
  simp only [mem_striped, mem_window]
  constructor
  · intro h
    choose y hy hv using h
    refine ⟨fun p => y p.1 p.2, hy, ?_⟩
    funext p
    exact congrFun (hv p.1) p.2
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (k,i), hy k, rfl⟩

private theorem window_map (I J : Slots) (g : (I → ℚ) ≃ₗ[ℚ] J → ℚ)
    (x : Submodule ℚ (I → W)) :
    (window q I x).map (expand V g.toLinearMap) =
      window q J (x.map (expand W g.toLinearMap)) := by
  ext v
  simp only [Submodule.mem_map, mem_window]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, hy, (cols_expand _ _ q _ y).symm⟩, cols_expand ..⟩
  · rintro ⟨y, ⟨z, hz, eq⟩, rfl⟩
    obtain ⟨y, rfl⟩ := (expand_bijective g).2 y
    rw [cols_expand] at eq
    have := (expand_bijective g).1 eq
    subst z
    exact ⟨_, ⟨_, hz, rfl⟩, (cols_expand ..).symm⟩

private theorem concrete_via [Small.{1} W] (mn : M ≤ N)
    (hq : Function.Surjective q) (ker : ∀ v, q v = 0 ↔ (v : V) ∈ M) :
    (concrete V).Win (boxed · M) (boxed · N) := by
  have test (I : Slots) (y : I → N) :
      cols I q y = 0 ↔ cols I N.subtype y ∈ boxed I M := by
    rw [funext_iff, mem_boxed]
    exact forall_congr' fun i => ker (y i)
  refine Cover.win (W := W) {
    rel := fun x u => x = window q _ u
    total := ?_
    uniq := fun h g => h.trans g.symm
    bot := ?_
    top := ?_
    inf := ?_
    sup := ?_
    stack := ?_
    perm := ?_
    mix := ?_
  }
  · intro I x hx hx'
    refine ⟨(x.comap (cols I N.subtype)).map (cols I q), ?_⟩
    unfold window
    rw [Submodule.comap_map_eq, sup_eq_left.mpr _, Submodule.map_comap_eq_self]
    · intro v hv
      have := mem_boxed.mp (hx' hv)
      exact ⟨fun i => ⟨_, this i⟩, rfl⟩
    · intro y hy
      exact Submodule.mem_comap.mpr (hx ((test I y).mp hy))
  · intro I
    ext v
    rw [mem_window]
    simp only [Submodule.mem_bot, test]
    constructor
    · intro hv
      exact ⟨fun i => ⟨_, mn (mem_boxed.mp hv i)⟩, hv, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  · intro I
    ext v
    rw [mem_window, mem_boxed]
    constructor
    · intro hv
      exact ⟨fun i => ⟨_, hv i⟩, Submodule.mem_top, rfl⟩
    · rintro ⟨y, -, rfl⟩ i
      exact (y i).property
  · rintro I _ _ x y rfl rfl
    unfold window
    rw [Submodule.comap_inf, Submodule.map_inf]
    exact fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  · rintro I _ _ x y rfl rfl
    unfold window
    rw [preimage_sup, Submodule.map_sup]
    intro v
    choose y hy using fun i => hq (v i)
    exact ⟨y, funext hy⟩
  · intro K I x u hx
    rw [funext hx]
    exact window_stack ..
  · rintro I J p _ u rfl
    have := window_map q I J (relabel ℚ p) u
    rw [expand_relabel, expand_relabel] at this
    exact this
  · rintro I g _ u rfl
    exact window_map ..

theorem concrete_win [Small.{1} V] (mn : M ≤ N) :
    (concrete V).Win (boxed · M) (boxed · N) := by
  let K := M.comap N.subtype
  have : Small.{1} (N ⧸ K) := small_of_surjective K.mkQ_surjective
  exact concrete_via _ mn K.mkQ_surjective fun _ => Submodule.Quotient.mk_eq_zero K

end Conjectures.Bsd.BookModel.C02.Cell

end
end FromC02WindowConcrete

/- C02.PP.Finish -/
noncomputable section FromC02PPFinish

noncomputable section
namespace Conjectures.Bsd.BookModel.PP

namespace Target
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Conjectures.Bsd.SeedC03.HeckeWeil.G Layout

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C Z : Rows ι} {L M N : Layout τ}
variable (I J : Slots)
variable {E : Env X} [E.Laws]

open C02 Cell SlotsLA

abbrev literal (E : Env X) [E.Laws] (A : Rows ι) (L : Layout τ) :
    Cell (fun I => Obj E (arrayRows I A) L) where
  stack I J P := Obj.gate (fuseGate I J A) (.refl _) (Obj.stack I P)
  perm I J e P := Obj.gate (permGate I J A e) (.refl _) P
  mix I g P := Obj.move (.mix I g) (.refl _) P

open Mat

omit [E.Laws] in

def test (m : Model X L Z) (P : Obj E (arrayRows I A) L) : Submodule ℚ (I → Mat Z A) :=
  (P.val m).map (coords I).toLinearMap

omit [E.Laws] in
lemma test_mem (m : Model X L Z) (P : Obj E (arrayRows I A) L) (f) :
    coords I f ∈ test I m P ↔ f ∈ P.val m := by
  simp [test]

lemma test_const (m : Model X L Z) (P : Obj E A L) :
    test I m (Obj.stack I (fun _ => P)) = boxed I (P.val m) := by
  ext x
  obtain ⟨f,rfl⟩ := (coords I).surjective x
  rw [test_mem, mem_boxed]
  rfl

lemma test_stack (m : Model X L Z) (P : I → Obj E (arrayRows J A) L) :
    test (I.prod J) m ((literal E A L).stack I J P) =
      striped _ (fun i => test J m (P i)) := by
  ext x
  obtain ⟨f,rfl⟩ := (coords (I.prod J)).surjective x
  let e := Iso.gate (fuseGate I J A)
  obtain ⟨f,rfl⟩ : ∃ f', f = (Mat.comp e.hom f') := ⟨_, (e.hom_inv_assoc f).symm⟩
  rw [test_mem, mem_striped]
  simp only [literal, Obj.gate_val, Form.rel_id]
  change (Mat.comp e.hom f) ∈ (Form.im e.hom _) m ↔ _
  rw [Form.im_iso_mem, Obj.stack_val, Form.mem_stack]
  refine forall_congr' fun i => ?_
  have h : (fun j => coords (I.prod J) ((Mat.comp e.hom f)) (i,j)) = coords J ((Mat.comp (take I i) f)) :=
    funext fun j => take_fuse I J f (i,j)
  rw [h, test_mem]

lemma test_motion (m : Model X L Z) (e : Iso (arrayRows I A) (arrayRows J A))
    (F : (I → Mat Z A) →ₗ[ℚ] (J → Mat Z A))
    (h : ∀ f, coords J ((Mat.comp e.hom f)) = F (coords I f))
    (P : Obj E (arrayRows I A) L) :
    test J m (Obj.move e (.refl _) P) = (test I m P).map F := by
  rw [test, Obj.move_val, Form.rel_id, test]
  change ((P.val m).map e.hom.post).map _ = _
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext h

lemma test_perm (m : Model X L Z) (e : I ≃ J) (P : Obj E (arrayRows I A) L) :
    test J m ((literal E A L).perm I J e P) =
      (test I m P).map (relabel _ e).toLinearMap :=
  test_motion I J m (.gate (permGate I J A e)) (relabel _ e).toLinearMap
    (fun f => funext fun k => take_perm I J e f k) P

lemma test_mix (m : Model X L Z) (g : I.GLQ) (P : Obj E (arrayRows I A) L) :
    test I m ((literal E A L).mix I g P) =
      (test I m P).map (expand _ g.toLinearMap) := by
  refine test_motion I I m (.mix I g) _ ?_ P
  intro f
  funext j
  classical
  rw [expand_apply]
  change (Mat.comp (take I j) (Mat.comp (Mat.mix I g) f)) = _
  rw [take_mix]
  simp only [coeff_apply]
  rfl

lemma literal_win (P Q : Obj E A L) (h : P ≤ Q) :
    (literal E A L).Win
      (fun I => Obj.stack I (fun _ => P)) (fun I => Obj.stack I (fun _ => Q)) := by
  refine Win.of_sim (fun m : Σ Z, Model X L Z =>
    concrete_win (h m.2)) {
      rel := fun {I} R f => ∀ m, test I m.2 R = f m
      total := fun R _ _ => ⟨_,fun _ => rfl⟩
      uniq := ?_
      bot := fun _ _ => test_const ..
      top := fun _ _ => test_const ..
      inf := ?_
      sup := ?_
      stack := ?_
      perm := ?_
      mix := ?_ }
  · intro I R S f hr hs
    refine Obj.ext (Form.ext_mem fun {Z} m a => ?_)
    rw [← test_mem I, ← test_mem I]
    rw [show test I m R = test I m S from (hr ⟨_,m⟩).trans (hs ⟨_,m⟩).symm]
  · intro I R S f g hr hs m
    rw [Pi.inf_apply, ← hr, ← hs]
    exact Submodule.map_inf _ (coords I).injective
  · intro I R S f g hr hs m
    rw [Pi.sup_apply, ← hr, ← hs]
    exact Submodule.map_sup ..
  · intro I J R f hr m
    simp_rw [← hr]
    exact test_stack ..
  · intro I J e R f hr m
    simp_rw [← hr]
    exact test_perm ..
  · intro I g R f hr m
    simp_rw [← hr]
    exact test_mix ..

open Filter
open scoped Topology

def Limit (x : Space E A L) (P : ℕ → Obj E A L) : Prop :=
  Tendsto (fun n => put (P n)) atTop (𝓝 x)

lemma hasLimit (x : Space E A L) : ∃ P, Limit x P := by
  obtain ⟨y,hy,k⟩ := mem_closure_iff_seq_limit.mp (densePut x)
  choose P h using hy
  exact ⟨P,by simpa only [Limit, h] using k⟩

namespace Limit

variable {x y : Space E A L} {P Q : ℕ → Obj E A L}

lemma inf (h : Limit x P) (k : Limit y Q) :
    Limit (x ⊓ y) (P ⊓ Q) := by
  simp only [Limit, Pi.inf_apply, put_inf]
  exact Tendsto.inf_nhds h k

lemma sup (h : Limit x P) (k : Limit y Q) :
    Limit (x ⊔ y) (P ⊔ Q) := by
  simp only [Limit, Pi.sup_apply, put_sup]
  exact Tendsto.sup_nhds h k

lemma move (e : Iso A B) (h : Limit x P) :
    Limit (motion e (.refl _) x) (fun n => Obj.move e (.refl _) (P n)) := by
  simp only [Limit, ← motion_put]
  exact ((continuous_motion ..).tendsto x).comp h

lemma stack {x : I → Space E A L} {P : I → ℕ → Obj E A L}
    (h : ∀ i, Limit (x i) (P i)) :
    Limit (array I x) (fun n => Obj.stack I (fun i => P i n)) := by
  have t : Tendsto (fun n i => put (P i n)) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr h
  simp only [Limit, ← array_put]
  exact ((continuous_array I).tendsto x).comp t

end Limit

abbrev cell (E : Env X) [E.Laws] (A : Rows ι) (L : Layout τ) :
    Cell (fun I => Space E (arrayRows I A) L) where
  stack I J x := act (fuseGate I J A) (.refl _) (array I x)
  perm I J e x := act (permGate I J A e) (.refl _) x
  mix I g x := blend I g x

lemma win (x y : Space E A L) (xy : x ≤ y) :
    (cell E A L).Win (basedEnd (fun I => array I) x) (basedEnd (fun I => array I) y) := by
  obtain ⟨P,h⟩ := hasLimit x
  obtain ⟨Q,k⟩ := hasLimit y
  have k' := h.sup k
  rw [sup_eq_right.mpr xy] at k'
  exact Win.of_sim (fun n => literal_win (P n) ((P ⊔ Q) n) le_sup_left) {
    rel := Limit
    total := fun z _ _ => hasLimit z
    uniq := fun hz hz' => tendsto_nhds_unique hz hz'
    bot := fun I => Limit.stack I (fun _ => h)
    top := fun I => Limit.stack I (fun _ => k')
    inf := Limit.inf
    sup := Limit.sup
    stack := fun I _ {_ _} hz => Limit.move _ (Limit.stack I hz)
    perm := fun _ _ _ => Limit.move _
    mix := fun _ _ => Limit.move _ }

lemma based : (cell E A L).Based (fun I => array I) := by
  intro I x
  simp only [cell]
  rw [fuse_array I singleSlot (fun i _ => x i), perm_array]
  rfl

lemma basedLat : BasedLat (array (E := E) (A := A) (L := L)) where
  inf x y := array_inf _ (fun _ => x) (fun _ => y)
  sup x y := array_sup _ (fun _ => x) (fun _ => y)

lemma looseWin : Mark.LooseWindow (web E) := fun _ => win

local instance : Mark.Loose (web E) where
  toLooseData := inferInstance
  lstk_inf I := array_inf I
  lstk_sup I := array_sup I
  lstk_shift I := array_shift I
  dist_lstk I := array_dist I
  lstk_const I := array_const I
  lstk_ten I := array_tensor I
  ctrl_lstk I := ctrl_array I
  perm_lstk I J := perm_array I J
  fuse_lstk I J := fuse_array I J

  lmix_id I := blend_id I
  lmix_trans I := blend_trans I
  lmix_inf I _ g := motion_inf (.mix I g) _
  lmix_shift I _ g := motion_shift (.mix I g) _
  dist_lmix I _ g := motion_dist (.mix I g) _
  lmix_act I _ _ g e := blend_act I g e.1 e.2
  lmix_ten I := blend_tensor I
  lmix_const I := blend_const I

  lmix_only I _ g i j hg x u h :=
    (win u x h).mix_only based I g i j hg
  lshear_elim x y u v h₁ h₂ h₃ h₄ :=
    (win u v (h₁.trans h₃)).shear_elim based basedLat x y h₁ h₂ h₃ h₄

theorem realizes : Goal where
  realizes E :=
    ⟨web E, inferInstance, inferInstance, inferInstance, point E,
      works E looseWin fuseMix (fun I => point_stack I) (fun I => point_mix I)⟩

end Target
end Conjectures.Bsd.BookModel.PP

end
end FromC02PPFinish
