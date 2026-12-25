import Mathlib
import Conjectures.Bsd.ClosureLowerWaveCV1

/-!
SPDX-License-Identifier: Apache-2.0
Ported from github.com/openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2
Source file: OAI/NumberTheory/BSD/RADCOM/Cat/Builder/Seed.lean
-/

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

universe u v w

structure Preadd (O : Type u) (Hom : O → O → Type v)
    [∀ A B, AddCommGroup (Hom A B)] where
  id (A) : Hom A A
  comp {A B C} : Hom B C → Hom A B → Hom A C
  plus : O → O → O
  inl (A B) : Hom A (plus A B)
  inr (A B) : Hom B (plus A B)
  fst (A B) : Hom (plus A B) A
  snd (A B) : Hom (plus A B) B
  id_comp {A B} (f : Hom A B) : comp (id B) f = f
  comp_id {A B} (f : Hom A B) : comp f (id A) = f
  comp_assoc {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    comp (comp h g) f = comp h (comp g f)
  comp_add {A B C} (h : Hom B C) (f g : Hom A B) :
    comp h (f + g) = comp h f + comp h g
  left_add_comp {A B C} (f g : Hom B C) (h : Hom A B) :
    comp (f + g) h = comp f h + comp g h
  fst_inl (A B) : comp (fst A B) (inl A B) = id A
  fst_inr (A B) : comp (fst A B) (inr A B) = 0
  snd_inl (A B) : comp (snd A B) (inl A B) = 0
  snd_inr (A B) : comp (snd A B) (inr A B) = id B
  biprod (A B) : comp (inl A B) (fst A B) + comp (inr A B) (snd A B) = id (plus A B)

variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]

/-- Abstract allowed cuts and covariance on generators. -/
structure Seed (P : Preadd O Hom) (Cut : O → Type w)
    [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)] where
  map {A B} : Hom A B → Cut A → Cut B
  comap {A B} : Hom A B → Cut B → Cut A
  gc {A B} (f : Hom A B) (u v) : map f u ≤ v ↔ u ≤ comap f v
  map_id {A} (u : Cut A) : map (P.id A) u = u
  map_comp {A B C} (f : Hom B C) (g : Hom A B) (u) :
    map (P.comp f g) u = map f (map g u)
  map_zero (A B) (u) : map (0 : Hom A B) u = ⊥
  map_sub {A B} (f g : Hom A B) (u) : map (f - g) u ≤ map f u ⊔ map g u

namespace Seed

variable {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

/-- Weak pullback law. If `f u` is contained in the image of `v`,
one can lift `f|u` after refining `u`. The canonical witness is

    D = A ⊞ B,   w = (u ⊞ v) ∩ ker [f,-g],
    p = fst,     q = snd.
-/
def WeakPB (s : Seed P Cut) : Prop :=
  ∀ ⦃A B C⦄ (f : Hom A C) (g : Hom B C) (u : Cut A) (v : Cut B),
    s.map f u ≤ s.map g v →
      ∃ (D : O) (p : Hom D A) (q : Hom D B) (w : Cut D),
        s.map p w = u ∧ s.map q w ≤ v ∧ s.map (P.comp f p - P.comp g q) w = ⊥

universe x

/-- Exact realization as subgroups of abelian groups. -/
structure Model (s : Seed P Cut) where
  El : O → Type x
  [group : ∀ A, AddCommGroup (El A)]
  act {A B} : Hom A B → El A →+ El B
  sub {A} : Cut A → AddSubgroup (El A)
  act_id (A) : act (P.id A) = AddMonoidHom.id _
  act_comp {A B C} (f : Hom B C) (g : Hom A B) :
    act (P.comp f g) = (act f).comp (act g)
  act_add {A B} (f g : Hom A B) : act (f + g) = act f + act g
  sub_le {A} (u v : Cut A) : sub u ≤ sub v ↔ u ≤ v
  sub_top (A) : sub (⊤ : Cut A) = ⊤
  sub_bot (A) : sub (⊥ : Cut A) = ⊥
  sub_inf {A} (u v : Cut A) : sub (u ⊓ v) = sub u ⊓ sub v
  sub_map {A B} (f : Hom A B) (u : Cut A) : sub (s.map f u) = (sub u).map (act f)
  sub_comap {A B} (f : Hom A B) (v : Cut B) : sub (s.comap f v) = (sub v).comap (act f)

instance instModelGroup {s : Seed P Cut} (m : Model s) (A : O) : AddCommGroup (m.El A) := m.group A

/-- Preservation of all meets (including in the MacNeille sense). -/
def Model.Intersection {s : Seed P Cut} (m : Model s) : Prop :=
  ∀ ⦃A⦄ (v : Cut A) (S : Set (Cut A)),
    (∀ u, (∀ w ∈ S, u ≤ w) → u ≤ v) →
      ∀ a, (∀ w ∈ S, a ∈ m.sub w) → a ∈ m.sub v

end Seed


@[simp] theorem Preadd.id_comp_s (P : Preadd O Hom) {A B} (f : Hom A B) : P.comp (P.id B) f = f := P.id_comp f
@[simp] theorem Preadd.comp_id_s (P : Preadd O Hom) {A B} (f : Hom A B) : P.comp f (P.id A) = f := P.comp_id f
@[simp] theorem Preadd.fst_inl_s (P : Preadd O Hom) (A B) : P.comp (P.fst A B) (P.inl A B) = P.id A := P.fst_inl A B
@[simp] theorem Preadd.fst_inr_s (P : Preadd O Hom) (A B) : P.comp (P.fst A B) (P.inr A B) = 0 := P.fst_inr A B
@[simp] theorem Preadd.snd_inl_s (P : Preadd O Hom) (A B) : P.comp (P.snd A B) (P.inl A B) = 0 := P.snd_inl A B
@[simp] theorem Preadd.snd_inr_s (P : Preadd O Hom) (A B) : P.comp (P.snd A B) (P.inr A B) = P.id B := P.snd_inr A B
@[simp] theorem Seed.map_zero_s {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
    (s : Seed P Cut) {A B} (u : Cut A) : s.map (0 : Hom A B) u = ⊥ := s.map_zero _ _ u
@[simp] theorem Seed.map_id_s {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
    (s : Seed P Cut) {A} (u : Cut A) : s.map (P.id A) u = u := s.map_id u
@[simp] theorem Seed.Model.act_id_s {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
    {s : Seed P Cut} (m : s.Model) (A) : m.act (P.id A) = AddMonoidHom.id _ := m.act_id A
@[simp] theorem Seed.Model.sub_le_s {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
    {s : Seed P Cut} (m : s.Model) {A} (u v : Cut A) : m.sub u ≤ m.sub v ↔ u ≤ v := m.sub_le u v
@[simp] theorem Seed.Model.sub_top_s {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
    {s : Seed P Cut} (m : s.Model) (A) : m.sub (⊤ : Cut A) = ⊤ := m.sub_top A
@[simp] theorem Seed.Model.sub_bot_s {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
    {s : Seed P Cut} (m : s.Model) (A) : m.sub (⊥ : Cut A) = ⊥ := m.sub_bot A

end Conjectures.Bsd.SeedC03.Builder
