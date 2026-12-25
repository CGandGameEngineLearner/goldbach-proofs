import Mathlib
import Conjectures.Bsd.ClosureLowerWaveCV1
import Conjectures.Cuts.Refute08a0f9afe3b6adef41a6965d.BuilderModel
import Conjectures.Cuts.Refute08a0f9afe3b6adef41a6965d.BuilderDisplay
import Conjectures.Cuts.Refute08a0f9afe3b6adef41a6965d.BuilderRawAPI

/-!
SPDX-License-Identifier: Apache-2.0
Ported from github.com/openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2
Source file: OAI/NumberTheory/BSD/RADCOM/Cat/Builder/ModelRaw.lean
-/

/-!
# Simulating a model on a sheet

-/

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed.Model

universe v w
variable {O : Type 1} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut} (m : Model.{1,v,w,1} s)
  (Z : O) (hz : (⊤ : Cut Z) = ⊥)
variable {A B C : O}

theorem pair_inl (A B) :
    m.act (P.inl A B) =
      (m.pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _) :=
  AddMonoidHom.ext fun _ => (m.pair_zero_right ..).symm

theorem pair_inr (A B) :
    m.act (P.inr A B) =
      (m.pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _) :=
  AddMonoidHom.ext fun _ => (m.pair_zero_left ..).symm

def wires (A B) : AddSubgroup (m.El A →+ m.El B) :=
  { carrier := Set.range m.act
    zero_mem' := ⟨0, m.act_zero A B⟩, add_mem' := by
      rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
      exact ⟨_, m.act_add f g⟩
    neg_mem' := by
      rintro _ ⟨f,rfl⟩
      exact ⟨_, m.act_neg f⟩ }

def raw (Z : O) (hz : (⊤ : Cut Z) = ⊥) : Raw O m.El where
  zero := Z
  plus := P.plus
  pair := m.pair
  wire := m.wires
  good U := U ∈ Set.range m.sub
  zero_subsingleton := m.subsingleton_el hz
  wire_id A := ⟨_, m.act_id A⟩
  wire_comp := by
    rintro A B C _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨_, m.act_comp f g⟩
  wire_inl A B := ⟨_, m.pair_inl A B⟩
  wire_inr A B := ⟨_, m.pair_inr A B⟩
  wire_fst A B := ⟨P.fst A B, rfl⟩
  wire_snd A B := ⟨P.snd A B, rfl⟩
  good_top A := ⟨_, m.sub_top A⟩
  good_bot A := ⟨_, m.sub_bot A⟩
  good_inf := by
    rintro A _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_, m.sub_inf u v⟩
  good_map := by
    rintro A B _ _ ⟨f,rfl⟩ ⟨u,rfl⟩
    exact ⟨_, m.sub_map f u⟩
  good_comap := by
    rintro A B _ _ ⟨f,rfl⟩ ⟨u,rfl⟩
    exact ⟨_, m.sub_comap f u⟩



theorem allows (f : Hom A B) : (m.raw Z hz).Allows (m.act f) := (m.raw Z hz).allows_wire ⟨f,rfl⟩

theorem good (u : Cut A) : (m.raw Z hz).good (m.sub u) := ⟨u,rfl⟩

def display : s.Display (m.raw Z hz).sheet where
  obj := (m.raw Z hz).obj
  arr f := (m.raw Z hz).arrow _ (m.allows Z hz f)
  cut u := (m.raw Z hz).cut _ (m.good Z hz u)
  arr_on _ := (m.raw Z hz).arrow_on ..
  arr_id A :=
    ((m.raw Z hz).arrow_congr (m.act_id A)).trans ((m.raw Z hz).arrow_id _)
  arr_comp g f :=
    ((m.raw Z hz).arrow_congr (m.act_comp g f)).trans
      ((m.raw Z hz).arrow_comp _ (m.allows Z hz g) _ (m.allows Z hz f))
  arr_add f g :=
    ((m.raw Z hz).arrow_congr (m.act_add f g)).trans
      ((m.raw Z hz).arrow_add _ (m.allows Z hz f) _ (m.allows Z hz g))
  cut_top A :=
    ((m.raw Z hz).cut_congr (m.sub_top A)).trans ((m.raw Z hz).cut_top _)
  cut_bot A :=
    ((m.raw Z hz).cut_congr (m.sub_bot A)).trans ((m.raw Z hz).cut_bot _)
  cut_inf u v :=
    ((m.raw Z hz).cut_congr (m.sub_inf u v)).trans ((m.raw Z hz).cut_inf _ _ (m.good Z hz u) (m.good Z hz v))
  cut_map f u :=
    ((m.raw Z hz).cut_congr (m.sub_map f u)).trans ((m.raw Z hz).cut_map _ (m.allows Z hz f) _ (m.good Z hz u))
  cut_comap f v :=
    ((m.raw Z hz).cut_congr (m.sub_comap f v)).trans ((m.raw Z hz).cut_comap _ (m.allows Z hz f) _ (m.good Z hz v))

theorem simulation : (m.display Z hz).Simulation where
  obj_plus _ _ := rfl
  arr_inl A B := by
    refine Eq.trans ?_ ((m.raw Z hz).arrow_inl A B)
    exact (m.raw Z hz).arrow_congr (hf := m.allows Z hz _) (m.pair_inl A B)
  arr_inr A B := by
    refine Eq.trans ?_ ((m.raw Z hz).arrow_inr A B)
    exact (m.raw Z hz).arrow_congr (hf := m.allows Z hz _) (m.pair_inr A B)
  arr_fst _ _ := rfl
  arr_snd _ _ := rfl
  cut_le u v :=
    ((m.raw Z hz).cut_le_cut _ _ (m.good Z hz u) (m.good Z hz v)).trans (m.sub_le u v)
  cut_surj {A} {_} h := by
    obtain ⟨U,hU,rfl⟩ := (m.raw Z hz).exists_cut (A := A) h
    obtain ⟨u,rfl⟩ := hU
    exact ⟨u,rfl⟩
  obj_bij := ⟨(m.raw Z hz).obj_injective, (m.raw Z hz).obj_surjective⟩

theorem display_zero : (m.display Z hz).obj Z = 0 := rfl

theorem intersection (h : m.Intersection) : (m.display Z hz).Intersection := by
  intro A v S hv x hx hall
  obtain ⟨x,rfl⟩ := ((m.raw Z hz).mem_full A x).mp hx
  refine ((m.raw Z hz).single_mem_cut _ (m.good Z hz v) _).mpr (h v S hv x ?_)
  exact fun w hw => ((m.raw Z hz).single_mem_cut _ (m.good Z hz w) _).mp (hall w hw)

end Seed.Model

end Conjectures.Bsd.SeedC03.Builder
