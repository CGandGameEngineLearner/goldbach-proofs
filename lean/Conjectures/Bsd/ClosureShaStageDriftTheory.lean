import Mathlib
import Conjectures.Bsd.ClosureExportShaPackD

/-!
Adapted from OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Upstream sources under lean/OAI/NumberTheory/ShaFiniteness:
Bundle/Stage/Drift.lean.
SPDX-License-Identifier: Apache-2.0. See lean/LICENSE in the upstream repository.
Objects and their maps are evaluated using the published Stage interface.
The final witness specifies the action on marks and verifies all four laws.
-/

noncomputable section
namespace Conjectures.Bsd.ShaPackD.Stage

open Obj

variable {C : Stage} {α β : Type 1} [AddCommGroup α] [AddCommGroup β]

namespace Drift

variable {X : ℝ → C.Mark α} {Y : ℝ → C.Mark β} {U : AddSubgroup α}

theorem stable_bot (X : ℝ → C.Mark α) : Stable X ⊥ := by
  intro t s
  rw [C.wt_bot, C.wt_bot]

theorem stable_step (hY : Conserves Y) (f : α →+ β) (hf : ∀ t, f ∈ C.wire (X t) (Y t))
    (hu : Common X U)
    (step : ∀ W ≤ U, W ≤ f.ker → Common X W → Stable X W) : Stable X U := by
  have wk : Common X f.ker := fun t => C.adm_comap (hf t) (C.adm_bot _)
  have sk := step (U ⊓ f.ker) inf_le_left inf_le_right (fun t => C.adm_inf _ (hu t) (wk t))
  have sm := hY (U.map f) (fun t => C.adm_map (hf t) (hu t))
  intro t s
  rw [← C.wt_map (hf t) (hu t), ← C.wt_map (hf s) (hu s), sk t s, sm t s]

theorem stable_finish (h : ∀ x ∈ U, x = 0) : Stable X U := by
  rw [show U = ⊥ from le_bot_iff.mp (fun _ => h _)]
  exact stable_bot _

theorem conserves_inj (hY : Conserves Y) (f : α →+ β) (hf : ∀ t, f ∈ C.wire (X t) (Y t))
    (inj : Function.Injective f) : Conserves X := by
  intro U h
  apply stable_step hY f hf h
  intro W _ hw _
  exact stable_finish (fun x hx => inj ((AddMonoidHom.mem_ker.mp (hw hx)).trans (map_zero _).symm))

theorem conserves_surj (hX : Conserves X) (f : α →+ β) (hf : ∀ t, f ∈ C.wire (X t) (Y t))
    (surj : Function.Surjective f) : Conserves Y := by
  intro V hV t s
  have hU : Common X (V.comap f) := fun t => C.adm_comap (hf t) (hV t)
  have hk : Common X f.ker := fun t => C.adm_comap (hf t) (C.adm_bot _)
  have hW : Common X (V.comap f ⊓ f.ker) := fun t => C.adm_inf _ (hU t) (hk t)
  have e := C.wt_map (hf t) (hU t)
  rw [hX _ hW t s, hX _ hU t s, ← C.wt_map (hf s) (hU s)] at e
  rw [← V.map_comap_eq_self_of_surjective surj]
  exact add_right_cancel e

variable (x : Mark C α) (y : Mark C β)

def wire : AddSubgroup (α →+ β) :=
  ⟨⟨⟨{f | ∀ t, f ∈ C.wire (x.look t) (y.look t)},
    fun {_ _} hf hg t => (C.wire ..).add_mem (hf t) (hg t)⟩,
    fun _ => (C.wire ..).zero_mem⟩,
    fun {_} hf t => (C.wire ..).neg_mem (hf t)⟩

theorem conserves_prod : Conserves (fun t => C.mp (x.look t) (y.look t)) := by
  intro U h
  apply stable_step x.conserves (AddMonoidHom.fst α β) (fun _ => C.wfst ..) h
  intro W _ hw h
  apply stable_step y.conserves (AddMonoidHom.snd α β) (fun _ => C.wsnd ..) h
  intro K le hk _
  exact stable_finish (fun z hz => Prod.ext (hw (le hz)) (hk hz))

theorem conserves_pi {ι : Type} [Finite ι] {A : ι → Type 1} [∀ i, AddCommGroup (A i)]
    (m : ∀ i, Mark C (A i)) :
    Conserves (fun t => C.mPi (fun i => (m i).look t)) := by
  let X (t : ℝ) := C.mPi (fun i => (m i).look t)
  classical
  have aux (d : Finset ι) : ∀ U, Common X U → (∀ z ∈ U, (∀ i ∈ d, z i = 0) → z = 0) →
      Stable X U := by
    induction d using Finset.induction_on with
    | empty => exact fun _ _ h => stable_finish (fun z hz => h z hz (by simp))
    | insert i d _ ih =>
      intro U hu h
      apply stable_step (m i).conserves (Pi.evalAddMonoidHom A i) (fun _ => C.weval ..) hu
      intro W le hw hW
      apply ih _ hW
      intro z hz g
      apply h z (le hz)
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hw hz
      · exact g j hj
  let := Fintype.ofFinite ι
  exact fun U hu => aux .univ U hu
    (fun _ _ h => funext (fun i => h i (Finset.mem_univ i)))

end Drift

open Drift in
def drift (C : Stage) : Stage where
  Mark := Drift.Mark C
  adm x U := Common x.look U
  wt x := C.wt (x.look 0)
  wire := Drift.wire
  mp x y := ⟨_, conserves_prod x y⟩
  mPi m := ⟨_, conserves_pi m⟩
  ms x U h := ⟨fun t => C.ms _ U (h t),
    conserves_inj x.conserves U.subtype (fun _ => C.wincl ..) Subtype.val_injective⟩
  mq x U h := ⟨fun t => C.mq _ U (h t),
    conserves_surj x.conserves (QuotientAddGroup.mk' U) (fun _ => C.wproj ..)
      (QuotientAddGroup.mk'_surjective _)⟩
  mt x e := ⟨fun t => C.mt (x.look t) e,
    conserves_surj x.conserves e (fun _ => C.wtrans ..) e.surjective⟩
  adm_bot _ _ := C.adm_bot _
  adm_top _ _ := C.adm_top _
  adm_inf _ _ _ h k t := C.adm_inf _ (h t) (k t)
  adm_sup _ _ _ h k t := C.adm_sup _ (h t) (k t)
  wt_bot _ := C.wt_bot _
  wt_mono _ _ _ h k := C.wt_mono _ (h 0) (k 0)
  wt_val _ _ _ h k := C.wt_val _ (h 0) (k 0)
  adm_map hf hu t := C.adm_map (hf t) (hu t)
  adm_comap hf hv t := C.adm_comap (hf t) (hv t)
  wt_map hf hu := C.wt_map (hf 0) (hu 0)
  wid _ := fun _ => C.wid _
  wcomp h k := fun t => C.wcomp (h t) (k t)
  wpair h k := fun t => C.wpair (h t) (k t)
  wfst _ _ := fun _ => C.wfst ..
  wsnd _ _ := fun _ => C.wsnd ..
  weval _ _ := fun _ => C.weval ..
  wincl _ _ _ := fun _ => C.wincl ..
  wproj _ _ _ := fun _ => C.wproj ..
  wtrans _ _ := fun _ => C.wtrans ..

namespace Drift

def tag (X : C.drift.Obj) : Drift.Mark C X := X.mark

abbrev view (X : C.drift.Obj) (t : ℝ) : C.Obj := ⟨X, (tag X).look t⟩

theorem isCut {X : C.drift.Obj} {P : X → Prop} :
    X.IsCut P ↔ ∀ t, IsCut (view X t) P := by
  constructor
  · rintro ⟨U, h⟩ t
    exact ⟨⟨_, U.adm t⟩, h⟩
  · intro h
    obtain ⟨U, e⟩ := h 0
    exact ⟨⟨U.sg, fun t => ((h t).congr (fun x => (e x).symm)).adm⟩, e⟩

theorem isHom {X Y : C.drift.Obj} {f : X → Y} :
    IsHom X Y f ↔ ∀ t, IsHom (view X t) (view Y t) f :=
  isCut

def motion (C : Stage) : C.drift.Motion where
  unit := 1
  pos := one_pos
  Semi s X Y f := ∀ t, IsHom (view X (t+s)) (view Y t) f
  zero {X Y f} := by
    rw [isHom]
    exact forall_congr' (fun t => by rw [add_zero])
  comp {s t X Y Z f g} hf hg u := by
    rw [add_comm s t, ← add_assoc]
    exact (Obj.Hom.comp (X := view X (u+t+s)) (Y := view Y (u+t)) (Z := view Z u)
      ⟨g,hg u⟩ ⟨f,hf (u+t)⟩).ok
  tw s X := ⟨fun t => (tag X).look (t+s), fun U h _ _ =>
    (tag X).conserves U (fun t => by simpa using h (t-s)) _ _⟩
  push _ _ _ := (Obj.id _).ok
  pull s X t := by
    change IsHom (view X (t+-s+s)) (view X t) _
    rw [neg_add_cancel_right]
    exact (Obj.id _).ok
  tw_adm s X U := by
    change (∀ t, C.adm ((tag X).look (t+s)) U) ↔ ∀ t, C.adm ((tag X).look t) U
    exact ⟨fun h t => by simpa using h (t-s), fun h _ => h _⟩
  tw_wt _ X := (tag X).conserves ⊤ (fun _ => C.adm_top _) _ _

section
variable {ι : Type 1} {R : ι → C.Obj}

structure Code (R : ι → C.Obj) where
  idx : ℝ → ι
  step (t : ℝ) : R (idx 0) → R (idx t)

def Match (c : Code R) (X : C.drift.Obj) : Prop :=
  ∃ e : ∀ t, Obj.Iso (view X t) (R (c.idx t)), ∀ t (x : X), c.step t ((e 0).hom x) = (e t).hom x

theorem hasCode (h : ∀ U, ∃ i, Nonempty (Obj.Iso U (R i))) (X : C.drift.Obj) :
    ∃ c : Code R, Match c X := by
  choose i hi using fun t => h (view X t)
  let e (t) := Classical.choice (hi t)
  refine ⟨⟨i, fun t z => (e t).hom ((e 0).symm.hom z)⟩, e, fun t x => ?_⟩
  exact congrArg (fun z : X => (e t).hom z) ((e 0).toEquiv.symm_apply_apply x)

theorem iso_of_match {c : Code R} {X Y : C.drift.Obj}
    (hx : Match c X) (hy : Match c Y) : Nonempty (Obj.Iso X Y) := by
  obtain ⟨e, he⟩ := hx
  obtain ⟨f, hf⟩ := hy
  let g t := (e t).trans (f t).symm
  let a (t) (x : X) : Y := (g t).hom x
  have ha t x : (f t).hom (a t x) = (e t).hom x := (f t).toEquiv.apply_symm_apply _
  refine ⟨⟨⟨a 0, isHom.mpr (fun t => ?_)⟩, (g 0).bijective⟩⟩
  have : a 0 = a t := by
    funext x
    apply (f t).bijective.1
    rw [ha t, ← hf, ha, he]
  rw [this]
  exact (g t).hom.ok
end

theorem bounded [C.Bounded] : C.drift.Bounded := by
  obtain ⟨ι, R, h⟩ := Bounded.skeleton (C := C)
  refine ⟨{c : Code R // ∃ X, Match c X}, fun c => c.property.choose, fun X => ?_⟩
  obtain ⟨c, k⟩ := hasCode h X
  have hc : ∃ X, Match c X := ⟨X, k⟩
  exact ⟨⟨c, hc⟩, iso_of_match k hc.choose_spec⟩

end Drift
end Conjectures.Bsd.ShaPackD.Stage

end

open Conjectures.Bsd.ShaPackD.Stage

theorem Conjectures.Bsd.ClosureShaStageDriftTheory : (Conjectures.Bsd.ShaPackD.Stage.DriftTheory) := by
  refine ⟨Drift.conserves_prod, Drift.conserves_pi, Drift.conserves_inj,
    Drift.conserves_surj, ?_⟩
  intro C _
  refine ⟨C.drift, Drift.motion C, fun x => x, Drift.bounded, rfl, ?_, ?_, ?_, ?_⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
