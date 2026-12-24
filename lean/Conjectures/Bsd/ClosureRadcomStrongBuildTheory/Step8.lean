import Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Transfer

-- Adapted from OpenAI math RADCOM under Apache 2.0, revised for SeedC03 and version 4.36.
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
-- Cat.Maps.Lift
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr
variable {C D E : Sheet}

structure LiftData (F : C.Map E) (J : D.Map E) where
  l : C.Ob → J.Link
  tgt {X} : F.Dom X → (l X).tgt = F.ob X

namespace LiftData

variable {F : C.Map E} {J : D.Map E} (s : F.LiftData J)
variable {X Y : C.Ob} {f : C.Arr} {U : C.Cut}

def ofExists (h : ∀ X, F.Dom X → ∃ l : J.Link, l.tgt = F.ob X) :
    F.LiftData J where
  l X := J.liftLink (F.ob X)
  tgt d := J.tgt_liftLink_of_exists (h _ d)


def arr (f : C.Arr) : D.Arr :=
  (s.l f.src).liftArr (s.l f.tgt) (F.arr f)

theorem src_arr (f : C.Arr) : (s.arr f).src = (s.l f.src).src := by unfold arr; exact Link.src_liftArr (l s (src f)) (l s (Arr.tgt f)) (Map.arr F f)
theorem tgt_arr (f : C.Arr) : (s.arr f).tgt = (s.l f.tgt).src := by unfold arr; exact Link.tgt_liftArr (l s (src f)) (l s (Arr.tgt f)) (Map.arr F f)

private theorem l_arr_aux [J.Full] (t : (Arr.On (f)  (X)  (Y))) (d : F.Dom X) (e : F.Dom Y) :
    (s.l X).arr (s.l Y) (s.arr f) = F.arr f := by
  (focus (rewrite [arr, t.src, t.tgt, Link.arr_liftArr]; rotate_left; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (Map.src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp on_iff t)))) (Eq.symm (tgt s d)), Eq.trans (Eq.trans (Map.tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff t)))) (Eq.symm (tgt s e))⟩; with_reducible rfl))

variable [J.Full] [J.Faithful]

section
omit [J.Full] [J.Faithful]

private def ob (X) := (s.l X).src

private theorem src_l_aux (X) : (s.l X).src = s.ob X := rfl

def lift : C.Map D where
  Dom := F.Dom
  dom_zero := F.dom_zero
  dom_plus := F.dom_plus
  dom_iso := F.dom_iso
  ob X := (s.l X).src
  arr := s.arr
  src_arr := s.src_arr
  tgt_arr := s.tgt_arr
  arr_id' X _ := by
    (focus (rewrite [← (s.l X).arr_inj (s.l X), l_arr_aux, Link.arr_id, F.arr_id, tgt]; rotate_left; (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mpr on_iff ⟨src_id X, tgt_id X⟩; (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr s (Ob.id X)) (Eq.trans (src_l_aux s (src (Ob.id X))) (congrArg (fun x => ob s x) (src_id X)))) (Eq.symm (src_l_aux s X)), Eq.trans (Eq.trans (tgt_arr s (Ob.id X)) (Eq.trans (src_l_aux s (Arr.tgt (Ob.id X))) (congrArg (fun x => ob s x) (tgt_id X)))) (Eq.symm (src_l_aux s X))⟩; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_id (Link.src (l s X))) (src_l_aux s X)) (Eq.symm (src_l_aux s X)), Eq.trans (Eq.trans (tgt_id (Link.src (l s X))) (src_l_aux s X)) (Eq.symm (src_l_aux s X))⟩; with_reducible rfl))
  arr_add' f _ _ _ _ := by
    (focus (rewrite [← (s.l f.src).arr_inj (s.l f.tgt), Link.arr_add,
      l_arr_aux, l_arr_aux, l_arr_aux, F.arr_add]; rotate_left; (focus (rename_i auxH3 auxH2 _ _; exact Iff.mpr par_iff ⟨And.left (Iff.mp par_iff auxH2), And.right (Iff.mp par_iff auxH2)⟩)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.symm (And.left (Iff.mp par_iff auxH2)), Eq.symm (And.right (Iff.mp par_iff auxH2))⟩)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (Arr.tgt f)⟩; (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.refl (src (f + auxH3)), Eq.refl (Arr.tgt (f + auxH3))⟩)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr s f) (Eq.trans (src_l_aux s (src f)) (congrArg (fun x => ob s x) (And.left (Iff.mp par_iff auxH2))))) (Eq.symm (Eq.trans (src_l_aux s (src f)) (congrArg (fun x => ob s x) (And.left (Iff.mp par_iff auxH2))))), Eq.trans (Eq.trans (tgt_arr s f) (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) (And.right (Iff.mp par_iff auxH2))))) (Eq.symm (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) (And.right (Iff.mp par_iff auxH2)))))⟩)); (focus (rename_i auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr s auxH3) (src_l_aux s (src auxH3))) (Eq.symm (Eq.trans (src_l_aux s (src f)) (congrArg (fun x => ob s x) (And.left (Iff.mp par_iff auxH2))))), Eq.trans (Eq.trans (tgt_arr s auxH3) (src_l_aux s (Arr.tgt auxH3))) (Eq.symm (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) (And.right (Iff.mp par_iff auxH2)))))⟩)); (focus (rename_i auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr s (f + auxH3)) (Eq.trans (src_l_aux s (src (f + auxH3))) (congrArg (fun x => ob s x) (Eq.trans (src_add f auxH3) (And.left (Iff.mp par_iff auxH2)))))) (Eq.symm (Eq.trans (src_l_aux s (src f)) (congrArg (fun x => ob s x) (And.left (Iff.mp par_iff auxH2))))), Eq.trans (Eq.trans (tgt_arr s (f + auxH3)) (Eq.trans (src_l_aux s (Arr.tgt (f + auxH3))) (congrArg (fun x => ob s x) (Eq.trans (tgt_add f auxH3) (And.right (Iff.mp par_iff auxH2)))))) (Eq.symm (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) (And.right (Iff.mp par_iff auxH2)))))⟩)); (focus (rename_i auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_add (arr s f) (arr s auxH3)) (Eq.trans (src_arr s f) (Eq.trans (src_l_aux s (src f)) (congrArg (fun x => ob s x) (And.left (Iff.mp par_iff auxH2)))))) (Eq.symm (Eq.trans (src_l_aux s (src f)) (congrArg (fun x => ob s x) (And.left (Iff.mp par_iff auxH2))))), Eq.trans (Eq.trans (tgt_add (arr s f) (arr s auxH3)) (Eq.trans (tgt_arr s f) (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) (And.right (Iff.mp par_iff auxH2)))))) (Eq.symm (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) (And.right (Iff.mp par_iff auxH2)))))⟩)); with_reducible rfl))
  arr_comp' g f _ _ _ _ := by
    (focus (rewrite [← (s.l f.src).arr_inj (s.l g.tgt), Link.arr_comp _ (s.l f.tgt),
      l_arr_aux, l_arr_aux, l_arr_aux, F.arr_comp]; rotate_left; (focus (rename_i auxH3 _ _ _; exact auxH3)); (focus (rename_i auxH2 _ _; exact auxH2)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (Arr.tgt f)⟩; (focus (rename_i auxH2 _ _; exact auxH2)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.symm auxH3, Eq.refl (Arr.tgt g)⟩)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mpr on_iff ⟨src_comp g f, tgt_comp g f⟩; (focus (rename_i auxH2 _ _; exact auxH2)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr s f) (src_l_aux s (src f))) (Eq.symm (src_l_aux s (src f))), Eq.trans (Eq.trans (tgt_arr s f) (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) auxH3))) (Eq.symm (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) auxH3)))⟩)); (focus (rename_i auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr s g) (src_l_aux s (src g))) (Eq.symm (Eq.trans (src_l_aux s (Arr.tgt f)) (congrArg (fun x => ob s x) auxH3))), Eq.trans (Eq.trans (tgt_arr s g) (src_l_aux s (Arr.tgt g))) (Eq.symm (src_l_aux s (Arr.tgt g)))⟩)); exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_arr s (Arr.comp g f)) (Eq.trans (src_l_aux s (src (Arr.comp g f))) (congrArg (fun x => ob s x) (src_comp g f)))) (Eq.symm (src_l_aux s (src f))), Eq.trans (Eq.trans (tgt_arr s (Arr.comp g f)) (Eq.trans (src_l_aux s (Arr.tgt (Arr.comp g f))) (congrArg (fun x => ob s x) (tgt_comp g f)))) (Eq.symm (src_l_aux s (Arr.tgt g)))⟩; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (arr s g) (arr s f)) (Eq.trans (src_arr s f) (src_l_aux s (src f)))) (Eq.symm (src_l_aux s (src f))), Eq.trans (Eq.trans (tgt_comp (arr s g) (arr s f)) (Eq.trans (tgt_arr s g) (src_l_aux s (Arr.tgt g)))) (Eq.symm (src_l_aux s (Arr.tgt g)))⟩; with_reducible rfl))

end

@[simp] theorem dom_lift (X) : s.lift.Dom X ↔ F.Dom X := Iff.rfl
theorem src_l (X) : (s.l X).src = s.lift.ob X := rfl
theorem dom_lift_ob (X) : J.Dom (s.lift.ob X) := (s.l X).dom

theorem dom_comp (X) : (J.comp s.lift).Dom X ↔ F.Dom X :=
  ⟨fun d => d.1, fun d => ⟨d, by (focus (rename_i auxH1 auxH0; exact dom_lift_ob s X))⟩⟩

theorem l_arr (t : (Arr.On (f)  (X)  (Y))) (d : F.Dom X) (e : F.Dom Y) :
    (s.l X).arr (s.l Y) (s.lift.arr f) = F.arr f := s.l_arr_aux t d e

def compare : (J.comp s.lift).Trans F :=
  Trans.ofApp (fun _ d => d.1) (fun X => (s.l X).iso) (by intros; (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (Link.src_iso (l s auxH1)) (congrArg (fun x => J.5 x) (src_l s auxH1))) (Eq.symm (comp_ob J (lift s) auxH1)), Eq.trans (Link.tgt_iso (l s auxH1)) (tgt s (Iff.mp (dom_lift s auxH1) (And.left (Iff.mp (comp_dom J (lift s) auxH1) auxH0))))⟩)))
    (fun f d e => by (focus (rewrite [← s.l_arr f.on_self d.1 e.1, Link.arr_iso, comp_arr]; rotate_left; (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.src_arr (lift s) f) (Eq.symm (src_l s (src f))))); with_reducible rfl)))

theorem compare_app (d : F.Dom X) : s.compare.app X = (s.l X).iso := by
  unfold compare; apply Trans.ofApp_app; (focus (rename_i auxH1 auxH0; exact Iff.mpr (comp_dom J (lift s) X) ⟨Iff.mpr (dom_lift s X) d, dom_lift_ob s X⟩))
theorem isIso_compare : s.compare.IsIso := by
  intro X d
  (focus (rewrite [compare_app]; rotate_left; (focus (rename_i auxH1 auxH0; exact Iff.mp (dom_lift s X) (And.left (Iff.mp (comp_dom J (lift s) X) d))))))
  exact Link.isIso (l s X)

instance [F.Total] : s.lift.Total := ⟨fun _ => by (focus (rename_i auxH3 auxH2 auxH1 auxH0; exact Iff.mpr (dom_lift s auxH0) (dom_all F auxH0)))⟩

instance [F.ClosedSub] : s.lift.ClosedSub := ⟨fun m d => F.dom_mono m d⟩
instance [F.ClosedQuot] : s.lift.ClosedQuot := ⟨fun m d => F.dom_epi m d⟩

instance [F.Faithful] : s.lift.Faithful :=
  faithful_of_comp _ J (by intros; (focus (rename_i auxH4 auxH3 _ auxH1 _; exact dom_lift_ob s auxH1))) s.isIso_compare.faithful

instance [F.Full] : s.lift.Full :=
  full_of_comp _ J (by intros; (focus (rename_i auxH4 auxH3 _ auxH1 _; exact dom_lift_ob s auxH1))) s.isIso_compare.full

instance [J.Total] [F.EssSurj] : s.lift.EssSurj :=
  essSurj_of_comp _ J (s.isIso_compare.essSurj (by intros; (focus (rename_i auxH5 auxH4 _ _ auxH1 auxH0; exact Iff.mpr (comp_dom J (lift s) auxH1) ⟨Iff.mpr (dom_lift s auxH1) auxH0, dom_lift_ob s auxH1⟩))))

section
variable [J.PP]

instance [J.Reflects] [F.ExactOn] : s.lift.ExactOn :=
  exactOn_of_comp _ J (by intros; (focus (rename_i auxH6 auxH5 _ _ _ auxH1 _; exact dom_lift_ob s auxH1))) s.isIso_compare.exactOn

instance [J.Reflects] [F.MidExact] : s.lift.MidExact :=
  midExact_of_comp _ J (by intros; (focus (rename_i auxH6 auxH5 _ _ _ auxH1 _; exact dom_lift_ob s auxH1))) s.isIso_compare.midExact

variable [J.Embeds] [F.PP]

def ppData : s.lift.PPData where
  cut X U := (s.l X).liftCut (F.cut U)
  bot {X} _ := by
    (focus (rewrite [← (s.l X).cut_inj, Link.cut_liftCut, cut_bot, Link.cut_bot]; rotate_left; (focus (rename_i auxH5 auxH4 _ _ auxH1 auxH0; exact Eq.mpr (congrArg (fun x => cut F ⊥ ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH0))) (cut_le_full F (Iff.mp (dom_lift s X) auxH0) (Cut.wt_bot_le (full X))))); (focus (rename_i auxH3 _ auxH1 _; exact Link.liftCut_le_full (l s X) (cut F ⊥))); exact Cut.wt_bot_le (full (Link.src (l s X))); with_reducible rfl))
  full {X} _ := by
    (focus (rewrite [← (s.l X).cut_inj, Link.cut_liftCut, cut_full, Link.cut_full_of, tgt]; rotate_left; (focus (rename_i auxH5 auxH4 _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH5 auxH4 _ _ _ _; exact Eq.symm (src_l s X))); (focus (rename_i auxH5 auxH4 _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH5 auxH4 _ _ auxH1 auxH0; exact Eq.mpr (congrArg (fun x => cut F (full X) ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH0))) (cut_le_full F (Iff.mp (dom_lift s X) auxH0) (le_refl (full X))))); (focus (rename_i auxH3 _ auxH1 _; exact Link.liftCut_le_full (l s X) (cut F (full X)))); (focus (rename_i auxH5 auxH4 _ _ _ _; exact Eq.mpr (congrArg (fun x => full (Map.ob (lift s) X) ≤ full x) (src_l s X)) (le_refl (full (Map.ob (lift s) X))))); with_reducible rfl))
  sup {X _ _} _ _ _ := by
    (focus (rewrite [← (s.l X).cut_inj, Link.cut_liftCut, Link.cut_sup, Link.cut_liftCut,
      Link.cut_liftCut, cut_sup]; rotate_left; (focus (rename_i auxH9 auxH8 _ _ auxH5 _ auxH3 auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => cut F auxH3 ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH2))) (cut_le_full F (Iff.mp (dom_lift s X) auxH2) auxH0))); (focus (rename_i auxH9 auxH8 _ _ auxH5 auxH4 _ auxH2 auxH1 _; exact Eq.mpr (congrArg (fun x => cut F auxH4 ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH2))) (cut_le_full F (Iff.mp (dom_lift s X) auxH2) auxH1))); (focus (rename_i auxH9 auxH8 _ _ auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.mpr (congrArg (fun x => cut F (auxH4 ⊔ auxH3) ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH2))) (cut_le_full F (Iff.mp (dom_lift s X) auxH2) (sup_le auxH1 auxH0)))); (focus (rename_i auxH7 _ auxH5 auxH4 auxH3 _ _ _; exact Link.liftCut_le_full (l s X) (cut F (auxH4 ⊔ auxH3)))); (focus (rename_i auxH7 _ auxH5 auxH4 auxH3 _ _ _; exact sup_le (Link.liftCut_le_full (l s X) (cut F auxH4)) (Link.liftCut_le_full (l s X) (cut F auxH3)))); with_reducible rfl))
  inf {X _ _} _ _ _ := by
    (focus (rewrite [← (s.l X).cut_inj, Link.cut_liftCut, Link.cut_inf, Link.cut_liftCut,
      Link.cut_liftCut, F.cut_inf (X := X)]; rotate_left; (focus (rename_i auxH9 auxH8 _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s X) auxH2)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH9 auxH8 _ _ auxH5 _ auxH3 auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => cut F auxH3 ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH2))) (cut_le_full F (Iff.mp (dom_lift s X) auxH2) auxH0))); (focus (rename_i auxH9 auxH8 _ _ auxH5 auxH4 _ auxH2 auxH1 _; exact Eq.mpr (congrArg (fun x => cut F auxH4 ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH2))) (cut_le_full F (Iff.mp (dom_lift s X) auxH2) auxH1))); (focus (rename_i auxH9 auxH8 _ _ auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Eq.mpr (congrArg (fun x => cut F (auxH4 ⊓ auxH3) ≤ full x) (tgt s (Iff.mp (dom_lift s X) auxH2))) (cut_le_full F (Iff.mp (dom_lift s X) auxH2) (le_trans inf_le_left auxH1)))); (focus (rename_i auxH7 _ auxH5 auxH4 auxH3 _ _ _; exact Link.liftCut_le_full (l s X) (cut F (auxH4 ⊓ auxH3)))); (focus (rename_i auxH7 _ auxH5 auxH4 auxH3 _ _ _; exact le_trans inf_le_left (Link.liftCut_le_full (l s X) (cut F auxH4)))); with_reducible rfl))
  map {f _} _ _ _ := by
    (focus (rewrite [← (s.l f.tgt).cut_inj, Link.cut_liftCut, Link.cut_map (s.l f.src),
      Link.cut_liftCut, l_arr, cut_map]; rotate_left; (focus (rename_i auxH8 auxH7 _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s (src f)) auxH2)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s (Arr.tgt f)) auxH1)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (Arr.tgt f)⟩; (focus (rename_i auxH8 auxH7 _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s (src f)) auxH2)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s (Arr.tgt f)) auxH1)); (focus (rename_i auxH8 auxH7 _ _ auxH4 auxH3 auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => cut F auxH3 ≤ full x) (tgt s (Iff.mp (dom_lift s (src f)) auxH2))) (cut_le_full F (Iff.mp (dom_lift s (src f)) auxH2) auxH0))); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_arr (lift s) f) (Eq.symm (src_l s (src f))), Eq.trans (Map.tgt_arr (lift s) f) (Eq.symm (src_l s (Arr.tgt f)))⟩)); (focus (rename_i auxH8 auxH7 _ _ auxH4 auxH3 _ auxH1 _; exact Eq.mpr (congrArg (fun x => cut F (map f auxH3) ≤ full x) (tgt s (Iff.mp (dom_lift s (Arr.tgt f)) auxH1))) (cut_le_full F (Iff.mp (dom_lift s (Arr.tgt f)) auxH1) (map_le_full f auxH3)))); (focus (rename_i auxH6 _ auxH4 auxH3 _ _ _; exact Link.liftCut_le_full (l s (Arr.tgt f)) (cut F (map f auxH3)))); (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 auxH3 _ _ _; exact le_trans (map_le_full (Map.arr (lift s) f) (Link.liftCut (l s (src f)) (cut F auxH3))) (Eq.mpr (Eq.trans (congrArg (fun x => full x ≤ full (Link.src (l s (Arr.tgt f)))) (Map.tgt_arr (lift s) f)) (congrArg (fun x => full (Map.ob (lift s) (Arr.tgt f)) ≤ full x) (src_l s (Arr.tgt f)))) (le_refl (full (Map.ob (lift s) (Arr.tgt f))))))); with_reducible rfl))
  comap {f _} _ _ _ := by
    (focus (rewrite [← (s.l f.src).cut_inj, Link.cut_liftCut, Link.cut_comap _ (s.l f.tgt),
      Link.cut_liftCut, l_arr, cut_comap]; rotate_left; (focus (rename_i auxH8 auxH7 _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s (src f)) auxH2)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s (Arr.tgt f)) auxH1)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (Arr.tgt f)⟩; (focus (rename_i auxH8 auxH7 _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s (src f)) auxH2)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s (Arr.tgt f)) auxH1)); (focus (rename_i auxH8 auxH7 _ _ auxH4 auxH3 _ auxH1 auxH0; exact Eq.mpr (congrArg (fun x => cut F auxH3 ≤ full x) (tgt s (Iff.mp (dom_lift s (Arr.tgt f)) auxH1))) (cut_le_full F (Iff.mp (dom_lift s (Arr.tgt f)) auxH1) auxH0))); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_arr (lift s) f) (Eq.symm (src_l s (src f))), Eq.trans (Map.tgt_arr (lift s) f) (Eq.symm (src_l s (Arr.tgt f)))⟩)); (focus (rename_i auxH8 auxH7 _ _ auxH4 auxH3 auxH2 _ _; exact Eq.mpr (congrArg (fun x => cut F (comap f auxH3) ≤ full x) (tgt s (Iff.mp (dom_lift s (src f)) auxH2))) (cut_le_full F (Iff.mp (dom_lift s (src f)) auxH2) (comap_le_full f auxH3)))); (focus (rename_i auxH6 _ auxH4 auxH3 _ _ _; exact Link.liftCut_le_full (l s (src f)) (cut F (comap f auxH3)))); (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 auxH3 _ _ _; exact le_trans (comap_le_full (Map.arr (lift s) f) (Link.liftCut (l s (Arr.tgt f)) (cut F auxH3))) (Eq.mpr (Eq.trans (congrArg (fun x => full x ≤ full (Link.src (l s (src f)))) (Map.src_arr (lift s) f)) (congrArg (fun x => full (Map.ob (lift s) (src f)) ≤ full x) (src_l s (src f)))) (le_refl (full (Map.ob (lift s) (src f))))))); with_reducible rfl))

instance : s.lift.PP := s.ppData.pp

theorem l_cut (d : F.Dom X) (u : U ≤ X.full) :
    (s.l X).cut (s.lift.cut U) = F.cut U := by
  have e : s.lift.cut U = (s.l X).liftCut (F.cut U) := s.ppData.cut_eq d u
  (focus (rewrite [e, Link.cut_liftCut]; rotate_left; (focus (rename_i auxH0; exact Eq.mpr (congrArg (fun x => cut F U ≤ full x) (tgt s d)) (cut_le_full F d u))); with_reducible rfl))

theorem respects_compare : s.compare.Respects := by
  intro X d U u
  (focus (rewrite [compare_app, comp_cut, ← Link.cut_eq, l_cut]; rotate_left; (focus (rename_i auxH4 auxH3 _ _ _; exact Iff.mp (dom_lift s X) (And.left (Iff.mp (comp_dom J (lift s) X) d)))); exact u; (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.mpr (congrArg (fun x => cut (lift s) U ≤ full x) (src_l s X)) (cut_le_full (lift s) (Iff.mpr (dom_lift s X) (Iff.mp (dom_lift s X) (And.left (Iff.mp (comp_dom J (lift s) X) d)))) u))); (focus (rename_i auxH4 auxH3 _ _ _; exact Iff.mp (dom_lift s X) (And.left (Iff.mp (comp_dom J (lift s) X) d)))); with_reducible rfl))

instance [F.Reflects] : s.lift.Reflects :=
  reflects_of_comp _ J (by intros; (focus (rename_i auxH7 auxH6 _ _ _ _ auxH1 _; exact dom_lift_ob s auxH1))) (s.isIso_compare.reflects s.respects_compare)

instance [F.CutSurj] : s.lift.CutSurj :=
  cutSurj_of_comp _ J (by intros; (focus (rename_i auxH7 auxH6 _ _ _ _ auxH1 _; exact dom_lift_ob s auxH1))) (s.isIso_compare.cutSurj s.respects_compare)

instance [F.Embeds] : s.lift.Embeds where
instance [J.Total] [F.IsEquiv] : s.lift.IsEquiv where

end

variable [C.Tensor] [D.Tensor] [E.Tensor] [J.Sym] [F.Sym]

def unit : D.Arr :=
  (s.l 1).liftArr 1 F.unit

def split (X Y : C.Ob) : D.Arr :=
  (s.l (X * Y)).liftArr (s.l X * s.l Y) (F.split X Y)

private theorem src_unit : s.unit.src = s.lift.ob 1 := by unfold unit; (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Link.src_liftArr (l s 1) 1 (Map.unit F)) (src_l s 1)))
omit [J.Full] [J.Faithful] in
private theorem tgt_unit : s.unit.tgt = 1 := by unfold unit; (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Link.tgt_liftArr (l s 1) 1 (Map.unit F)) (Link.src_one J)))
private theorem src_split (X Y) : (s.split X Y).src = s.lift.ob (X * Y) := by
  unfold split
  (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Link.src_liftArr (l s (X * Y)) (l s X * l s Y) (Map.split F X Y)) (src_l s (X * Y))))
private theorem tgt_split (X Y) :
    (s.split X Y).tgt = s.lift.ob X * s.lift.ob Y := by unfold split; (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Link.tgt_liftArr (l s (X * Y)) (l s X * l s Y) (Map.split F X Y)) (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y))))))

omit [J.Faithful] in
private theorem l_unit_aux : (s.l 1).arr 1 s.unit = F.unit := by
  (focus (rewrite [unit, Link.arr_liftArr]; rotate_left; (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_unit F) (Eq.symm (tgt s (dom_one F))), Eq.trans (Map.tgt_unit F) (Eq.symm (Link.tgt_one J))⟩)); with_reducible rfl))

omit [J.Faithful] in
private theorem l_split_aux (d : F.Dom X) (e : F.Dom Y) :
    (s.l (X * Y)).arr (s.l X * s.l Y) (s.split X Y) = F.split X Y := by
  (focus (rewrite [split, Link.arr_liftArr]; rotate_left; (focus (rename_i auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_split F X Y) (Eq.symm (tgt s (dom_mul F d e))), Eq.trans (Map.tgt_split F X Y) (Eq.symm (Eq.trans (Link.tgt_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.tgt (l s Y)) (tgt s d)) (congrArg (fun x => Map.ob F X * x) (tgt s e)))))⟩)); with_reducible rfl))

omit [C.Tensor] [D.Tensor] [E.Tensor] [J.Sym] [F.Sym] in
private theorem l_id (d : F.Dom X) :
    (s.l X).arr (s.l X) (s.lift.ob X).id = (F.ob X).id := by
  (focus (rewrite [Link.arr_id_of, tgt]; rotate_left; exact d; (focus (rename_i auxH1 auxH0; exact Eq.symm (src_l s X))); with_reducible rfl))

instance : s.lift.Sym where
  dom_one := by (focus (rename_i auxH6 auxH5 auxH4 _ auxH2 _ auxH0; exact Iff.mpr (dom_lift s 1) (dom_one F)))
  dom_mul _ _ := by (focus (rename_i auxH10 auxH9 auxH8 _ auxH6 _ auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr (dom_lift s (auxH3 * auxH2)) (dom_mul F (Iff.mp (dom_lift s auxH3) auxH1) (Iff.mp (dom_lift s auxH2) auxH0))))
  unit := s.unit
  split := s.split
  unit_on := by (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨src_unit s, tgt_unit s⟩))
  split_on _ _ := by (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨src_split s auxH1 auxH0, tgt_split s auxH1 auxH0⟩))
  unit_iso := by
    (focus (rewrite [← (s.l 1).iso_arr_iff_full 1, l_unit_aux]; rotate_left; (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_unit s) (Eq.symm (src_l s 1)), Eq.trans (tgt_unit s) (Eq.symm (Link.src_one J))⟩))))
    (focus (rename_i auxH4 _ auxH2 _ auxH0; exact iso_unit F))
  split_iso X Y _ _ := by
    (focus (rewrite [← (s.l (X * Y)).iso_arr_iff_full (s.l X * s.l Y), l_split_aux]; rotate_left; (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s X) auxH1)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Y) auxH0)); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s X Y) (Eq.symm (src_l s (X * Y))), Eq.trans (tgt_split s X Y) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y)))))⟩))))
    (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 _ auxH2 auxH1 auxH0; exact iso_split F (Iff.mp (dom_lift s X) auxH1) (Iff.mp (dom_lift s Y) auxH0)))
  split_one_mul X _ := by
    (focus (rewrite [← (s.l (1 * X)).arr_inj (1 * s.l X),
      Link.arr_comp _ (s.l 1 * s.l X), Link.arr_mul,
      l_split_aux, l_unit_aux, l_id, F.split_one_mul,
      one_mul, one_mul, l_id]; rotate_left; (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH5 _ auxH3 _ auxH1 _; exact dom_one F)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (src_unit s) (Eq.symm (src_l s 1)), Eq.trans (tgt_unit s) (Eq.symm (Link.src_one J))⟩)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Map.ob (lift s) X)) (Eq.symm (src_l s X)), Eq.trans (tgt_id (Map.ob (lift s) X)) (Eq.symm (src_l s X))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_split s 1 X) (congrArg (fun x => (lift s).5 x) (one_mul X))) (Eq.symm (Eq.trans (src_l s (1 * X)) (congrArg (fun x => (lift s).5 x) (one_mul X)))), Eq.trans (tgt_split s 1 X) (Eq.symm (Eq.trans (Link.src_mul (l s 1) (l s X)) (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (src_l s 1)) (congrArg (fun x => Map.ob (lift s) 1 * x) (src_l s X)))))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_mul (unit s) (Ob.id (Map.ob (lift s) X))) (Eq.trans (congrArg (fun x => x * src (Ob.id (Map.ob (lift s) X))) (src_unit s)) (congrArg (fun x => Map.ob (lift s) 1 * x) (src_id (Map.ob (lift s) X))))) (Eq.symm (Eq.trans (Link.src_mul (l s 1) (l s X)) (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (src_l s 1)) (congrArg (fun x => Map.ob (lift s) 1 * x) (src_l s X))))), Eq.trans (Eq.trans (tgt_mul (unit s) (Ob.id (Map.ob (lift s) X))) (Eq.trans (Eq.trans (congrArg (fun x => x * Arr.tgt (Ob.id (Map.ob (lift s) X))) (tgt_unit s)) (congrArg (fun x => 1 * x) (tgt_id (Map.ob (lift s) X)))) (one_mul (Map.ob (lift s) X)))) (Eq.symm (Eq.trans (Link.src_mul 1 (l s X)) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (Link.src_one J)) (congrArg (fun x => 1 * x) (src_l s X))) (one_mul (Map.ob (lift s) X)))))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (unit s * Ob.id (Map.ob (lift s) X)) (split s 1 X)) (Eq.trans (src_split s 1 X) (congrArg (fun x => (lift s).5 x) (one_mul X)))) (Eq.symm (Eq.trans (src_l s (1 * X)) (congrArg (fun x => (lift s).5 x) (one_mul X)))), Eq.trans (Eq.trans (tgt_comp (unit s * Ob.id (Map.ob (lift s) X)) (split s 1 X)) (Eq.trans (tgt_mul (unit s) (Ob.id (Map.ob (lift s) X))) (Eq.trans (Eq.trans (congrArg (fun x => x * Arr.tgt (Ob.id (Map.ob (lift s) X))) (tgt_unit s)) (congrArg (fun x => 1 * x) (tgt_id (Map.ob (lift s) X)))) (one_mul (Map.ob (lift s) X))))) (Eq.symm (Eq.trans (Link.src_mul 1 (l s X)) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (Link.src_one J)) (congrArg (fun x => 1 * x) (src_l s X))) (one_mul (Map.ob (lift s) X)))))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Map.ob (lift s) X)) (Eq.symm (Eq.trans (src_l s (1 * X)) (congrArg (fun x => (lift s).5 x) (one_mul X)))), Eq.trans (tgt_id (Map.ob (lift s) X)) (Eq.symm (Eq.trans (Link.src_mul 1 (l s X)) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (Link.src_one J)) (congrArg (fun x => 1 * x) (src_l s X))) (one_mul (Map.ob (lift s) X)))))⟩)); with_reducible rfl))
  split_mul_one X _ := by
    (focus (rewrite [← (s.l (X * 1)).arr_inj (s.l X * 1),
      Link.arr_comp _ (s.l X * s.l 1), Link.arr_mul,
      l_split_aux, l_unit_aux, l_id, F.split_mul_one,
      mul_one, mul_one, l_id]; rotate_left; (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s X) auxH0)); (focus (rename_i auxH5 _ auxH3 _ auxH1 _; exact dom_one F)); (focus (rename_i auxH7 auxH6 _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Map.ob (lift s) X)) (Eq.symm (src_l s X)), Eq.trans (tgt_id (Map.ob (lift s) X)) (Eq.symm (src_l s X))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (src_unit s) (Eq.symm (src_l s 1)), Eq.trans (tgt_unit s) (Eq.symm (Link.src_one J))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_split s X 1) (congrArg (fun x => (lift s).5 x) (mul_one X))) (Eq.symm (Eq.trans (src_l s (X * 1)) (congrArg (fun x => (lift s).5 x) (mul_one X)))), Eq.trans (tgt_split s X 1) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s 1)) (Eq.trans (congrArg (fun x => x * Link.src (l s 1)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s 1)))))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_mul (Ob.id (Map.ob (lift s) X)) (unit s)) (Eq.trans (congrArg (fun x => x * src (unit s)) (src_id (Map.ob (lift s) X))) (congrArg (fun x => Map.ob (lift s) X * x) (src_unit s)))) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s 1)) (Eq.trans (congrArg (fun x => x * Link.src (l s 1)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s 1))))), Eq.trans (Eq.trans (tgt_mul (Ob.id (Map.ob (lift s) X)) (unit s)) (Eq.trans (Eq.trans (congrArg (fun x => x * Arr.tgt (unit s)) (tgt_id (Map.ob (lift s) X))) (congrArg (fun x => Map.ob (lift s) X * x) (tgt_unit s))) (mul_one (Map.ob (lift s) X)))) (Eq.symm (Eq.trans (Link.src_mul (l s X) 1) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src 1) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (Link.src_one J))) (mul_one (Map.ob (lift s) X)))))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (Ob.id (Map.ob (lift s) X) * unit s) (split s X 1)) (Eq.trans (src_split s X 1) (congrArg (fun x => (lift s).5 x) (mul_one X)))) (Eq.symm (Eq.trans (src_l s (X * 1)) (congrArg (fun x => (lift s).5 x) (mul_one X)))), Eq.trans (Eq.trans (tgt_comp (Ob.id (Map.ob (lift s) X) * unit s) (split s X 1)) (Eq.trans (tgt_mul (Ob.id (Map.ob (lift s) X)) (unit s)) (Eq.trans (Eq.trans (congrArg (fun x => x * Arr.tgt (unit s)) (tgt_id (Map.ob (lift s) X))) (congrArg (fun x => Map.ob (lift s) X * x) (tgt_unit s))) (mul_one (Map.ob (lift s) X))))) (Eq.symm (Eq.trans (Link.src_mul (l s X) 1) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src 1) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (Link.src_one J))) (mul_one (Map.ob (lift s) X)))))⟩)); (focus (rename_i auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Map.ob (lift s) X)) (Eq.symm (Eq.trans (src_l s (X * 1)) (congrArg (fun x => (lift s).5 x) (mul_one X)))), Eq.trans (tgt_id (Map.ob (lift s) X)) (Eq.symm (Eq.trans (Link.src_mul (l s X) 1) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src 1) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (Link.src_one J))) (mul_one (Map.ob (lift s) X)))))⟩)); with_reducible rfl))
  split_assoc X Y Z _ _ _ := by
    (focus (rewrite [← (s.l (X * Y * Z)).arr_inj (s.l X * s.l Y * s.l Z),
      Link.arr_comp _ (s.l (X * Y) * s.l Z), Link.arr_mul,
      l_split_aux, l_split_aux, l_id,
      mul_assoc, mul_assoc,
      Link.arr_comp _ (s.l X * s.l (Y * Z)), Link.arr_mul,
      l_split_aux, l_split_aux, l_id,
      F.split_assoc]; rotate_left; (focus (rename_i auxH9 auxH8 _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s X) auxH2)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s Y) auxH1)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Z) auxH0)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s X) auxH2)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s X) auxH2)); (focus (rename_i auxH9 auxH8 auxH7 _ auxH5 _ auxH3 _ auxH1 auxH0; exact dom_mul F (Iff.mp (dom_lift s Y) auxH1) (Iff.mp (dom_lift s Z) auxH0))); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s Y) auxH1)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Z) auxH0)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Map.ob (lift s) X)) (Eq.symm (src_l s X)), Eq.trans (tgt_id (Map.ob (lift s) X)) (Eq.symm (src_l s X))⟩)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s Y Z) (Eq.symm (src_l s (Y * Z))), Eq.trans (tgt_split s Y Z) (Eq.symm (Eq.trans (Link.src_mul (l s Y) (l s Z)) (Eq.trans (congrArg (fun x => x * Link.src (l s Z)) (src_l s Y)) (congrArg (fun x => Map.ob (lift s) Y * x) (src_l s Z)))))⟩)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s X (Y * Z)) (Eq.symm (src_l s (X * (Y * Z)))), Eq.trans (tgt_split s X (Y * Z)) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s (Y * Z))) (Eq.trans (congrArg (fun x => x * Link.src (l s (Y * Z))) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s (Y * Z))))))⟩)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_mul (Ob.id (Map.ob (lift s) X)) (split s Y Z)) (Eq.trans (congrArg (fun x => x * src (split s Y Z)) (src_id (Map.ob (lift s) X))) (congrArg (fun x => Map.ob (lift s) X * x) (src_split s Y Z)))) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s (Y * Z))) (Eq.trans (congrArg (fun x => x * Link.src (l s (Y * Z))) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s (Y * Z)))))), Eq.trans (Eq.trans (tgt_mul (Ob.id (Map.ob (lift s) X)) (split s Y Z)) (Eq.trans (congrArg (fun x => x * Arr.tgt (split s Y Z)) (tgt_id (Map.ob (lift s) X))) (congrArg (fun x => Map.ob (lift s) X * x) (tgt_split s Y Z)))) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s Y * l s Z)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y * l s Z)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (Eq.trans (Link.src_mul (l s Y) (l s Z)) (Eq.trans (congrArg (fun x => x * Link.src (l s Z)) (src_l s Y)) (congrArg (fun x => Map.ob (lift s) Y * x) (src_l s Z))))))))⟩)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Z) auxH0)); (focus (rename_i auxH9 auxH8 auxH7 _ auxH5 _ auxH3 auxH2 auxH1 _; exact dom_mul F (Iff.mp (dom_lift s X) auxH2) (Iff.mp (dom_lift s Y) auxH1))); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Z) auxH0)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s X) auxH2)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s Y) auxH1)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s X Y) (Eq.symm (src_l s (X * Y))), Eq.trans (tgt_split s X Y) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y)))))⟩)); (focus (rename_i auxH9 auxH8 _ _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (Map.ob (lift s) Z)) (Eq.symm (src_l s Z)), Eq.trans (tgt_id (Map.ob (lift s) Z)) (Eq.symm (src_l s Z))⟩)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_split s (X * Y) Z) (congrArg (fun x => (lift s).5 x) (mul_assoc X Y Z))) (Eq.symm (Eq.trans (src_l s (X * Y * Z)) (congrArg (fun x => (lift s).5 x) (mul_assoc X Y Z)))), Eq.trans (tgt_split s (X * Y) Z) (Eq.symm (Eq.trans (Link.src_mul (l s (X * Y)) (l s Z)) (Eq.trans (congrArg (fun x => x * Link.src (l s Z)) (src_l s (X * Y))) (congrArg (fun x => Map.ob (lift s) (X * Y) * x) (src_l s Z)))))⟩)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_mul (split s X Y) (Ob.id (Map.ob (lift s) Z))) (Eq.trans (congrArg (fun x => x * src (Ob.id (Map.ob (lift s) Z))) (src_split s X Y)) (congrArg (fun x => Map.ob (lift s) (X * Y) * x) (src_id (Map.ob (lift s) Z))))) (Eq.symm (Eq.trans (Link.src_mul (l s (X * Y)) (l s Z)) (Eq.trans (congrArg (fun x => x * Link.src (l s Z)) (src_l s (X * Y))) (congrArg (fun x => Map.ob (lift s) (X * Y) * x) (src_l s Z))))), Eq.trans (Eq.trans (tgt_mul (split s X Y) (Ob.id (Map.ob (lift s) Z))) (Eq.trans (Eq.trans (congrArg (fun x => x * Arr.tgt (Ob.id (Map.ob (lift s) Z))) (tgt_split s X Y)) (congrArg (fun x => Map.ob (lift s) X * Map.ob (lift s) Y * x) (tgt_id (Map.ob (lift s) Z)))) (mul_assoc (Map.ob (lift s) X) (Map.ob (lift s) Y) (Map.ob (lift s) Z)))) (Eq.symm (Eq.trans (Link.src_mul (l s X * l s Y) (l s Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src (l s Z)) (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y))))) (congrArg (fun x => Map.ob (lift s) X * Map.ob (lift s) Y * x) (src_l s Z))) (mul_assoc (Map.ob (lift s) X) (Map.ob (lift s) Y) (Map.ob (lift s) Z)))))⟩)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (split s X Y * Ob.id (Map.ob (lift s) Z)) (split s (X * Y) Z)) (Eq.trans (src_split s (X * Y) Z) (congrArg (fun x => (lift s).5 x) (mul_assoc X Y Z)))) (Eq.symm (Eq.trans (src_l s (X * Y * Z)) (congrArg (fun x => (lift s).5 x) (mul_assoc X Y Z)))), Eq.trans (Eq.trans (tgt_comp (split s X Y * Ob.id (Map.ob (lift s) Z)) (split s (X * Y) Z)) (Eq.trans (tgt_mul (split s X Y) (Ob.id (Map.ob (lift s) Z))) (Eq.trans (Eq.trans (congrArg (fun x => x * Arr.tgt (Ob.id (Map.ob (lift s) Z))) (tgt_split s X Y)) (congrArg (fun x => Map.ob (lift s) X * Map.ob (lift s) Y * x) (tgt_id (Map.ob (lift s) Z)))) (mul_assoc (Map.ob (lift s) X) (Map.ob (lift s) Y) (Map.ob (lift s) Z))))) (Eq.symm (Eq.trans (Link.src_mul (l s X * l s Y) (l s Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src (l s Z)) (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y))))) (congrArg (fun x => Map.ob (lift s) X * Map.ob (lift s) Y * x) (src_l s Z))) (mul_assoc (Map.ob (lift s) X) (Map.ob (lift s) Y) (Map.ob (lift s) Z)))))⟩)); (focus (rename_i auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (Ob.id (Map.ob (lift s) X) * split s Y Z) (split s X (Y * Z))) (src_split s X (Y * Z))) (Eq.symm (Eq.trans (src_l s (X * Y * Z)) (congrArg (fun x => (lift s).5 x) (mul_assoc X Y Z)))), Eq.trans (Eq.trans (tgt_comp (Ob.id (Map.ob (lift s) X) * split s Y Z) (split s X (Y * Z))) (Eq.trans (tgt_mul (Ob.id (Map.ob (lift s) X)) (split s Y Z)) (Eq.trans (congrArg (fun x => x * Arr.tgt (split s Y Z)) (tgt_id (Map.ob (lift s) X))) (congrArg (fun x => Map.ob (lift s) X * x) (tgt_split s Y Z))))) (Eq.symm (Eq.trans (Link.src_mul (l s X * l s Y) (l s Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src (l s Z)) (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y))))) (congrArg (fun x => Map.ob (lift s) X * Map.ob (lift s) Y * x) (src_l s Z))) (mul_assoc (Map.ob (lift s) X) (Map.ob (lift s) Y) (Map.ob (lift s) Z)))))⟩)); with_reducible rfl))
  natural f g _ _ _ _ := by
    (focus (rewrite [← (s.l (f.src * g.src)).arr_inj (s.l f.tgt * s.l g.tgt),
      Link.arr_comp _ (s.l f.src * s.l g.src), Link.arr_mul,
      l_arr, l_arr, l_split_aux,
      Link.arr_comp _ (s.l (f.tgt * g.tgt)), l_split_aux, l_arr, F.split_nat]; rotate_left; (focus (rename_i auxH10 auxH9 _ _ _ _ _ auxH3 _ _ _; exact Iff.mp (dom_lift s (src f)) auxH3)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s (Arr.tgt f)) auxH2)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s (src g)) auxH1)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s (Arr.tgt g)) auxH0)); (focus (rename_i auxH8 _ _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨src_mul f g, tgt_mul f g⟩)); (focus (rename_i auxH10 auxH9 auxH8 _ auxH6 _ auxH4 auxH3 _ auxH1 _; exact dom_mul F (Iff.mp (dom_lift s (src f)) auxH3) (Iff.mp (dom_lift s (src g)) auxH1))); (focus (rename_i auxH10 auxH9 auxH8 _ auxH6 _ auxH4 _ auxH2 _ auxH0; exact dom_mul F (Iff.mp (dom_lift s (Arr.tgt f)) auxH2) (Iff.mp (dom_lift s (Arr.tgt g)) auxH0))); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s (Arr.tgt f)) auxH2)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s (Arr.tgt g)) auxH0)); (focus (rename_i auxH10 auxH9 auxH8 _ _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (Map.src_arr (lift s) (f * g)) (congrArg (fun x => (lift s).5 x) (src_mul f g))) (Eq.symm (src_l s (src f * src g))), Eq.trans (Eq.trans (Map.tgt_arr (lift s) (f * g)) (congrArg (fun x => (lift s).5 x) (tgt_mul f g))) (Eq.symm (src_l s (Arr.tgt f * Arr.tgt g)))⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s (Arr.tgt f) (Arr.tgt g)) (Eq.symm (src_l s (Arr.tgt f * Arr.tgt g))), Eq.trans (tgt_split s (Arr.tgt f) (Arr.tgt g)) (Eq.symm (Eq.trans (Link.src_mul (l s (Arr.tgt f)) (l s (Arr.tgt g))) (Eq.trans (congrArg (fun x => x * Link.src (l s (Arr.tgt g))) (src_l s (Arr.tgt f))) (congrArg (fun x => Map.ob (lift s) (Arr.tgt f) * x) (src_l s (Arr.tgt g))))))⟩)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ auxH3 _ _ _; exact Iff.mp (dom_lift s (src f)) auxH3)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s (src g)) auxH1)); exact Iff.mpr on_iff ⟨Eq.refl (src g), Eq.refl (Arr.tgt g)⟩; (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s (src g)) auxH1)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s (Arr.tgt g)) auxH0)); exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (Arr.tgt f)⟩; (focus (rename_i auxH10 auxH9 _ _ _ _ _ auxH3 _ _ _; exact Iff.mp (dom_lift s (src f)) auxH3)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ auxH2 _ _; exact Iff.mp (dom_lift s (Arr.tgt f)) auxH2)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_arr (lift s) f) (Eq.symm (src_l s (src f))), Eq.trans (Map.tgt_arr (lift s) f) (Eq.symm (src_l s (Arr.tgt f)))⟩)); (focus (rename_i auxH10 auxH9 _ _ _ _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_arr (lift s) g) (Eq.symm (src_l s (src g))), Eq.trans (Map.tgt_arr (lift s) g) (Eq.symm (src_l s (Arr.tgt g)))⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s (src f) (src g)) (Eq.symm (src_l s (src f * src g))), Eq.trans (tgt_split s (src f) (src g)) (Eq.symm (Eq.trans (Link.src_mul (l s (src f)) (l s (src g))) (Eq.trans (congrArg (fun x => x * Link.src (l s (src g))) (src_l s (src f))) (congrArg (fun x => Map.ob (lift s) (src f) * x) (src_l s (src g))))))⟩)); (focus (rename_i auxH10 auxH9 _ auxH7 auxH6 auxH5 _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_mul (Map.arr (lift s) f) (Map.arr (lift s) g)) (Eq.trans (congrArg (fun x => x * src (Map.arr (lift s) g)) (Map.src_arr (lift s) f)) (congrArg (fun x => Map.ob (lift s) (src f) * x) (Map.src_arr (lift s) g)))) (Eq.symm (Eq.trans (Link.src_mul (l s (src f)) (l s (src g))) (Eq.trans (congrArg (fun x => x * Link.src (l s (src g))) (src_l s (src f))) (congrArg (fun x => Map.ob (lift s) (src f) * x) (src_l s (src g)))))), Eq.trans (Eq.trans (tgt_mul (Map.arr (lift s) f) (Map.arr (lift s) g)) (Eq.trans (congrArg (fun x => x * Arr.tgt (Map.arr (lift s) g)) (Map.tgt_arr (lift s) f)) (congrArg (fun x => Map.ob (lift s) (Arr.tgt f) * x) (Map.tgt_arr (lift s) g)))) (Eq.symm (Eq.trans (Link.src_mul (l s (Arr.tgt f)) (l s (Arr.tgt g))) (Eq.trans (congrArg (fun x => x * Link.src (l s (Arr.tgt g))) (src_l s (Arr.tgt f))) (congrArg (fun x => Map.ob (lift s) (Arr.tgt f) * x) (src_l s (Arr.tgt g))))))⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (Map.arr (lift s) f * Map.arr (lift s) g) (split s (src f) (src g))) (src_split s (src f) (src g))) (Eq.symm (src_l s (src f * src g))), Eq.trans (Eq.trans (tgt_comp (Map.arr (lift s) f * Map.arr (lift s) g) (split s (src f) (src g))) (Eq.trans (tgt_mul (Map.arr (lift s) f) (Map.arr (lift s) g)) (Eq.trans (congrArg (fun x => x * Arr.tgt (Map.arr (lift s) g)) (Map.tgt_arr (lift s) f)) (congrArg (fun x => Map.ob (lift s) (Arr.tgt f) * x) (Map.tgt_arr (lift s) g))))) (Eq.symm (Eq.trans (Link.src_mul (l s (Arr.tgt f)) (l s (Arr.tgt g))) (Eq.trans (congrArg (fun x => x * Link.src (l s (Arr.tgt g))) (src_l s (Arr.tgt f))) (congrArg (fun x => Map.ob (lift s) (Arr.tgt f) * x) (src_l s (Arr.tgt g))))))⟩)); (focus (rename_i auxH10 auxH9 auxH8 auxH7 auxH6 auxH5 auxH4 _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (split s (Arr.tgt f) (Arr.tgt g)) (Map.arr (lift s) (f * g))) (Eq.trans (Map.src_arr (lift s) (f * g)) (congrArg (fun x => (lift s).5 x) (src_mul f g)))) (Eq.symm (src_l s (src f * src g))), Eq.trans (Eq.trans (tgt_comp (split s (Arr.tgt f) (Arr.tgt g)) (Map.arr (lift s) (f * g))) (tgt_split s (Arr.tgt f) (Arr.tgt g))) (Eq.symm (Eq.trans (Link.src_mul (l s (Arr.tgt f)) (l s (Arr.tgt g))) (Eq.trans (congrArg (fun x => x * Link.src (l s (Arr.tgt g))) (src_l s (Arr.tgt f))) (congrArg (fun x => Map.ob (lift s) (Arr.tgt f) * x) (src_l s (Arr.tgt g))))))⟩)); with_reducible rfl))
  swap X Y _ _ := by
    (focus (rewrite [← (s.l (X * Y)).arr_inj (s.l Y * s.l X),
      Link.arr_comp _ (s.l X * s.l Y), Link.arr_swap_of, tgt, tgt, l_split_aux,
      Link.arr_comp _ (s.l (Y * X)), l_split_aux, l_arr, F.split_swap]; rotate_left; (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s X) auxH1)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Y) auxH0)); (focus (rename_i auxH6 _ _ _ _ _ _; exact Iff.mpr on_iff ⟨src_swap X Y, tgt_swap X Y⟩)); (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 _ auxH2 auxH1 auxH0; exact dom_mul F (Iff.mp (dom_lift s X) auxH1) (Iff.mp (dom_lift s Y) auxH0))); (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 _ auxH2 auxH1 auxH0; exact dom_mul F (Iff.mp (dom_lift s Y) auxH0) (Iff.mp (dom_lift s X) auxH1))); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Y) auxH0)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s X) auxH1)); (focus (rename_i auxH8 auxH7 auxH6 _ _ _ _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (Map.src_arr (lift s) (swap X Y)) (congrArg (fun x => (lift s).5 x) (src_swap X Y))) (Eq.symm (src_l s (X * Y))), Eq.trans (Eq.trans (Map.tgt_arr (lift s) (swap X Y)) (congrArg (fun x => (lift s).5 x) (tgt_swap X Y))) (Eq.symm (src_l s (Y * X)))⟩)); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s Y X) (Eq.symm (src_l s (Y * X))), Eq.trans (tgt_split s Y X) (Eq.symm (Eq.trans (Link.src_mul (l s Y) (l s X)) (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (src_l s Y)) (congrArg (fun x => Map.ob (lift s) Y * x) (src_l s X)))))⟩)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s X) auxH1)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Y) auxH0)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s Y) auxH0)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s X) auxH1)); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ _; exact Eq.symm (src_l s X))); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ _; exact Eq.symm (src_l s Y))); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_split s X Y) (Eq.symm (src_l s (X * Y))), Eq.trans (tgt_split s X Y) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y)))))⟩)); (focus (rename_i auxH8 auxH7 _ auxH5 auxH4 auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_swap (Map.ob (lift s) X) (Map.ob (lift s) Y)) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src_l s X)) (congrArg (fun x => Map.ob (lift s) X * x) (src_l s Y))))), Eq.trans (tgt_swap (Map.ob (lift s) X) (Map.ob (lift s) Y)) (Eq.symm (Eq.trans (Link.src_mul (l s Y) (l s X)) (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (src_l s Y)) (congrArg (fun x => Map.ob (lift s) Y * x) (src_l s X)))))⟩)); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (swap (Map.ob (lift s) X) (Map.ob (lift s) Y)) (split s X Y)) (src_split s X Y)) (Eq.symm (src_l s (X * Y))), Eq.trans (Eq.trans (tgt_comp (swap (Map.ob (lift s) X) (Map.ob (lift s) Y)) (split s X Y)) (tgt_swap (Map.ob (lift s) X) (Map.ob (lift s) Y))) (Eq.symm (Eq.trans (Link.src_mul (l s Y) (l s X)) (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (src_l s Y)) (congrArg (fun x => Map.ob (lift s) Y * x) (src_l s X)))))⟩)); (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (split s Y X) (Map.arr (lift s) (swap X Y))) (Eq.trans (Map.src_arr (lift s) (swap X Y)) (congrArg (fun x => (lift s).5 x) (src_swap X Y)))) (Eq.symm (src_l s (X * Y))), Eq.trans (Eq.trans (tgt_comp (split s Y X) (Map.arr (lift s) (swap X Y))) (tgt_split s Y X)) (Eq.symm (Eq.trans (Link.src_mul (l s Y) (l s X)) (Eq.trans (congrArg (fun x => x * Link.src (l s X)) (src_l s Y)) (congrArg (fun x => Map.ob (lift s) Y * x) (src_l s X)))))⟩)); with_reducible rfl))

theorem l_unit : (s.l 1).arr 1 s.lift.unit = F.unit := s.l_unit_aux
theorem l_split (d : F.Dom X) (e : F.Dom Y) :
    (s.l (X * Y)).arr (s.l X * s.l Y) (s.lift.split X Y) = F.split X Y :=
  s.l_split_aux d e

theorem monoidal_compare : s.compare.Monoidal where
  unit := by (focus (rewrite [compare_app, comp_unit, ← s.l_unit, Link.arr_iso, Link.iso_one]; rotate_left; (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Map.src_unit (lift s)) (Eq.symm (src_l s 1)))); (focus (rename_i auxH4 _ auxH2 _ auxH0; exact dom_one F)); with_reducible rfl))
  split _ _ d e := by
    (focus (rewrite [compare_app, compare_app, compare_app, comp_split,
      ← s.l_split d.1 e.1, Link.arr_iso, Link.iso_mul, comp_assoc,
      src_l, src_l]; rotate_left; (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 auxH2 auxH1 auxH0; exact Eq.trans (Map.src_split (lift s) auxH1 auxH0) (Eq.symm (src_l s (auxH1 * auxH0))))); (focus (rename_i auxH8 auxH7 _ _ _ _ _ _ auxH0; exact Iff.mp (dom_lift s auxH0) (And.left (Iff.mp (comp_dom J (lift s) auxH0) e)))); (focus (rename_i auxH8 auxH7 _ _ _ _ _ auxH1 _; exact Iff.mp (dom_lift s auxH1) (And.left (Iff.mp (comp_dom J (lift s) auxH1) d)))); (focus (rename_i auxH8 auxH7 auxH6 _ auxH4 _ auxH2 auxH1 auxH0; exact dom_mul F (Iff.mp (dom_lift s auxH1) (And.left (Iff.mp (comp_dom J (lift s) auxH1) d))) (Iff.mp (dom_lift s auxH0) (And.left (Iff.mp (comp_dom J (lift s) auxH0) e))))); with_reducible rfl))

instance [C.Rectangle] [D.Rectangle] [E.Rectangle] [J.PP] [J.Embeds] [J.Rect]
    [F.PP] [F.Rect] : s.lift.Rect :=
  rect_of_comp _ J (by intros; (focus (rename_i auxH16 auxH15 _ _ _ _ _ _ _ _ _ _ _ _ _ auxH1 _; exact dom_lift_ob s auxH1))) (s.isIso_compare.rect s.respects_compare s.monoidal_compare)

end LiftData

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.Maps.Reassociate
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr

variable {A B C D : Sheet}

theorem assoc_dom (H : C.Map D) (G : B.Map C) (F : A.Map B) (X) :
    ((H.comp G).comp F).Dom X ↔ (H.comp (G.comp F)).Dom X := and_assoc.symm

variable [A.Tensor] [B.Tensor] [C.Tensor] [D.Tensor]

section
variable (H : C.Map D) (G : B.Map C) (F : A.Map B) [H.Sym] [G.Sym] [F.Sym]

theorem assoc_unit :
    ((H.comp G).comp F).unit = (H.comp (G.comp F)).unit := by
  have := ((H.comp G).comp F).dom_one
  have := (H.comp G).dom_one
  (focus (rewrite [comp_unit, comp_unit, comp_arr, comp_unit, comp_unit,
    comp_assoc, H.arr_comp]; rotate_left; (focus (rename_i auxH7 auxH6 auxH5 _ _ auxH2 auxH1 _; exact Eq.trans (Eq.trans (tgt_arr G (unit F)) (congrArg (fun x => G.5 x) (tgt_unit F))) (Eq.symm (src_unit G)))); (focus (rename_i auxH7 auxH6 _ _ _ _ auxH1 auxH0; exact Eq.mpr (congrArg (fun x => H.1 x) (Eq.trans (src_arr G (unit F)) (congrArg (fun x => G.5 x) (src_unit F)))) (And.right (Iff.mp (comp_dom H G (ob F 1)) (And.right (Iff.mp (comp_dom (comp H G) F 1) auxH0)))))); (focus (rename_i auxH7 auxH6 _ _ _ _ auxH1 _; exact Eq.mpr (congrArg (fun x => H.1 x) (Eq.trans (tgt_arr G (unit F)) (congrArg (fun x => G.5 x) (tgt_unit F)))) (And.right (Iff.mp (comp_dom H G 1) this)))); (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Eq.mpr (congrArg (fun x => H.1 x) (tgt_unit G)) (dom_one H))); with_reducible rfl))

theorem assoc_split {X Y} (d : ((H.comp G).comp F).Dom X) (e : ((H.comp G).comp F).Dom Y) :
    ((H.comp G).comp F).split X Y = (H.comp (G.comp F)).split X Y := by
  have := ((H.comp G).comp F).dom_mul d e
  have : (H.comp G).Dom (F.ob X * F.ob Y) := (H.comp G).dom_mul (by exact Iff.mpr (comp_dom H G (ob F X)) ⟨And.left (Iff.mp (comp_dom H G (ob F X)) (And.right (Iff.mp (comp_dom (comp H G) F X) d))), And.right (Iff.mp (comp_dom H G (ob F X)) (And.right (Iff.mp (comp_dom (comp H G) F X) d)))⟩) (by exact Iff.mpr (comp_dom H G (ob F Y)) ⟨And.left (Iff.mp (comp_dom H G (ob F Y)) (And.right (Iff.mp (comp_dom (comp H G) F Y) e))), And.right (Iff.mp (comp_dom H G (ob F Y)) (And.right (Iff.mp (comp_dom (comp H G) F Y) e)))⟩)
  (focus (rewrite [comp_split, comp_split, comp_arr, comp_split, comp_split,
    comp_assoc, H.arr_comp, comp_ob, comp_ob]; rotate_left; (focus (rename_i auxH7 auxH6 auxH5 _ _ auxH2 auxH1 _; exact Eq.trans (Eq.trans (tgt_arr G (split F X Y)) (congrArg (fun x => G.5 x) (tgt_split F X Y))) (Eq.symm (src_split G (ob F X) (ob F Y))))); (focus (rename_i auxH7 auxH6 _ _ _ _ auxH1 auxH0; exact Eq.mpr (congrArg (fun x => H.1 x) (Eq.trans (src_arr G (split F X Y)) (congrArg (fun x => G.5 x) (src_split F X Y)))) (And.right (Iff.mp (comp_dom H G (ob F (X * Y))) (And.right (Iff.mp (comp_dom (comp H G) F (X * Y)) auxH0)))))); (focus (rename_i auxH7 auxH6 _ _ _ _ auxH1 _; exact Eq.mpr (congrArg (fun x => H.1 x) (Eq.trans (tgt_arr G (split F X Y)) (congrArg (fun x => G.5 x) (tgt_split F X Y)))) (And.right (Iff.mp (comp_dom H G (ob F X * ob F Y)) this)))); (focus (rename_i auxH6 auxH5 auxH4 auxH3 auxH2 _ _; exact Eq.mpr (congrArg (fun x => H.1 x) (tgt_split G (ob F X) (ob F Y))) (dom_mul H (And.right (Iff.mp (comp_dom H G (ob F X)) (And.right (Iff.mp (comp_dom (comp H G) F X) d)))) (And.right (Iff.mp (comp_dom H G (ob F Y)) (And.right (Iff.mp (comp_dom (comp H G) F Y) e))))))); with_reducible rfl))
end

section
variable (P : C.Ob → Prop) [AdditiveDomain P] [TensorDomain P]

section
variable (F : B.Map C) [F.Sym]

theorem inclusion_comp_unit :
    ((inclusion P).comp F).unit = F.unit := by
  (focus (rewrite [comp_unit, inclusion_unit, inclusion_arr, ← id_one, id_comp]; rotate_left; (focus (rename_i auxH4 auxH3 _ _ auxH0; exact tgt_unit F)); with_reducible rfl))

theorem inclusion_comp_split (X Y) :
    ((inclusion P).comp F).split X Y = F.split X Y := by
  (focus (rewrite [comp_split, inclusion_split, inclusion_arr, id_comp]; rotate_left; (focus (rename_i auxH4 auxH3 _ _ auxH0; exact tgt_split F X Y)); with_reducible rfl))

end

variable (G : C.Map D) [G.Sym]

theorem comp_inclusion_unit :
    (G.comp (inclusion P)).unit = G.unit := by
  (focus (rewrite [comp_unit, inclusion_unit, ← id_one, arr_id, comp_id]; rotate_left; (focus (rename_i auxH4 auxH3 _ _ auxH0; exact src_unit G)); (focus (rename_i auxH4 auxH3 _ _ auxH0; exact dom_one G)); with_reducible rfl))

theorem comp_inclusion_split {X Y} (d : G.Dom X) (e : G.Dom Y) :
    (G.comp (inclusion P)).split X Y = G.split X Y := by
  (focus (rewrite [comp_split, inclusion_split, arr_id, inclusion_ob, inclusion_ob, comp_id]; rotate_left; (focus (rename_i auxH4 auxH3 _ _ auxH0; exact src_split G X Y)); (focus (rename_i auxH4 auxH3 _ _ auxH0; exact dom_mul G d e)); with_reducible rfl))
end

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.Maps.Replace
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Arr Ob

variable {C D : Sheet}

structure Section (F : C.Map D) where
  l : C.Ob → F.Link
  src {X} : F.Dom X → (l X).src = X

namespace Section


variable {F : C.Map D} (s : F.Section)
variable {X Y : C.Ob} {f : C.Arr} {U : C.Cut}

def liftData : F.LiftData D.idMap where
  l X := ⟨(s.l X).tgt, F.ob (s.l X).src, by exact Iff.mpr (inclusion_dom (fun x => True) (Link.tgt (l s X))) True.intro, (s.l X).iso.inv,
    by exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_inv (Link.iso (l s X))) (Link.tgt_iso (l s X))) (Eq.symm (inclusion_ob (fun x => True) (Link.tgt (l s X)))), Eq.trans (tgt_inv (Link.iso (l s X))) (Link.src_iso (l s X))⟩, by exact Iso.inv (Link.isIso (l s X))⟩
  tgt d := congrArg F.ob (s.src d)

abbrev replace : C.Map D := s.liftData.lift

theorem dom_replace (X) : s.replace.Dom X ↔ F.Dom X := Iff.rfl

theorem ob_replace (X) : s.replace.ob X = (s.l X).tgt := rfl

theorem tgt (X) : (s.l X).tgt = s.replace.ob X := rfl

private def back : s.replace.Trans F where
  dom d := d
  app := s.liftData.compare.app
  on X := s.liftData.compare.on X
  natural' f _ _ := s.liftData.compare.natural (by (focus (rename_i auxH1 _; exact Iff.mpr (comp_dom (idMap D) (LiftData.lift (liftData s)) (Arr.src f)) ⟨Iff.mpr (LiftData.dom_lift (liftData s) (Arr.src f)) (Iff.mp (LiftData.dom_lift (liftData s) (Arr.src f)) auxH1), Iff.mpr (inclusion_dom (fun x => True) (ob (LiftData.lift (liftData s)) (Arr.src f))) True.intro⟩))) (by (focus (rename_i auxH0; exact Iff.mpr (comp_dom (idMap D) (LiftData.lift (liftData s)) (Arr.tgt f)) ⟨Iff.mpr (LiftData.dom_lift (liftData s) (Arr.tgt f)) (Iff.mp (LiftData.dom_lift (liftData s) (Arr.tgt f)) auxH0), Iff.mpr (inclusion_dom (fun x => True) (ob (LiftData.lift (liftData s)) (Arr.tgt f))) True.intro⟩)))

private theorem backIso : s.back.IsIso := fun X _ => s.liftData.isIso_compare X (by (focus (rename_i auxH0; exact Iff.mpr (comp_dom (idMap D) (LiftData.lift (liftData s)) X) ⟨Iff.mpr (LiftData.dom_lift (liftData s) X) (Iff.mp (LiftData.dom_lift (liftData s) X) auxH0), Iff.mpr (inclusion_dom (fun x => True) (ob (LiftData.lift (liftData s)) X)) True.intro⟩)))

def compare : F.Trans s.replace :=
  s.back.inv s.backIso (fun _ d => d)

theorem isIso_compare : s.compare.IsIso :=
  Trans.isIso_inv s.backIso _

theorem compare_app (d : F.Dom X) : s.compare.app X = (s.l X).iso := by
  change (s.liftData.compare.app X).inv = _
  rw [s.liftData.compare_app d]
  exact (s.l X).isIso.inv_inv

theorem compare_link (d : F.Dom X) : s.compare.link X = s.l X := by
  have i := s.isIso_compare
  apply Link.ext (by exact Eq.trans (Trans.src_link d (Trans.IsIso.iso_app i d)) (Eq.symm (src s d)))
  (focus (rewrite [Trans.iso_link, compare_app]; rotate_left; exact d; exact d; exact Trans.IsIso.iso_app i d; with_reducible rfl))

theorem replace_arr (t : (Arr.On (f)  (X)  (Y))) (d : F.Dom X) (e : F.Dom Y) :
    s.replace.arr f = (s.l X).arr (s.l Y) f := by
  rw [← s.compare_link d, ← s.compare_link e, s.isIso_compare.link_arr t d e]

section
variable [F.PP]

private theorem backRespects : s.back.Respects :=
  fun X _ U u => s.liftData.respects_compare X (by (focus (rename_i auxH0; exact Iff.mpr (comp_dom (idMap D) (LiftData.lift (liftData s)) X) ⟨Iff.mpr (LiftData.dom_lift (liftData s) X) (Iff.mp (LiftData.dom_lift (liftData s) X) auxH0), Iff.mpr (inclusion_dom (fun x => True) (ob (LiftData.lift (liftData s)) X)) True.intro⟩))) U u

theorem respects_compare : s.compare.Respects := s.backRespects.inv s.backIso _

theorem replace_cut (d : F.Dom X) (u : U ≤ X.full) :
    s.replace.cut U = (s.l X).cut U := by
  rw [← s.compare_link d, s.isIso_compare.link_cut s.respects_compare d u]

end

section
variable [C.Tensor] [D.Tensor] [F.Sym]

private theorem backMonoidal : s.back.Monoidal where
  unit := by
    have h := s.liftData.monoidal_compare.unit
    rw [inclusion_comp_unit] at h
    exact h
  split X Y _ _ := by
    have h := s.liftData.monoidal_compare.split X Y (by (focus (rename_i auxH1 _; exact Iff.mpr (comp_dom (idMap D) (LiftData.lift (liftData s)) X) ⟨Iff.mpr (LiftData.dom_lift (liftData s) X) (Iff.mp (LiftData.dom_lift (liftData s) X) auxH1), Iff.mpr (inclusion_dom (fun x => True) (ob (LiftData.lift (liftData s)) X)) True.intro⟩))) (by (focus (rename_i auxH0; exact Iff.mpr (comp_dom (idMap D) (LiftData.lift (liftData s)) Y) ⟨Iff.mpr (LiftData.dom_lift (liftData s) Y) (Iff.mp (LiftData.dom_lift (liftData s) Y) auxH0), Iff.mpr (inclusion_dom (fun x => True) (ob (LiftData.lift (liftData s)) Y)) True.intro⟩)))
    rw [inclusion_comp_split] at h
    exact h

theorem monoidal_compare : s.compare.Monoidal := s.backMonoidal.inv s.backIso _

theorem replace_unit : s.replace.unit = (s.l 1).cmp 1 := by
  apply (s.l 1).isIso.epi.cancel (by (focus (rename_i auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (Link.tgt_iso (l s 1)) (tgt s 1)) (Eq.symm (src_unit (replace s)))))) (by (focus (rename_i auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (Link.tgt_iso (l s 1)) (tgt s 1)) (Eq.symm (Eq.trans (Link.src_cmp (l s 1) 1) (tgt s 1))))))
  (focus (rewrite [Link.cmp_iso, ← compare_app, s.monoidal_compare.unit, Link.iso_one]; rotate_left; (focus (rename_i auxH2 auxH1 auxH0; exact dom_one F)); (focus (rename_i auxH2 auxH1 auxH0; exact Eq.trans (src s (dom_one F)) (Eq.symm (Link.src_one F)))); with_reducible rfl))

theorem replace_split (d : F.Dom X) (e : F.Dom Y) :
    s.replace.split X Y = (s.l (X * Y)).cmp (s.l X * s.l Y) := by
  apply (s.l (X * Y)).isIso.epi.cancel (by (focus (rename_i auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (Link.tgt_iso (l s (X * Y))) (tgt s (X * Y))) (Eq.symm (src_split (replace s) X Y))))) (by (focus (rename_i auxH2 auxH1 auxH0; exact Eq.trans (Eq.trans (Link.tgt_iso (l s (X * Y))) (tgt s (X * Y))) (Eq.symm (Eq.trans (Link.src_cmp (l s (X * Y)) (l s X * l s Y)) (tgt s (X * Y)))))))
  (focus (rewrite [Link.cmp_iso, ← compare_app, s.monoidal_compare.split,
    compare_app, compare_app, Link.iso_mul, src, src]; rotate_left; exact e; exact d; exact e; exact d; exact d; exact e; (focus (rename_i auxH2 auxH1 auxH0; exact dom_mul F d e)); (focus (rename_i auxH2 auxH1 auxH0; exact Eq.trans (src s (dom_mul F d e)) (Eq.symm (Eq.trans (Link.src_mul (l s X) (l s Y)) (Eq.trans (congrArg (fun x => x * Link.src (l s Y)) (src s d)) (congrArg (fun x => X * x) (src s e))))))); with_reducible rfl))

end

theorem strictAdd (zero : s.l 0 = 0)
    (plus : ∀ X Y, F.Dom X → F.Dom Y → s.l ((HasPlus.plus (X)  (Y))) = (HasPlus.plus (s.l X)  (s.l Y))) :
    s.replace.StrictAdd where
  zero := by rw [ob_replace, zero, Link.tgt_zero]
  fst X Y _ _ := by
    (focus (rewrite [s.replace_arr (by exact Iff.mpr on_iff ⟨src_fst X Y, tgt_fst X Y⟩ : (Arr.On (X.fst Y)  ((HasPlus.plus (X)  (Y)))  (X))), plus,
      Link.arr_fst_of, tgt, tgt]; rotate_left; (focus (rename_i auxH1 _; exact Eq.symm (src s (Iff.mp (LiftData.dom_lift (liftData s) X) auxH1)))); (focus (rename_i auxH0; exact Eq.symm (src s (Iff.mp (LiftData.dom_lift (liftData s) Y) auxH0)))); (focus (rename_i auxH1 _; exact Iff.mp (LiftData.dom_lift (liftData s) X) auxH1)); (focus (rename_i auxH0; exact Iff.mp (LiftData.dom_lift (liftData s) Y) auxH0)); (focus (rename_i auxH1 auxH0; exact dom_plus F (Iff.mp (LiftData.dom_lift (liftData s) X) auxH1) (Iff.mp (LiftData.dom_lift (liftData s) Y) auxH0))); (focus (rename_i auxH1 _; exact Iff.mp (LiftData.dom_lift (liftData s) X) auxH1)); with_reducible rfl))
  snd X Y _ _ := by
    (focus (rewrite [s.replace_arr (by exact Iff.mpr on_iff ⟨src_snd X Y, tgt_snd X Y⟩ : (Arr.On (X.snd Y)  ((HasPlus.plus (X)  (Y)))  (Y))), plus,
      Link.arr_snd_of, tgt, tgt]; rotate_left; (focus (rename_i auxH1 _; exact Eq.symm (src s (Iff.mp (LiftData.dom_lift (liftData s) X) auxH1)))); (focus (rename_i auxH0; exact Eq.symm (src s (Iff.mp (LiftData.dom_lift (liftData s) Y) auxH0)))); (focus (rename_i auxH1 _; exact Iff.mp (LiftData.dom_lift (liftData s) X) auxH1)); (focus (rename_i auxH0; exact Iff.mp (LiftData.dom_lift (liftData s) Y) auxH0)); (focus (rename_i auxH1 auxH0; exact dom_plus F (Iff.mp (LiftData.dom_lift (liftData s) X) auxH1) (Iff.mp (LiftData.dom_lift (liftData s) Y) auxH0))); (focus (rename_i auxH0; exact Iff.mp (LiftData.dom_lift (liftData s) Y) auxH0)); with_reducible rfl))

theorem strictSub [C.Reg] [D.Reg] [F.PP]
    (sub : ∀ X U, F.Dom X → F.Dom (X.sub U) → U ≤ X.full →
      s.l (X.sub U) = (s.l X).sub U) :
    s.replace.StrictSub where
  incl X U d _ _ := by
    (focus (rewrite [s.replace_arr (by (focus (rename_i auxH4 _ _ _ _; exact Iff.mpr on_iff ⟨src_incl X U, tgt_incl X U⟩)) : (Arr.On (X.incl U)  (X.sub U)  (X))), sub,
      Link.arr_incl_of, tgt, s.replace_cut (show F.Dom X from d)]; rotate_left; (focus (rename_i auxH0; exact auxH0)); exact Eq.symm (src s (Iff.mp (LiftData.dom_lift (liftData s) X) d)); (focus (rename_i auxH4 _ _ auxH1 _; exact Iff.mp (LiftData.dom_lift (liftData s) (Ob.sub X U)) auxH1)); exact Iff.mp (LiftData.dom_lift (liftData s) X) d; (focus (rename_i auxH4 _ _ auxH1 _; exact Iff.mp (LiftData.dom_lift (liftData s) (Ob.sub X U)) auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH4 _ _ auxH1 _; exact Iff.mp (LiftData.dom_lift (liftData s) (Ob.sub X U)) auxH1)); exact Iff.mp (LiftData.dom_lift (liftData s) X) d; with_reducible rfl))

theorem strictQuot [C.Coker] [D.Coker] [F.PP]
    (quot : ∀ X U, F.Dom X → F.Dom (X.quot U) → U ≤ X.full →
      s.l (X.quot U) = (s.l X).quot U) :
    s.replace.StrictQuot where
  proj X U d _ _ := by
    (focus (rewrite [s.replace_arr (by (focus (rename_i auxH4 _ _ _ _; exact Iff.mpr on_iff ⟨src_proj X U, tgt_proj X U⟩)) : (Arr.On (X.proj U)  (X)  (X.quot U))), quot,
      Link.arr_proj_of, tgt, s.replace_cut (show F.Dom X from d)]; rotate_left; (focus (rename_i auxH0; exact auxH0)); exact Eq.symm (src s (Iff.mp (LiftData.dom_lift (liftData s) X) d)); (focus (rename_i auxH4 _ _ auxH1 _; exact Iff.mp (LiftData.dom_lift (liftData s) (Ob.quot X U)) auxH1)); exact Iff.mp (LiftData.dom_lift (liftData s) X) d; (focus (rename_i auxH4 _ _ auxH1 _; exact Iff.mp (LiftData.dom_lift (liftData s) (Ob.quot X U)) auxH1)); (focus (rename_i auxH0; exact auxH0)); exact Iff.mp (LiftData.dom_lift (liftData s) X) d; (focus (rename_i auxH4 _ _ auxH1 _; exact Iff.mp (LiftData.dom_lift (liftData s) (Ob.quot X U)) auxH1)); with_reducible rfl))

variable [C.Tensor] [D.Tensor]

theorem strictMul [F.Sym] (one : s.l 1 = 1)
    (mul : ∀ X Y, F.Dom X → F.Dom Y → s.l (X * Y) = s.l X * s.l Y) :
    s.replace.StrictMul where
  unit_one := by rw [replace_unit, one, Link.cmp_self, Link.tgt_one, id_one]
  split_id _ _ _ _ := by
    (focus (rewrite [replace_split, mul, Link.cmp_self, Link.tgt_mul, tgt, tgt]; rotate_left; (focus (rename_i auxH3 _ auxH1 _; exact Iff.mp (LiftData.dom_lift (liftData s) auxH3) auxH1)); (focus (rename_i auxH2 _ auxH0; exact Iff.mp (LiftData.dom_lift (liftData s) auxH2) auxH0)); (focus (rename_i auxH3 _ auxH1 _; exact Iff.mp (LiftData.dom_lift (liftData s) auxH3) auxH1)); (focus (rename_i auxH2 _ auxH0; exact Iff.mp (LiftData.dom_lift (liftData s) auxH2) auxH0)); with_reducible rfl))

variable [C.Tag] [D.Tag]

theorem strictTag (tag : ∀ X r, F.Dom X → s.l (X.tag r) = (s.l X).tag r) :
    s.replace.StrictTag where
  enter X r _ := by
    (focus (rewrite [s.replace_arr (by (focus (rename_i auxH4 _ auxH2 _ _; exact Iff.mpr on_iff ⟨src_enter X r, tgt_enter X r⟩)) : (Arr.On (X.enter r)  (X)  (X.tag r))), tag, Link.arr_enter_of, tgt]; rotate_left; (focus (rename_i auxH0; exact Eq.symm (src s (Iff.mp (LiftData.dom_lift (liftData s) X) auxH0)))); (focus (rename_i auxH0; exact Iff.mp (LiftData.dom_lift (liftData s) X) auxH0)); (focus (rename_i auxH0; exact Iff.mp (LiftData.dom_lift (liftData s) X) auxH0)); (focus (rename_i auxH4 _ auxH2 _ auxH0; exact dom_tag F (Iff.mp (LiftData.dom_lift (liftData s) X) auxH0) r)); with_reducible rfl))

variable [C.Ab] [D.Ab] [F.PP] [F.Sym]

structure IsStrict : Prop where
  zero : s.l 0 = 0
  one : s.l 1 = 1
  plus : ∀ X Y, F.Dom X → F.Dom Y → s.l ((HasPlus.plus (X)  (Y))) = (HasPlus.plus (s.l X)  (s.l Y))
  mul : ∀ X Y, F.Dom X → F.Dom Y → s.l (X * Y) = s.l X * s.l Y
  tag : ∀ X r, F.Dom X → s.l (X.tag r) = (s.l X).tag r
  sub : ∀ X U, F.Dom X → F.Dom (X.sub U) → U ≤ X.full → s.l (X.sub U) = (s.l X).sub U
  quot : ∀ X U, F.Dom X → F.Dom (X.quot U) → U ≤ X.full → s.l (X.quot U) = (s.l X).quot U

theorem strict (h : s.IsStrict) : s.replace.Strict where
  toStrictAdd := s.strictAdd h.zero h.plus
  toStrictMul := s.strictMul h.one h.mul
  toStrictTag := s.strictTag h.tag
  toStrictSub := s.strictSub h.sub
  toStrictQuot := s.strictQuot h.quot

end Section

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- C03.Strict.Proof
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Adjustment

variable {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V)

def sec : P.c.Section where
  l := P.link
  src _ := P.src_link _

theorem strict : P.sec.IsStrict where
  zero := P.link_zero
  one := P.link_one
  plus _ _ _ _ := P.link_plus ..
  mul _ _ _ _ := P.link_mul ..
  tag _ _ _ := P.link_tag ..
  sub _ _ _ _ := P.link_sub _
  quot _ _ _ _ := P.link_quot _

theorem ob (A) : P.sec.replace.ob A = (P.link A).tgt := rfl

theorem arr {A B} {f : W.C.Arr} (t : (Arr.On (f)  (A)  (B))) :
    P.sec.replace.arr f = (P.link A).arr (P.link B) f :=
  P.sec.replace_arr t (by (focus (rename_i auxH1 auxH0; exact Map.dom_all (c P) A))) (by (focus (rename_i auxH1 auxH0; exact Map.dom_all (c P) B)))

def adjusted : W.Map V where
  c := P.sec.replace
  g := P.g
  cs' := P.sec.strict P.strict
  rk := P.can.rk
  eta_ob A := by rw [ob, (P.aligned_link A).tgt, src_link]
  eta_arr f := by
    rw [P.arr (by exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (tgt f)⟩ : (Arr.On (f)  (f.src)  (f.tgt)))]
    exact (P.aligned_link _).arr (P.aligned_link _) (by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.symm (src_link P (src f)), Eq.symm (src_link P (tgt f))⟩)))
  d A := by
    rw [ob, ← V.d_iso (P.link A).iso_on (P.link A).isIso, P.can.d, src_link]
  bundle b := by rw [ob, ← P.link_bundle, src_link]; exact b
  roof A := by
    rw [P.arr (show (Arr.On (W.roof A)  ((W.roof A).src)  (A)) from ⟨rfl, Strict.roof_tgt _⟩), ob]
    exact P.roof_link _

theorem adjust :
    ∃ (F : W.Map V) (τ : P.c.Trans F.c), F.Over P.g ∧ τ.IsIso ∧ τ.Monoidal ∧
      ∀ A, V.η.arr (τ.app A) = P.i A := by
  refine ⟨P.adjusted, P.sec.compare, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    P.sec.isIso_compare, P.sec.monoidal_compare, fun A => ?_⟩
  change V.η.arr (P.sec.compare.app A) = _
  (focus (rewrite [P.sec.compare_app]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (c P) A))))
  change V.η.arr (P.link A).iso = _
  rw [(P.aligned_link A).eqn, src_link]

end Adjustment

theorem strictifier : Strictifier where
  adjust h := Adjustment.adjust ⟨_,_,_,h⟩

end Conjectures.Bsd.SeedC03.Coh.SF
end
