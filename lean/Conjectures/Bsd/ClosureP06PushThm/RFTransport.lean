import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07Phase2Sig
import Conjectures.Bsd.ClosureP06PushThm.CohProps

noncomputable section

namespace Conjectures.Bsd.ClosureP06PushThm.P06Push

open Set Filter MeasureTheory
open scoped Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet.Map.Total

/-! ## Section 4: Unified PreservesRF transport for WeakRF, cross, and IsRF -/

section RFTransport

structure PreservesRF {W V : Coh} [W.Here] [V.Here]
    (F : W.C.Map V.C) (z : ℝ) : Prop where
  nonneg : 0 ≤ z
  bundle {A} : W.Bundle A → V.Bundle (F.ob A)
  neutral {A} : W.Neutral A → V.Neutral (F.ob A)
  r (A) : V.r (F.ob A) = W.r A * z
  d (A) : V.d (F.ob A) = W.d A * z
  degKer {A} (f : W.C.Arr) (s : f.src = A) (a : W.Bundle A) :
    V.deg (F.ob A) (V.η.arr (F.arr f)).ker = W.deg A (W.η.arr f).ker * z
  red (p : Nat.Primes) (d : ℝ) (A : W.C.Ob) :
    F.ob ((W.place (some p)).red d A) = (V.place (some p)).red d (F.ob A)
  redArr (p : Nat.Primes) (d : ℝ) (f : W.C.Arr) :
    F.arr ((W.place (some p)).redArr d f) = (V.place (some p)).redArr d (F.arr f)
  sharp {p : Nat.Primes} {A B : W.C.Ob} {f : W.C.Arr} {lo hi : ℝ} :
    (W.place (some p)).Sharp A B f lo hi →
      (V.place (some p)).Sharp (F.ob A) (F.ob B) (F.arr f) lo hi

def HasSection {C : Sheet} (f : C.Arr) (X Y : C.Ob) : Prop :=
  ∃ i : C.Arr, i.On Y X ∧ f.comp i = Y.id

lemma sectionEpi {C : Sheet} {f : C.Arr} {X Y : C.Ob}
    (hf : f.On X Y) (s : HasSection f X Y) : f.Epi := by
  obtain ⟨i, _, e⟩ := s
  exact Arr.epi_of_right_inv (g := i) (e.trans (congrArg Ob.id hf.tgt.symm))

lemma sectionComp {C : Sheet} {f g : C.Arr} {X Y Z : C.Ob}
    (sf : HasSection f X Y) (sg : HasSection g Y Z) : HasSection (g.comp f) X Z := by
  obtain ⟨i, hi, ei⟩ := sf
  obtain ⟨j, hj, ej⟩ := sg
  refine ⟨i.comp j, hi.comp hj, ?_⟩
  rw [Arr.comp_assoc, ← Arr.comp_assoc f, ei, Arr.id_comp hj.tgt, ej]

lemma sectionMap {C D : Sheet} (F : C.Map D) [F.Total] {f : C.Arr} {X Y : C.Ob}
    (hf : f.On X Y) (s : HasSection f X Y) : HasSection (F.arr f) (F.ob X) (F.ob Y) := by
  obtain ⟨i, hi, ei⟩ := s
  refine ⟨F.arr i, ⟨by rw [F.src_arr, hi.src], by rw [F.tgt_arr, hi.tgt]⟩, ?_⟩
  rw [← map_arr_comp F f i (hi.tgt.trans hf.src.symm), ei, map_arr_id F]

lemma inverseExists {C : Sheet} {a : C.Arr} (ha : a.Iso) :
    ∃ i : C.Arr, i.On a.tgt a.src ∧ i.comp a = a.src.id ∧ a.comp i = a.tgt.id := by
  have ex (x : C.El) := ha.2.surj (a.tgt.id_mem x)
  choose g hg he using ex
  let b : C.El →+ C.El := {
    toFun := g
    map_zero' := by
      apply ha.1.inj (hg _) (Cut.zero_mem _)
      rw [he, map_zero, map_zero]
    map_add' := fun x y => by
      apply ha.1.inj (hg _) (Cut.add_mem _ (hg _) (hg _))
      rw [he, map_add, map_add, he, he]
  }
  have left (x : C.El) : g (a x) = a.src.id x := by
    apply ha.1.inj (hg _) (a.src.id_mem x)
    rw [he, Ob.id_apply (a.apply_mem x), Arr.apply_id (f := a) rfl]
  have good : b ∈ C.arrows a.tgt a.src := by
    refine C.graph_rule a.tgt a.src b ?_ hg ?_
    · intro x
      change g (a.tgt.id x) = g x
      apply ha.1.inj (hg _) (hg _)
      rw [he, he, Ob.id_apply (a.tgt.id_mem x)]
    · have eq : (C.fiber a.tgt).map
          (C.inl a.tgt a.src + (C.inr a.tgt a.src).comp b) = (a.pair a.src.id).im.sg := by
        ext t
        change (∃ x ∈ a.tgt.full, a.tgt.zip a.src x (g x) = t) ↔ t ∈ (a.pair a.src.id).im
        rw [Arr.mem_im]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨g x, hg x, ?_⟩
          rw [Arr.pair_apply (f := a) (g := a.src.id) rfl, he, Ob.id_apply hx,
            Ob.id_apply (hg x), Ob.tgt_id]
        · rintro ⟨x, hx, rfl⟩
          refine ⟨a x, a.apply_mem x, ?_⟩
          rw [Arr.pair_apply (f := a) (g := a.src.id) rfl, Ob.tgt_id, left]
      rw [eq]
      exact (a.pair a.src.id).im.adm
  let i : C.Arr := ⟨a.tgt, a.src, b, good⟩
  exact ⟨i, ⟨rfl, rfl⟩, Arr.ext rfl rfl left, Arr.ext rfl rfl he⟩

lemma isoSection {C : Sheet} {f : C.Arr} {X Y : C.Ob}
    (hf : f.On X Y) (iso : f.Iso) : HasSection f X Y := by
  obtain ⟨i, hi, _, ri⟩ := inverseExists iso
  exact ⟨i, ⟨hi.src.trans hf.tgt, hi.tgt.trans hf.src⟩, ri.trans (congrArg Ob.id hf.tgt)⟩

lemma mapIsoAny {C D : Sheet} (F : C.Map D) [F.Total] {a : C.Arr} (ha : a.Iso) :
    (F.arr a).Iso := by
  obtain ⟨i, hi, li, ri⟩ := inverseExists ha
  refine ⟨?_, ?_⟩
  · apply Arr.mono_of_left_inv (g := F.arr i)
    rw [← map_arr_comp F i a hi.src.symm, li, map_arr_id F, F.src_arr]
  · apply Arr.epi_of_right_inv (g := F.arr i)
    rw [← map_arr_comp F a i hi.tgt, ri, map_arr_id F, F.tgt_arr]

lemma leftIso {C : Sheet} [C.Tensor] (X : C.Ob) {a : C.Arr} (ha : a.Iso) :
    (X.id * a).Iso := by
  obtain ⟨i, hi, li, ri⟩ := inverseExists ha
  have xx : X.id.comp X.id = X.id := Arr.comp_id rfl
  refine ⟨?_, ?_⟩
  · apply Arr.mono_of_left_inv (g := X.id * i)
    rw [← Tensor.comp_mul_comp (f := X.id) (g := X.id) rfl hi.src.symm, xx, li,
      Tensor.src_mul, Ob.src_id, Tensor.id_mul]
  · apply Arr.epi_of_right_inv (g := X.id * i)
    rw [← Tensor.comp_mul_comp (f := X.id) (g := X.id) rfl hi.tgt, xx, ri,
      Tensor.tgt_mul, Ob.tgt_id, Tensor.id_mul]

lemma factorSection {C : Sheet} {f g : C.Arr} {X Y Z : C.Ob}
    (hf : f.On X Y) (hg : g.On X Z) (s : HasSection f X Y) (k : f.ker ≤ g.ker) :
    ∃ m : C.Arr, m.On Y Z ∧ m.comp f = g := by
  obtain ⟨i, hi, e⟩ := s
  refine ⟨g.comp i, hg.comp hi, Arr.ext (hf.src.trans hg.src.symm) rfl fun x => ?_⟩
  have hi' : i (f x) ∈ f.src.full := by rw [hf.src]; exact hi.apply_mem _
  have hk : i (f x) - f.src.id x ∈ f.ker := by
    refine Arr.mem_ker.mpr ⟨f.src.full.sub_mem hi' (f.src.id_mem x), ?_⟩
    rw [map_sub, ← Arr.comp_apply f i, e, Arr.id_apply_apply hf.tgt,
      Arr.apply_id (f := f) rfl, sub_self]
  have he := (Arr.mem_ker.mp (k hk)).2
  rw [map_sub, Arr.apply_id (f := g) (hg.src.trans hf.src.symm)] at he
  exact sub_eq_zero.mp he

lemma mapOn {C D : Sheet} (F : C.Map D) {a : C.Arr} {X Y : C.Ob} (ha : a.On X Y) :
    (F.arr a).On (F.ob X) (F.ob Y) :=
  ⟨(F.src_arr a).trans (congrArg F.ob ha.src), (F.tgt_arr a).trans (congrArg F.ob ha.tgt)⟩

lemma mapSum {C D : Sheet} (F : C.Map D) [F.Total] {ι : Type}
    (X Y : C.Ob) (f : ι → C.Arr) (hf : ∀ i, (f i).On X Y) (s : Finset ι) (x : D.El) :
    F.arr (X.sum Y s f) x = ∑ i ∈ s, F.arr (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : X.sum Y ∅ f = X.zero Y := by
      refine Arr.ext rfl rfl fun y => ?_
      rw [Ob.sum_apply (fun i _ => hf i), Finset.sum_empty]
      rfl
    rw [e, map_arr_zero F, Finset.sum_empty]
    rfl
  | @insert i s hi ih =>
    have hp : (f i).Par (X.sum Y s f) := ⟨(hf i).src, (hf i).tgt⟩
    have e : X.sum Y (insert i s) f = f i + X.sum Y s f := by
      refine Arr.ext (hf i).src.symm (hf i).tgt.symm fun y => ?_
      rw [Ob.sum_apply (fun j _ => hf j), Arr.add_apply hp,
        Ob.sum_apply (fun j _ => hf j), Finset.sum_insert hi]
    have hp' : (F.arr (f i)).Par (F.arr (X.sum Y s f)) :=
      (mapOn F (hf i)).par ⟨F.src_arr _, F.tgt_arr _⟩
    rw [e, map_arr_add F hp, Arr.add_apply hp', ih, Finset.sum_insert hi]

def mappedStack {C D : Sheet} (F : C.Map D) [F.Total] {ι : Type} [Finite ι]
    (s : C.Stack ι) : D.Stack ι where
  part i := F.ob (s.part i)
  total := F.ob s.total
  inc i := F.arr (s.inc i)
  pr i := F.arr (s.pr i)
  inc_on i := mapOn F (s.inc_on i)
  pr_on i := mapOn F (s.pr_on i)
  pr_inc i := by
    rw [← map_arr_comp F (s.pr i) (s.inc i) ((s.inc_on i).tgt.trans (s.pr_on i).src.symm),
      s.pr_inc, map_arr_id F]
  pr_inc_ne {i j} hij := by
    rw [← map_arr_comp F (s.pr i) (s.inc j) ((s.inc_on j).tgt.trans (s.pr_on i).src.symm),
      s.pr_inc_ne hij, map_arr_zero F]
  sum_inc_pr := by
    letI := Fintype.ofFinite ι
    refine Arr.ext rfl rfl fun x => ?_
    have hcomp : ∀ i, (F.arr (s.inc i)).comp (F.arr (s.pr i)) = F.arr ((s.inc i).comp (s.pr i)) :=
      fun i => (map_arr_comp F (s.inc i) (s.pr i) ((s.pr_on i).tgt.trans (s.inc_on i).src.symm)).symm
    rw [Ob.sumAll_apply (fun i => (mapOn F (s.inc_on i)).comp (mapOn F (s.pr_on i)))]
    simp only [hcomp]
    rw [← mapSum F s.total s.total (fun i => (s.inc i).comp (s.pr i))
      (fun i => (s.inc_on i).comp (s.pr_on i)) Finset.univ x]
    change F.arr (s.total.sumAll s.total (fun i => (s.inc i).comp (s.pr i))) x = (F.ob s.total).id x
    rw [s.sum_inc_pr, map_arr_id F]

lemma prLift {C : Sheet} {ι : Type} [Finite ι] (s : C.Stack ι) {X : C.Ob}
    (a : ι → C.Arr) (ha : ∀ i, (a i).On X (s.part i)) (i : ι) :
    (s.pr i).comp (s.lift X a) = a i := by
  classical
  letI := Fintype.ofFinite ι
  refine Arr.ext (ha i).src.symm ((s.pr_on i).tgt.trans (ha i).tgt.symm) fun x => ?_
  rw [Arr.comp_apply, Stack.lift, Ob.sumAll_apply (X := X) (Y := s.total)
    (f := fun j => (s.inc j).comp (a j)) (fun j => (s.inc_on j).comp (ha j)),
    map_sum, Finset.sum_eq_single i]
  · rw [Arr.comp_apply, ← Arr.comp_apply (s.pr i) (s.inc i), s.pr_inc,
      Arr.id_apply_apply (ha i).tgt]
  · intro j _ hji
    rw [Arr.comp_apply, ← Arr.comp_apply (s.pr i) (s.inc j), s.pr_inc_ne hji.symm]
    rfl
  · simp

lemma prExt {C : Sheet} {ι : Type} [Finite ι] (s : C.Stack ι) {X : C.Ob} {a b : C.Arr}
    (ha : a.On X s.total) (hb : b.On X s.total)
    (e : ∀ i, (s.pr i).comp a = (s.pr i).comp b) : a = b := by
  letI := Fintype.ofFinite ι
  refine Arr.ext (ha.src.trans hb.src.symm) (ha.tgt.trans hb.tgt.symm) fun x => ?_
  have hsum : ∀ y ∈ s.total.full, ∑ i : ι, s.inc i (s.pr i y) = y := fun y hy => by
    have h1 := congrArg (fun f : C.Arr => f.run y) s.sum_inc_pr
    rw [Ob.sumAll_apply (fun i => (s.inc_on i).comp (s.pr_on i))] at h1
    change ∑ i : ι, s.inc i (s.pr i y) = s.total.id y at h1
    rwa [Ob.id_apply hy] at h1
  calc a x = ∑ i : ι, s.inc i (s.pr i (a x)) := (hsum (a x) (ha.tgt ▸ a.apply_mem x)).symm
    _ = ∑ i : ι, s.inc i (s.pr i (b x)) :=
      Finset.sum_congr rfl fun i _ => congrArg (s.inc i).run (congrArg (fun f : C.Arr => f.run x) (e i))
    _ = b x := hsum (b x) (hb.tgt ▸ b.apply_mem x)

lemma compareStacks {C : Sheet} {ι : Type} [Finite ι]
    (s t : C.Stack ι) (hp : ∀ i, s.part i = t.part i) :
    ∃ k : C.Arr, k.On s.total t.total ∧ k.Iso ∧ ∀ i, (t.pr i).comp k = s.pr i := by
  let k := t.lift s.total s.pr
  let l := s.lift t.total t.pr
  have hk (i) : (t.pr i).comp k = s.pr i :=
    prLift t s.pr (fun j => ⟨(s.pr_on j).src, (s.pr_on j).tgt.trans (hp j)⟩) i
  have hl (i) : (s.pr i).comp l = t.pr i :=
    prLift s t.pr (fun j => ⟨(t.pr_on j).src, (t.pr_on j).tgt.trans (hp j).symm⟩) i
  refine ⟨k, ⟨rfl, rfl⟩, ⟨?_, ?_⟩, hk⟩
  · apply Arr.mono_of_left_inv (g := l)
    change l.comp k = s.total.id
    refine prExt s ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fun i => ?_
    rw [← Arr.comp_assoc, hl, hk, Arr.comp_id (s.pr_on i).src]
  · apply Arr.epi_of_right_inv (g := l)
    change k.comp l = t.total.id
    refine prExt t ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fun i => ?_
    rw [← Arr.comp_assoc, hk, hl, Arr.comp_id (t.pr_on i).src]

lemma mapLift {C D : Sheet} (F : C.Map D) [F.Total] {ι : Type} [Finite ι]
    (s : C.Stack ι) (t : D.Stack ι) (hp : ∀ i, F.ob (s.part i) = t.part i)
    {X : C.Ob} {f : ι → C.Arr} (hf : ∀ i, (f i).On X (s.part i)) :
    ∃ k : D.Arr, k.On (F.ob s.total) t.total ∧ k.Iso ∧
      t.lift (F.ob X) (fun i => F.arr (f i)) = k.comp (F.arr (s.lift X f)) := by
  obtain ⟨k, hk, ik, pk⟩ := compareStacks (mappedStack F s) t hp
  change k.On (F.ob s.total) t.total at hk
  change ∀ i, (t.pr i).comp k = F.arr (s.pr i) at pk
  refine ⟨k, hk, ik, prExt t ⟨rfl, rfl⟩ (hk.comp ⟨F.src_arr _, F.tgt_arr _⟩) fun i => ?_⟩
  have hf' (j) : (F.arr (f j)).On (F.ob X) (t.part j) :=
    ⟨(mapOn F (hf j)).src, (mapOn F (hf j)).tgt.trans (hp j)⟩
  rw [prLift t _ hf', ← Arr.comp_assoc, pk,
    ← map_arr_comp F (s.pr i) (s.lift X f) (s.pr_on i).src.symm, prLift s f hf]

def binaryStack {C : Sheet} (X Y : C.Ob) : C.Stack Bool where
  part b := cond b Y X
  total := X.plus Y
  inc b := cond b (X.inr Y) (X.inl Y)
  pr b := cond b (X.snd Y) (X.fst Y)
  inc_on b := by cases b <;> exact ⟨rfl, rfl⟩
  pr_on b := by cases b <;> exact ⟨rfl, rfl⟩
  pr_inc b := by cases b <;> simp
  pr_inc_ne {b c} h := by cases b <;> cases c <;> simp_all
  sum_inc_pr := by
    refine Arr.ext rfl rfl fun x => ?_
    rw [Ob.sumAll_apply (fun b => by cases b <;> exact ⟨rfl, rfl⟩), Fintype.sum_bool, add_comm]
    exact C.pair_fst_snd X Y x

lemma mapCopair {C D : Sheet} (F : C.Map D) [F.Total] {f g : C.Arr}
    (ht : f.tgt = g.tgt) (hi : (f.copair g).Iso) :
    ((F.arr f).copair (F.arr g)).Iso := by
  obtain ⟨k, hk, ik, pk⟩ := compareStacks (binaryStack (F.ob f.src) (F.ob g.src))
    (mappedStack F (binaryStack f.src g.src)) (by intro i; cases i <;> rfl)
  have hfst : (F.arr (f.src.fst g.src)).comp k = (F.ob f.src).fst (F.ob g.src) := pk false
  have hsnd : (F.arr (f.src.snd g.src)).comp k = (F.ob f.src).snd (F.ob g.src) := pk true
  have par : (f.comp (f.src.fst g.src)).Par (g.comp (f.src.snd g.src)) := ⟨rfl, ht⟩
  have eq : (F.arr f).copair (F.arr g) = (F.arr (f.copair g)).comp k := by
    have mp : (F.arr (f.comp (f.src.fst g.src))).Par (F.arr (g.comp (f.src.snd g.src))) :=
      (mapOn F (show (f.comp (f.src.fst g.src)).On (f.src.plus g.src) f.tgt from ⟨rfl, rfl⟩)).par
        (mapOn F ⟨rfl, ht.symm⟩)
    unfold Arr.copair
    rw [map_arr_add F par, Arr.add_comp mp, map_arr_comp F f _ rfl, map_arr_comp F g _ rfl,
      Arr.comp_assoc, Arr.comp_assoc, hfst, hsnd, F.src_arr, F.src_arr]
  rw [eq]
  exact (mapIsoAny F hi).comp ik (hk.tgt.trans (F.src_arr (f.copair g)).symm)

lemma mapRadial {C D : Sheet} (F : C.Map D) [F.Total] {P : GoodSet}
    {X : C.Radial} (h : X.RadialLaws P) : (F.table X).RadialLaws P := by
  have mid (p q : Nat.Primes) (u v w : ℝ) : (X.rad p u v).tgt = (X.rad q v w).src :=
    (h.valid.rad p u v).tgt.trans (h.valid.rad q v w).src.symm
  refine ⟨fun e => mapOn F (h.valid e), ?_, ?_, ?_, ?_⟩
  · intro p u v hn
    change F.arr (X.rad p u v) = (F.ob (X.obj u)).zero (F.ob (X.obj v))
    rw [h.rad_zero hn, map_arr_zero F]
  · intro p hp u
    change F.arr (X.rad p u u) = (F.ob (X.obj u)).id
    rw [h.rad_self hp, map_arr_id F]
  · intro p u v w hu hv
    exact (map_arr_comp F _ _ (mid p p u v w)).symm.trans (congrArg F.arr (h.rad_comp p hu hv))
  · intro p q u v v' w he
    exact (map_arr_comp F _ _ (mid p q u v w)).symm.trans
      ((congrArg F.arr (h.rad_comm p q he)).trans (map_arr_comp F _ _ (mid q p u v' w)))

lemma mapHom {C D : Sheet} (F : C.Map D) [F.Total] {X Z : C.Radial} {m : ℝ → C.Arr}
    (hx : X.Valid) (hz : Z.Valid) (hm : X.IsHom Z m) :
    (F.table X).IsHom (F.table Z) (fun w => F.arr (m w)) := by
  refine ⟨fun i => mapOn F (hm.on i), fun e => ?_⟩
  exact (map_arr_comp F _ _ ((hx e).tgt.trans (hm.on _).src.symm)).symm.trans
    ((congrArg F.arr (hm.comm e)).trans
      (map_arr_comp F _ _ ((hm.on _).tgt.trans (hz e).src.symm)))

lemma mapRFLaws {C D : Sheet} (F : C.Map D) [F.Total] {P : GoodSet}
    {Y : C.RF} (h : Y.RFLaws P) : (F.table Y).RFLaws P := by
  refine ⟨mapRadial F h.tape_laws, fun B => mapRadial F (h.slot_laws B),
    fun B => mapHom F h.tape_laws.valid (h.slot_laws B).valid (h.eval_hom B),
    fun B A => mapHom F (h.slot_laws B).valid (h.slot_laws A).valid (h.res_hom B A),
    ?_, ?_, ?_, ?_⟩
  · intro B A hn w
    exact (congrArg F.arr (h.res_zero hn w)).trans (map_arr_zero F _ _)
  · intro B w
    exact (congrArg F.arr (h.res_self B w)).trans (map_arr_id F _)
  · intro B A D' ha hd w
    have mid := (h.valid.res B A w).tgt.trans (h.valid.res A D' w).src.symm
    exact (map_arr_comp F _ _ mid).symm.trans (congrArg F.arr (h.res_comp ha hd w))
  · intro B A ha w
    have mid := (h.valid.eval B w).tgt.trans (h.valid.res B A w).src.symm
    exact (map_arr_comp F _ _ mid).symm.trans (congrArg F.arr (h.res_eval ha w))

lemma partitionBox (B : Box) (n : ℕ) (b : ℝ) (hb : B.hi ≤ b)
    (hn : b - B.hi ≤ (n : ℝ) * 0.54) :
    ∃ ι : Type, Finite ι ∧ ∃ U : ι → Box, (∀ i, (U i).h = B.h) ∧
      Band.Partition B.lo b (fun i => (U i).band) ∧ ∃ i, U i = B := by
  induction n generalizing b with
  | zero =>
    have he : b = B.hi := by norm_num at hn; linarith
    subst b
    refine ⟨Unit, inferInstance, fun _ => B, fun _ => rfl, ⟨?_, ?_⟩, (), rfl⟩
    · intro i j hij; exact (hij (Subsingleton.elim _ _)).elim
    · change (⋃ _ : Unit, B.band.oc) = B.band.oc
      ext t; simp
  | succ n ih =>
    by_cases h : b - B.hi ≤ (n : ℝ) * 0.54
    · exact ih b hb h
    push_cast at hn
    let c := max B.hi (b - 0.54)
    have hc : c < b := max_lt (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    have cs : b - c ≤ 0.54 := by linarith [show b - 0.54 ≤ c from le_max_right _ _]
    have cn : c - B.hi ≤ (n : ℝ) * 0.54 :=
      sub_le_iff_le_add.mpr (max_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith))
    obtain ⟨ι, fi, U, ht, part, j, hj⟩ := ih c (le_max_left _ _) cn
    letI : Finite ι := fi
    let last : Box := ⟨⟨c, b, hc, cs⟩, B.h, B.h_nonneg⟩
    let V : Option ι → Box := fun i => Option.elim i last U
    have top (i : ι) : (U i).hi ≤ c := by
      have hm : (U i).hi ∈ ⋃ k, (U k).band.oc := Set.mem_iUnion.mpr ⟨i, (U i).band.hi_mem_oc⟩
      rw [part.union_oc] at hm
      exact hm.2
    refine ⟨Option ι, inferInstance, V, ?_, ⟨?_, ?_⟩, some j, hj⟩
    · rintro (_ | i)
      · rfl
      · exact ht i
    · rintro (_ | i) (_ | j) hne
      · exact (hne rfl).elim
      · exact Or.inr (top j)
      · exact Or.inl (top i)
      · exact part.disj (fun e => hne (congrArg some e))
    · ext t
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨(_ | i), hmem⟩
        · change c < t ∧ t ≤ b at hmem
          exact ⟨lt_trans (B.lo_lt_hi.trans_le (le_max_left _ _)) hmem.1, hmem.2⟩
        · have hm : t ∈ ⋃ k, (U k).band.oc := Set.mem_iUnion.mpr ⟨i, hmem⟩
          rw [part.union_oc] at hm
          exact ⟨hm.1, hm.2.trans hc.le⟩
      · intro hm
        by_cases htc : t ≤ c
        · have hu : t ∈ Set.Ioc B.lo c := ⟨hm.1, htc⟩
          rw [← part.union_oc] at hu
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
          exact ⟨some i, hi⟩
        · exact ⟨none, show c < t ∧ t ≤ b from ⟨lt_of_not_ge htc, hm.2⟩⟩

lemma extendCross {C : Sheet}
    (S : Box → ℝ → C.Ob) (T : ℝ → C.Ob)
    (E : Box → ℝ → C.Arr) (R : Box → Nat.Primes → ℝ → ℝ → C.Arr)
    (L : Nat.Primes → ℝ → ℝ → C.Arr)
    (eo : ∀ I u, (E I u).On (T u) (S I u))
    (ro : ∀ I r u v, (R I r u v).On (S I u) (S I v))
    (nat : ∀ I r u v, (R I r u v).comp (E I u) = (E I v).comp (L r u v))
    (q : Nat.Primes)
    (iso : ∀ I u v, u ≤ v → (R I q u v).Iso)
    (chain : ∀ I u v w, u ≤ v → v ≤ w → (R I q v w).comp (R I q u v) = R I q u w)
    (square : ∀ I r u v a b, v - u = b - a →
      (R I q v b).comp (R I r u v) = (R I r a b).comp (R I q u a))
    (B A : Box)
    (tail : ∀ᶠ u in atTop, HasSection (E B u) (T u) (S B u) ∧ (E B u).ker ≤ (E A u).ker) :
    ∃ m : ℝ → C.Arr, (∀ u, (m u).On (S B u) (S A u)) ∧
      (∀ u, (m u).comp (E B u) = E A u) ∧
      ∀ r u v, (m v).comp (R B r u v) = (R A r u v).comp (m u) := by
  obtain ⟨t, ht⟩ := eventually_atTop.1 tail
  have high (u : ℝ) (hu : t ≤ u) := factorSection (eo B u) (eo A u) (ht u hu).1 (ht u hu).2
  choose k ko ke using high
  have natural (r : Nat.Primes) (u v : ℝ) (hu : t ≤ u) (hv : t ≤ v) :
      (k v hv).comp (R B r u v) = (R A r u v).comp (k u hu) := by
    refine (sectionEpi (eo B u) (ht u hu).1).cancel ?_ ?_ ?_
    · exact (eo B u).tgt.trans (ro B r u v).src.symm
    · exact (eo B u).tgt.trans (ko u hu).src.symm
    rw [Arr.comp_assoc, nat, ← Arr.comp_assoc, ke, Arr.comp_assoc (R A r u v), ke, nat]
  have descend (u : ℝ) : ∃ m : C.Arr, m.On (S B u) (S A u) ∧
      ∀ v (hv : t ≤ v), u ≤ v → (R A q u v).comp m = (k v hv).comp (R B q u v) := by
    let a := max t u
    have ta : t ≤ a := le_max_left _ _
    have ua : u ≤ a := le_max_right _ _
    obtain ⟨i, hi, ei⟩ := isoSection (ro A q u a) (iso A u a ua)
    let m := i.comp ((k a ta).comp (R B q u a))
    have base : (R A q u a).comp m = (k a ta).comp (R B q u a) := by
      unfold m
      rw [← Arr.comp_assoc, ei, Arr.id_comp ((ko a ta).comp (ro B q u a)).tgt]
    refine ⟨m, hi.comp ((ko a ta).comp (ro B q u a)), ?_⟩
    intro v hv uv
    have av : a ≤ v := max_le hv uv
    rw [← chain A u a v ua av, Arr.comp_assoc, base, ← Arr.comp_assoc,
      ← natural q a v ta hv, Arr.comp_assoc, chain B u a v ua av]
  choose m mo shift using descend
  refine ⟨m, mo, ?_, ?_⟩
  · intro u
    let v := max t u
    have tv : t ≤ v := le_max_left _ _
    have uv : u ≤ v := le_max_right _ _
    refine (iso A u v uv).mono.cancel ?_ ?_ ?_
    · exact (mo u).tgt.trans (ro A q u v).src.symm
    · exact (eo A u).tgt.trans (ro A q u v).src.symm
    rw [← Arr.comp_assoc, shift u v tv uv, Arr.comp_assoc, nat, ← Arr.comp_assoc, ke, nat]
  · intro r u v
    let s := max 0 (max (t - u) (t - v))
    have hs : 0 ≤ s := le_max_left _ _
    have tu : t ≤ u + s := by linarith [show t - u ≤ s from le_trans (le_max_left _ _) (le_max_right _ _)]
    have tv : t ≤ v + s := by linarith [show t - v ≤ s from le_trans (le_max_right _ _) (le_max_right _ _)]
    have uu : u ≤ u + s := le_add_of_nonneg_right hs
    have vv : v ≤ v + s := le_add_of_nonneg_right hs
    have eq : v - u = v + s - (u + s) := by ring
    refine (iso A v (v + s) vv).mono.cancel ?_ ?_ ?_
    · exact (mo v).tgt.trans (ro A q v (v + s)).src.symm
    · exact (ro A r u v).tgt.trans (ro A q v (v + s)).src.symm
    rw [← Arr.comp_assoc, shift v (v + s) tv vv, Arr.comp_assoc, square B r u v (u + s) (v + s) eq,
      ← Arr.comp_assoc, natural r (u + s) (v + s) tu tv, Arr.comp_assoc, ← shift u (u + s) tu uu,
      ← Arr.comp_assoc, ← square A r u v (u + s) (v + s) eq, Arr.comp_assoc]

lemma reduceOn {W : Coh} (v : W.Place) (d : ℝ) {a : W.C.Arr} {U Z : W.C.Ob}
    (ha : a.On U Z) : (v.redArr d a).On (v.red d U) (v.red d Z) :=
  ⟨by rw [Coh.Place.redArr, Tensor.src_mul, Ob.src_id, ha.src]; rfl,
   by rw [Coh.Place.redArr, Tensor.tgt_mul, Ob.tgt_id, ha.tgt]; rfl⟩

lemma reduceComp {W : Coh} (v : W.Place) (d : ℝ) {a b : W.C.Arr} (e : b.tgt = a.src) :
    (v.redArr d a).comp (v.redArr d b) = v.redArr d (a.comp b) := by
  unfold Coh.Place.redArr
  rw [← Tensor.comp_mul_comp (show (v.tape d).id.tgt = (v.tape d).id.src from rfl) e,
    Arr.id_comp (f := (v.tape d).id) (show (v.tape d).id.tgt = v.tape d from rfl)]

lemma periodSection {W : Coh} [W.Here] {P : GoodSet} {Y : W.C.RF}
    (h : Y.WeakRF P) {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d) (B : Box) :
    HasSection ((W.place (some p)).redArr d (Y.eval B (B.h * logPrime p)))
      ((W.place (some p)).red d (Y.T (B.h * logPrime p)))
      ((W.place (some p)).red d (Y.S B (B.h * logPrime p))) := by
  have hb : B.hi ≤ B.lo + logPrime p := by
    have he : B.hi - B.lo < logPrime p := B.band.ell_lt_logPrime p
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((B.lo + logPrime p - B.hi) / 0.54)
  obtain ⟨ι, fi, U, thick, part, i, hi⟩ := partitionBox B n _ hb
    ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.54)).mp hn).le
  letI : Finite ι := fi
  have per : Box.Period p B.h U := ⟨⟨B.lo, part⟩, thick⟩
  let t := B.h * logPrime p
  let s := Y.slots U t
  let v := W.place (some p)
  have sj := isoSection (reduceOn v d (Y.joint_on U t)) (h.period hp per d hd)
  have sp : HasSection (v.redArr d (s.pr i)) (v.red d s.total) (v.red d (s.part i)) := by
    refine ⟨v.redArr d (s.inc i), reduceOn v d (s.inc_on i), ?_⟩
    rw [reduceComp v d ((s.inc_on i).tgt.trans (s.pr_on i).src.symm), s.pr_inc]
    exact (Tensor.id_mul (v.tape d) (s.part i)).symm
  have e : (s.pr i).comp (Y.joint U t) = Y.eval B t := by
    have valid := h.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid
    exact (prLift s (fun j => Y.eval (U j) t) (fun j => valid.eval (U j) t) i).trans
      (congrArg (fun I => Y.eval I t) hi)
  have sec := sectionComp sj sp
  rw [reduceComp v d ((Y.joint_on U t).tgt.trans (s.pr_on i).src.symm), e] at sec
  change HasSection (v.redArr d (Y.eval B t)) (v.red d (Y.T t)) (v.red d (Y.S (U i) t)) at sec
  rwa [hi] at sec

lemma lateSection {W : Coh} [W.Here] {P : GoodSet} {Y : W.C.RF}
    (h : Y.WeakRF P) {p q : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d)
    (hq : q ∈ P) (hne : p ≠ q) (B : Box) :
    ∀ᶠ w in atTop, HasSection ((W.place (some p)).redArr d (Y.eval B w))
      ((W.place (some p)).red d (Y.T w)) ((W.place (some p)).red d (Y.S B w)) := by
  let t := B.h * logPrime p
  let v := W.place (some p)
  refine (eventually_ge_atTop t).mono fun w hw => ?_
  have laws := h.toSharpRF.toPeriodRF.toBaseRF.toRFLaws
  have ro := reduceOn v d ((laws.slot_laws B).valid.rad q t w)
  have sr := isoSection ro (h.other B hp hq hne hw d hd)
  have sec := sectionComp (periodSection h hp hd B) sr
  have e1 := (laws.valid.eval B t).tgt.trans ((laws.slot_laws B).valid.rad q t w).src.symm
  have e2 := (laws.tape_laws.valid.rad q t w).tgt.trans (laws.valid.eval B w).src.symm
  have hnat : (v.redArr d ((Y.slot B).rad q t w)).comp (v.redArr d (Y.eval B t)) =
      (v.redArr d (Y.eval B w)).comp (v.redArr d (Y.tape.rad q t w)) := by
    rw [reduceComp v d e1, reduceComp v d e2, (laws.eval_hom B).rad q t w]
  rw [hnat] at sec
  obtain ⟨i, hi, ei⟩ := sec
  have lo := reduceOn v d (laws.tape_laws.valid.rad q t w)
  exact ⟨(v.redArr d (Y.tape.rad q t w)).comp i, lo.comp hi, ei⟩

lemma existsCross {W : Coh} [W.Here] {P : GoodSet} {Y : W.C.RF}
    (h : Y.WeakRF P) {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d)
    {B A : Box} (x : Box.Cross p d B A) : ∃ m, Y.IsCross p d B A m := by
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  let v := W.place (some p)
  have laws := h.toSharpRF.toPeriodRF.toBaseRF.toRFLaws
  have evalOn (I : Box) (w : ℝ) := reduceOn v d (laws.valid.eval I w)
  have radOn (I : Box) (r : Nat.Primes) (u w : ℝ) := reduceOn v d ((laws.slot_laws I).valid.rad r u w)
  have evalNat (I : Box) (r : Nat.Primes) (u w : ℝ) :
      (v.redArr d ((Y.slot I).rad r u w)).comp (v.redArr d (Y.eval I u)) =
      (v.redArr d (Y.eval I w)).comp (v.redArr d (Y.tape.rad r u w)) := by
    have e1 := (laws.valid.eval I u).tgt.trans ((laws.slot_laws I).valid.rad r u w).src.symm
    have e2 := (laws.tape_laws.valid.rad r u w).tgt.trans (laws.valid.eval I w).src.symm
    rw [reduceComp v d e1, reduceComp v d e2, (laws.eval_hom I).rad r u w]
  have chain (I : Box) (u a b : ℝ) (ha : u ≤ a) (hb : a ≤ b) :
      (v.redArr d ((Y.slot I).rad q a b)).comp (v.redArr d ((Y.slot I).rad q u a)) =
        v.redArr d ((Y.slot I).rad q u b) := by
    have l := laws.slot_laws I
    rw [reduceComp v d ((l.valid.rad q u a).tgt.trans (l.valid.rad q a b).src.symm),
      l.rad_comp q ha hb]
  have square (I : Box) (r : Nat.Primes) (u w a b : ℝ) (e : w - u = b - a) :
      (v.redArr d ((Y.slot I).rad q w b)).comp (v.redArr d ((Y.slot I).rad r u w)) =
      (v.redArr d ((Y.slot I).rad r a b)).comp (v.redArr d ((Y.slot I).rad q u a)) := by
    have l := laws.slot_laws I
    rw [reduceComp v d ((l.valid.rad r u w).tgt.trans (l.valid.rad q w b).src.symm),
      reduceComp v d ((l.valid.rad q u a).tgt.trans (l.valid.rad r a b).src.symm),
      l.rad_comm r q e]
  have lateKer : ∀ᶠ w in atTop, (v.redArr d (Y.eval B w)).ker ≤ (v.redArr d (Y.eval A w)).ker := by
    have sub {I : Box} (le : I ≤ B) (w : ℝ) :
        (v.redArr d (Y.eval B w)).ker ≤ (v.redArr d (Y.eval I w)).ker := by
      have mid := (laws.valid.eval B w).tgt.trans (laws.valid.res B I w).src.symm
      have k := Arr.ker_le_ker_comp (v.redArr d (Y.res B I w)) (v.redArr d (Y.eval B w))
      rwa [reduceComp v d mid, laws.res_eval le w] at k
    rcases x.factor with le | ⟨I, le, al⟩
    · exact Eventually.of_forall (sub le)
    · exact (h.crossing hp hd al).mono fun w hw => (sub le w).trans hw
  obtain ⟨m, mo, me, mr⟩ := extendCross (C := W.C)
    (fun I w => v.red d (Y.S I w)) (fun w => v.red d (Y.T w))
    (fun I w => v.redArr d (Y.eval I w))
    (fun I r u w => v.redArr d ((Y.slot I).rad r u w))
    (fun r u w => v.redArr d (Y.tape.rad r u w))
    evalOn radOn evalNat q
    (fun I _ _ hu => h.other I hp hq ne.symm hu d hd) chain square B A
    ((lateSection h hp hd hq ne.symm B).and lateKer)
  exact ⟨m, mo, me, mr⟩

lemma chosenCross {W : Coh} [W.Here] {Y : W.C.RF} {p : Nat.Primes} {d : ℝ} {B A : Box}
    (ex : ∃ m, Y.IsCross p d B A m) : Y.IsCross p d B A (Y.cross p d B A) := by
  unfold Table.cross
  rw [dite_eq_left ex]
  exact ex.choose_spec

lemma transportCross {W V : Coh} [W.Here] [V.Here] {F : W.C.Map V.C} [F.Total]
    {z : ℝ} (H : PreservesRF F z) {P : GoodSet} {Y : W.C.RF} (h : Y.WeakRF P)
    {p : Nat.Primes} {d : ℝ} {B A : Box} {m : ℝ → W.C.Arr} (hm : Y.IsCross p d B A m) :
    (F.table Y).IsCross p d B A (fun w => F.arr (m w)) := by
  have laws := h.toSharpRF.toPeriodRF.toBaseRF.toRFLaws
  refine ⟨fun w => ⟨?_, ?_⟩, fun w => ?_, fun r u v => ?_⟩
  · change (F.arr (m w)).src = (V.place (some p)).red d (F.ob (Y.S B w))
    rw [F.src_arr, (hm.on w).src, H.red]
  · change (F.arr (m w)).tgt = (V.place (some p)).red d (F.ob (Y.S A w))
    rw [F.tgt_arr, (hm.on w).tgt, H.red]
  · have e := congrArg F.arr (hm.eval w)
    have eo := reduceOn (W.place (some p)) d (laws.valid.eval B w)
    rw [map_arr_comp F _ _ (eo.tgt.trans (hm.on w).src.symm), H.redArr, H.redArr] at e
    exact e
  · have e := congrArg F.arr (hm.rad r u v)
    have roB := reduceOn (W.place (some p)) d ((laws.slot_laws B).valid.rad r u v)
    have roA := reduceOn (W.place (some p)) d ((laws.slot_laws A).valid.rad r u v)
    rw [map_arr_comp F _ _ (roB.tgt.trans (hm.on v).src.symm),
      map_arr_comp F _ _ ((hm.on u).tgt.trans roA.src.symm), H.redArr, H.redArr] at e
    exact e

lemma preservesRF_weakRF {W V : Coh} [W.Here] [V.Here] {F : W.C.Map V.C} [F.Total]
    {z : ℝ} (H : PreservesRF F z) {P : GoodSet} {Y : W.C.RF} (h : Y.WeakRF P) :
    (F.table Y).WeakRF P := by
  have hrho : (F.table Y).ρ = Y.ρ * z := H.r (Y.T 1)
  have hTape : (F.table Y).tape.IsTape P := by
    refine ⟨mapRadial F h.tape.toRadialLaws, fun w => H.neutral (h.tape.neutral w), fun w => ?_,
      fun {p q} hp hq hne {u v} hu hv => mapCopair F ((h.tape.valid.rad _ _ _).tgt.trans
        (h.tape.valid.rad _ _ _).tgt.symm) (h.tape.two hp hq hne hu hv)⟩
    change V.r (F.ob (Y.tape.obj w)) = (F.table Y).tape.mult * max w 0
    rw [H.r, show (F.table Y).tape.mult = Y.tape.mult * z from H.r (Y.tape.obj 1),
      h.tape.rank w, mul_right_comm]
  have hPeriod : (F.table Y).PeriodRF P := by
    refine ⟨⟨mapRFLaws F h.toSharpRF.toPeriodRF.toBaseRF.toRFLaws, hTape,
      fun B w => H.bundle (h.bundle_S B w), fun B w => ?_, ?_⟩, ?_⟩
    · change V.r (F.ob (Y.S B w)) = (F.table Y).ρ * B.mass
      rw [H.r, hrho, h.rank_S B w, mul_right_comm]
    · intro p hp u ι fi A part
      letI : Finite ι := fi
      have hy := h.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid
      obtain ⟨k, hk, ik, eq⟩ := mapLift F (Y.slots A (u * logPrime p))
        ((F.table Y).slots A (u * logPrime p)) (fun _ => rfl)
        (X := Y.T (u * logPrime p)) (f := fun i => Y.eval (A i) (u * logPrime p))
        (fun i => hy.eval (A i) (u * logPrime p))
      change (F.table Y).joint A (u * logPrime p) = k.comp (F.arr (Y.joint A (u * logPrime p))) at eq
      have mid : (F.arr (Y.joint A (u * logPrime p))).tgt = k.src :=
        (F.tgt_arr _).trans hk.src.symm
      intro d hd
      have hi := mapIsoAny F (h.period hp part d hd)
      rw [H.redArr] at hi
      rw [eq]
      let X := (V.place (some p)).tape d
      change (X.id * k.comp (F.arr (Y.joint A (u * logPrime p)))).Iso
      have hxx : X.id.comp X.id = X.id := Arr.comp_id (f := X.id) (Ob.src_id X)
      have ec : X.id * k.comp (F.arr (Y.joint A (u * logPrime p))) =
          (X.id * k).comp (X.id * F.arr (Y.joint A (u * logPrime p))) := by
        rw [← Tensor.comp_mul_comp (f := X.id) (g := X.id) rfl mid, hxx]
      rw [ec]
      exact (leftIso X ik).comp hi (by
        change (X.id * F.arr (Y.joint A (u * logPrime p))).tgt = (X.id * k).src
        rw [Tensor.tgt_mul, Tensor.src_mul, mid, Ob.tgt_id, Ob.src_id])
    · intro B p q hp hq hne u v hu d hd
      have hi := mapIsoAny F (h.other B hp hq hne hu d hd)
      rwa [H.redArr] at hi
  refine ⟨⟨hPeriod, fun B p hp u v hu => H.sharp (h.sharp B hp hu)⟩, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := h.bound
    refine ⟨K, fun B w => ?_⟩
    change V.d (F.ob (Y.S B w)) ≤ (F.table Y).ρ * B.vol * (w + K * B.allowance)
    rw [H.d, hrho]
    have h1 := mul_le_mul_of_nonneg_right (hK B w) H.nonneg
    linarith
  · intro p hp d hd B A align
    obtain ⟨m, hm⟩ := existsCross h hp hd align.cross
    have t := transportCross H h hm
    refine Eventually.of_forall fun w => ?_
    have k := Arr.ker_le_ker_comp (F.arr (m w)) ((V.place (some p)).redArr d ((F.table Y).eval B w))
    rwa [t.eval w] at k

lemma preservesRF_cross {W V : Coh} [W.Here] [V.Here] {F : W.C.Map V.C} [F.Total]
    {z : ℝ} (H : PreservesRF F z) {P : GoodSet} {Y : W.C.RF} (h : Y.WeakRF P)
    {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d)
    {B A : Box} (x : Box.Cross p d B A) (w : ℝ) :
    (F.table Y).cross p d B A w = F.arr (Y.cross p d B A w) := by
  have src := chosenCross (existsCross h hp hd x)
  have dst := transportCross H h src
  have hm := chosenCross (Y := F.table Y) (p := p) (d := d) (B := B) (A := A) ⟨_, dst⟩
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  obtain ⟨u, hu, sec⟩ := ((eventually_ge_atTop w).and (lateSection h hp hd hq ne.symm B)).exists
  have laws := h.toSharpRF.toPeriodRF.toBaseRF.toRFLaws
  have eo := reduceOn (W.place (some p)) d (laws.valid.eval B u)
  have ep := sectionMap F eo sec
  have onE : (F.arr ((W.place (some p)).redArr d (Y.eval B u))).On
      (F.ob ((W.place (some p)).red d (Y.T u))) (F.ob ((W.place (some p)).red d (Y.S B u))) :=
    ⟨by rw [F.src_arr, eo.src], by rw [F.tgt_arr, eo.tgt]⟩
  have epi := sectionEpi onE ep
  rw [H.redArr] at epi
  have et : ((V.place (some p)).redArr d (F.arr (Y.eval B u))).tgt =
      (V.place (some p)).red d ((F.table Y).S B u) :=
    (congrArg Arr.tgt (H.redArr p d (Y.eval B u)).symm).trans (onE.tgt.trans (H.red p d (Y.S B u)))
  have eu : (F.table Y).cross p d B A u = F.arr (Y.cross p d B A u) :=
    epi.cancel (et.trans (hm.on u).src.symm) (et.trans (dst.on u).src.symm)
      ((hm.eval u).trans (dst.eval u).symm)
  have mono := (mapIsoAny F (h.other A hp hq ne.symm hu d hd)).1
  rw [H.redArr] at mono
  have roA := reduceOn (W.place (some p)) d ((laws.slot_laws A).valid.rad q w u)
  have rs : ((V.place (some p)).redArr d (F.arr ((Y.slot A).rad q w u))).src =
      (V.place (some p)).red d ((F.table Y).S A w) := by
    change _ = (V.place (some p)).red d (F.ob (Y.S A w))
    rw [← H.redArr, F.src_arr, roA.src, H.red]
  refine mono.cancel ((hm.on w).tgt.trans rs.symm) ((dst.on w).tgt.trans rs.symm) ?_
  exact (hm.rad q w u).symm.trans ((congrArg
    (fun a : V.C.Arr => a.comp ((V.place (some p)).redArr d (((F.table Y).slot B).rad q w u)))
      eu).trans (dst.rad q w u))

lemma preservesRF_isRF {W V : Coh} [W.Here] [V.Here] {F : W.C.Map V.C} [F.Total]
    {z : ℝ} (H : PreservesRF F z) {P : GoodSet} {Y : W.C.RF} (h : Y.IsRF P) :
    (F.table Y).IsRF P := by
  refine ⟨preservesRF_weakRF H h.toWeakRF, fun B => ?_⟩
  have hdef : ∀ w, (F.table Y).defect B w = Y.defect B w * z := fun w => by
    have hsrc : (Y.eval B w).src = Y.T w := (h.toWeakRF.toSharpRF.toPeriodRF.toBaseRF.valid.eval B w).src
    have hb : W.Bundle (Y.T w) := h.toWeakRF.toSharpRF.toPeriodRF.toBaseRF.bundle_T w
    change V.d (F.ob (Y.S B w)) + V.deg (F.ob (Y.T w)) ((V.η.arr (F.arr (Y.eval B w))).ker) =
      (W.d (Y.S B w) + W.deg (Y.T w) ((W.η.arr (Y.eval B w)).ker)) * z
    rw [H.d (Y.S B w), H.degKer (Y.eval B w) hsrc hb]
    ring
  rw [funext hdef]
  simpa only [zero_mul] using (h.full B).mul_const z

lemma strong_preservesRF {W V : Coh} [W.Here] [V.Here]
    (f : Coh.Strong W V) [f.toMap.Here] : PreservesRF f.c 1 where
  nonneg := zero_le_one
  bundle h := f.toMap.bundle h
  neutral h := strong_neutral f h
  r A := by
    rw [mul_one]
    unfold Coh.r
    rw [f.toMap.eta_ob]
    exact f.toMap.rk (W.η.ob A)
  d A := by rw [mul_one]; exact f.toMap.d A
  degKer {A} u hs hA := by
    rw [mul_one, f.toMap.eta_arr, ← map_cut_ker f.g]
    have hreg : W.Reg A (W.η.arr u).ker := by
      refine ⟨⟨hA, ?_⟩, u.ker, hs ▸ u.ker_le_full, map_cut_ker W.η u⟩
      rw [← hs, ← W.η.src_arr u]
      exact Arr.ker_le_full _
    exact map_deg f.toMap hreg
  red p d A := map_red f.toMap p d A
  redArr p d u := map_redArr f.toMap p d u
  sharp h := map_sharp f.toMap h

def rightMap {W : Coh} (A : W.C.Ob) : W.C.Map W.C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := X * A
  arr f := f * A.id
  src_arr f := by rw [Tensor.src_mul, Ob.src_id]
  tgt_arr f := by rw [Tensor.tgt_mul, Ob.tgt_id]
  arr_id' X _ := (Tensor.id_mul X A).symm
  arr_add' f g hp _ _ := Tensor.add_mul hp A.id
  arr_comp' g f h _ _ _ := comp_right h A

instance rightMap_total {W : Coh} (A : W.C.Ob) : (rightMap A).Total := ⟨fun _ => trivial⟩

lemma right_preservesRF {W : Coh} [W.Here] {A : W.C.Ob} (ha : W.Neutral A) :
    PreservesRF (rightMap A) (W.r A) where
  nonneg := (W.η.ob A).rk_nonneg
  bundle h := h.mul ha.bundle
  neutral h := neutral_mul h ha
  r X := rank_mul X A
  d X := d_right_neutral ha X
  degKer {X} u hs hX := by
    change W.deg (X * A) (W.η.arr (u * A.id)).ker = W.deg X (W.η.arr u).ker * W.r A
    rw [eta_right u A, ker_right (W.η.arr u) (Biexact.flat _)]
    have hreg : W.Reg X (W.η.arr u).ker := by
      refine ⟨⟨hX, ?_⟩, u.ker, hs ▸ u.ker_le_full, map_cut_ker W.η u⟩
      rw [← hs, ← W.η.src_arr u]
      exact Arr.ker_le_full _
    exact right_deg hreg ha
  red p d X := mul_assoc _ _ _
  redArr p d u := mul_assoc _ _ _
  sharp {p X Y u lo hi} h := by
    refine ⟨⟨h.source.mul ha.bundle, h.target.mul ha.bundle, on_right h.on A, ?_⟩,
      h.nonneg, h.le, ?_, ?_⟩
    · change (W.η.arr (u * A.id)).Iso
      rw [eta_right u A]
      exact iso_right h.generic (Biexact.flat _)
    · change (u * A.id).im ≤ (W.place (some p)).power lo (Y * A)
      rw [im_right, Coh.Place.power, Coh.Place.incoming, Tensor.id_mul, ← mul_assoc, im_right]
      exact cut_mul_mono_left h.lower
    · change (W.place (some p)).power hi (Y * A) ≤ (u * A.id).im
      rw [im_right, Coh.Place.power, Coh.Place.incoming, Tensor.id_mul, ← mul_assoc, im_right]
      exact cut_mul_mono_left h.upper

end RFTransport

end Conjectures.Bsd.ClosureP06PushThm.P06Push
