import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureLowerWaveEV1
import Conjectures.Bsd.ClosureP03TowerExistence
import Conjectures.Bsd.ClosureTowerUnified
import Conjectures.Cuts.Refutea6fec08df7e001086334a16f.UpTheory

/-!
Generic rank-ultrapower linear structure (no Tensor needed),
rank-preserving functor lift satisfying DiagLift, and
SeedC06.Tower.Laws transport from ClosureP03TowerExistence.
-/

noncomputable section

namespace Conjectures.Cuts.DiagSecondRefute

open Filter
open scoped Topology Classical
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.LowerWaveEV1

/-! ## 1. Rank-ultrapower fraction descent, linear lift, and DiagLift -/

section UPHelpers

variable [UPTheory]

private abbrev udata (U : Ultrafilter ℕ) (C : Sheet) [C.Length] :
    UP.Data U (fun _ => C) (UPP.upSheet U (fun _ => C)) :=
  (UPP.model U (fun _ => C)).data

private abbrev uob (U : Ultrafilter ℕ) (C : Sheet) [C.Length] (X : ℕ → C.Ob) :
    (UPP.upSheet U (fun _ => C)).Ob :=
  (udata U C).ob X

private abbrev ucut (U : Ultrafilter ℕ) (C : Sheet) [C.Length] (A : ℕ → C.Cut) :
    (UPP.upSheet U (fun _ => C)).Cut :=
  (udata U C).cut A

private abbrev uarr (U : Ultrafilter ℕ) (C : Sheet) [C.Length] (f : ℕ → C.Arr) :
    (UPP.upSheet U (fun _ => C)).Arr :=
  (udata U C).arr f

private lemma fits_of_le {U : Ultrafilter ℕ} {C : Sheet} [C.Length]
    {X Y : ℕ → C.Ob} (hx : UP.Fits U X)
    (h : ∀ᶠ i in (U : Filter ℕ), (Y i).rk ≤ (X i).rk) : UP.Fits U Y := by
  obtain ⟨b, hb⟩ := hx
  exact ⟨b, (h.and hb).mono fun _ ⟨h1, h2⟩ => h1.trans h2⟩

private lemma fits_congr {U : Ultrafilter ℕ} {C : Sheet} [C.Length]
    {X Y : ℕ → C.Ob} (hx : UP.Fits U X)
    (h : ∀ᶠ i in (U : Filter ℕ), X i = Y i) : UP.Fits U Y :=
  fits_of_le hx (h.mono fun _ he => le_of_eq (congrArg Ob.rk he.symm))

private lemma arr_ext {D : Sheet} {f g : D.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; dsimp at hs ht; subst hs ht
  congr 1; exact AddMonoidHom.ext h

private lemma fitsCut_bot {U : Ultrafilter ℕ} {C : Sheet} [C.Length] :
    UP.FitsCut U (C := fun _ => C) (fun _ => ⊥) :=
  .mono (.full (X := fun _ => (0 : C.Ob)) ⟨0, .of_forall fun _ => by
    change len (0 : C.Ob).full ≤ 0
    have : (0 : C.Ob).full = ⊥ := Cut.sg_injective <| by
      ext x
      exact ⟨fun h => by change x ∈ C.fiber C.zero at h; rw [C.fiber_zero] at h; exact h,
        by rintro rfl; exact (0 : C.Ob).full.sg.zero_mem⟩
    rw [this, Cut.len_bot]⟩) (.of_forall fun _ => bot_le)

private lemma fitsArr_map {U : Ultrafilter ℕ} {C : Sheet} [C.Length]
    {f : ℕ → C.Arr} {A : ℕ → C.Cut} (hf : UP.FitsArr U f) :
    UP.FitsCut U (fun i => (f i).map (A i)) :=
  .mono (.full hf.tgt) (.of_forall fun _ => (f _).map_le_full _)

private lemma fitsArr_comap {U : Ultrafilter ℕ} {C : Sheet} [C.Length]
    {f : ℕ → C.Arr} {A : ℕ → C.Cut} (hf : UP.FitsArr U f) :
    UP.FitsCut U (fun i => (f i).comap (A i)) :=
  .mono (.full hf.src) (.of_forall fun _ => (f _).comap_le_full _)

private lemma uob_rk {U : Ultrafilter ℕ} {C : Sheet} [C.Length]
    {X : ℕ → C.Ob} (hx : UP.Fits U X) :
    Tendsto (fun i => (X i).rk) U (𝓝 (uob U C X).rk) := by
  change Tendsto (fun i => len (X i).full) U (𝓝 (len (uob U C X).full))
  rw [← (udata U C).cut_full hx]
  exact (udata U C).cut_len (.full hx)

private lemma ucut_im {U : Ultrafilter ℕ} {C : Sheet} [C.Length]
    {f : ℕ → C.Arr} (hf : UP.FitsArr U f) :
    ucut U C (fun i => (f i).im) = (uarr U C f).im := by
  change (udata U C).cut (fun i => (f i).map (f i).src.full) =
    (uarr U C f).map (uarr U C f).src.full
  rw [(udata U C).cut_map hf (.full hf.src), (udata U C).cut_full hf.src, (udata U C).src_arr]

private lemma ucut_ker {U : Ultrafilter ℕ} {C : Sheet} [C.Length]
    {f : ℕ → C.Arr} (hf : UP.FitsArr U f) :
    ucut U C (fun i => (f i).ker) = (uarr U C f).ker := by
  change (udata U C).cut (fun i => (f i).comap ⊥) = (uarr U C f).comap ⊥
  rw [(udata U C).cut_comap hf fitsCut_bot, (udata U C).cut_bot]

private lemma uarr_len {U : Ultrafilter ℕ} {C : Sheet} [C.Length]
    {f : ℕ → C.Arr} (hf : UP.FitsArr U f) :
    Tendsto (fun i => len (f i)) U (𝓝 (len (uarr U C f))) := by
  change Tendsto (fun i => len (f i).im) U (𝓝 (len (uarr U C f).im))
  rw [← ucut_im hf]
  exact (udata U C).cut_len (fitsArr_map hf)

private lemma ucut_lift_on {U : Ultrafilter ℕ} {C : Sheet} [C.Length]
    {X : ℕ → C.Ob} (hx : UP.Fits U X)
    {a : (UPP.upSheet U (fun _ => C)).Cut} (ha : a ≤ (uob U C X).full) :
    ∃ A : ℕ → C.Cut, (∀ i, A i ≤ (X i).full) ∧ ucut U C A = a := by
  obtain ⟨A, hA, rfl⟩ := (udata U C).cut_lift a
  refine ⟨fun i => A i ⊓ (X i).full, fun _ => inf_le_right, ?_⟩
  have h1 := (udata U C).cut_inf hA (.full hx)
  rw [(udata U C).cut_full hx, inf_eq_left.mpr ha] at h1
  exact h1

private lemma uob_plus {U : Ultrafilter ℕ} {C : Sheet} [C.Length]
    {X Y : ℕ → C.Ob} (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    uob U C (fun i => HasPlus.plus (X i) (Y i)) = HasPlus.plus (uob U C X) (uob U C Y) := by
  have h := congrArg Arr.src ((udata U C).arr_fst hx hy)
  rw [(udata U C).src_arr] at h
  exact h

private lemma arr_comp_id_left {D : Sheet} {f : D.Arr} : Arr.comp f.tgt.id f = f :=
  arr_ext rfl rfl fun x => D.pr_self f.tgt (D.tgt_rule f.good x)

private lemma arr_comp_id_right {D : Sheet} {f : D.Arr} : Arr.comp f f.src.id = f :=
  arr_ext rfl rfl fun x => D.src_rule f.good x

private lemma arr_comp_assoc {D : Sheet} {h g f : D.Arr} :
    Arr.comp (Arr.comp h g) f = Arr.comp h (Arr.comp g f) :=
  arr_ext rfl rfl fun _ => rfl

private lemma arr_add_apply_par {D : Sheet} {f g : D.Arr} (hp : f.Par g) (x : D.El) :
    (f + g) x = f x + g x := by
  change f.run x + D.pr f.tgt (g.run (D.pr f.src x)) = f.run x + g.run x
  rw [hp.src, D.src_rule g.good x, hp.tgt, D.pr_self g.tgt (D.tgt_rule g.good x)]

private lemma arr_add_comp_par {D : Sheet} {f g h : D.Arr} (hp : f.Par g) :
    Arr.comp (f + g) h = Arr.comp f h + Arr.comp g h :=
  arr_ext rfl rfl fun x => by
    have h1 := arr_add_apply_par hp (h x)
    have h2 := arr_add_apply_par (f := Arr.comp f h) (g := Arr.comp g h) ⟨rfl, hp.tgt⟩ x
    exact h1.trans h2.symm

private lemma arr_mono_ker_len {D : Sheet} [D.Length] [D.Ranked] {f : D.Arr} :
    f.Mono ↔ len f.ker = 0 := by
  constructor
  · intro hm; rw [show f.ker = ⊥ from hm, Cut.len_bot]
  · intro h0
    by_contra hne
    have hlt : (⊥ : D.Cut) < f.ker := lt_of_le_of_ne bot_le (Ne.symm hne)
    exact (Ranked.strict hlt).ne (by rw [Cut.len_bot, h0])

private lemma arr_epi_im_len {D : Sheet} [D.Length] [D.Ranked] {f : D.Arr} :
    f.Epi ↔ len f.im = f.tgt.rk := by
  constructor
  · intro he; rw [show f.im = f.tgt.full from he]; rfl
  · intro h
    by_contra hne
    have hlt : f.im < f.tgt.full := lt_of_le_of_ne f.im_le_full hne
    exact (Ranked.strict hlt).ne h

private lemma arr_epi_cancel {D : Sheet} {s f g : D.Arr} (he : s.Epi)
    (hf : s.tgt = f.src) (hg : s.tgt = g.src) (ht : f.tgt = g.tgt)
    (h : Arr.comp f s = Arr.comp g s) : f = g := by
  refine arr_ext (hf.symm.trans hg) ht fun x => ?_
  have hpr : f (D.pr f.src x) = f x := D.src_rule f.good x
  have hprg : g (D.pr g.src x) = g x := D.src_rule g.good x
  have hmem : D.pr s.tgt x ∈ s.im := by
    rw [show s.im = s.tgt.full from he]
    exact D.pr_mem s.tgt x
  obtain ⟨w, _, hw⟩ := hmem
  have this := congrArg (fun a : D.Arr => a w) h
  change f (s w) = g (s w) at this
  rw [hw] at this
  have h1 : f (D.pr s.tgt x) = f x := by rw [hf]; exact hpr
  have h2 : g (D.pr s.tgt x) = g x := by rw [hg]; exact hprg
  exact h1.symm.trans (this.trans h2)

private lemma arr_iso_inv_exists {D : Sheet} {s : D.Arr} (hi : s.Iso) :
    ∃ t : D.Arr, Arr.On t s.tgt s.src ∧ Arr.comp s t = s.tgt.id ∧ Arr.comp t s = s.src.id := by
  have hbij : ∀ y ∈ s.tgt.full, ∃! x, x ∈ s.src.full ∧ s x = y := by
    intro y hy
    have hsurj : y ∈ s.im := by rw [show s.im = s.tgt.full from hi.2]; exact hy
    obtain ⟨x, hx, rfl⟩ := hsurj
    refine ⟨x, ⟨hx, rfl⟩, fun x' ⟨hx', he'⟩ => ?_⟩
    have hker : x' - x ∈ s.ker := ⟨s.src.full.sg.sub_mem hx' hx, by
      change s.run (x' - x) = 0; rw [map_sub, he', sub_self]⟩
    rw [show s.ker = ⊥ from hi.1] at hker
    exact sub_eq_zero.mp hker
  let fn : D.El → D.El := fun y =>
    if hy : D.pr s.tgt y ∈ s.tgt.full then (hbij (D.pr s.tgt y) hy).choose else 0
  have hspec : ∀ y, fn y ∈ s.src.full ∧ s (fn y) = D.pr s.tgt y := by
    intro y
    have hy : D.pr s.tgt y ∈ s.tgt.full := D.pr_mem s.tgt y
    simpa [fn, hy] using (hbij (D.pr s.tgt y) hy).choose_spec.1
  have hleft : ∀ x, fn (s x) = D.pr s.src x := by
    intro x
    have h1 := (hbij (D.pr s.tgt (s x)) (D.pr_mem s.tgt (s x))).choose_spec.2
    have hpr : D.pr s.tgt (s x) = s x := D.pr_self s.tgt (D.tgt_rule s.good x)
    have hx' : D.pr s.src x ∈ s.src.full ∧ s (D.pr s.src x) = D.pr s.tgt (s x) :=
      ⟨D.pr_mem s.src x, (D.src_rule s.good x).trans hpr.symm⟩
    have : fn (s x) = (hbij (D.pr s.tgt (s x)) (D.pr_mem s.tgt (s x))).choose := by
      dsimp only [fn]; exact dite_cond_eq_true (eq_true (D.pr_mem s.tgt (s x)))
    rw [this]
    exact (h1 (D.pr s.src x) hx').symm
  let tHom : D.El →+ D.El := {
    toFun := fn
    map_zero' := by
      have := hleft 0; rw [map_zero, map_zero] at this; exact this
    map_add' := fun y1 y2 => by
      have hsum : s (fn y1 + fn y2) = D.pr s.tgt (y1 + y2) := by
        rw [map_add, (hspec y1).2, (hspec y2).2, ← map_add]
      have := hleft (fn y1 + fn y2)
      rw [hsum, D.pr_self s.src (s.src.full.sg.add_mem (hspec y1).1 (hspec y2).1)] at this
      have hpr : fn (D.pr s.tgt (y1 + y2)) = fn (y1 + y2) := by
        simp [fn, D.pr_mem, D.pr_self]
      exact hpr.symm.trans this
  }
  have hgood : tHom ∈ D.arrows s.tgt s.src := by
    let sw : D.Arr := Arr.comp (s.tgt.inl s.src) (s.src.snd s.tgt) +
      Arr.comp (s.tgt.inr s.src) (s.src.fst s.tgt)
    have hgr : D.adm (AddSubgroup.map ((D.inl s.tgt s.src).comp s.run + D.inr s.tgt s.src) s.src.full.sg) := by
      have h1 : D.adm s.graph.sg := s.graph.adm
      have hsw := D.adm_map sw.good h1
      have heq_sw : s.graph.sg.map sw.run =
          AddSubgroup.map ((D.inl s.tgt s.src).comp s.run + D.inr s.tgt s.src) s.src.full.sg := by
        ext z; constructor
        · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨x, hx, ?_⟩
          have hp : (Arr.comp (s.src.inl s.tgt) s.src.id).Par (Arr.comp (s.src.inr s.tgt) s) := ⟨rfl, rfl⟩
          have hpair : (Arr.pair s.src.id s) x = D.inl s.src s.tgt x + D.inr s.src s.tgt (s x) := by
            change (Arr.comp (s.src.inl s.tgt) s.src.id + Arr.comp (s.src.inr s.tgt) s) x = _
            rw [arr_add_apply_par hp]
            change D.inl s.src s.tgt (D.pr s.src x) + D.inr s.src s.tgt (s x) = _
            rw [D.pr_self s.src hx]
          symm; change sw ((Arr.pair s.src.id s) x) = _
          rw [hpair]
          have hsp : (Arr.comp (s.tgt.inl s.src) (s.src.snd s.tgt)).Par
              (Arr.comp (s.tgt.inr s.src) (s.src.fst s.tgt)) := ⟨rfl, rfl⟩
          rw [arr_add_apply_par hsp]
          change D.inl s.tgt s.src (D.snd s.src s.tgt (D.inl s.src s.tgt x + D.inr s.src s.tgt (s x))) +
            D.inr s.tgt s.src (D.fst s.src s.tgt (D.inl s.src s.tgt x + D.inr s.src s.tgt (s x))) = _
          rw [D.snd_pair, D.fst_pair, D.pr_self s.tgt (D.tgt_rule s.good x), D.pr_self s.src hx]
          rfl
        · rintro ⟨x, hx, rfl⟩
          refine ⟨(Arr.pair s.src.id s) x, ⟨x, hx, rfl⟩, ?_⟩
          have hp : (Arr.comp (s.src.inl s.tgt) s.src.id).Par (Arr.comp (s.src.inr s.tgt) s) := ⟨rfl, rfl⟩
          have hpair : (Arr.pair s.src.id s) x = D.inl s.src s.tgt x + D.inr s.src s.tgt (s x) := by
            change (Arr.comp (s.src.inl s.tgt) s.src.id + Arr.comp (s.src.inr s.tgt) s) x = _
            rw [arr_add_apply_par hp]
            change D.inl s.src s.tgt (D.pr s.src x) + D.inr s.src s.tgt (s x) = _
            rw [D.pr_self s.src hx]
          change sw ((Arr.pair s.src.id s) x) = _
          rw [hpair]
          have hsp : (Arr.comp (s.tgt.inl s.src) (s.src.snd s.tgt)).Par
              (Arr.comp (s.tgt.inr s.src) (s.src.fst s.tgt)) := ⟨rfl, rfl⟩
          rw [arr_add_apply_par hsp]
          change D.inl s.tgt s.src (D.snd s.src s.tgt (D.inl s.src s.tgt x + D.inr s.src s.tgt (s x))) +
            D.inr s.tgt s.src (D.fst s.src s.tgt (D.inl s.src s.tgt x + D.inr s.src s.tgt (s x))) = _
          rw [D.snd_pair, D.fst_pair, D.pr_self s.tgt (D.tgt_rule s.good x), D.pr_self s.src hx]; rfl
      exact heq_sw ▸ hsw
    exact D.graph_rule s.tgt s.src tHom (fun y => by simp [tHom, fn, D.pr_mem, D.pr_self])
      (fun y => (hspec y).1) (by
        have heq : (AddSubgroup.map (D.inl s.tgt s.src + (D.inr s.tgt s.src).comp tHom) s.tgt.full.sg) =
            AddSubgroup.map ((D.inl s.tgt s.src).comp s.run + D.inr s.tgt s.src) s.src.full.sg := by
          ext z; constructor
          · rintro ⟨y, hy, rfl⟩
            exact ⟨fn y, (hspec y).1, by
              change D.inl s.tgt s.src (s (fn y)) + D.inr s.tgt s.src (fn y) =
                D.inl s.tgt s.src y + D.inr s.tgt s.src (fn y)
              rw [(hspec y).2, D.pr_self s.tgt hy]⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨s x, D.tgt_rule s.good x, by
              change D.inl s.tgt s.src (s x) + D.inr s.tgt s.src (fn (s x)) =
                D.inl s.tgt s.src (s x) + D.inr s.tgt s.src x
              rw [hleft x, D.pr_self s.src hx]⟩
        exact heq ▸ hgr)
  exact ⟨⟨s.tgt, s.src, tHom, hgood⟩, ⟨rfl, rfl⟩,
    arr_ext rfl rfl (fun y => (hspec y).2),
    arr_ext rfl rfl (fun x => hleft x)⟩

private def denom (U : Ultrafilter ℕ) {C : Sheet} [C.Length] (f : ℕ → C.Arr) : Prop :=
  UP.FitsArr U f ∧
  Tendsto (fun i => len (f i).ker) U (𝓝 0) ∧
  Tendsto (fun i => (f i).tgt.rk - len (f i).im) U (𝓝 0)

private lemma arr_iso_iff_denom {U : Ultrafilter ℕ} {C : Sheet} [C.Length]
    {f : ℕ → C.Arr} (hf : UP.FitsArr U f) :
    (uarr U C f).Iso ↔ denom U f := by
  have hk : Tendsto (fun i => len (f i).ker) U (𝓝 (len (uarr U C f).ker)) := by
    rw [← ucut_ker hf]; exact (udata U C).cut_len (fitsArr_comap hf)
  have hc : Tendsto (fun i => (f i).tgt.rk - len (f i).im) U
      (𝓝 ((uarr U C f).tgt.rk - len (uarr U C f))) := by
    rw [(udata U C).tgt_arr]; exact (uob_rk hf.tgt).sub (uarr_len hf)
  constructor
  · intro ⟨hm, he⟩
    have hm0 : len (uarr U C f).ker = 0 := arr_mono_ker_len.mp hm
    have he0 : (uarr U C f).tgt.rk - len (uarr U C f) = 0 := by
      rw [show len (uarr U C f) = len (uarr U C f).im from rfl, arr_epi_im_len.mp he, sub_self]
    exact ⟨hf, hm0 ▸ hk, he0 ▸ hc⟩
  · rintro ⟨_, hker, hcok⟩
    exact ⟨arr_mono_ker_len.mpr (tendsto_nhds_unique hk hker),
      arr_epi_im_len.mpr (sub_eq_zero.mp (tendsto_nhds_unique hc hcok)).symm⟩

private lemma exists_fraction {U : Ultrafilter ℕ} {C : Sheet} [C.Length] [C.Reg]
    (a : (UPP.upSheet U (fun _ => C)).Arr) :
    ∃ (s f : ℕ → C.Arr), denom U s ∧ UP.FitsArr U f ∧
      (uarr U C s).tgt = a.src ∧ Arr.comp a (uarr U C s) = uarr U C f := by
  obtain ⟨X, hx, ex⟩ := (udata U C).ob_lift a.src
  obtain ⟨Y, hy, ey⟩ := (udata U C).ob_lift a.tgt
  have hz : UP.Fits U (fun i => HasPlus.plus (X i) (Y i)) := by
    obtain ⟨bx, hbx⟩ := hx; obtain ⟨by', hby⟩ := hy
    refine ⟨bx + by', (hbx.and hby).mono fun i ⟨h1, h2⟩ => ?_⟩
    have hsum : (HasPlus.plus (X i) (Y i)).rk = (X i).rk + (Y i).rk := by
      have hm := (Length.charge C).map ((X i).fst (Y i)) le_rfl
      have hker : ((X i).fst (Y i)).ker = ((X i).inr (Y i)).im := by
        apply Cut.sg_injective; ext z
        constructor
        · rintro ⟨hz, hfz⟩
          have hp := (C.pair_fst_snd (X i) (Y i) z).trans (C.pr_self _ hz)
          have h0 : C.inl (X i) (Y i) (C.fst (X i) (Y i) z) = 0 := by
            have hfz0 : C.fst (X i) (Y i) z = 0 := hfz
            rw [hfz0, map_zero]
          rw [h0, zero_add] at hp
          exact ⟨C.snd (X i) (Y i) z, C.tgt_rule (C.snd_rule _ _) z, hp⟩
        · rintro ⟨b, _, rfl⟩
          exact ⟨C.tgt_rule (C.inr_rule _ _) b, by
            have := C.fst_pair (X i) (Y i) 0 b; simp at this ⊢⟩
      have him : ((X i).fst (Y i)).im = (X i).full := by
        apply Cut.sg_injective; ext u
        constructor
        · rintro ⟨z, _, rfl⟩; exact C.tgt_rule (C.fst_rule _ _) z
        · intro hu
          exact ⟨C.inl (X i) (Y i) u, C.tgt_rule (C.inl_rule _ _) u, by
            have := C.fst_pair (X i) (Y i) u 0; simp only [map_zero, add_zero] at this
            exact this.trans (C.pr_self _ hu)⟩
      have hbr : len ((X i).inr (Y i)).im = (Y i).rk := by
        have h2 := (Length.charge C).map ((X i).inr (Y i)) le_rfl
        have hk : ((X i).inr (Y i)).ker = ⊥ := by
          apply Cut.sg_injective; ext b
          constructor
          · rintro ⟨hb, hbz⟩
            have := C.snd_pair (X i) (Y i) 0 b; simp only [map_zero, zero_add] at this
            have hs : C.snd (X i) (Y i) (C.inr (X i) (Y i) b) = 0 := by
              have hbz0 : C.inr (X i) (Y i) b = 0 := hbz
              rw [hbz0, map_zero]
            rw [hs] at this; exact (C.pr_self _ hb).symm.trans this.symm
          · rintro rfl; exact ⟨(Y i).full.sg.zero_mem, map_zero _⟩
        rw [hk, inf_bot_eq, (Length.charge C).zero, add_zero] at h2; exact h2
      have h1' : ((X i).fst (Y i)).map ((X i).fst (Y i)).src.full = (X i).full := him
      have h2' : ((X i).fst (Y i)).src.full ⊓ ((X i).inr (Y i)).im = ((X i).inr (Y i)).im :=
        inf_of_le_right ((X i).inr (Y i)).im_le_full
      have hsrc_eq : ((X i).fst (Y i)).src.full = (HasPlus.plus (X i) (Y i)).full := rfl
      rw [hker, h1', h2', hsrc_eq] at hm
      change len (X i).full + len ((X i).inr (Y i)).im = len (HasPlus.plus (X i) (Y i)).full at hm
      rw [hbr] at hm
      change len (X i).full + len (Y i).full = len (HasPlus.plus (X i) (Y i)).full at hm
      change len (HasPlus.plus (X i) (Y i)).full = len (X i).full + len (Y i).full
      linarith
    linarith
  have hgle : a.graph ≤ (uob U C (fun i => HasPlus.plus (X i) (Y i))).full := by
    rw [uob_plus hx hy, show uob U C X = a.src from ex, show uob U C Y = a.tgt from ey]
    intro z ⟨w, _, hw⟩
    rw [← hw]
    exact (UPP.upSheet U (fun _ => C)).tgt_rule (Arr.pair a.src.id a).good w
  obtain ⟨A, hA, eA⟩ := ucut_lift_on hz hgle
  let b := fun i => (HasPlus.plus (X i) (Y i)).incl (A i)
  have hb : UP.FitsArr U b := by
    refine ⟨?_, ?_⟩
    · refine fits_of_le hz (.of_forall fun i => ?_)
      have h1 := (Length.charge C).map (b i) le_rfl
      have hk : (b i).ker = ⊥ := Reg.incl_mono (HasPlus.plus (X i) (Y i)) (A i ⊓ _) inf_le_right
      rw [hk, inf_bot_eq, (Length.charge C).zero, add_zero] at h1
      change (Length.charge C).eval (b i).src.full ≤ (Length.charge C).eval (HasPlus.plus (X i) (Y i)).full
      rw [← h1]
      exact len_mono ((b i).im_le_full.trans (by
        have ht : (b i).tgt = HasPlus.plus (X i) (Y i) := Reg.incl_tgt (HasPlus.plus (X i) (Y i)) (A i ⊓ _) inf_le_right
        rw [ht]))
    · exact fits_congr hz (.of_forall fun i => (Reg.incl_tgt (HasPlus.plus (X i) (Y i)) (A i ⊓ _) inf_le_right).symm)
  have hs : UP.FitsArr U (fun i => Arr.comp ((X i).fst (Y i)) (b i)) := ⟨hb.src, hx⟩
  have hf : UP.FitsArr U (fun i => Arr.comp ((X i).snd (Y i)) (b i)) := ⟨hb.src, hy⟩
  have him : (uarr U C b).im = a.graph := by
    rw [← ucut_im hb, ← eA]
    apply (udata U C).cut_congr
    exact .of_forall fun i => by
      change (Reg.incl (HasPlus.plus (X i) (Y i)) (A i ⊓ _) inf_le_right).im = A i
      rw [Reg.incl_im, inf_of_le_left (hA i)]
  have hbm : (uarr U C b).Mono := by
    rw [Arr.Mono, ← ucut_ker hb, ← (udata U C).cut_bot]
    exact (udata U C).cut_congr (.of_forall fun i =>
      Reg.incl_mono (HasPlus.plus (X i) (Y i)) (A i ⊓ _) inf_le_right)
  have hfst_b : uarr U C (fun i => Arr.comp ((X i).fst (Y i)) (b i)) =
      Arr.comp ((uob U C X).fst (uob U C Y)) (uarr U C b) := by
    have hc := (udata U C).arr_comp (f := b) (g := fun i => (X i).fst (Y i)) ⟨hz, hx⟩ hb
    change uarr U C (fun i => Arr.comp ((X i).fst (Y i)) (b i)) =
      Arr.comp (uarr U C fun i => (X i).fst (Y i)) (uarr U C b) at hc
    rw [hc]; exact congrArg (fun z => Arr.comp z (uarr U C b)) ((udata U C).arr_fst hx hy)
  have hsnd_b : uarr U C (fun i => Arr.comp ((X i).snd (Y i)) (b i)) =
      Arr.comp ((uob U C X).snd (uob U C Y)) (uarr U C b) := by
    have hc := (udata U C).arr_comp (f := b) (g := fun i => (X i).snd (Y i)) ⟨hz, hy⟩ hb
    change uarr U C (fun i => Arr.comp ((X i).snd (Y i)) (b i)) =
      Arr.comp (uarr U C fun i => (X i).snd (Y i)) (uarr U C b) at hc
    rw [hc]; exact congrArg (fun z => Arr.comp z (uarr U C b)) ((udata U C).arr_snd hx hy)
  have hiso : (Arr.comp ((uob U C X).fst (uob U C Y)) (uarr U C b)).Iso := by
    have hepi : (Arr.comp ((uob U C X).fst (uob U C Y)) (uarr U C b)).Epi := by
      rw [Arr.Epi]
      apply le_antisymm ((Arr.comp _ _).im_le_full)
      intro v hv
      have hva : v ∈ a.src.full := ex.symm ▸ hv
      have hg : (Arr.pair a.src.id a) v ∈ a.graph := ⟨v, hva, rfl⟩
      rw [← him] at hg
      obtain ⟨w, hw, hbw⟩ := hg
      refine ⟨w, hw, ?_⟩
      change (UPP.upSheet U (fun _ => C)).fst (uob U C X) (uob U C Y) ((uarr U C b) w) = v
      rw [hbw]
      have hp : (Arr.comp (a.src.inl a.tgt) a.src.id).Par (Arr.comp (a.src.inr a.tgt) a) := ⟨rfl, rfl⟩
      change (UPP.upSheet U (fun _ => C)).fst (uob U C X) (uob U C Y)
        ((Arr.comp (a.src.inl a.tgt) a.src.id + Arr.comp (a.src.inr a.tgt) a) v) = v
      rw [arr_add_apply_par hp]
      change (UPP.upSheet U (fun _ => C)).fst (uob U C X) (uob U C Y)
        ((UPP.upSheet U (fun _ => C)).inl a.src a.tgt ((UPP.upSheet U (fun _ => C)).pr a.src v) +
         (UPP.upSheet U (fun _ => C)).inr a.src a.tgt (a v)) = v
      rw [← ex, ← ey, (UPP.upSheet U (fun _ => C)).fst_pair]
      exact ((UPP.upSheet U (fun _ => C)).pr_self (uob U C X)
        ((UPP.upSheet U (fun _ => C)).pr_mem _ v)).trans
        ((UPP.upSheet U (fun _ => C)).pr_self (uob U C X) hv)
    have hmono : (Arr.comp ((uob U C X).fst (uob U C Y)) (uarr U C b)).Mono := by
      apply arr_mono_ker_len.mpr
      have h1 := (Length.charge (UPP.upSheet U (fun _ => C))).map
        (Arr.comp ((uob U C X).fst (uob U C Y)) (uarr U C b)) le_rfl
      have him_eq : len (Arr.comp ((uob U C X).fst (uob U C Y)) (uarr U C b)).im = (uob U C X).rk := by
        rw [show (Arr.comp ((uob U C X).fst (uob U C Y)) (uarr U C b)).im = (uob U C X).full from hepi]; rfl
      have hsrc_eq : len (Arr.comp ((uob U C X).fst (uob U C Y)) (uarr U C b)).src.full = (uob U C X).rk := by
        have hbm' := (Length.charge (UPP.upSheet U (fun _ => C))).map (uarr U C b) le_rfl
        have hk : (uarr U C b).ker = ⊥ := hbm
        rw [hk, inf_bot_eq, (Length.charge (UPP.upSheet U (fun _ => C))).zero, add_zero] at hbm'
        have hbm'' : len (uarr U C b).src.full = len a.graph := by
          change (Length.charge (UPP.upSheet U (fun _ => C))).eval (uarr U C b).im = _ at hbm'
          rw [him] at hbm'; exact hbm'.symm
        rw [show (Arr.comp ((uob U C X).fst (uob U C Y)) (uarr U C b)).src = (uarr U C b).src from rfl, hbm'']
        have hga := (Length.charge (UPP.upSheet U (fun _ => C))).map (Arr.pair a.src.id a) le_rfl
        have hgk : (Arr.pair a.src.id a).ker = ⊥ := by
          apply Cut.sg_injective; ext v
          constructor
          · rintro ⟨hv, hzv⟩
            have hp : (Arr.comp (a.src.inl a.tgt) a.src.id).Par (Arr.comp (a.src.inr a.tgt) a) := ⟨rfl, rfl⟩
            change (Arr.comp (a.src.inl a.tgt) a.src.id + Arr.comp (a.src.inr a.tgt) a) v = 0 at hzv
            rw [arr_add_apply_par hp] at hzv
            have hf0 := congrArg ((UPP.upSheet U (fun _ => C)).fst a.src a.tgt) hzv
            rw [map_zero] at hf0
            change (UPP.upSheet U (fun _ => C)).fst a.src a.tgt
              ((UPP.upSheet U (fun _ => C)).inl a.src a.tgt ((UPP.upSheet U (fun _ => C)).pr a.src v) +
               (UPP.upSheet U (fun _ => C)).inr a.src a.tgt (a v)) = 0 at hf0
            rw [(UPP.upSheet U (fun _ => C)).fst_pair,
              (UPP.upSheet U (fun _ => C)).pr_self a.src hv,
              (UPP.upSheet U (fun _ => C)).pr_self a.src hv] at hf0
            exact hf0
          · rintro rfl; exact ⟨a.src.full.sg.zero_mem, map_zero _⟩
        rw [hgk, inf_bot_eq, (Length.charge (UPP.upSheet U (fun _ => C))).zero, add_zero] at hga
        change len a.graph = len a.src.full at hga
        rw [hga, ← ex]; rfl
      change len (Arr.comp ((uob U C X).fst (uob U C Y)) (uarr U C b)).im +
        len ((Arr.comp ((uob U C X).fst (uob U C Y)) (uarr U C b)).src.full ⊓
          (Arr.comp ((uob U C X).fst (uob U C Y)) (uarr U C b)).ker) =
        len (Arr.comp ((uob U C X).fst (uob U C Y)) (uarr U C b)).src.full at h1
      rw [him_eq, inf_of_le_right (Arr.comp _ _).ker_le_full, hsrc_eq] at h1
      linarith
    exact ⟨hmono, hepi⟩
  have hcomp_eq : Arr.comp a (Arr.comp ((uob U C X).fst (uob U C Y)) (uarr U C b)) =
      Arr.comp ((uob U C X).snd (uob U C Y)) (uarr U C b) := by
    refine arr_ext rfl ey.symm fun w => ?_
    have hg : (uarr U C b) w ∈ a.graph := him ▸
      ⟨(UPP.upSheet U (fun _ => C)).pr (uarr U C b).src w,
       (UPP.upSheet U (fun _ => C)).pr_mem _ w,
       (UPP.upSheet U (fun _ => C)).src_rule (uarr U C b).good w⟩
    obtain ⟨v, _, hv⟩ := hg
    have hp : (Arr.comp (a.src.inl a.tgt) a.src.id).Par (Arr.comp (a.src.inr a.tgt) a) := ⟨rfl, rfl⟩
    change (Arr.comp (a.src.inl a.tgt) a.src.id + Arr.comp (a.src.inr a.tgt) a) v = (uarr U C b) w at hv
    rw [arr_add_apply_par hp] at hv
    change a ((UPP.upSheet U (fun _ => C)).fst (uob U C X) (uob U C Y) ((uarr U C b) w)) =
      (UPP.upSheet U (fun _ => C)).snd (uob U C X) (uob U C Y) ((uarr U C b) w)
    rw [← hv]
    change a ((UPP.upSheet U (fun _ => C)).fst (uob U C X) (uob U C Y)
      ((UPP.upSheet U (fun _ => C)).inl a.src a.tgt ((UPP.upSheet U (fun _ => C)).pr a.src v) +
       (UPP.upSheet U (fun _ => C)).inr a.src a.tgt (a v))) =
      (UPP.upSheet U (fun _ => C)).snd (uob U C X) (uob U C Y)
        ((UPP.upSheet U (fun _ => C)).inl a.src a.tgt ((UPP.upSheet U (fun _ => C)).pr a.src v) +
         (UPP.upSheet U (fun _ => C)).inr a.src a.tgt (a v))
    rw [show uob U C X = a.src from ex, show uob U C Y = a.tgt from ey,
      (UPP.upSheet U (fun _ => C)).fst_pair, (UPP.upSheet U (fun _ => C)).snd_pair,
      (UPP.upSheet U (fun _ => C)).pr_self a.src ((UPP.upSheet U (fun _ => C)).pr_mem _ v),
      (UPP.upSheet U (fun _ => C)).src_rule a.good v,
      (UPP.upSheet U (fun _ => C)).pr_self a.tgt ((UPP.upSheet U (fun _ => C)).tgt_rule a.good v)]
  refine ⟨fun i => Arr.comp ((X i).fst (Y i)) (b i),
    fun i => Arr.comp ((X i).snd (Y i)) (b i),
    (arr_iso_iff_denom hs).mp (hfst_b ▸ hiso), hf,
    by rw [hfst_b]; exact ex,
    by rw [hfst_b, hsnd_b]; exact hcomp_eq⟩

private lemma exists_equalizer {U : Ultrafilter ℕ} {C : Sheet} [C.Length] [C.Reg]
    {f g : ℕ → C.Arr} (hf : UP.FitsArr U f) (hg : UP.FitsArr U g)
    (h : uarr U C f = uarr U C g) :
    ∃ s : ℕ → C.Arr, denom U s ∧ ∀ᶠ i in (U : Filter ℕ),
      (s i).tgt = (f i).src ∧ Arr.comp (f i) (s i) = Arr.comp (g i) (s i) := by
  have hpar : ∀ᶠ i in (U : Filter ℕ), (f i).Par (g i) := by
    have hs : uob U C (fun i => (f i).src) = uob U C (fun i => (g i).src) := by
      have := congrArg Arr.src h; simpa [(udata U C).src_arr] using this
    have ht : uob U C (fun i => (f i).tgt) = uob U C (fun i => (g i).tgt) := by
      have := congrArg Arr.tgt h; simpa [(udata U C).tgt_arr] using this
    exact (((udata U C).ob_reflect hf.src hg.src hs).and
      ((udata U C).ob_reflect hf.tgt hg.tgt ht)).mono fun _ p => ⟨p.1, p.2⟩
  let d := fun i => f i - g i
  have hd : UP.FitsArr U d := ⟨hf.src, hf.tgt⟩
  let s := fun i => (d i).src.incl (d i).ker
  have hs : UP.FitsArr U s :=
    ⟨fits_of_le hd.src (.of_forall fun i => by
        have h1 := (Length.charge C).map (s i) le_rfl
        have hk : (s i).ker = ⊥ := Reg.incl_mono (d i).src ((d i).ker ⊓ _) inf_le_right
        rw [hk, inf_bot_eq, (Length.charge C).zero, add_zero] at h1
        change (Length.charge C).eval (s i).src.full ≤ (Length.charge C).eval (d i).src.full
        rw [← h1]; exact len_mono ((s i).im_le_full.trans (by
          have ht : (s i).tgt = (d i).src := Reg.incl_tgt (d i).src ((d i).ker ⊓ _) inf_le_right
          rw [ht]))),
     fits_congr hd.src (.of_forall fun i => (Reg.incl_tgt (d i).src ((d i).ker ⊓ _) inf_le_right).symm)⟩
  have hneg : uarr U C (fun i => -g i) = -uarr U C g := by
    have hp : (uarr U C g).Par (uarr U C (fun i => -g i)) :=
      ⟨by rw [(udata U C).src_arr, (udata U C).src_arr]; rfl,
       by rw [(udata U C).tgt_arr, (udata U C).tgt_arr]; rfl⟩
    have hsum : uarr U C g + uarr U C (fun i => -g i) = (uarr U C g).src.zero (uarr U C g).tgt := by
      have hadd := (udata U C).arr_add hg (g := fun i => -g i) ⟨hg.src, hg.tgt⟩
      change uarr U C (fun i => g i + (-g i)) = uarr U C g + uarr U C (fun i => -g i) at hadd
      rw [← hadd]
      have hz : ∀ i, g i + (-g i) = (g i).src.zero (g i).tgt := fun i =>
        arr_ext rfl rfl fun x => by
          rw [arr_add_apply_par (f := g i) (g := -g i) ⟨rfl, rfl⟩]
          change (g i) x + -((g i) x) = 0; exact add_neg_cancel _
      have hz' : uarr U C (fun i => (g i).src.zero (g i).tgt) = (uarr U C g).src.zero (uarr U C g).tgt := by
        have ha : (uarr U C (fun i => (g i).src.zero (g i).tgt)) +
            (uarr U C (fun i => (g i).src.zero (g i).tgt)) =
            uarr U C (fun i => (g i).src.zero (g i).tgt) := by
          have hadd2 := (udata U C).arr_add (f := fun i => (g i).src.zero (g i).tgt)
            (g := fun i => (g i).src.zero (g i).tgt) ⟨hg.src, hg.tgt⟩ ⟨hg.src, hg.tgt⟩
          change uarr U C (fun i => (g i).src.zero (g i).tgt + (g i).src.zero (g i).tgt) = _ at hadd2
          rw [← hadd2]
          exact (udata U C).arr_congr (.of_forall fun i => arr_ext rfl rfl fun x => by
            rw [arr_add_apply_par ⟨rfl, rfl⟩]; change (0 : C.El) + 0 = 0; simp)
        refine arr_ext (by rw [(udata U C).src_arr, (udata U C).src_arr]; rfl)
          (by rw [(udata U C).tgt_arr, (udata U C).tgt_arr]; rfl) fun x => ?_
        have he := congrArg (fun a : (UPP.upSheet U (fun _ => C)).Arr => a x) ha
        rw [arr_add_apply_par ⟨rfl, rfl⟩] at he
        exact add_left_cancel (he.trans (add_zero _).symm)
      rw [← hz']
      exact (udata U C).arr_congr (.of_forall hz)
    refine arr_ext hp.src.symm hp.tgt.symm fun x => ?_
    have he := congrArg (fun a : (UPP.upSheet U (fun _ => C)).Arr => a x) hsum
    rw [arr_add_apply_par hp] at he
    exact add_left_cancel (he.trans (add_neg_cancel _).symm)
  have hdker : (uarr U C d).ker = (uarr U C d).src.full := by
    have : uarr U C d = uarr U C f - uarr U C g := by
      have hadd := (udata U C).arr_add hf (g := fun i => -g i) ⟨hg.src, hg.tgt⟩
      change uarr U C (fun i => f i + -g i) = uarr U C f + uarr U C (fun i => -g i) at hadd
      exact hadd.trans (by rw [hneg]; rfl)
    rw [this, h]
    apply Cut.sg_injective; ext x
    constructor
    · exact fun hx => hx.1
    · intro hx; exact ⟨hx, by
        have hap := arr_add_apply_par (f := uarr U C g) (g := -uarr U C g) ⟨rfl, rfl⟩ x
        exact hap.trans (add_neg_cancel _)⟩
  have hmono : (uarr U C s).Mono := by
    rw [Arr.Mono, ← ucut_ker hs, ← (udata U C).cut_bot]
    exact (udata U C).cut_congr (.of_forall fun i =>
      Reg.incl_mono (d i).src ((d i).ker ⊓ _) inf_le_right)
  have hepi : (uarr U C s).Epi := by
    rw [Arr.Epi, ← ucut_im hs, (udata U C).tgt_arr]
    have ht : uob U C (fun i => (s i).tgt) = (uarr U C d).src := by
      rw [show (uarr U C d).src = uob U C (fun i => (d i).src) from (udata U C).src_arr _]
      exact (udata U C).ob_congr (.of_forall fun i => Reg.incl_tgt (d i).src ((d i).ker ⊓ _) inf_le_right)
    change ucut U C (fun i => (s i).im) = (uob U C fun i => (s i).tgt).full
    rw [ht, ← hdker, ← ucut_ker hd]
    exact (udata U C).cut_congr (.of_forall fun i => by
      change (Reg.incl (d i).src ((d i).ker ⊓ _) inf_le_right).im = (d i).ker
      rw [Reg.incl_im, inf_of_le_left (d i).ker_le_full])
  refine ⟨s, (arr_iso_iff_denom hs).mp ⟨hmono, hepi⟩, hpar.mono fun i hi => ?_⟩
  refine ⟨Reg.incl_tgt (d i).src ((d i).ker ⊓ _) inf_le_right, ?_⟩
  refine arr_ext rfl hi.tgt fun x => by
    have hmem : (s i) x ∈ (d i).ker := by
      have : (s i) x ∈ (s i).im := ⟨C.pr (s i).src x, C.pr_mem _ x, C.src_rule (s i).good x⟩
      change (s i) x ∈ (Reg.incl (d i).src ((d i).ker ⊓ _) inf_le_right).im at this
      rw [Reg.incl_im, inf_of_le_left (d i).ker_le_full] at this
      exact this
    have h0 : (f i) ((s i) x) + -((g i) ((s i) x)) = 0 := by
      have h1 := hmem.2
      change (f i + -g i) ((s i) x) = 0 at h1
      rwa [arr_add_apply_par (f := f i) (g := -g i) ⟨hi.src, hi.tgt⟩] at h1
    exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])

private lemma arr_iso_comp {D : Sheet} {f g : D.Arr} (hf : f.Iso) (hg : g.Iso)
    (hm : g.tgt = f.src) : (Arr.comp f g).Iso := by
  constructor
  · rw [Arr.Mono]
    apply Cut.sg_injective; ext x
    constructor
    · rintro ⟨hx, hzx⟩
      have h1 : g x ∈ f.ker := ⟨hm ▸ D.tgt_rule g.good x, hzx⟩
      rw [show f.ker = ⊥ from hf.1] at h1
      have h2 : x ∈ g.ker := ⟨hx, h1⟩
      rw [show g.ker = ⊥ from hg.1] at h2
      exact h2
    · rintro rfl; exact ⟨(Arr.comp f g).src.full.sg.zero_mem, map_zero _⟩
  · rw [Arr.Epi]
    apply Cut.sg_injective; ext z
    constructor
    · rintro ⟨x, _, rfl⟩; exact D.tgt_rule f.good _
    · intro hz
      obtain ⟨y, hy, rfl⟩ := (show z ∈ f.im by rw [show f.im = f.tgt.full from hf.2]; exact hz)
      obtain ⟨x, hx, rfl⟩ := (show y ∈ g.im by rw [show g.im = g.tgt.full from hg.2]; exact hm.symm ▸ hy)
      exact ⟨x, hx, rfl⟩

private structure ExtData (E F : Sheet) where
  Good : E.Arr → Prop
  id (x : E.Ob) : Good x.id
  add {f g : E.Arr} : Good f → Good g → f.Par g → Good (f + g)
  comp {g f : E.Arr} : Good g → Good f → f.tgt = g.src → Good (Arr.comp g f)
  clear (f : E.Arr) : ∃ s, Good s ∧ s.Iso ∧ s.tgt = f.src ∧ Good (Arr.comp f s)
  ob : E.Ob → F.Ob
  arr : E.Arr → F.Arr
  src_arr {f : E.Arr} : Good f → (arr f).src = ob f.src
  tgt_arr {f : E.Arr} : Good f → (arr f).tgt = ob f.tgt
  arr_id (x : E.Ob) : arr x.id = (ob x).id
  arr_add {f g : E.Arr} : Good f → Good g → f.Par g → arr (f + g) = arr f + arr g
  arr_comp {g f : E.Arr} : Good g → Good f → f.tgt = g.src → arr (Arr.comp g f) = Arr.comp (arr g) (arr f)
  arr_iso {f : E.Arr} : Good f → f.Iso → (arr f).Iso

private lemma extData_extend {E F : Sheet} (p : ExtData E F) :
    ∃ G : E.Map F, G.Total ∧ G.ob = p.ob ∧ ∀ f, p.Good f → G.arr f = p.arr f := by
  have hex : ∀ f : E.Arr, ∃ b : F.Arr, Arr.On b (p.ob f.src) (p.ob f.tgt) ∧
      ∀ r, p.Good r → p.Good (Arr.comp f r) → r.tgt = f.src →
        Arr.comp b (p.arr r) = p.arr (Arr.comp f r) := by
    intro f
    obtain ⟨s, hs, his, ms, hfs⟩ := p.clear f
    obtain ⟨si, hsi, _, hsis⟩ := arr_iso_inv_exists (p.arr_iso hs his)
    let b := Arr.comp (p.arr (Arr.comp f s)) si
    have hb : Arr.On b (p.ob f.src) (p.ob f.tgt) :=
      ⟨by change si.src = p.ob f.src; rw [hsi.src, p.tgt_arr hs, ms],
       by change (p.arr (Arr.comp f s)).tgt = p.ob f.tgt; rw [p.tgt_arr hfs]; rfl⟩
    have he : Arr.comp b (p.arr s) = p.arr (Arr.comp f s) := by
      change Arr.comp (Arr.comp (p.arr (Arr.comp f s)) si) (p.arr s) = p.arr (Arr.comp f s)
      rw [arr_comp_assoc, hsis,
        show (p.arr s).src = (p.arr (Arr.comp f s)).src from by rw [p.src_arr hs, p.src_arr hfs]; rfl]
      exact arr_comp_id_right
    refine ⟨b, hb, fun r hr hfr mr => ?_⟩
    obtain ⟨ti, hti, htir, _⟩ := arr_iso_inv_exists his
    obtain ⟨u, hu, hiu, mu, hru⟩ := p.clear (Arr.comp ti r)
    have hmu : u.tgt = r.src := mu
    let v := Arr.comp (Arr.comp ti r) u
    have hv : p.Good v := hru
    have htv : v.tgt = s.src := hti.tgt
    have heq : Arr.comp r u = Arr.comp s v := by
      change Arr.comp r u = Arr.comp s (Arr.comp (Arr.comp ti r) u)
      rw [← arr_comp_assoc, ← arr_comp_assoc, htir,
        show s.tgt = r.tgt from ms.trans mr.symm, arr_comp_id_left]
    apply arr_epi_cancel (p.arr_iso hu hiu).2
      (by rw [p.tgt_arr hu, hmu]; change p.ob r.src = (p.arr r).src; rw [p.src_arr hr])
      (by rw [p.tgt_arr hu, hmu, show r.src = (Arr.comp f r).src from rfl, p.src_arr hfr])
      (by change b.tgt = (p.arr (Arr.comp f r)).tgt; rw [hb.tgt, p.tgt_arr hfr]; rfl)
    calc Arr.comp (Arr.comp b (p.arr r)) (p.arr u)
        = Arr.comp b (Arr.comp (p.arr r) (p.arr u)) := arr_comp_assoc
      _ = Arr.comp b (p.arr (Arr.comp r u)) := by rw [← p.arr_comp hr hu hmu]
      _ = Arr.comp b (p.arr (Arr.comp s v)) := by rw [heq]
      _ = Arr.comp b (Arr.comp (p.arr s) (p.arr v)) := by rw [p.arr_comp hs hv htv]
      _ = Arr.comp (Arr.comp b (p.arr s)) (p.arr v) := arr_comp_assoc.symm
      _ = Arr.comp (p.arr (Arr.comp f s)) (p.arr v) := by rw [he]
      _ = p.arr (Arr.comp (Arr.comp f s) v) := (p.arr_comp hfs hv htv).symm
      _ = p.arr (Arr.comp f (Arr.comp s v)) := by rw [arr_comp_assoc]
      _ = p.arr (Arr.comp f (Arr.comp r u)) := by rw [← heq]
      _ = p.arr (Arr.comp (Arr.comp f r) u) := by rw [arr_comp_assoc]
      _ = Arr.comp (p.arr (Arr.comp f r)) (p.arr u) := p.arr_comp hfr hu hmu
  let send (f : E.Arr) : F.Arr := (hex f).choose
  have send_src (f : E.Arr) : (send f).src = p.ob f.src := (hex f).choose_spec.1.src
  have send_tgt (f : E.Arr) : (send f).tgt = p.ob f.tgt := (hex f).choose_spec.1.tgt
  have send_comp_arr {f r : E.Arr} (hr : p.Good r) (hfr : p.Good (Arr.comp f r)) (mr : r.tgt = f.src) :
      Arr.comp (send f) (p.arr r) = p.arr (Arr.comp f r) :=
    (hex f).choose_spec.2 r hr hfr mr
  have send_of {f : E.Arr} (hf : p.Good f) : send f = p.arr f := by
    have e := send_comp_arr (f := f) (p.id f.src) (p.comp hf (p.id f.src) rfl) rfl
    rw [p.arr_id, ← send_src f, arr_comp_id_right] at e
    exact e.trans (congrArg p.arr arr_comp_id_right)
  have clear_two (f g : E.Arr) :
      ∃ s, p.Good s ∧ s.Iso ∧ s.tgt = f.src ∧ p.Good (Arr.comp f s) ∧ p.Good (Arr.comp g s) := by
    obtain ⟨s, hs, his, ms, hfs⟩ := p.clear f
    obtain ⟨t, ht, hit, mt, hgst⟩ := p.clear (Arr.comp g s)
    have hmt : t.tgt = s.src := mt
    exact ⟨Arr.comp s t, p.comp hs ht hmt, arr_iso_comp his hit hmt, ms,
      by rw [← arr_comp_assoc]; exact p.comp hfs ht hmt, hgst⟩
  let G : E.Map F :=
    { Dom := fun _ => True
      dom_zero := trivial
      dom_plus := fun _ _ => trivial
      dom_iso := fun _ _ => trivial
      ob := p.ob
      arr := send
      src_arr := send_src
      tgt_arr := send_tgt
      arr_id' := fun x _ => (send_of (p.id x)).trans (p.arr_id x)
      arr_add' := fun f g hp _ _ => by
        obtain ⟨s, hs, his, ms, hfs, hgs⟩ := clear_two f g
        have hfg : p.Good (Arr.comp (f + g) s) := by
          rw [arr_add_comp_par hp]; exact p.add hfs hgs ⟨rfl, hp.tgt⟩
        apply arr_epi_cancel (p.arr_iso hs his).2
          (by rw [p.tgt_arr hs, ms, send_src]; rfl)
          (by rw [p.tgt_arr hs, ms]; change p.ob f.src = (send f).src; rw [send_src])
          (by rw [send_tgt]; change p.ob (f + g).tgt = (send f).tgt; rw [send_tgt]; rfl)
        rw [arr_add_comp_par ⟨by rw [send_src, send_src, hp.src], by rw [send_tgt, send_tgt, hp.tgt]⟩,
          send_comp_arr hs hfg ms, send_comp_arr hs hfs ms, send_comp_arr hs hgs (ms.trans hp.src),
          arr_add_comp_par hp, p.arr_add hfs hgs ⟨rfl, hp.tgt⟩]
      arr_comp' := fun g f h _ _ _ => by
        obtain ⟨s, hs, his, ms, hfs, hgfs⟩ := clear_two f (Arr.comp g f)
        apply arr_epi_cancel (p.arr_iso hs his).2
          (by rw [p.tgt_arr hs, ms, send_src]; rfl)
          (by rw [p.tgt_arr hs, ms]; change p.ob f.src = (send f).src; rw [send_src])
          (by rw [send_tgt]; change p.ob (Arr.comp g f).tgt = (send g).tgt; rw [send_tgt]; rfl)
        rw [arr_comp_assoc, send_comp_arr hs hgfs ms, send_comp_arr hs hfs ms]
        exact (send_comp_arr hfs (by rw [← arr_comp_assoc]; exact hgfs) h).symm }
  exact ⟨G, ⟨fun _ => trivial⟩, rfl, fun _ => send_of⟩

private lemma arr_induction {U : Ultrafilter ℕ} {C : Sheet} [C.Length] [C.Reg]
    {P : (UPP.upSheet U (fun _ => C)).Arr → Prop} (a : (UPP.upSheet U (fun _ => C)).Arr)
    (base : ∀ f, UP.FitsArr U f → P (uarr U C f))
    (step : ∀ a s : (UPP.upSheet U (fun _ => C)).Arr, s.Iso → s.tgt = a.src → P s → P (Arr.comp a s) → P a) :
    P a := by
  obtain ⟨s, f, hs, hf, m, e⟩ := exists_fraction a
  exact step _ _ ((arr_iso_iff_denom hs.1).mpr hs) m (base _ hs.1) (e.symm ▸ base _ hf)

private lemma map_iso_arr {E F : Sheet} (G : E.Map F) [G.Total] {s : E.Arr} (hi : s.Iso) :
    (G.arr s).Iso := by
  obtain ⟨t, ht, hst, hts⟩ := arr_iso_inv_exists hi
  have h1 : Arr.comp (G.arr s) (G.arr t) = (G.arr s).tgt.id := by
    rw [← G.arr_comp' s t ht.tgt (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
      hst, G.arr_id' s.tgt (Map.Total.all _), G.tgt_arr]
  have h2 : Arr.comp (G.arr t) (G.arr s) = (G.arr s).src.id := by
    rw [← G.arr_comp' t s ht.src.symm (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
      hts, G.arr_id' s.src (Map.Total.all _), G.src_arr]
  constructor
  · apply Cut.sg_injective; ext x; constructor
    · rintro ⟨hx, hfx⟩
      have := congrArg (fun a : F.Arr => a x) h2
      change (G.arr t) ((G.arr s) x) = F.pr (G.arr s).src x at this
      have h0 : (G.arr s) x = 0 := hfx
      rw [h0, map_zero, F.pr_self _ hx] at this; exact this.symm
    · rintro rfl; exact ⟨(G.arr s).src.full.sg.zero_mem, map_zero _⟩
  · apply Cut.sg_injective; ext y; constructor
    · rintro ⟨x, _, hy⟩; exact hy ▸ F.tgt_rule (G.arr s).good x
    · intro hy
      refine ⟨(G.arr t) y, G.src_arr s ▸ ht.tgt ▸ G.tgt_arr t ▸ F.tgt_rule (G.arr t).good y, ?_⟩
      have := congrArg (fun a : F.Arr => a y) h1
      change (G.arr s) ((G.arr t) y) = F.pr (G.arr s).tgt y at this
      exact this.trans (F.pr_self _ hy)

private lemma natural_extend {U : Ultrafilter ℕ} {C : Sheet} [C.Length] [C.Reg]
    (F G : (UPP.upSheet U (fun _ => C)).Map (UPP.upSheet U (fun _ => C))) [F.Total] [G.Total]
    (η : (UPP.upSheet U (fun _ => C)).Ob → (UPP.upSheet U (fun _ => C)).Arr)
    (h : ∀ x, Arr.On (η x) (F.ob x) (G.ob x))
    (base : ∀ f, UP.FitsArr U f →
      Arr.comp (G.arr (uarr U C f)) (η (uarr U C f).src) =
        Arr.comp (η (uarr U C f).tgt) (F.arr (uarr U C f)))
    (a : (UPP.upSheet U (fun _ => C)).Arr) :
    Arr.comp (G.arr a) (η a.src) = Arr.comp (η a.tgt) (F.arr a) := by
  induction a using arr_induction with
  | base f hf => exact base f hf
  | step a s i m hs has =>
    have hFi : (F.arr s).Iso := map_iso_arr F i
    have hFa : (F.arr s).tgt = (F.arr a).src := by rw [F.tgt_arr, F.src_arr, m]
    apply arr_epi_cancel hFi.2
      (by change (F.arr s).tgt = (η a.src).src; rw [F.tgt_arr, (h a.src).src, m])
      (by change (F.arr s).tgt = (F.arr a).src; exact hFa)
      (by change (G.arr a).tgt = (η a.tgt).tgt; rw [G.tgt_arr, (h a.tgt).tgt])
    calc Arr.comp (Arr.comp (G.arr a) (η a.src)) (F.arr s)
        = Arr.comp (G.arr a) (Arr.comp (η s.tgt) (F.arr s)) := by rw [arr_comp_assoc, m]
      _ = Arr.comp (G.arr a) (Arr.comp (G.arr s) (η s.src)) := by rw [← hs]
      _ = Arr.comp (Arr.comp (G.arr a) (G.arr s)) (η s.src) := arr_comp_assoc.symm
      _ = Arr.comp (G.arr (Arr.comp a s)) (η (Arr.comp a s).src) := by
          rw [← G.arr_comp' a s m (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)]; rfl
      _ = Arr.comp (η (Arr.comp a s).tgt) (F.arr (Arr.comp a s)) := has
      _ = Arr.comp (Arr.comp (η a.tgt) (F.arr a)) (F.arr s) := by
          rw [F.arr_comp' a s m (Map.Total.all _) (Map.Total.all _) (Map.Total.all _), arr_comp_assoc]; rfl

private lemma desc_map_to {U : Ultrafilter ℕ} {C D : Sheet} [C.Length] [C.Reg] [D.Length]
    {ob : (ℕ → C.Ob) → (UPP.upSheet U (fun _ => D)).Ob}
    {arr : (ℕ → C.Arr) → (UPP.upSheet U (fun _ => D)).Arr}
    (ob_c : ∀ {X Y}, UP.Fits U X → (∀ᶠ i in (U : Filter ℕ), X i = Y i) → ob X = ob Y)
    (arr_c : ∀ {f g}, UP.FitsArr U f → (∀ᶠ i in (U : Filter ℕ), f i = g i) → arr f = arr g)
    (arr_on : ∀ {f}, UP.FitsArr U f → Arr.On (arr f) (ob (fun i => (f i).src)) (ob (fun i => (f i).tgt)))
    (arr_id : ∀ {X}, UP.Fits U X → arr (fun i => (X i).id) = (ob X).id)
    (arr_add : ∀ {f g}, UP.FitsArr U f → UP.FitsArr U g →
      (∀ᶠ i in (U : Filter ℕ), (f i).Par (g i)) → arr (fun i => f i + g i) = arr f + arr g)
    (arr_comp : ∀ {g f}, UP.FitsArr U g → UP.FitsArr U f →
      (∀ᶠ i in (U : Filter ℕ), (f i).tgt = (g i).src) → arr (fun i => Arr.comp (g i) (f i)) = Arr.comp (arr g) (arr f))
    (arr_iso : ∀ {f}, denom U f → (arr f).Iso) :
    ∃ G : (UPP.upSheet U (fun _ => C)).Map (UPP.upSheet U (fun _ => D)), G.Total ∧
      (∀ X, UP.Fits U X → G.ob (uob U C X) = ob X) ∧
      (∀ f, UP.FitsArr U f → G.arr (uarr U C f) = arr f) := by
  have hwell : ∀ {f g}, UP.FitsArr U f → UP.FitsArr U g → uarr U C f = uarr U C g → arr f = arr g := by
    intro f g hf hg he
    obtain ⟨s, hs, h⟩ := exists_equalizer hf hg he
    have hi := arr_iso hs
    have hsf := h.mono fun _ p => p.1
    have hpar : ∀ᶠ i in (U : Filter ℕ), (f i).Par (g i) := by
      have hs0 : uob U C (fun i => (f i).src) = uob U C (fun i => (g i).src) := by
        have := congrArg Arr.src he; simpa [(udata U C).src_arr] using this
      have ht0 : uob U C (fun i => (f i).tgt) = uob U C (fun i => (g i).tgt) := by
        have := congrArg Arr.tgt he; simpa [(udata U C).tgt_arr] using this
      exact (((udata U C).ob_reflect hf.src hg.src hs0).and
        ((udata U C).ob_reflect hf.tgt hg.tgt ht0)).mono fun _ p => ⟨p.1, p.2⟩
    have hsg := (hsf.and hpar).mono fun _ ⟨p1, p2⟩ => p1.trans p2.src
    have hfs := arr_comp hf hs.1 hsf
    have hgs := arr_comp hg hs.1 hsg
    have heq := arr_c (f := fun i => Arr.comp (f i) (s i)) ⟨hs.1.src, hf.tgt⟩ (h.mono fun _ p => p.2)
    have hs1 : (arr s).tgt = (arr f).src := by rw [(arr_on hs.1).tgt, (arr_on hf).src]; exact ob_c hs.1.tgt hsf
    have hs2 : (arr s).tgt = (arr g).src := by rw [(arr_on hs.1).tgt, (arr_on hg).src]; exact ob_c hs.1.tgt hsg
    have ht1 : (arr f).tgt = (arr g).tgt := by
      rw [(arr_on hf).tgt, (arr_on hg).tgt]; exact ob_c hf.tgt (hpar.mono fun _ p => p.tgt)
    exact arr_epi_cancel hi.2 hs1 hs2 ht1 (hfs.symm.trans (heq.trans hgs))
  let rep : (UPP.upSheet U (fun _ => C)).Ob → (ℕ → C.Ob) := fun x => ((udata U C).ob_lift x).choose
  have fits_rep : ∀ x, UP.Fits U (rep x) := fun x => ((udata U C).ob_lift x).choose_spec.1
  have uob_rep : ∀ x, uob U C (rep x) = x := fun x => ((udata U C).ob_lift x).choose_spec.2
  have rep_uob : ∀ {X}, UP.Fits U X → ∀ᶠ i in (U : Filter ℕ), rep (uob U C X) i = X i :=
    fun hx => (udata U C).ob_reflect (fits_rep _) hx (uob_rep _)
  let q := fun x : (UPP.upSheet U (fun _ => C)).Ob => ob (rep x)
  have hq : ∀ X, UP.Fits U X → q (uob U C X) = ob X := fun X hx => ob_c (fits_rep _) (rep_uob hx)
  let Good : (UPP.upSheet U (fun _ => C)).Arr → Prop := fun a => ∃ f, UP.FitsArr U f ∧ uarr U C f = a
  have ex : ∀ a, ∃ b, ∀ f, UP.FitsArr U f → uarr U C f = a → b = arr f := by
    intro a
    by_cases h : Good a
    · obtain ⟨g, hg, rfl⟩ := h
      exact ⟨arr g, fun _ hf e => hwell hg hf e.symm⟩
    · exact ⟨(0 : (UPP.upSheet U (fun _ => D)).Ob).id, fun f hf e => (h ⟨f, hf, e⟩).elim⟩
  let r a := (ex a).choose
  have hr : ∀ f, UP.FitsArr U f → r (uarr U C f) = arr f := fun f hf => (ex _).choose_spec f hf rfl
  let R : ExtData (UPP.upSheet U (fun _ => C)) (UPP.upSheet U (fun _ => D)) := {
    Good := Good
    id := fun x => by
      obtain ⟨X, hx, rfl⟩ := (udata U C).ob_lift x
      exact ⟨fun i => (X i).id, ⟨hx, hx⟩, (udata U C).arr_id hx⟩
    add := by
      rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ _
      exact ⟨fun i => f i + g i, ⟨hf.src, hf.tgt⟩, (udata U C).arr_add hf hg⟩
    comp := by
      rintro _ _ ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩ _
      exact ⟨fun i => Arr.comp (g i) (f i), ⟨hf.src, hg.tgt⟩, (udata U C).arr_comp hg hf⟩
    clear := fun a => by
      obtain ⟨s, f, hs, hf, em, e⟩ := exists_fraction a
      exact ⟨uarr U C s, ⟨s, hs.1, rfl⟩, (arr_iso_iff_denom hs.1).mpr hs, em, ⟨f, hf, e.symm⟩⟩
    ob := q
    arr := r
    src_arr := by
      rintro _ ⟨f, hf, rfl⟩
      rw [hr _ hf, (udata U C).src_arr, hq _ hf.src, (arr_on hf).src]
    tgt_arr := by
      rintro _ ⟨f, hf, rfl⟩
      rw [hr _ hf, (udata U C).tgt_arr, hq _ hf.tgt, (arr_on hf).tgt]
    arr_id := fun x => by
      obtain ⟨X, hx, rfl⟩ := (udata U C).ob_lift x
      rw [← (udata U C).arr_id hx, hr _ ⟨hx, hx⟩, hq _ hx, arr_id hx]
    arr_add := by
      rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ hp
      have hpar : ∀ᶠ i in (U : Filter ℕ), (f i).Par (g i) := by
        have hs0 : uob U C (fun i => (f i).src) = uob U C (fun i => (g i).src) := by
          simpa [(udata U C).src_arr] using hp.src
        have ht0 : uob U C (fun i => (f i).tgt) = uob U C (fun i => (g i).tgt) := by
          simpa [(udata U C).tgt_arr] using hp.tgt
        exact (((udata U C).ob_reflect hf.src hg.src hs0).and
          ((udata U C).ob_reflect hf.tgt hg.tgt ht0)).mono fun _ p => ⟨p.1, p.2⟩
      rw [hr _ hf, hr _ hg, ← (udata U C).arr_add hf hg]
      have hrfg := hr (fun i => f i + g i) ⟨hf.src, hf.tgt⟩
      exact hrfg.trans (arr_add hf hg hpar)
    arr_comp := by
      rintro _ _ ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩ e
      rw [(udata U C).tgt_arr, (udata U C).src_arr] at e
      rw [hr _ hf, hr _ hg, ← (udata U C).arr_comp hg hf,
        hr (fun i => Arr.comp (g i) (f i)) ⟨hf.src, hg.tgt⟩,
        arr_comp hg hf ((udata U C).ob_reflect hf.tgt hg.src e)]
    arr_iso := by
      rintro _ ⟨f, hf, rfl⟩ hi
      rw [hr _ hf]
      exact arr_iso ((arr_iso_iff_denom hf).mp hi) }
  obtain ⟨G, ht, ho, ha⟩ := extData_extend R
  exact ⟨G, ht, fun X hx => (congrFun ho _).trans (hq X hx),
    fun f hf => (ha _ ⟨f, hf, rfl⟩).trans (hr f hf)⟩

/-! ## 2. Exported: DiagLift for any length-preserving Total + PP functor -/

theorem exists_diagLift (U : Ultrafilter ℕ) {C D : Sheet} [C.Length] [C.Reg] [D.Length]
    (F : C.Map D) [F.Total] [F.PP] (hlen : ∀ A : C.Cut, len (F.cut A) = len A) :
    ∃ G : (UPP.upSheet U (fun _ => C)).Map (UPP.upSheet U (fun _ => D)), DiagLift U F G := by
  have hF_rk : ∀ X : C.Ob, (F.ob X).rk = X.rk := fun X => by
    change len (F.ob X).full = len X.full
    rw [← Map.PP.full (F := F) X (Map.Total.all X)]
    exact hlen X.full
  have hF_fits : ∀ {X : ℕ → C.Ob}, UP.Fits U X → UP.Fits U (fun i => F.ob (X i)) := by
    intro X ⟨b, hb⟩
    exact ⟨b, hb.mono fun i hi => by rw [hF_rk]; exact hi⟩
  have hF_fitsArr : ∀ {f : ℕ → C.Arr}, UP.FitsArr U f → UP.FitsArr U (fun i => F.arr (f i)) :=
    fun hf => ⟨fits_congr (hF_fits hf.src) (.of_forall fun i => (F.src_arr _).symm),
      fits_congr (hF_fits hf.tgt) (.of_forall fun i => (F.tgt_arr _).symm)⟩
  have hF_im : ∀ g : C.Arr, F.cut g.im = (F.arr g).im := fun g => by
    change Map.PP.cut (F := F) (g.map g.src.full) = (F.arr g).map (F.arr g).src.full
    rw [Map.PP.map (F := F) g g.src.full (Map.Total.all _) (Map.Total.all _) le_rfl,
      Map.PP.full (F := F) g.src (Map.Total.all _), F.src_arr]
  have hF_ker : ∀ g : C.Arr, F.cut g.ker = (F.arr g).ker := fun g => by
    change Map.PP.cut (F := F) (g.comap ⊥) = (F.arr g).comap ⊥
    rw [Map.PP.comap (F := F) g ⊥ (Map.Total.all _) (Map.Total.all _) bot_le,
      Map.PP.bot (F := F)]
  have hF_denom : ∀ {f : ℕ → C.Arr}, denom U f → denom U (fun i => F.arr (f i)) := by
    intro f ⟨hf, hker, hcok⟩
    refine ⟨hF_fitsArr hf, ?_, ?_⟩
    · exact hker.congr fun i => by rw [← hF_ker, hlen]
    · exact hcok.congr fun i => by rw [F.tgt_arr, hF_rk, ← hF_im, hlen]
  obtain ⟨G, _, hGob, hGarr⟩ := desc_map_to (U := U) (C := C) (D := D)
    (ob := fun X => uob U D (fun i => F.ob (X i)))
    (arr := fun f => uarr U D (fun i => F.arr (f i)))
    (fun _ he => (udata U D).ob_congr (he.mono fun i hi => congrArg F.ob hi))
    (fun _ he => (udata U D).arr_congr (he.mono fun i hi => congrArg F.arr hi))
    (fun {f} _ => ⟨by rw [(udata U D).src_arr]; exact (udata U D).ob_congr (.of_forall fun i => F.src_arr _),
      by rw [(udata U D).tgt_arr]; exact (udata U D).ob_congr (.of_forall fun i => F.tgt_arr _)⟩)
    (fun {X} hX => by
      rw [← (udata U D).arr_id (hF_fits hX)]
      exact (udata U D).arr_congr (.of_forall fun i => F.arr_id' (X i) (Map.Total.all _)))
    (fun {f g} hf hg hpar => by
      rw [← (udata U D).arr_add (hF_fitsArr hf) (hF_fitsArr hg)]
      exact (udata U D).arr_congr (hpar.mono fun i hi =>
        F.arr_add' (f i) (g i) hi (Map.Total.all _) (Map.Total.all _)))
    (fun {g f} hg hf hcomp => by
      rw [← (udata U D).arr_comp (hF_fitsArr hg) (hF_fitsArr hf)]
      exact (udata U D).arr_congr (hcomp.mono fun i hi =>
        F.arr_comp' (g i) (f i) hi (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)))
    (fun {f} hd => (arr_iso_iff_denom (hF_fitsArr hd.1)).mpr (hF_denom hd))
  exact ⟨G, ⟨fun h => hF_fits h, fun h => hGob _ h, fun h => hGarr _ h⟩⟩

/-! ## 3. Exported: Generic Linear K structure on UPP.upSheet (no Tensor needed) -/

private def upIdMap (D : Sheet) : D.Map D where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := X
  arr f := f
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl

private instance instTotalUpIdMap (D : Sheet) : (upIdMap D).Total := ⟨fun _ => trivial⟩

private def upScaOb (U : Ultrafilter ℕ) (C : Sheet) [C.Length]
    {K : Type*} [Field K] (linC : C.Linear K)
    (a : K) (x : (UPP.upSheet U (fun _ => C)).Ob) : (UPP.upSheet U (fun _ => C)).Arr :=
  let X := ((udata U C).ob_lift x).choose
  uarr U C (fun i => @Ob.sca C K _ linC (X i) a)

private lemma upScaOb_eq (U : Ultrafilter ℕ) (C : Sheet) [C.Length]
    {K : Type*} [Field K] (linC : C.Linear K)
    (a : K) {X : ℕ → C.Ob} (hx : UP.Fits U X) :
    upScaOb U C linC a (uob U C X) = uarr U C (fun i => @Ob.sca C K _ linC (X i) a) := by
  unfold upScaOb
  let Y := ((udata U C).ob_lift (uob U C X)).choose
  have hY : UP.Fits U Y ∧ uob U C Y = uob U C X := ((udata U C).ob_lift (uob U C X)).choose_spec
  have heq : ∀ᶠ i in (U : Filter ℕ), Y i = X i := (udata U C).ob_reflect hY.1 hx hY.2
  change uarr U C (fun i => @Ob.sca C K _ linC (Y i) a) =
    uarr U C (fun i => @Ob.sca C K _ linC (X i) a)
  exact (udata U C).arr_congr (heq.mono fun i hi => by rw [hi])

private lemma upScaOb_on (U : Ultrafilter ℕ) (C : Sheet) [C.Length]
    {K : Type*} [Field K] (linC : C.Linear K)
    (a : K) (x : (UPP.upSheet U (fun _ => C)).Ob) :
    Arr.On (upScaOb U C linC a x) x x := by
  let _ : C.Linear K := linC
  obtain ⟨X, hx, rfl⟩ := (udata U C).ob_lift x
  rw [upScaOb_eq U C linC a hx]
  refine ⟨?_, ?_⟩
  · rw [(udata U C).src_arr]
    exact (udata U C).ob_congr (.of_forall fun i => ((Linear.scalar a).on (X i)).src)
  · rw [(udata U C).tgt_arr]
    exact (udata U C).ob_congr (.of_forall fun i => ((Linear.scalar a).on (X i)).tgt)

private lemma fitsArr_sca (U : Ultrafilter ℕ) (C : Sheet) [C.Length]
    {K : Type*} [Field K] (linC : C.Linear K)
    (a : K) {X : ℕ → C.Ob} (hx : UP.Fits U X) :
    UP.FitsArr U (fun i => @Ob.sca C K _ linC (X i) a) := by
  let _ : C.Linear K := linC
  obtain ⟨b, hb⟩ := hx
  exact ⟨⟨b, hb.mono fun i hi => by
      change ((Linear.scalar a).app (X i)).src.rk ≤ b
      rw [((Linear.scalar a).on (X i)).src]; exact hi⟩,
    ⟨b, hb.mono fun i hi => by
      change ((Linear.scalar a).app (X i)).tgt.rk ≤ b
      rw [((Linear.scalar a).on (X i)).tgt]; exact hi⟩⟩

def instUPLinearOf (U : Ultrafilter ℕ) (C : Sheet) [C.Length] [C.Reg]
    {K : Type*} [Field K] (linC : C.Linear K) :
    (UPP.upSheet U (fun _ => C)).Linear K where
  scalar a :=
    { app := upScaOb U C linC a
      on := upScaOb_on U C linC a
      natural := fun f => by
        let _ : C.Linear K := linC
        exact natural_extend (upIdMap (UPP.upSheet U (fun _ => C)))
          (upIdMap (UPP.upSheet U (fun _ => C)))
          (upScaOb U C linC a) (upScaOb_on U C linC a) (fun g hg => by
            change Arr.comp (uarr U C g) (upScaOb U C linC a (uarr U C g).src) =
              Arr.comp (upScaOb U C linC a (uarr U C g).tgt) (uarr U C g)
            rw [(udata U C).src_arr, (udata U C).tgt_arr,
              upScaOb_eq U C linC a hg.src, upScaOb_eq U C linC a hg.tgt,
              ← (udata U C).arr_comp hg (fitsArr_sca U C linC a hg.src),
              ← (udata U C).arr_comp (fitsArr_sca U C linC a hg.tgt) hg]
            exact (udata U C).arr_congr (.of_forall fun i => (Linear.scalar a).natural (g i))) f
      stable := fun x V hV => by
        let _ : C.Linear K := linC
        obtain ⟨X, hx, rfl⟩ := (udata U C).ob_lift x
        obtain ⟨A, hA, rfl⟩ := (udata U C).cut_lift V
        let B : ℕ → C.Cut := fun i => A i ⊓ (X i).full
        have hB : UP.FitsCut U B := UP.FitsCut.mono hA (.of_forall fun _ => inf_le_left)
        have hBeq : ucut U C B = ucut U C A := by
          change (udata U C).cut (fun i => A i ⊓ (X i).full) = ucut U C A
          rw [(udata U C).cut_inf hA (UP.FitsCut.full hx), (udata U C).cut_full hx]
          exact inf_of_le_left hV
        change (upScaOb U C linC a (uob U C X)).map (ucut U C A) ≤ ucut U C A
        rw [upScaOb_eq U C linC a hx, ← hBeq, ← (udata U C).cut_map (fitsArr_sca U C linC a hx) hB]
        have hmap_fits : UP.FitsCut U (fun i => ((X i).sca a).map (B i)) :=
          UP.FitsCut.mono hB (.of_forall fun i => (Linear.scalar a).stable (X i) (B i) inf_le_right)
        have hinf : ucut U C (fun i => ((X i).sca a).map (B i)) ⊓ ucut U C B =
            ucut U C (fun i => ((X i).sca a).map (B i)) := by
          rw [← (udata U C).cut_inf hmap_fits hB]
          exact (udata U C).cut_congr (.of_forall fun i =>
            inf_of_le_left ((Linear.scalar a).stable (X i) (B i) inf_le_right))
        change ucut U C (fun i => ((X i).sca a).map (B i)) ≤ ucut U C B
        rw [← hinf]
        exact inf_le_right }
  add x a b := by
    let _ : C.Linear K := linC
    obtain ⟨X, hx, rfl⟩ := (udata U C).ob_lift x
    change upScaOb U C linC (a + b) (uob U C X) =
      upScaOb U C linC a (uob U C X) + upScaOb U C linC b (uob U C X)
    rw [upScaOb_eq U C linC (a + b) hx, upScaOb_eq U C linC a hx, upScaOb_eq U C linC b hx,
      ← (udata U C).arr_add (fitsArr_sca U C linC a hx) (fitsArr_sca U C linC b hx)]
    exact (udata U C).arr_congr (.of_forall fun i => Linear.add (X i) a b)
  mul x a b := by
    let _ : C.Linear K := linC
    obtain ⟨X, hx, rfl⟩ := (udata U C).ob_lift x
    change upScaOb U C linC (a * b) (uob U C X) =
      Arr.comp (upScaOb U C linC a (uob U C X)) (upScaOb U C linC b (uob U C X))
    rw [upScaOb_eq U C linC (a * b) hx, upScaOb_eq U C linC a hx, upScaOb_eq U C linC b hx,
      ← (udata U C).arr_comp (fitsArr_sca U C linC a hx) (fitsArr_sca U C linC b hx)]
    exact (udata U C).arr_congr (.of_forall fun i => Linear.mul (X i) a b)
  one x := by
    let _ : C.Linear K := linC
    obtain ⟨X, hx, rfl⟩ := (udata U C).ob_lift x
    change upScaOb U C linC 1 (uob U C X) = (uob U C X).id
    rw [upScaOb_eq U C linC 1 hx, ← (udata U C).arr_id hx]
    exact (udata U C).arr_congr (.of_forall fun i => Linear.one (X i))

lemma upLinearOf_sca_eq (U : Ultrafilter ℕ) (C : Sheet) [C.Length] [C.Reg]
    {K : Type*} [Field K] (linC : C.Linear K)
    (a : K) {X : ℕ → C.Ob} (hx : UP.Fits U X) :
    @Ob.sca (UPP.upSheet U (fun _ => C)) K _ (instUPLinearOf U C linC)
      ((UPP.model U (fun _ => C)).data.ob X) a =
      (UPP.model U (fun _ => C)).data.arr (fun i => @Ob.sca C K _ linC (X i) a) :=
  upScaOb_eq U C linC a hx

end UPHelpers

/-! ## 4. Exported: Existence of SeedC06.Tower with Laws and nonempty pts -/

section TowerTransport

open Conjectures.Bsd.TowerUnified

private lemma qmatEquiv_tr {ι : Type} (A : Conjectures.Bsd.SeedC03.QMat ι ι) :
    (QMatEquiv ι ι A).tr = A.tr := by
  rfl

private lemma hmatEquiv_quad {ι : Type} (A : Conjectures.Bsd.SeedC03.HMat ι)
    (x : Conjectures.Bsd.SeedC03.QCol ι) :
    (HMatEquiv ι A).quad (QMatEquiv ι Unit x) = A.quad x := by
  change ((QMatEquiv ι Unit x).adj * (HMatEquiv ι A).mat * QMatEquiv ι Unit x).tr =
    (x.adj * A.mat * x).tr
  rw [← qmatEquiv_adj, hmatEquiv_mat, ← qmatEquiv_mul, ← qmatEquiv_mul]
  exact qmatEquiv_tr _

private lemma hmatEquiv_le_iff {ι : Type} (A B : Conjectures.Bsd.SeedC03.HMat ι) :
    HMatEquiv ι A ≤ HMatEquiv ι B ↔ A ≤ B := by
  constructor
  · intro h x
    have hx := h (QMatEquiv ι Unit x)
    rwa [hmatEquiv_quad, hmatEquiv_quad] at hx
  · intro h x
    have hx := h ((QMatEquiv ι Unit).symm x)
    have h1 := hmatEquiv_quad A ((QMatEquiv ι Unit).symm x)
    have h2 := hmatEquiv_quad B ((QMatEquiv ι Unit).symm x)
    rw [Equiv.apply_symm_apply] at h1 h2
    rwa [h1, h2]

private lemma hmatEquiv_zero {ι : Type} :
    HMatEquiv ι (0 : Conjectures.Bsd.SeedC03.HMat ι) = 0 := rfl

private lemma hmatEquiv_sub {ι : Type} (A B : Conjectures.Bsd.SeedC03.HMat ι) :
    HMatEquiv ι (A - B) = HMatEquiv ι A - HMatEquiv ι B := rfl

private lemma towerInv_curve_a (T0 : Conjectures.Bsd.SeedEcTower.Tower) (i : ℕ) :
    ((towerInv T0).curve i).a = (T0.curve i).a := by
  have h := towerTo_curve (towerInv T0) i
  rw [towerTo_towerInv] at h
  exact (congrArg Conjectures.Bsd.SeedEC.Curve.a h).symm

private lemma towerInv_curve_b (T0 : Conjectures.Bsd.SeedEcTower.Tower) (i : ℕ) :
    ((towerInv T0).curve i).b = (T0.curve i).b := by
  have h := towerTo_curve (towerInv T0) i
  rw [towerTo_towerInv] at h
  exact (congrArg Conjectures.Bsd.SeedEC.Curve.b h).symm

private lemma towerInv_basicLaws (T0 : Conjectures.Bsd.SeedEcTower.Tower) [h0 : T0.BasicLaws] :
    (towerInv T0).BasicLaws where
  pts_ext := h0.pts_ext
  H_zero := h0.H_zero
  mul_mem := fun hs ht => h0.mul_mem hs ht
  allowed := fun hs hne => (hmat_allowed_iff _).mp (h0.allowed hs hne)
  pull_mem := fun hP hs => by
    have h := h0.pull_mem ((qmat_allowed_iff _).mpr hP) hs
    rwa [← hmatEquiv_pull] at h
  pull_pts := fun hP hp => h0.pull_pts ((qmat_allowed_iff _).mpr hP) hp
  pull_pull := fun hQ hP s => h0.pull_pull ((qmat_allowed_iff _).mpr hQ) ((qmat_allowed_iff _).mpr hP) s
  pull_diagId := fun {W I s} hOn hs => by
    have h := h0.pull_diagId ((hmat_on_iff W I).mpr hOn) hs
    change T0.pull (QMatEquiv ℕ ℕ (.diagId I)) s = s
    rw [qmatEquiv_diagId]
    exact h
  sx_mem := fun i => by
    change T0.sx i ∈ T0.H (HMatEquiv ℕ ((2 : ℕ) • Conjectures.Bsd.SeedC03.HMat.diagId {i}))
    rw [hmatEquiv_smul_nat, hmatEquiv_diagId]
    exact h0.sx_mem i
  sy_mem := fun i => by
    change T0.sy i ∈ T0.H (HMatEquiv ℕ ((3 : ℕ) • Conjectures.Bsd.SeedC03.HMat.diagId {i}))
    rw [hmatEquiv_smul_nat, hmatEquiv_diagId]
    exact h0.sy_mem i
  sz_mem := fun i => by
    change T0.sz i ∈ T0.H (HMatEquiv ℕ (Conjectures.Bsd.SeedC03.HMat.diagId {i}))
    rw [hmatEquiv_diagId]
    exact h0.sz_mem i
  sx_bpf := h0.sx_bpf
  sy_bpf := h0.sy_bpf
  s_equation := fun i => by
    rw [towerInv_curve_a, towerInv_curve_b]
    exact h0.s_equation i
  pull_coords := fun {P i j} hP hrow => by
    have hrow' : Conjectures.Bsd.SeedEcTower.QMat.unitRow i * QMatEquiv ℕ ℕ P =
        Conjectures.Bsd.SeedEcTower.QMat.unitRow j := by
      rw [← qmatEquiv_unitRow i, ← qmatEquiv_unitRow j, ← qmatEquiv_mul, hrow]
    exact h0.pull_coords ((qmat_allowed_iff P).mpr hP) hrow'
  tensorMul_range := fun hW hV hdisj =>
    h0.tensorMul_range ((hmat_width_iff _ _).mpr hW) ((hmat_width_iff _ _).mpr hV) hdisj
  tensorMul_injective := fun hW hV hdisj =>
    h0.tensorMul_injective ((hmat_width_iff _ _).mpr hW) ((hmat_width_iff _ _).mpr hV) hdisj

private lemma towerInv_laws (T0 : Conjectures.Bsd.SeedEcTower.Tower) [h0 : T0.Laws] :
    (towerInv T0).Laws := by
  let _ : (towerInv T0).BasicLaws := towerInv_basicLaws T0
  refine
    { nonneg := fun hs hne => (hmatEquiv_le_iff 0 _).mp (h0.nonneg hs hne)
      pull_congr := fun hP hQ hs hmul =>
        h0.pull_congr ((qmat_allowed_iff _).mpr hP) ((qmat_allowed_iff _).mpr hQ) hs
          (by rw [hmatEquiv_mat, ← qmatEquiv_mul, ← qmatEquiv_mul, hmul])
      exists_pencil := fun hStep => by
        obtain ⟨s, t, hp⟩ := h0.exists_pencil ((hmat_step_iff _).mp hStep)
        exact ⟨s, t, ⟨hp.left, hp.right, hp.bpf⟩⟩
      pencil_kernel := fun hp ha hb heq =>
        h0.pencil_kernel ⟨hp.left, hp.right, hp.bpf⟩ ha hb heq
      pencil_lift := fun hp hStep ha ⟨r, hr, hle⟩ =>
        h0.pencil_lift ⟨hp.left, hp.right, hp.bpf⟩ ((hmat_step_iff _).mp hStep) ha
          ⟨r, hr, by rw [← hmatEquiv_smul_real]; exact (hmatEquiv_le_iff _ _).mpr hle⟩ }

theorem exists_seedC06_tower :
    ∃ (T : Conjectures.Bsd.SeedC06.Tower), T.Laws ∧ T.pts.Nonempty := by
  have : Conjectures.Bsd.SeedEcTower.Tower.Existence :=
    Conjectures.Bsd.ClosureP03TowerExistence
  obtain ⟨T0, _, hLaws0, _, _⟩ :=
    Conjectures.Bsd.SeedEcTower.Tower.exists_tower Conjectures.Bsd.SeedEC.Curve.aux
  let _ : T0.Laws := hLaws0
  let T : Conjectures.Bsd.SeedC06.Tower := towerInv T0
  have hLaws : T.Laws := towerInv_laws T0
  have hpts : T.pts.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h01 : (0 : T.A) = 1 :=
      hLaws.pts_ext (fun p hp => by rw [hemp] at hp; exact hp.elim)
    exact zero_ne_one h01
  exact ⟨T, hLaws, hpts⟩

end TowerTransport

end Conjectures.Cuts.DiagSecondRefute
