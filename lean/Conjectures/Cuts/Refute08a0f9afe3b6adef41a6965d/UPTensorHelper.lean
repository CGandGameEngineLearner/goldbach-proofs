import Mathlib
import Conjectures.Bsd.ClosureLowerWaveCV1

/-!
Free ultrafilters, rank ultraproduct `upSheet` transferred along
`equivShrink.{1} ι` from `SeedC03.Sheet.UPTheory`, abelian structure,
one-sided fraction descent, and constructive symmetric tensor `instUPTensor`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
Cat/UP/{Defs,Basic,Algebra,Localization,PreFun,Desc,Natural,Tensor}.lean,
C08/Split/Defs.lean.
-/

noncomputable section

namespace Conjectures.Cuts.WordGridUPT

open Filter
open scoped Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ## 1. Free (countably incomplete) ultrafilters -/

class FreeUl {ι : Type*} (U : Ultrafilter ι) : Prop where
  exists_nat : ∃ n : ι → ℕ, Tendsto n U atTop

/-! ## 2. Transport `UP.Model` along `equivShrink.{1} ι` (`Cat/UP/Defs.lean`) -/

namespace UPP

section Equiv

variable {ι κ : Type*} {C : ι → Sheet} [∀ i, (C i).Length] {V : Ultrafilter κ}

private lemma fits_equiv (e : κ ≃ ι) {X : ∀ i, (C i).Ob} :
    UP.Fits (V.map e) X ↔ UP.Fits V (fun j => X (e j)) := Iff.rfl

private lemma fitsCut_preimage (e : κ ≃ ι)
    {B : ∀ j, (C (e j)).Cut} (h : UP.FitsCut V B) :
    ∃ A : ∀ i, (C i).Cut, UP.FitsCut (V.map e) A ∧ (fun j => A (e j)) = B := by
  induction h with
  | @full Y h =>
    obtain ⟨X, hX⟩ := (Equiv.piCongrLeft (fun i => (C i).Ob) e).symm.surjective Y
    subst Y
    exact ⟨_, .full ((fits_equiv e).mpr h), rfl⟩
  | sup _ _ ix iy =>
    obtain ⟨_, hx, rfl⟩ := ix
    obtain ⟨_, hy, rfl⟩ := iy
    exact ⟨_, .sup hx hy, rfl⟩
  | @mono A _ _ hab ib =>
    obtain ⟨_, hb, rfl⟩ := ib
    obtain ⟨a, ha⟩ := (Equiv.piCongrLeft (fun i => (C i).Cut) e).symm.surjective A
    subst A
    exact ⟨a, .mono hb hab, rfl⟩

private lemma fitsArr_equiv (e : κ ≃ ι)
    {f : ∀ i, (C i).Arr} (h : UP.FitsArr (V.map e) f) :
    UP.FitsArr V (fun j => f (e j)) := ⟨h.src, h.tgt⟩

private lemma fitsCut_equiv (e : κ ≃ ι)
    {A : ∀ i, (C i).Cut} (h : UP.FitsCut (V.map e) A) :
    UP.FitsCut V (fun j => A (e j)) := by
  induction h with
  | full h => exact .full ((fits_equiv e).mp h)
  | sup _ _ ih ij => exact .sup ih ij
  | mono _ hab ib => exact .mono ib hab

private theorem exists_of_equiv (e : κ ≃ ι)
    (m : UP.Model V (fun j => C (e j))) :
    Nonempty (UP.Model (V.map e) C) := by
  let d := m.data
  refine ⟨⟨m.D, ?_⟩⟩
  exact {
    ob := fun X => d.ob (fun j => X (e j))
    cut := fun A => d.cut (fun j => A (e j))
    arr := fun f => d.arr (fun j => f (e j))
    ob_congr := fun h => d.ob_congr h
    cut_congr := fun h => d.cut_congr h
    arr_congr := fun h => d.arr_congr h
    ob_reflect := fun hx hy he => d.ob_reflect ((fits_equiv e).mp hx) ((fits_equiv e).mp hy) he
    ob_lift := fun X => by
      obtain ⟨Y, hy, rfl⟩ := d.ob_lift X
      obtain ⟨Z, he⟩ := (Equiv.piCongrLeft (fun i => (C i).Ob) e).symm.surjective Y
      subst Y
      exact ⟨Z, (fits_equiv e).mpr hy, rfl⟩
    cut_lift := fun A => by
      obtain ⟨B, hb, rfl⟩ := d.cut_lift A
      obtain ⟨A, ha, rfl⟩ := fitsCut_preimage e hb
      exact ⟨A, ha, rfl⟩
    cut_len := fun h => tendsto_map'_iff.mpr (d.cut_len (fitsCut_equiv e h))
    cut_bot := d.cut_bot
    cut_inf := fun ha hb => d.cut_inf (fitsCut_equiv e ha) (fitsCut_equiv e hb)
    cut_sup := fun ha hb => d.cut_sup (fitsCut_equiv e ha) (fitsCut_equiv e hb)
    cut_full := fun hx => d.cut_full ((fits_equiv e).mp hx)
    src_arr := fun _ => d.src_arr _
    tgt_arr := fun _ => d.tgt_arr _
    ob_zero := d.ob_zero
    arr_id := fun hx => d.arr_id ((fits_equiv e).mp hx)
    arr_fst := fun hx hy => d.arr_fst ((fits_equiv e).mp hx) ((fits_equiv e).mp hy)
    arr_snd := fun hx hy => d.arr_snd ((fits_equiv e).mp hx) ((fits_equiv e).mp hy)
    arr_comp := fun hg hf => d.arr_comp (fitsArr_equiv e hg) (fitsArr_equiv e hf)
    arr_add := fun hf hg => d.arr_add (fitsArr_equiv e hf) (fitsArr_equiv e hg)
    cut_map := fun hf ha => d.cut_map (fitsArr_equiv e hf) (fitsCut_equiv e ha)
    cut_comap := fun hf ha => d.cut_comap (fitsArr_equiv e hf) (fitsCut_equiv e ha)
  }

end Equiv

theorem exists_model {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] : Nonempty (UP.Model U C) := by
  let e := equivShrink.{1} ι
  have h : (U.map e).map e.symm = U := by
    apply Ultrafilter.coe_injective
    rw [Ultrafilter.coe_map, Ultrafilter.coe_map, map_map]
    simp
  rw [← h]
  exact exists_of_equiv e.symm (UPTheory.exists_model _ _).some

def model {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] : UP.Model U C :=
  (exists_model U C).some

def upSheet {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] : Sheet :=
  (model U C).D

instance instUPLength {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] : (upSheet U C).Length :=
  (model U C).length

instance instUPRanked {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] : (upSheet U C).Ranked :=
  (model U C).ranked

instance instUPHonestMeets {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] : (upSheet U C).HonestMeets :=
  (model U C).honestMeets

private abbrev data {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] : UP.Data U C (upSheet U C) :=
  (model U C).data

private abbrev uob {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    {C : ι → Sheet} [∀ i, (C i).Length] (X : ∀ i, (C i).Ob) : (upSheet U C).Ob :=
  (data U C).ob X

private abbrev ucut {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    {C : ι → Sheet} [∀ i, (C i).Length] (A : ∀ i, (C i).Cut) : (upSheet U C).Cut :=
  (data U C).cut A

private abbrev uarr {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    {C : ι → Sheet} [∀ i, (C i).Length] (f : ∀ i, (C i).Arr) : (upSheet U C).Arr :=
  (data U C).arr f

/-! ## 3. Basic & fraction-descent lemmas (`Cat/UP/{Basic,Algebra,Localization,Desc}`) -/

section Tensor

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {C : ι → Sheet} [∀ i, (C i).Length]

private lemma fits_of_le {X Y : ∀ i, (C i).Ob} (hx : UP.Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), (Y i).rk ≤ (X i).rk) : UP.Fits U Y := by
  obtain ⟨b, hb⟩ := hx
  exact ⟨b, (h.and hb).mono fun _ ⟨h1, h2⟩ => h1.trans h2⟩

private lemma fits_congr {X Y : ∀ i, (C i).Ob} (hx : UP.Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), X i = Y i) : UP.Fits U Y :=
  fits_of_le hx (h.mono fun _ he => le_of_eq (congrArg Ob.rk he.symm))

private lemma arr_ext {D : Sheet} {f g : D.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; dsimp at hs ht; subst hs ht
  congr 1; exact AddMonoidHom.ext h

private lemma fitsCut_bot : UP.FitsCut U (C := C) (fun _ => ⊥) :=
  .mono (.full (X := fun i => (0 : (C i).Ob)) ⟨0, .of_forall fun i => by
    change len (0 : (C i).Ob).full ≤ 0
    have : (0 : (C i).Ob).full = ⊥ := Cut.sg_injective <| by
      ext x; exact ⟨fun h => by change x ∈ (C i).fiber (C i).zero at h; rw [(C i).fiber_zero] at h; exact h,
        by rintro rfl; exact (0 : (C i).Ob).full.sg.zero_mem⟩
    rw [this, Cut.len_bot]⟩) (.of_forall fun _ => bot_le)

private lemma fitsArr_map {f : ∀ i, (C i).Arr} {A : ∀ i, (C i).Cut}
    (hf : UP.FitsArr U f) : UP.FitsCut U (fun i => (f i).map (A i)) :=
  .mono (.full hf.tgt) (.of_forall fun _ => (f _).map_le_full _)

private lemma fitsArr_comap {f : ∀ i, (C i).Arr} {A : ∀ i, (C i).Cut}
    (hf : UP.FitsArr U f) : UP.FitsCut U (fun i => (f i).comap (A i)) :=
  .mono (.full hf.src) (.of_forall fun _ => (f _).comap_le_full _)

private lemma uob_rk {X : ∀ i, (C i).Ob} (hx : UP.Fits U X) :
    Tendsto (fun i => (X i).rk) U (𝓝 (uob U X).rk) := by
  change Tendsto (fun i => len (X i).full) U (𝓝 (len (uob U X).full))
  rw [← (data U C).cut_full hx]
  exact (data U C).cut_len (.full hx)

private lemma ucut_im {f : ∀ i, (C i).Arr} (hf : UP.FitsArr U f) :
    ucut U (fun i => (f i).im) = (uarr U f).im := by
  change (data U C).cut (fun i => (f i).map (f i).src.full) = (uarr U f).map (uarr U f).src.full
  rw [(data U C).cut_map hf (.full hf.src), (data U C).cut_full hf.src, (data U C).src_arr]

private lemma ucut_ker {f : ∀ i, (C i).Arr} (hf : UP.FitsArr U f) :
    ucut U (fun i => (f i).ker) = (uarr U f).ker := by
  change (data U C).cut (fun i => (f i).comap ⊥) = (uarr U f).comap ⊥
  rw [(data U C).cut_comap hf fitsCut_bot, (data U C).cut_bot]

private lemma uarr_len {f : ∀ i, (C i).Arr} (hf : UP.FitsArr U f) :
    Tendsto (fun i => len (f i)) U (𝓝 (len (uarr U f))) := by
  change Tendsto (fun i => len (f i).im) U (𝓝 (len (uarr U f).im))
  rw [← ucut_im hf]
  exact (data U C).cut_len (fitsArr_map hf)

private lemma ucut_mono {A B : ∀ i, (C i).Cut} (hb : UP.FitsCut U B)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ B i) : ucut U A ≤ ucut U B := by
  rw [← inf_eq_left, ← (data U C).cut_inf (.mono hb h) hb]
  exact (data U C).cut_congr (h.mono fun _ => inf_eq_left.mpr)

private lemma ucut_lift_on {X : ∀ i, (C i).Ob} (hx : UP.Fits U X)
    {a : (upSheet U C).Cut} (ha : a ≤ (uob U X).full) :
    ∃ A : ∀ i, (C i).Cut, (∀ i, A i ≤ (X i).full) ∧ ucut U A = a := by
  obtain ⟨A, hA, rfl⟩ := (data U C).cut_lift a
  refine ⟨fun i => A i ⊓ (X i).full, fun _ => inf_le_right, ?_⟩
  have h1 := (data U C).cut_inf hA (.full hx)
  rw [(data U C).cut_full hx, inf_eq_left.mpr ha] at h1
  exact h1

private lemma uob_plus {X Y : ∀ i, (C i).Ob} (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    uob U (fun i => HasPlus.plus (X i) (Y i)) = HasPlus.plus (uob U X) (uob U Y) := by
  have h := congrArg Arr.src ((data U C).arr_fst hx hy)
  rw [(data U C).src_arr] at h
  exact h

private lemma arr_comp_id_left {D : Sheet} {f : D.Arr} : Arr.comp f.tgt.id f = f :=
  arr_ext rfl rfl fun x => D.pr_self f.tgt (D.tgt_rule f.good x)

private lemma arr_comp_id_right {D : Sheet} {f : D.Arr} : Arr.comp f f.src.id = f :=
  arr_ext rfl rfl fun x => D.src_rule f.good x

private lemma arr_comp_assoc {D : Sheet} {h g f : D.Arr} :
    Arr.comp (Arr.comp h g) f = Arr.comp h (Arr.comp g f) := by
  refine arr_ext rfl rfl fun _ => rfl

private lemma arr_add_apply_par {D : Sheet} {f g : D.Arr} (hp : f.Par g) (x : D.El) :
    (f + g) x = f x + g x := by
  change f.run x + D.pr f.tgt (g.run (D.pr f.src x)) = f.run x + g.run x
  rw [hp.src, D.src_rule g.good x, hp.tgt, D.pr_self g.tgt (D.tgt_rule g.good x)]

private lemma arr_add_comp_par {D : Sheet} {f g h : D.Arr} (hp : f.Par g) :
    Arr.comp (f + g) h = Arr.comp f h + Arr.comp g h := by
  refine arr_ext rfl rfl fun x => by
    have h1 := arr_add_apply_par hp (h x)
    have h2 := arr_add_apply_par (f := Arr.comp f h) (g := Arr.comp g h) ⟨rfl, hp.tgt⟩ x
    exact h1.trans h2.symm

private lemma arr_pair_fst_snd_eq {D : Sheet} {a : D.Arr} {x y : D.Ob}
    (ha : Arr.On a x y) (z : D.El) :
    a (x.fst y z) = x.snd y z → z ∈ (HasPlus.plus x y).full →
    z ∈ a.graph := by
  intro he hz
  have hmem : ∃ w ∈ a.src.full, (Arr.pair a.src.id a) w = z := by
    refine ⟨D.fst x y z, ha.src ▸ D.tgt_rule (D.fst_rule x y) z, ?_⟩
    have hsrc : a.src = x := ha.src
    have htgt : a.tgt = y := ha.tgt
    have hp : (Arr.comp (a.src.inl a.tgt) a.src.id).Par (Arr.comp (a.src.inr a.tgt) a) :=
      ⟨rfl, rfl⟩
    change (Arr.comp (a.src.inl a.tgt) a.src.id + Arr.comp (a.src.inr a.tgt) a) (D.fst x y z) = z
    rw [arr_add_apply_par hp]
    change D.inl a.src a.tgt (D.pr a.src (D.fst x y z)) +
      D.inr a.src a.tgt (a (D.fst x y z)) = z
    rw [hsrc, htgt, D.pr_self x (D.tgt_rule (D.fst_rule x y) z), show a.run (D.fst x y z) = D.snd x y z from he]
    exact (D.pair_fst_snd x y z).trans (D.pr_self (HasPlus.plus x y) hz)
  exact hmem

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
  classical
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
      dsimp only [fn]; exact dif_pos (D.pr_mem s.tgt (s x))
    rw [this]
    exact (h1 (D.pr s.src x) hx').symm
  let tHom : D.El →+ D.El := {
    toFun := fn
    map_zero' := by
      have := hleft 0; rw [map_zero, map_zero] at this; exact this
    map_add' := fun y1 y2 => by
      have hsum : s (fn y1 + fn y2) = D.pr s.tgt (y1 + y2) := by
        rw [map_add, (hspec y1).2]; rw [(hspec y2).2]; rw [← map_add]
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
            exact ⟨fn y, (hspec y).1, by change D.inl s.tgt s.src (s (fn y)) + D.inr s.tgt s.src (fn y) = D.inl s.tgt s.src y + D.inr s.tgt s.src (fn y); rw [(hspec y).2, D.pr_self s.tgt hy]⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨s x, D.tgt_rule s.good x, by change D.inl s.tgt s.src (s x) + D.inr s.tgt s.src (fn (s x)) = D.inl s.tgt s.src (s x) + D.inr s.tgt s.src x; rw [hleft x, D.pr_self s.src hx]⟩
        exact heq ▸ hgr)
  exact ⟨⟨s.tgt, s.src, tHom, hgood⟩, ⟨rfl, rfl⟩,
    arr_ext rfl rfl (fun y => (hspec y).2),
    arr_ext rfl rfl (fun x => hleft x)⟩

private def denom {ι : Type*} (U : Ultrafilter ι) {C : ι → Sheet} [∀ i, (C i).Length]
    (f : ∀ i, (C i).Arr) : Prop :=
  UP.FitsArr U f ∧
  Tendsto (fun i => len (f i).ker) U (𝓝 0) ∧
  Tendsto (fun i => (f i).tgt.rk - len (f i).im) U (𝓝 0)

private lemma arr_iso_iff_denom {f : ∀ i, (C i).Arr} (hf : UP.FitsArr U f) :
    (uarr U f).Iso ↔ denom U f := by
  have hk : Tendsto (fun i => len (f i).ker) U (𝓝 (len (uarr U f).ker)) := by
    rw [← ucut_ker hf]; exact (data U C).cut_len (fitsArr_comap hf)
  have hc : Tendsto (fun i => (f i).tgt.rk - len (f i).im) U
      (𝓝 ((uarr U f).tgt.rk - len (uarr U f))) := by
    rw [(data U C).tgt_arr]; exact (uob_rk hf.tgt).sub (uarr_len hf)
  constructor
  · intro ⟨hm, he⟩
    have hm0 : len (uarr U f).ker = 0 := arr_mono_ker_len.mp hm
    have he0 : (uarr U f).tgt.rk - len (uarr U f) = 0 := by
      rw [show len (uarr U f) = len (uarr U f).im from rfl, arr_epi_im_len.mp he, sub_self]
    exact ⟨hf, hm0 ▸ hk, he0 ▸ hc⟩
  · rintro ⟨_, hker, hcok⟩
    exact ⟨arr_mono_ker_len.mpr (tendsto_nhds_unique hk hker),
      arr_epi_im_len.mpr (sub_eq_zero.mp (tendsto_nhds_unique hc hcok)).symm⟩

private lemma exists_fraction [∀ i, (C i).Reg] (a : (upSheet U C).Arr) :
    ∃ (s f : ∀ i, (C i).Arr), denom U s ∧ UP.FitsArr U f ∧
      (uarr U s).tgt = a.src ∧ Arr.comp a (uarr U s) = uarr U f := by
  obtain ⟨X, hx, ex⟩ := (data U C).ob_lift a.src
  obtain ⟨Y, hy, ey⟩ := (data U C).ob_lift a.tgt
  have hz : UP.Fits U (fun i => HasPlus.plus (X i) (Y i)) := by
    obtain ⟨bx, hbx⟩ := hx; obtain ⟨by', hby⟩ := hy
    refine ⟨bx + by', (hbx.and hby).mono fun i ⟨h1, h2⟩ => ?_⟩
    have hsum : (HasPlus.plus (X i) (Y i)).rk = (X i).rk + (Y i).rk := by
      have hm := (Length.charge (C i)).map ((X i).fst (Y i)) le_rfl
      have hker : ((X i).fst (Y i)).ker = ((X i).inr (Y i)).im := by
        apply Cut.sg_injective; ext z
        constructor
        · rintro ⟨hz, hfz⟩
          have hp := ((C i).pair_fst_snd (X i) (Y i) z).trans ((C i).pr_self _ hz)
          have h0 : (C i).inl (X i) (Y i) ((C i).fst (X i) (Y i) z) = 0 := by
            have hfz0 : (C i).fst (X i) (Y i) z = 0 := hfz
            rw [hfz0, map_zero]
          rw [h0, zero_add] at hp
          exact ⟨(C i).snd (X i) (Y i) z, (C i).tgt_rule ((C i).snd_rule _ _) z, hp⟩
        · rintro ⟨b, _, rfl⟩
          exact ⟨(C i).tgt_rule ((C i).inr_rule _ _) b, by
            have := (C i).fst_pair (X i) (Y i) 0 b; simp at this ⊢⟩
      have him : ((X i).fst (Y i)).im = (X i).full := by
        apply Cut.sg_injective; ext u
        constructor
        · rintro ⟨z, _, rfl⟩; exact (C i).tgt_rule ((C i).fst_rule _ _) z
        · intro hu
          exact ⟨(C i).inl (X i) (Y i) u, (C i).tgt_rule ((C i).inl_rule _ _) u, by
            have := (C i).fst_pair (X i) (Y i) u 0; simp only [map_zero, add_zero] at this
            exact this.trans ((C i).pr_self _ hu)⟩
      have hbr : len ((X i).inr (Y i)).im = (Y i).rk := by
        have h2 := (Length.charge (C i)).map ((X i).inr (Y i)) le_rfl
        have hk : ((X i).inr (Y i)).ker = ⊥ := by
          apply Cut.sg_injective; ext b
          constructor
          · rintro ⟨hb, hbz⟩
            have := (C i).snd_pair (X i) (Y i) 0 b; simp only [map_zero, zero_add] at this
            have hs : (C i).snd (X i) (Y i) ((C i).inr (X i) (Y i) b) = 0 := by
              have hbz0 : (C i).inr (X i) (Y i) b = 0 := hbz
              rw [hbz0, map_zero]
            rw [hs] at this; exact ((C i).pr_self _ hb).symm.trans this.symm
          · rintro rfl; exact ⟨(Y i).full.sg.zero_mem, map_zero _⟩
        rw [hk, inf_bot_eq, (Length.charge (C i)).zero, add_zero] at h2; exact h2
      have h1 : ((X i).fst (Y i)).map ((X i).fst (Y i)).src.full = (X i).full := him
      have h2 : ((X i).fst (Y i)).src.full ⊓ ((X i).inr (Y i)).im = ((X i).inr (Y i)).im :=
        inf_of_le_right ((X i).inr (Y i)).im_le_full
      have hsrc_eq : ((X i).fst (Y i)).src.full = (HasPlus.plus (X i) (Y i)).full := rfl
      rw [hker, h1, h2, hsrc_eq] at hm
      change len (X i).full + len ((X i).inr (Y i)).im = len (HasPlus.plus (X i) (Y i)).full at hm
      rw [hbr] at hm
      change len (X i).full + len (Y i).full = len (HasPlus.plus (X i) (Y i)).full at hm
      change len (HasPlus.plus (X i) (Y i)).full = len (X i).full + len (Y i).full
      linarith
    linarith
  have hgle : a.graph ≤ (uob U (fun i => HasPlus.plus (X i) (Y i))).full := by
    rw [uob_plus hx hy, show uob U X = a.src from ex, show uob U Y = a.tgt from ey]
    intro z ⟨w, _, hw⟩
    rw [← hw]
    exact (upSheet U C).tgt_rule (Arr.pair a.src.id a).good w
  obtain ⟨A, hA, eA⟩ := ucut_lift_on hz hgle
  let b := fun i => (HasPlus.plus (X i) (Y i)).incl (A i)
  have hb : UP.FitsArr U b := by
    refine ⟨?_, ?_⟩
    · refine fits_of_le hz (.of_forall fun i => ?_)
      have h1 := (Length.charge (C i)).map (b i) le_rfl
      have hk : (b i).ker = ⊥ := Reg.incl_mono (HasPlus.plus (X i) (Y i)) (A i ⊓ _) inf_le_right
      rw [hk, inf_bot_eq, (Length.charge (C i)).zero, add_zero] at h1
      change (Length.charge (C i)).eval (b i).src.full ≤ (Length.charge (C i)).eval (HasPlus.plus (X i) (Y i)).full
      rw [← h1]
      exact len_mono ((b i).im_le_full.trans (by
        have ht : (b i).tgt = HasPlus.plus (X i) (Y i) := Reg.incl_tgt (HasPlus.plus (X i) (Y i)) (A i ⊓ _) inf_le_right
        rw [ht]))
    · exact fits_congr hz (.of_forall fun i => (Reg.incl_tgt (HasPlus.plus (X i) (Y i)) (A i ⊓ _) inf_le_right).symm)
  have hs : UP.FitsArr U (fun i => Arr.comp ((X i).fst (Y i)) (b i)) :=
    ⟨hb.src, hx⟩
  have hf : UP.FitsArr U (fun i => Arr.comp ((X i).snd (Y i)) (b i)) :=
    ⟨hb.src, hy⟩
  have him : (uarr U b).im = a.graph := by
    rw [← ucut_im hb, ← eA]
    apply (data U C).cut_congr
    exact .of_forall fun i => by
      change (Reg.incl (HasPlus.plus (X i) (Y i)) (A i ⊓ _) inf_le_right).im = A i
      rw [Reg.incl_im, inf_of_le_left (hA i)]
  have hbm : (uarr U b).Mono := by
    rw [Arr.Mono, ← ucut_ker hb, ← (data U C).cut_bot]
    exact (data U C).cut_congr (.of_forall fun i =>
      Reg.incl_mono (HasPlus.plus (X i) (Y i)) (A i ⊓ _) inf_le_right)
  have hfst_b : uarr U (fun i => Arr.comp ((X i).fst (Y i)) (b i)) =
      Arr.comp ((uob U X).fst (uob U Y)) (uarr U b) := by
    have hc := (data U C).arr_comp (f := b) (g := fun i => (X i).fst (Y i)) ⟨hz, hx⟩ hb
    change uarr U (fun i => Arr.comp ((X i).fst (Y i)) (b i)) = Arr.comp (uarr U fun i => (X i).fst (Y i)) (uarr U b) at hc
    rw [hc]; exact congrArg (fun z => Arr.comp z (uarr U b)) ((data U C).arr_fst hx hy)
  have hsnd_b : uarr U (fun i => Arr.comp ((X i).snd (Y i)) (b i)) =
      Arr.comp ((uob U X).snd (uob U Y)) (uarr U b) := by
    have hc := (data U C).arr_comp (f := b) (g := fun i => (X i).snd (Y i)) ⟨hz, hy⟩ hb
    change uarr U (fun i => Arr.comp ((X i).snd (Y i)) (b i)) = Arr.comp (uarr U fun i => (X i).snd (Y i)) (uarr U b) at hc
    rw [hc]; exact congrArg (fun z => Arr.comp z (uarr U b)) ((data U C).arr_snd hx hy)
  have hbt : (uarr U b).tgt = HasPlus.plus (uob U X) (uob U Y) := by
    rw [(data U C).tgt_arr, ← uob_plus hx hy]
    exact (data U C).ob_congr (.of_forall fun i => Reg.incl_tgt _ _ _)
  have hiso : (Arr.comp ((uob U X).fst (uob U Y)) (uarr U b)).Iso := by
    have hepi : (Arr.comp ((uob U X).fst (uob U Y)) (uarr U b)).Epi := by
      rw [Arr.Epi]
      apply le_antisymm ((Arr.comp _ _).im_le_full)
      intro v hv
      have hva : v ∈ a.src.full := ex.symm ▸ hv
      have hg : (Arr.pair a.src.id a) v ∈ a.graph := ⟨v, hva, rfl⟩
      rw [← him] at hg
      obtain ⟨w, hw, hbw⟩ := hg
      refine ⟨w, hw, ?_⟩
      change (upSheet U C).fst (uob U X) (uob U Y) ((uarr U b) w) = v
      rw [hbw]
      have hp : (Arr.comp (a.src.inl a.tgt) a.src.id).Par (Arr.comp (a.src.inr a.tgt) a) := ⟨rfl, rfl⟩
      change (upSheet U C).fst (uob U X) (uob U Y)
        ((Arr.comp (a.src.inl a.tgt) a.src.id + Arr.comp (a.src.inr a.tgt) a) v) = v
      rw [arr_add_apply_par hp]
      change (upSheet U C).fst (uob U X) (uob U Y)
        ((upSheet U C).inl a.src a.tgt ((upSheet U C).pr a.src v) +
         (upSheet U C).inr a.src a.tgt (a v)) = v
      rw [← ex, ← ey, (upSheet U C).fst_pair]
      exact ((upSheet U C).pr_self (uob U X) ((upSheet U C).pr_mem _ v)).trans ((upSheet U C).pr_self (uob U X) hv)
    have hmono : (Arr.comp ((uob U X).fst (uob U Y)) (uarr U b)).Mono := by
      apply arr_mono_ker_len.mpr
      have h1 := (Length.charge (upSheet U C)).map (Arr.comp ((uob U X).fst (uob U Y)) (uarr U b)) le_rfl
      have him_eq : len (Arr.comp ((uob U X).fst (uob U Y)) (uarr U b)).im = (uob U X).rk := by
        rw [show (Arr.comp ((uob U X).fst (uob U Y)) (uarr U b)).im = (uob U X).full from hepi]; rfl
      have hsrc_eq : len (Arr.comp ((uob U X).fst (uob U Y)) (uarr U b)).src.full = (uob U X).rk := by
        have hbm' := (Length.charge (upSheet U C)).map (uarr U b) le_rfl
        have hk : (uarr U b).ker = ⊥ := hbm
        rw [hk, inf_bot_eq, (Length.charge (upSheet U C)).zero, add_zero] at hbm'
        have hbm'' : len (uarr U b).src.full = len a.graph := by
          change (Length.charge (upSheet U C)).eval (uarr U b).im = _ at hbm'
          rw [him] at hbm'; exact hbm'.symm
        rw [show (Arr.comp ((uob U X).fst (uob U Y)) (uarr U b)).src = (uarr U b).src from rfl, hbm'']
        have hga := (Length.charge (upSheet U C)).map (Arr.pair a.src.id a) le_rfl
        have hgk : (Arr.pair a.src.id a).ker = ⊥ := by
          apply Cut.sg_injective; ext v
          constructor
          · rintro ⟨hv, hzv⟩
            have hp : (Arr.comp (a.src.inl a.tgt) a.src.id).Par (Arr.comp (a.src.inr a.tgt) a) := ⟨rfl, rfl⟩
            change (Arr.comp (a.src.inl a.tgt) a.src.id + Arr.comp (a.src.inr a.tgt) a) v = 0 at hzv
            rw [arr_add_apply_par hp] at hzv
            have hf0 := congrArg ((upSheet U C).fst a.src a.tgt) hzv
            rw [map_zero] at hf0
            change (upSheet U C).fst a.src a.tgt ((upSheet U C).inl a.src a.tgt ((upSheet U C).pr a.src v) +
              (upSheet U C).inr a.src a.tgt (a v)) = 0 at hf0
            rw [(upSheet U C).fst_pair, (upSheet U C).pr_self a.src hv, (upSheet U C).pr_self a.src hv] at hf0
            exact hf0
          · rintro rfl; exact ⟨a.src.full.sg.zero_mem, map_zero _⟩
        rw [hgk, inf_bot_eq, (Length.charge (upSheet U C)).zero, add_zero] at hga
        change len a.graph = len a.src.full at hga
        rw [hga, ← ex]; rfl
      change len (Arr.comp ((uob U X).fst (uob U Y)) (uarr U b)).im +
        len ((Arr.comp ((uob U X).fst (uob U Y)) (uarr U b)).src.full ⊓
          (Arr.comp ((uob U X).fst (uob U Y)) (uarr U b)).ker) =
        len (Arr.comp ((uob U X).fst (uob U Y)) (uarr U b)).src.full at h1
      rw [him_eq, inf_of_le_right (Arr.comp _ _).ker_le_full, hsrc_eq] at h1
      linarith
    exact ⟨hmono, hepi⟩
  have hcomp_eq : Arr.comp a (Arr.comp ((uob U X).fst (uob U Y)) (uarr U b)) =
      Arr.comp ((uob U X).snd (uob U Y)) (uarr U b) := by
    refine arr_ext rfl ey.symm fun w => ?_
    have hg : (uarr U b) w ∈ a.graph := him ▸ ⟨(upSheet U C).pr (uarr U b).src w, (upSheet U C).pr_mem _ w, (upSheet U C).src_rule (uarr U b).good w⟩
    obtain ⟨v, _, hv⟩ := hg
    have hp : (Arr.comp (a.src.inl a.tgt) a.src.id).Par (Arr.comp (a.src.inr a.tgt) a) := ⟨rfl, rfl⟩
    change (Arr.comp (a.src.inl a.tgt) a.src.id + Arr.comp (a.src.inr a.tgt) a) v = (uarr U b) w at hv
    rw [arr_add_apply_par hp] at hv
    change a ((upSheet U C).fst (uob U X) (uob U Y) ((uarr U b) w)) =
      (upSheet U C).snd (uob U X) (uob U Y) ((uarr U b) w)
    rw [← hv]
    change a ((upSheet U C).fst (uob U X) (uob U Y)
      ((upSheet U C).inl a.src a.tgt ((upSheet U C).pr a.src v) +
       (upSheet U C).inr a.src a.tgt (a v))) =
      (upSheet U C).snd (uob U X) (uob U Y)
        ((upSheet U C).inl a.src a.tgt ((upSheet U C).pr a.src v) +
         (upSheet U C).inr a.src a.tgt (a v))
    rw [show uob U X = a.src from ex, show uob U Y = a.tgt from ey,
      (upSheet U C).fst_pair, (upSheet U C).snd_pair,
      (upSheet U C).pr_self a.src ((upSheet U C).pr_mem _ v),
      (upSheet U C).src_rule a.good v, (upSheet U C).pr_self a.tgt ((upSheet U C).tgt_rule a.good v)]
  refine ⟨fun i => Arr.comp ((X i).fst (Y i)) (b i),
    fun i => Arr.comp ((X i).snd (Y i)) (b i),
    (arr_iso_iff_denom hs).mp (hfst_b ▸ hiso), hf,
    by rw [hfst_b]; exact ex,
    by rw [hfst_b, hsnd_b]; exact hcomp_eq⟩

private lemma exists_equalizer [∀ i, (C i).Reg] {f g : ∀ i, (C i).Arr}
    (hf : UP.FitsArr U f) (hg : UP.FitsArr U g) (h : uarr U f = uarr U g) :
    ∃ s : ∀ i, (C i).Arr, denom U s ∧ ∀ᶠ i in (U : Filter ι),
      (s i).tgt = (f i).src ∧ Arr.comp (f i) (s i) = Arr.comp (g i) (s i) := by
  have hpar : ∀ᶠ i in (U : Filter ι), (f i).Par (g i) := by
    have hs : uob U (fun i => (f i).src) = uob U (fun i => (g i).src) := by
      have := congrArg Arr.src h; simpa [(data U C).src_arr] using this
    have ht : uob U (fun i => (f i).tgt) = uob U (fun i => (g i).tgt) := by
      have := congrArg Arr.tgt h; simpa [(data U C).tgt_arr] using this
    exact (((data U C).ob_reflect hf.src hg.src hs).and ((data U C).ob_reflect hf.tgt hg.tgt ht)).mono
      fun _ p => ⟨p.1, p.2⟩
  let d := fun i => f i - g i
  have hd : UP.FitsArr U d := ⟨hf.src, hf.tgt⟩
  let s := fun i => (d i).src.incl (d i).ker
  have hs : UP.FitsArr U s :=
    ⟨fits_of_le hd.src (.of_forall fun i => by
        have h1 := (Length.charge (C i)).map (s i) le_rfl
        have hk : (s i).ker = ⊥ := Reg.incl_mono (d i).src ((d i).ker ⊓ _) inf_le_right
        rw [hk, inf_bot_eq, (Length.charge (C i)).zero, add_zero] at h1
        change (Length.charge (C i)).eval (s i).src.full ≤ (Length.charge (C i)).eval (d i).src.full
        rw [← h1]; exact len_mono ((s i).im_le_full.trans (by
        have ht : (s i).tgt = (d i).src := Reg.incl_tgt (d i).src ((d i).ker ⊓ _) inf_le_right
        rw [ht]))),
     fits_congr hd.src (.of_forall fun i => (Reg.incl_tgt (d i).src ((d i).ker ⊓ _) inf_le_right).symm)⟩
  have hneg : uarr U (fun i => -g i) = -uarr U g := by
    have hp : (uarr U g).Par (uarr U (fun i => -g i)) :=
      ⟨by rw [(data U C).src_arr, (data U C).src_arr]; rfl,
       by rw [(data U C).tgt_arr, (data U C).tgt_arr]; rfl⟩
    have hsum : uarr U g + uarr U (fun i => -g i) = (uarr U g).src.zero (uarr U g).tgt := by
      have hadd := (data U C).arr_add hg (g := fun i => -g i) ⟨hg.src, hg.tgt⟩
      change uarr U (fun i => g i + (-g i)) = uarr U g + uarr U (fun i => -g i) at hadd
      rw [← hadd]
      have hz : ∀ i, g i + (-g i) = (g i).src.zero (g i).tgt := fun i =>
        arr_ext rfl rfl fun x => by
          rw [arr_add_apply_par (f := g i) (g := -g i) ⟨rfl, rfl⟩]; change (g i) x + -((g i) x) = 0; exact add_neg_cancel _
      have hz' : uarr U (fun i => (g i).src.zero (g i).tgt) = (uarr U g).src.zero (uarr U g).tgt := by
        have ha : (uarr U (fun i => (g i).src.zero (g i).tgt)) + (uarr U (fun i => (g i).src.zero (g i).tgt)) =
            uarr U (fun i => (g i).src.zero (g i).tgt) := by
          have hadd2 := (data U C).arr_add (f := fun i => (g i).src.zero (g i).tgt)
            (g := fun i => (g i).src.zero (g i).tgt) ⟨hg.src, hg.tgt⟩ ⟨hg.src, hg.tgt⟩
          change uarr U (fun i => (g i).src.zero (g i).tgt + (g i).src.zero (g i).tgt) = _ at hadd2
          rw [← hadd2]
          exact (data U C).arr_congr (.of_forall fun i => arr_ext rfl rfl fun x => by
            rw [arr_add_apply_par ⟨rfl, rfl⟩]; change (0 : (C i).El) + 0 = 0; simp)
        refine arr_ext (by rw [(data U C).src_arr, (data U C).src_arr]; rfl)
          (by rw [(data U C).tgt_arr, (data U C).tgt_arr]; rfl) fun x => ?_
        have he := congrArg (fun a : (upSheet U C).Arr => a x) ha
        rw [arr_add_apply_par ⟨rfl, rfl⟩] at he
        exact add_left_cancel (he.trans (add_zero _).symm)
      rw [← hz']
      exact (data U C).arr_congr (.of_forall hz)
    refine arr_ext hp.src.symm hp.tgt.symm fun x => ?_
    have he := congrArg (fun a : (upSheet U C).Arr => a x) hsum
    rw [arr_add_apply_par hp] at he
    exact add_left_cancel (he.trans (add_neg_cancel _).symm)
  have hdker : (uarr U d).ker = (uarr U d).src.full := by
    have : uarr U d = uarr U f - uarr U g := by
      have hadd := (data U C).arr_add hf (g := fun i => -g i) ⟨hg.src, hg.tgt⟩
      change uarr U (fun i => f i + -g i) = uarr U f + uarr U (fun i => -g i) at hadd
      exact hadd.trans (by rw [hneg]; rfl)
    rw [this, h]
    apply Cut.sg_injective; ext x
    constructor
    · exact fun hx => hx.1
    · intro hx; exact ⟨hx, by
        have hap := arr_add_apply_par (f := uarr U g) (g := -uarr U g) ⟨rfl, rfl⟩ x
        exact hap.trans (add_neg_cancel _)⟩
  have hmono : (uarr U s).Mono := by
    rw [Arr.Mono, ← ucut_ker hs, ← (data U C).cut_bot]
    exact (data U C).cut_congr (.of_forall fun i =>
      Reg.incl_mono (d i).src ((d i).ker ⊓ _) inf_le_right)
  have hepi : (uarr U s).Epi := by
    rw [Arr.Epi, ← ucut_im hs, (data U C).tgt_arr]
    have ht : uob U (fun i => (s i).tgt) = (uarr U d).src := by
      rw [show (uarr U d).src = uob U (fun i => (d i).src) from (data U C).src_arr _]
      exact (data U C).ob_congr (.of_forall fun i => Reg.incl_tgt (d i).src ((d i).ker ⊓ _) inf_le_right)
    change ucut U (fun i => (s i).im) = (uob U fun i => (s i).tgt).full
    rw [ht, ← hdker, ← ucut_ker hd]
    exact (data U C).cut_congr (.of_forall fun i => by
      change (Reg.incl (d i).src ((d i).ker ⊓ _) inf_le_right).im = (d i).ker
      rw [Reg.incl_im, inf_of_le_left (d i).ker_le_full])
  refine ⟨s, (arr_iso_iff_denom hs).mp ⟨hmono, hepi⟩, hpar.mono fun i hi => ?_⟩
  refine ⟨Reg.incl_tgt (d i).src ((d i).ker ⊓ _) inf_le_right, ?_⟩
  refine arr_ext rfl hi.tgt fun x => by
    have hmem : (s i) x ∈ (d i).ker := by
      have : (s i) x ∈ (s i).im := ⟨(C i).pr (s i).src x, (C i).pr_mem _ x, (C i).src_rule (s i).good x⟩
      change (s i) x ∈ (Reg.incl (d i).src ((d i).ker ⊓ _) inf_le_right).im at this
      rw [Reg.incl_im, inf_of_le_left (d i).ker_le_full] at this
      exact this
    have h0 : (f i) ((s i) x) + -((g i) ((s i) x)) = 0 := by
      have h1 := hmem.2
      change (f i + -g i) ((s i) x) = 0 at h1
      rwa [arr_add_apply_par (f := f i) (g := -g i) ⟨hi.src, hi.tgt⟩] at h1
    exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])

/-! ## 4. Constructive `UP.Tensor` (`Cat/UP/Tensor.lean`) -/

class HalfProductLength (D : Sheet) [D.Tensor] [D.Length] : Prop where
  rk_one : (1 : D.Ob).rk = 1 / 2
  rk_mul (x y : D.Ob) : (x * y).rk = 2 * x.rk * y.rk
  len_mul_im (f g : D.Arr) : len (f * g).im = 2 * len f.im * len g.im

variable [∀ i, (C i).Tensor] [∀ i, HalfProductLength (C i)] [∀ i, (C i).Reg]

private lemma fits_one : UP.Fits U (C := C) (fun _ => 1) :=
  ⟨1 / 2, .of_forall fun i => (HalfProductLength.rk_one (D := C i)).le⟩

private lemma fits_mul {X Y : ∀ i, (C i).Ob} (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    UP.Fits U (fun i => X i * Y i) := by
  obtain ⟨bx, hbx⟩ := hx; obtain ⟨by', hby⟩ := hy
  refine ⟨2 * bx * by', (hbx.and hby).mono fun i ⟨h1, h2⟩ => ?_⟩
  rw [HalfProductLength.rk_mul]
  have hmul := mul_le_mul h1 h2 (Ob.rk_nonneg _) ((Ob.rk_nonneg _).trans h1)
  linarith

private lemma fitsArr_mul {f g : ∀ i, (C i).Arr} (hf : UP.FitsArr U f) (hg : UP.FitsArr U g) :
    UP.FitsArr U (fun i => f i * g i) :=
  ⟨by rw [show (fun i => (f i * g i).src) = fun i => (f i).src * (g i).src from
        funext fun i => Tensor.src_mul _ _]; exact fits_mul hf.src hg.src,
   by rw [show (fun i => (f i * g i).tgt) = fun i => (f i).tgt * (g i).tgt from
        funext fun i => Tensor.tgt_mul _ _]; exact fits_mul hf.tgt hg.tgt⟩

private def rep (x : (upSheet U C).Ob) : ∀ i, (C i).Ob := ((data U C).ob_lift x).choose
private lemma fits_rep (x : (upSheet U C).Ob) : UP.Fits U (rep x) := ((data U C).ob_lift x).choose_spec.1
private lemma uob_rep (x : (upSheet U C).Ob) : uob U (rep x) = x := ((data U C).ob_lift x).choose_spec.2
private lemma rep_uob {X : ∀ i, (C i).Ob} (hx : UP.Fits U X) :
    ∀ᶠ i in (U : Filter ι), rep (uob U X) i = X i :=
  (data U C).ob_reflect (fits_rep _) hx (uob_rep _)

private def upOneOb : (upSheet U C).Ob := uob U (fun _ => 1)
private def upMulOb (x y : (upSheet U C).Ob) : (upSheet U C).Ob :=
  uob U (fun i => rep x i * rep y i)

private lemma upMulOb_eq {X Y : ∀ i, (C i).Ob} (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    uob U (fun i => X i * Y i) = upMulOb (uob U X) (uob U Y) :=
  ((data U C).ob_congr (((rep_uob hx).and (rep_uob hy)).mono fun _ ⟨h1, h2⟩ => congrArg₂ (· * ·) h1 h2)).symm

private lemma upMulOb_rk (x y : (upSheet U C).Ob) : (upMulOb x y).rk = 2 * x.rk * y.rk := by
  obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
  obtain ⟨Y, hy, rfl⟩ := (data U C).ob_lift y
  rw [← upMulOb_eq hx hy]
  have ht := (tendsto_const_nhds (x := (2 : ℝ)).mul (uob_rk hx)).mul (uob_rk hy)
  exact tendsto_nhds_unique (uob_rk (fits_mul hx hy))
    (ht.congr fun i => (HalfProductLength.rk_mul (X i) (Y i)).symm)

private lemma uarr_mul_len {f g : ∀ i, (C i).Arr} (hf : UP.FitsArr U f) (hg : UP.FitsArr U g) :
    len (uarr U (fun i => f i * g i)) = 2 * len (uarr U f) * len (uarr U g) := by
  have ht := (tendsto_const_nhds (x := (2 : ℝ)).mul (uarr_len hf)).mul (uarr_len hg)
  refine tendsto_nhds_unique (uarr_len (fitsArr_mul hf hg))
    (ht.congr fun i => (HalfProductLength.len_mul_im (f i) (g i)).symm)

private lemma uarr_mul_iso {f g : ∀ i, (C i).Arr} (hf : UP.FitsArr U f) (hg : UP.FitsArr U g)
    (hi : (uarr U f).Iso) (hj : (uarr U g).Iso) :
    (uarr U (fun i => f i * g i)).Iso := by
  have hs : (uarr U (fun i => f i * g i)).src = upMulOb (uarr U f).src (uarr U g).src := by
    rw [(data U C).src_arr, (data U C).src_arr, (data U C).src_arr, ← upMulOb_eq hf.src hg.src]
    exact (data U C).ob_congr (.of_forall fun i => Tensor.src_mul _ _)
  have ht : (uarr U (fun i => f i * g i)).tgt = upMulOb (uarr U f).tgt (uarr U g).tgt := by
    rw [(data U C).tgt_arr, (data U C).tgt_arr, (data U C).tgt_arr, ← upMulOb_eq hf.tgt hg.tgt]
    exact (data U C).ob_congr (.of_forall fun i => Tensor.tgt_mul _ _)
  have hl : len (uarr U (fun i => f i * g i)) = (uarr U (fun i => f i * g i)).src.rk := by
    rw [uarr_mul_len hf hg, hs, upMulOb_rk]
    have h1 : len (uarr U f) = (uarr U f).src.rk := by
      have hm := (Length.charge (upSheet U C)).map (uarr U f) le_rfl
      rw [show (uarr U f).ker = ⊥ from hi.1, inf_bot_eq, (Length.charge (upSheet U C)).zero, add_zero] at hm; exact hm
    have h2 : len (uarr U g) = (uarr U g).src.rk := by
      have hm := (Length.charge (upSheet U C)).map (uarr U g) le_rfl
      rw [show (uarr U g).ker = ⊥ from hj.1, inf_bot_eq, (Length.charge (upSheet U C)).zero, add_zero] at hm; exact hm
    rw [h1, h2]
  have hr : len (uarr U (fun i => f i * g i)) = (uarr U (fun i => f i * g i)).tgt.rk := by
    rw [uarr_mul_len hf hg, ht, upMulOb_rk,
      show len (uarr U f) = (uarr U f).tgt.rk from arr_epi_im_len.mp hi.2,
      show len (uarr U g) = (uarr U g).tgt.rk from arr_epi_im_len.mp hj.2]
  constructor
  · apply arr_mono_ker_len.mpr
    have hm := (Length.charge (upSheet U C)).map (uarr U (fun i => f i * g i)) le_rfl
    rw [inf_of_le_right (uarr U (fun i => f i * g i)).ker_le_full] at hm
    change len (uarr U (fun i => f i * g i)).im + len (uarr U (fun i => f i * g i)).ker =
      (uarr U (fun i => f i * g i)).src.rk at hm
    change len (uarr U (fun i => f i * g i)).im = _ at hl
    have hkn : 0 ≤ len (uarr U (fun i => f i * g i)).ker := by
      simpa [Cut.len_bot] using len_mono (bot_le : ⊥ ≤ (uarr U (fun i => f i * g i)).ker)
    linarith
  · exact arr_epi_im_len.mpr hr

private lemma arr_iso_inv_right {D : Sheet} {s t : D.Arr}
    (hs : s.Iso) (ht : Arr.On t s.tgt s.src) (hcomp : Arr.comp s t = s.tgt.id) :
    Arr.comp t s = s.src.id := by
  have h1 : Arr.comp s (Arr.comp t s) = Arr.comp s s.src.id := by
    rw [← arr_comp_assoc, hcomp, arr_comp_id_left, arr_comp_id_right]
  refine arr_ext rfl ht.tgt fun x => ?_
  have he : s ((Arr.comp t s) x) = s (s.src.id x) := congrArg (fun a : D.Arr => a x) h1
  have hmem : (Arr.comp t s) x - s.src.id x ∈ s.ker :=
    ⟨s.src.full.sg.sub_mem (ht.tgt ▸ D.tgt_rule t.good _) (D.pr_mem s.src x), by
      change s.run ((Arr.comp t s) x - s.src.id x) = 0; rw [map_sub, he, sub_self]⟩
  rw [show s.ker = ⊥ from hs.1] at hmem
  exact sub_eq_zero.mp hmem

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

private lemma arr_epi_cancel_right {D : Sheet} {f g s : D.Arr} (he : s.Epi)
    (hf : s.tgt = f.src) (hg : s.tgt = g.src) (ht : f.tgt = g.tgt)
    (h : Arr.comp f s = Arr.comp g s) : f = g :=
  arr_epi_cancel he hf hg ht h

private lemma arr_zero_comp {D : Sheet} {x y : D.Ob} {g : D.Arr} :
    Arr.comp (x.zero y) g = g.src.zero y :=
  arr_ext rfl rfl fun _ => rfl

private lemma arr_id_iso {D : Sheet} (x : D.Ob) : x.id.Iso :=
  ⟨Cut.sg_injective (by ext z; exact ⟨fun ⟨hz, hzz⟩ => (D.pr_self x hz).symm.trans hzz,
      by rintro rfl; exact ⟨x.full.sg.zero_mem, map_zero _⟩⟩),
   Cut.sg_injective (by ext z; exact ⟨fun ⟨y, _, hy⟩ => hy ▸ D.pr_mem x y,
      fun hz => ⟨z, hz, D.pr_self x hz⟩⟩)⟩

private structure ExtData (C D : Sheet) where
  Good : C.Arr → Prop
  id (x : C.Ob) : Good x.id
  add {f g : C.Arr} : Good f → Good g → f.Par g → Good (f + g)
  comp {g f : C.Arr} : Good g → Good f → f.tgt = g.src → Good (Arr.comp g f)
  clear (f : C.Arr) : ∃ s, Good s ∧ s.Iso ∧ s.tgt = f.src ∧ Good (Arr.comp f s)
  ob : C.Ob → D.Ob
  arr : C.Arr → D.Arr
  src_arr {f : C.Arr} : Good f → (arr f).src = ob f.src
  tgt_arr {f : C.Arr} : Good f → (arr f).tgt = ob f.tgt
  arr_id (x : C.Ob) : arr x.id = (ob x).id
  arr_add {f g : C.Arr} : Good f → Good g → f.Par g → arr (f + g) = arr f + arr g
  arr_comp {g f : C.Arr} : Good g → Good f → f.tgt = g.src → arr (Arr.comp g f) = Arr.comp (arr g) (arr f)
  arr_iso {f : C.Arr} : Good f → f.Iso → (arr f).Iso

private lemma extData_extend {C D : Sheet} (p : ExtData C D) :
    ∃ F : C.Map D, F.Total ∧ F.ob = p.ob ∧ ∀ f, p.Good f → F.arr f = p.arr f := by
  have hex : ∀ f : C.Arr, ∃ b : D.Arr, Arr.On b (p.ob f.src) (p.ob f.tgt) ∧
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
      rw [arr_comp_assoc, hsis, show (p.arr s).src = (p.arr (Arr.comp f s)).src from by rw [p.src_arr hs, p.src_arr hfs]; rfl]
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
      rw [← arr_comp_assoc, ← arr_comp_assoc, htir, show s.tgt = r.tgt from ms.trans mr.symm, arr_comp_id_left]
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
  let send (f : C.Arr) : D.Arr := (hex f).choose
  have send_src (f : C.Arr) : (send f).src = p.ob f.src := (hex f).choose_spec.1.src
  have send_tgt (f : C.Arr) : (send f).tgt = p.ob f.tgt := (hex f).choose_spec.1.tgt
  have send_comp_arr {f r : C.Arr} (hr : p.Good r) (hfr : p.Good (Arr.comp f r)) (mr : r.tgt = f.src) :
      Arr.comp (send f) (p.arr r) = p.arr (Arr.comp f r) :=
    (hex f).choose_spec.2 r hr hfr mr
  have send_of {f : C.Arr} (hf : p.Good f) : send f = p.arr f := by
    have e := send_comp_arr (f := f) (p.id f.src) (p.comp hf (p.id f.src) rfl) rfl
    rw [p.arr_id, ← send_src f, arr_comp_id_right] at e
    exact e.trans (congrArg p.arr arr_comp_id_right)
  have clear_two (f g : C.Arr) :
      ∃ s, p.Good s ∧ s.Iso ∧ s.tgt = f.src ∧ p.Good (Arr.comp f s) ∧ p.Good (Arr.comp g s) := by
    obtain ⟨s, hs, his, ms, hfs⟩ := p.clear f
    obtain ⟨t, ht, hit, mt, hgst⟩ := p.clear (Arr.comp g s)
    have hmt : t.tgt = s.src := mt
    exact ⟨Arr.comp s t, p.comp hs ht hmt, arr_iso_comp his hit hmt, ms,
      by rw [← arr_comp_assoc]; exact p.comp hfs ht hmt, hgst⟩
  let F : C.Map D :=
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
  exact ⟨F, ⟨fun _ => trivial⟩, rfl, fun _ => send_of⟩

private lemma arr_induction {P : (upSheet U C).Arr → Prop} (a : (upSheet U C).Arr)
    (base : ∀ f, UP.FitsArr U f → P (uarr U f))
    (step : ∀ a s : (upSheet U C).Arr, s.Iso → s.tgt = a.src → P s → P (Arr.comp a s) → P a) :
    P a := by
  obtain ⟨s, f, hs, hf, m, e⟩ := exists_fraction a
  exact step _ _ ((arr_iso_iff_denom hs.1).mpr hs) m (base _ hs.1) (e.symm ▸ base _ hf)

private lemma map_iso_arr {D E : Sheet} (F : D.Map E) [F.Total] {s : D.Arr} (hi : s.Iso) :
    (F.arr s).Iso := by
  obtain ⟨t, ht, hst, hts⟩ := arr_iso_inv_exists hi
  have h1 : Arr.comp (F.arr s) (F.arr t) = (F.arr s).tgt.id := by
    rw [← F.arr_comp' s t ht.tgt (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
      hst, F.arr_id' s.tgt (Map.Total.all _), F.tgt_arr]
  have h2 : Arr.comp (F.arr t) (F.arr s) = (F.arr s).src.id := by
    rw [← F.arr_comp' t s ht.src.symm (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
      hts, F.arr_id' s.src (Map.Total.all _), F.src_arr]
  constructor
  · apply Cut.sg_injective; ext x; constructor
    · rintro ⟨hx, hfx⟩
      have := congrArg (fun a : E.Arr => a x) h2
      change (F.arr t) ((F.arr s) x) = E.pr (F.arr s).src x at this
      have h0 : (F.arr s) x = 0 := hfx
      rw [h0, map_zero, E.pr_self _ hx] at this; exact this.symm
    · rintro rfl; exact ⟨(F.arr s).src.full.sg.zero_mem, map_zero _⟩
  · apply Cut.sg_injective; ext y; constructor
    · rintro ⟨x, _, hy⟩; exact hy ▸ E.tgt_rule (F.arr s).good x
    · intro hy
      refine ⟨(F.arr t) y, F.src_arr s ▸ ht.tgt ▸ F.tgt_arr t ▸ E.tgt_rule (F.arr t).good y, ?_⟩
      have := congrArg (fun a : E.Arr => a y) h1
      change (F.arr s) ((F.arr t) y) = E.pr (F.arr s).tgt y at this
      exact this.trans (E.pr_self _ hy)

private lemma natural_extend (F G : (upSheet U C).Map (upSheet U C)) [F.Total] [G.Total]
    (η : (upSheet U C).Ob → (upSheet U C).Arr) (h : ∀ x, Arr.On (η x) (F.ob x) (G.ob x))
    (base : ∀ f, UP.FitsArr U f →
      Arr.comp (G.arr (uarr U f)) (η (uarr U f).src) = Arr.comp (η (uarr U f).tgt) (F.arr (uarr U f)))
    (a : (upSheet U C).Arr) :
    Arr.comp (G.arr a) (η a.src) = Arr.comp (η a.tgt) (F.arr a) := by
  induction a using arr_induction with
  | base f hf => exact base f hf
  | step a s i m hs has =>
    have hFi : (F.arr s).Iso := map_iso_arr F i
    have hFa : (F.arr s).tgt = (F.arr a).src := by rw [F.tgt_arr, F.src_arr, m]
    have hGa : (G.arr s).tgt = (G.arr a).src := by rw [G.tgt_arr, G.src_arr, m]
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

private lemma desc_map {ob : (∀ i, (C i).Ob) → (upSheet U C).Ob}
    {arr : (∀ i, (C i).Arr) → (upSheet U C).Arr}
    (ob_c : ∀ {X Y}, UP.Fits U X → (∀ᶠ i in (U : Filter ι), X i = Y i) → ob X = ob Y)
    (arr_c : ∀ {f g}, UP.FitsArr U f → (∀ᶠ i in (U : Filter ι), f i = g i) → arr f = arr g)
    (arr_on : ∀ {f}, UP.FitsArr U f → Arr.On (arr f) (ob (fun i => (f i).src)) (ob (fun i => (f i).tgt)))
    (arr_id : ∀ {X}, UP.Fits U X → arr (fun i => (X i).id) = (ob X).id)
    (arr_add : ∀ {f g}, UP.FitsArr U f → UP.FitsArr U g →
      (∀ᶠ i in (U : Filter ι), (f i).Par (g i)) → arr (fun i => f i + g i) = arr f + arr g)
    (arr_comp : ∀ {g f}, UP.FitsArr U g → UP.FitsArr U f →
      (∀ᶠ i in (U : Filter ι), (f i).tgt = (g i).src) → arr (fun i => Arr.comp (g i) (f i)) = Arr.comp (arr g) (arr f))
    (arr_iso : ∀ {f}, denom U f → (arr f).Iso) :
    ∃ F : (upSheet U C).Map (upSheet U C), F.Total ∧
      (∀ X, UP.Fits U X → F.ob (uob U X) = ob X) ∧
      (∀ f, UP.FitsArr U f → F.arr (uarr U f) = arr f) := by
  have hwell : ∀ {f g}, UP.FitsArr U f → UP.FitsArr U g → uarr U f = uarr U g → arr f = arr g := by
    intro f g hf hg he
    obtain ⟨s, hs, h⟩ := exists_equalizer hf hg he
    have hi := arr_iso hs
    have hsf := h.mono fun _ p => p.1
    have hpar : ∀ᶠ i in (U : Filter ι), (f i).Par (g i) := by
      have hs0 : uob U (fun i => (f i).src) = uob U (fun i => (g i).src) := by
        have := congrArg Arr.src he; simpa [(data U C).src_arr] using this
      have ht0 : uob U (fun i => (f i).tgt) = uob U (fun i => (g i).tgt) := by
        have := congrArg Arr.tgt he; simpa [(data U C).tgt_arr] using this
      exact (((data U C).ob_reflect hf.src hg.src hs0).and ((data U C).ob_reflect hf.tgt hg.tgt ht0)).mono
        fun _ p => ⟨p.1, p.2⟩
    have hsg := (hsf.and hpar).mono fun _ ⟨p1, p2⟩ => p1.trans p2.src
    have hfs := arr_comp hf hs.1 hsf
    have hgs := arr_comp hg hs.1 hsg
    have heq := arr_c (f := fun i => Arr.comp (f i) (s i)) ⟨hs.1.src, hf.tgt⟩ (h.mono fun _ p => p.2)
    have hs1 : (arr s).tgt = (arr f).src := by rw [(arr_on hs.1).tgt, (arr_on hf).src]; exact ob_c hs.1.tgt hsf
    have hs2 : (arr s).tgt = (arr g).src := by rw [(arr_on hs.1).tgt, (arr_on hg).src]; exact ob_c hs.1.tgt hsg
    have ht1 : (arr f).tgt = (arr g).tgt := by
      rw [(arr_on hf).tgt, (arr_on hg).tgt]; exact ob_c hf.tgt (hpar.mono fun _ p => p.tgt)
    exact arr_epi_cancel hi.2 hs1 hs2 ht1 (hfs.symm.trans (heq.trans hgs))
  let q := fun x : (upSheet U C).Ob => ob (rep x)
  have hq : ∀ X, UP.Fits U X → q (uob U X) = ob X := fun X hx => ob_c (fits_rep _) (rep_uob hx)
  let Good : (upSheet U C).Arr → Prop := fun a => ∃ f, UP.FitsArr U f ∧ uarr U f = a
  have ex : ∀ a, ∃ b, ∀ f, UP.FitsArr U f → uarr U f = a → b = arr f := by
    intro a
    by_cases h : Good a
    · obtain ⟨g, hg, rfl⟩ := h
      exact ⟨arr g, fun _ hf e => hwell hg hf e.symm⟩
    · exact ⟨(0 : (upSheet U C).Ob).id, fun f hf e => (h ⟨f, hf, e⟩).elim⟩
  let r a := (ex a).choose
  have hr : ∀ f, UP.FitsArr U f → r (uarr U f) = arr f := fun f hf => (ex _).choose_spec f hf rfl
  let R : ExtData (upSheet U C) (upSheet U C) := {
    Good := Good
    id := fun x => by
      obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
      exact ⟨fun i => (X i).id, ⟨hx, hx⟩, (data U C).arr_id hx⟩
    add := by
      rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ _
      exact ⟨fun i => f i + g i, ⟨hf.src, hf.tgt⟩, (data U C).arr_add hf hg⟩
    comp := by
      rintro _ _ ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩ _
      exact ⟨fun i => Arr.comp (g i) (f i), ⟨hf.src, hg.tgt⟩, (data U C).arr_comp hg hf⟩
    clear := fun a => by
      obtain ⟨s, f, hs, hf, em, e⟩ := exists_fraction a
      exact ⟨uarr U s, ⟨s, hs.1, rfl⟩, (arr_iso_iff_denom hs.1).mpr hs, em, ⟨f, hf, e.symm⟩⟩
    ob := q
    arr := r
    src_arr := by
      rintro _ ⟨f, hf, rfl⟩
      rw [hr _ hf, (data U C).src_arr, hq _ hf.src, (arr_on hf).src]
    tgt_arr := by
      rintro _ ⟨f, hf, rfl⟩
      rw [hr _ hf, (data U C).tgt_arr, hq _ hf.tgt, (arr_on hf).tgt]
    arr_id := fun x => by
      obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
      rw [← (data U C).arr_id hx, hr _ ⟨hx, hx⟩, hq _ hx, arr_id hx]
    arr_add := by
      rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ hp
      have hpar : ∀ᶠ i in (U : Filter ι), (f i).Par (g i) := by
        have hs0 : uob U (fun i => (f i).src) = uob U (fun i => (g i).src) := by
          simpa [(data U C).src_arr] using hp.src
        have ht0 : uob U (fun i => (f i).tgt) = uob U (fun i => (g i).tgt) := by
          simpa [(data U C).tgt_arr] using hp.tgt
        exact (((data U C).ob_reflect hf.src hg.src hs0).and ((data U C).ob_reflect hf.tgt hg.tgt ht0)).mono
          fun _ p => ⟨p.1, p.2⟩
      rw [hr _ hf, hr _ hg, ← (data U C).arr_add hf hg]
      have hrfg := hr (fun i => f i + g i) ⟨hf.src, hf.tgt⟩
      exact hrfg.trans (arr_add hf hg hpar)
    arr_comp := by
      rintro _ _ ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩ e
      rw [(data U C).tgt_arr, (data U C).src_arr] at e
      rw [hr _ hf, hr _ hg, ← (data U C).arr_comp hg hf, hr (fun i => Arr.comp (g i) (f i)) ⟨hf.src, hg.tgt⟩,
        arr_comp hg hf ((data U C).ob_reflect hf.tgt hg.src e)]
    arr_iso := by
      rintro _ ⟨f, hf, rfl⟩ hi
      rw [hr _ hf]
      exact arr_iso ((arr_iso_iff_denom hf).mp hi) }
  obtain ⟨F, ht, ho, ha⟩ := extData_extend R
  exact ⟨F, ht, fun X hx => (congrFun ho _).trans (hq X hx),
    fun f hf => (ha _ ⟨f, hf, rfl⟩).trans (hr f hf)⟩

private def upOneArr : (upSheet U C).Arr := (upOneOb (U := U) (C := C)).id

private def mapR (x : (upSheet U C).Ob) :
    ∃ F : (upSheet U C).Map (upSheet U C), F.Total ∧
      (∀ Y, UP.Fits U Y → F.ob (uob U Y) = upMulOb (uob U Y) x) ∧
      (∀ f, UP.FitsArr U f → F.arr (uarr U f) = uarr U (fun i => f i * (rep x i).id)) :=
  desc_map
    (ob := fun Y => upMulOb (uob U Y) x)
    (arr := fun f => uarr U (fun i => f i * (rep x i).id))
    (fun hy he => congrArg (fun z => upMulOb z x) ((data U C).ob_congr he))
    (fun hf he => (data U C).arr_congr (he.mono fun i hi => by rw [hi]))
    (fun {f} hf => by
      constructor
      · rw [(data U C).src_arr, show x = uob U (rep x) from (uob_rep x).symm, ← upMulOb_eq hf.src (fits_rep x), uob_rep]
        exact (data U C).ob_congr (.of_forall fun i => Tensor.src_mul _ _)
      · rw [(data U C).tgt_arr, show x = uob U (rep x) from (uob_rep x).symm, ← upMulOb_eq hf.tgt (fits_rep x), uob_rep]
        exact (data U C).ob_congr (.of_forall fun i => Tensor.tgt_mul _ _))
    (fun {Y} hy => by
      rw [show x = uob U (rep x) from (uob_rep x).symm, ← upMulOb_eq hy (fits_rep x), uob_rep, ← (data U C).arr_id (fits_mul hy (fits_rep x))]
      exact (data U C).arr_congr (.of_forall fun i => (Tensor.id_mul _ _).symm))
    (fun {f g} hf hg hp => by
      rw [← (data U C).arr_add (fitsArr_mul hf ⟨fits_rep x, fits_rep x⟩) (fitsArr_mul hg ⟨fits_rep x, fits_rep x⟩)]
      exact (data U C).arr_congr (hp.mono fun i hi => Tensor.addMul hi _))
    (fun {g f} hg hf hm => by
      rw [← (data U C).arr_comp (fitsArr_mul hg ⟨fits_rep x, fits_rep x⟩) (fitsArr_mul hf ⟨fits_rep x, fits_rep x⟩)]
      exact (data U C).arr_congr (hm.mono fun i hi => by
        have := Tensor.comp_mul_comp (f := g i) (g := f i) (h := (rep x i).id) (k := (rep x i).id) hi rfl
        rw [show Arr.comp (rep x i).id (rep x i).id = (rep x i).id from arr_comp_id_left] at this
        exact this))
    (fun hf => uarr_mul_iso hf.1 ⟨fits_rep x, fits_rep x⟩ ((arr_iso_iff_denom hf.1).mpr hf) (by
      have hid := (data U C).arr_id (fits_rep x)
      change uarr U (fun i => (rep x i).id) = (uob U (rep x)).id at hid
      rw [hid]; exact arr_id_iso _))

private def mapL (x : (upSheet U C).Ob) :
    ∃ F : (upSheet U C).Map (upSheet U C), F.Total ∧
      (∀ Y, UP.Fits U Y → F.ob (uob U Y) = upMulOb x (uob U Y)) ∧
      (∀ f, UP.FitsArr U f → F.arr (uarr U f) = uarr U (fun i => (rep x i).id * f i)) :=
  desc_map
    (ob := fun Y => upMulOb x (uob U Y))
    (arr := fun f => uarr U (fun i => (rep x i).id * f i))
    (fun hy he => congrArg (fun z => upMulOb x z) ((data U C).ob_congr he))
    (fun hf he => (data U C).arr_congr (he.mono fun i hi => by rw [hi]))
    (fun {f} hf => by
      constructor
      · rw [(data U C).src_arr, show x = uob U (rep x) from (uob_rep x).symm, ← upMulOb_eq (fits_rep x) hf.src, uob_rep]
        exact (data U C).ob_congr (.of_forall fun i => Tensor.src_mul _ _)
      · rw [(data U C).tgt_arr, show x = uob U (rep x) from (uob_rep x).symm, ← upMulOb_eq (fits_rep x) hf.tgt, uob_rep]
        exact (data U C).ob_congr (.of_forall fun i => Tensor.tgt_mul _ _))
    (fun {Y} hy => by
      rw [show x = uob U (rep x) from (uob_rep x).symm, ← upMulOb_eq (fits_rep x) hy, uob_rep, ← (data U C).arr_id (fits_mul (fits_rep x) hy)]
      exact (data U C).arr_congr (.of_forall fun i => (Tensor.id_mul _ _).symm))
    (fun {f g} hf hg hp => by
      have hm : ∀ (a b : (∀ i, (C i).Arr)), (∀ᶠ i in (U : Filter ι), (a i).Par (b i)) →
          ∀ᶠ i in (U : Filter ι), (rep x i).id * (a i + b i) = (rep x i).id * a i + (rep x i).id * b i := by
        intro a b hab
        exact hab.mono fun i hi => by
          have hmul_eq : ∀ (f' : (C i).Arr), (rep x i).id * f' =
              Arr.comp (Tensor.braid f'.tgt (rep x i))
                (Arr.comp (f' * (rep x i).id) (Tensor.braid (rep x i) f'.src)) :=
            fun f' => by
              have hb_eq : Arr.comp (Tensor.braid (rep x i) f'.tgt) ((rep x i).id * f') =
                  Arr.comp (f' * (rep x i).id) (Tensor.braid (rep x i) f'.src) :=
                Tensor.braid_nat (rep x i).id f'
              rw [← hb_eq, ← arr_comp_assoc]
              have hbb : Arr.comp (Tensor.braid f'.tgt (rep x i)) (Tensor.braid (rep x i) f'.tgt) =
                  ((rep x i) * f'.tgt).id := Tensor.braid_braid f'.tgt (rep x i)
              rw [hbb]
              have hsrc : ((rep x i).id * f').tgt = (rep x i) * f'.tgt := Tensor.tgt_mul _ _
              rw [← hsrc, arr_comp_id_left]
          have hpar_m : (a i * (rep x i).id).Par (b i * (rep x i).id) :=
            ⟨by simp [Tensor.src_mul, hi.src], by simp [Tensor.tgt_mul, hi.tgt]⟩
          have hpar_r : (Arr.comp (a i * (rep x i).id) (Tensor.braid (rep x i) (a i).src)).Par
              (Arr.comp (b i * (rep x i).id) (Tensor.braid (rep x i) (a i).src)) :=
            ⟨rfl, hpar_m.tgt⟩
          have hbr_add : Arr.comp (Tensor.braid (a i).tgt (rep x i))
              (Arr.comp (a i * (rep x i).id) (Tensor.braid (rep x i) (a i).src) +
               Arr.comp (b i * (rep x i).id) (Tensor.braid (rep x i) (a i).src)) =
              Arr.comp (Tensor.braid (a i).tgt (rep x i))
                (Arr.comp (a i * (rep x i).id) (Tensor.braid (rep x i) (a i).src)) +
              Arr.comp (Tensor.braid (a i).tgt (rep x i))
                (Arr.comp (b i * (rep x i).id) (Tensor.braid (rep x i) (a i).src)) := by
            refine arr_ext rfl rfl fun z => ?_
            change (Tensor.braid (a i).tgt (rep x i))
                ((Arr.comp (a i * (rep x i).id) (Tensor.braid (rep x i) (a i).src) +
                  Arr.comp (b i * (rep x i).id) (Tensor.braid (rep x i) (a i).src)) z) = _
            rw [arr_add_apply_par hpar_r, map_add,
              arr_add_apply_par (f := Arr.comp (Tensor.braid (a i).tgt (rep x i))
                (Arr.comp (a i * (rep x i).id) (Tensor.braid (rep x i) (a i).src)))
                (g := Arr.comp (Tensor.braid (a i).tgt (rep x i))
                (Arr.comp (b i * (rep x i).id) (Tensor.braid (rep x i) (a i).src))) ⟨rfl, rfl⟩]
            rfl
          rw [hmul_eq (a i + b i), hmul_eq (a i), hmul_eq (b i)]
          have hs : (a i + b i).src = (a i).src := rfl
          have ht : (a i + b i).tgt = (a i).tgt := rfl
          rw [hs, ht, ← hi.src, ← hi.tgt, Tensor.addMul hi (rep x i).id,
            arr_add_comp_par hpar_m]
          exact hbr_add
      rw [← (data U C).arr_add (fitsArr_mul ⟨fits_rep x, fits_rep x⟩ hf) (fitsArr_mul ⟨fits_rep x, fits_rep x⟩ hg)]
      exact (data U C).arr_congr (hm f g hp))
    (fun {g f} hg hf hm => by
      rw [← (data U C).arr_comp (fitsArr_mul ⟨fits_rep x, fits_rep x⟩ hg) (fitsArr_mul ⟨fits_rep x, fits_rep x⟩ hf)]
      exact (data U C).arr_congr (hm.mono fun i hi => by
        have := Tensor.comp_mul_comp (f := (rep x i).id) (g := (rep x i).id) (h := g i) (k := f i) rfl hi
        rw [show Arr.comp (rep x i).id (rep x i).id = (rep x i).id from arr_comp_id_left] at this
        exact this))
    (fun hf => uarr_mul_iso ⟨fits_rep x, fits_rep x⟩ hf.1 (by
      have hid := (data U C).arr_id (fits_rep x)
      change uarr U (fun i => (rep x i).id) = (uob U (rep x)).id at hid
      rw [hid]; exact arr_id_iso _) ((arr_iso_iff_denom hf.1).mpr hf))

private def Rmap (x : (upSheet U C).Ob) : (upSheet U C).Map (upSheet U C) := (mapR x).choose
private def Lmap (x : (upSheet U C).Ob) : (upSheet U C).Map (upSheet U C) := (mapL x).choose

private instance instTotalRmap (x : (upSheet U C).Ob) : (Rmap x).Total := (mapR x).choose_spec.1
private instance instTotalLmap (x : (upSheet U C).Ob) : (Lmap x).Total := (mapL x).choose_spec.1

private lemma Rmap_ob (x y : (upSheet U C).Ob) : (Rmap x).ob y = upMulOb y x := by
  obtain ⟨Y, hy, rfl⟩ := (data U C).ob_lift y
  exact (mapR x).choose_spec.2.1 Y hy

private lemma Lmap_ob (x y : (upSheet U C).Ob) : (Lmap x).ob y = upMulOb x y := by
  obtain ⟨Y, hy, rfl⟩ := (data U C).ob_lift y
  exact (mapL x).choose_spec.2.1 Y hy

private lemma Rmap_arr {X : ∀ i, (C i).Ob} {f : ∀ i, (C i).Arr} (hx : UP.Fits U X) (hf : UP.FitsArr U f) :
    (Rmap (uob U X)).arr (uarr U f) = uarr U (fun i => f i * (X i).id) :=
  ((mapR (uob U X)).choose_spec.2.2 f hf).trans
    ((data U C).arr_congr ((rep_uob hx).mono fun i hi => by rw [hi]))

private lemma Lmap_arr {X : ∀ i, (C i).Ob} {f : ∀ i, (C i).Arr} (hx : UP.Fits U X) (hf : UP.FitsArr U f) :
    (Lmap (uob U X)).arr (uarr U f) = uarr U (fun i => (X i).id * f i) :=
  ((mapL (uob U X)).choose_spec.2.2 f hf).trans
    ((data U C).arr_congr ((rep_uob hx).mono fun i hi => by rw [hi]))

private def upMulArr (a b : (upSheet U C).Arr) : (upSheet U C).Arr :=
  Arr.comp ((Rmap b.tgt).arr a) ((Lmap a.src).arr b)

private lemma upArr_mul {f g : ∀ i, (C i).Arr} (hf : UP.FitsArr U f) (hg : UP.FitsArr U g) :
    uarr U (fun i => f i * g i) = upMulArr (uarr U f) (uarr U g) := by
  rw [upMulArr, (data U C).src_arr, (data U C).tgt_arr, Rmap_arr hg.tgt hf, Lmap_arr hf.src hg,
    ← (data U C).arr_comp (f := fun i => (f i).src.id * g i) (g := fun i => f i * (g i).tgt.id)
      (fitsArr_mul hf ⟨hg.tgt, hg.tgt⟩) (fitsArr_mul ⟨hf.src, hf.src⟩ hg)]
  exact (data U C).arr_congr (.of_forall fun i => by
    have := Tensor.comp_mul_comp (f := f i) (g := (f i).src.id) (h := (g i).tgt.id) (k := g i) rfl rfl
    simpa [arr_comp_id_left, arr_comp_id_right] using this)

private lemma up_interchange (a b : (upSheet U C).Arr) :
    Arr.comp ((Rmap b.tgt).arr a) ((Lmap a.src).arr b) =
    Arr.comp ((Lmap a.tgt).arr b) ((Rmap b.src).arr a) := by
  refine natural_extend (Rmap b.src) (Rmap b.tgt) (fun x => (Lmap x).arr b)
    (fun x => ⟨by rw [(Lmap x).src_arr, Lmap_ob, Rmap_ob],
               by rw [(Lmap x).tgt_arr, Lmap_ob, Rmap_ob]⟩) ?_ a
  intro f hf
  symm
  refine natural_extend (Lmap (uarr U f).src) (Lmap (uarr U f).tgt)
    (fun y => (Rmap y).arr (uarr U f))
    (fun y => ⟨by rw [(Rmap y).src_arr, Rmap_ob, Lmap_ob],
               by rw [(Rmap y).tgt_arr, Rmap_ob, Lmap_ob]⟩) ?_ b
  intro g hg
  rw [← upMulArr, ← upArr_mul hf hg, (data U C).src_arr, (data U C).tgt_arr,
    Rmap_arr hg.src hf, Lmap_arr hf.tgt hg,
    ← (data U C).arr_comp (f := fun i => f i * (g i).src.id) (g := fun i => (f i).tgt.id * g i)
      (fitsArr_mul ⟨hf.tgt, hf.tgt⟩ hg) (fitsArr_mul hf ⟨hg.src, hg.src⟩)]
  exact (data U C).arr_congr (.of_forall fun i => by
    have := Tensor.comp_mul_comp (f := (f i).tgt.id) (g := f i) (h := g i) (k := (g i).src.id) rfl rfl
    simpa [arr_comp_id_left, arr_comp_id_right] using this.symm)

private lemma upMulArr_src (a b : (upSheet U C).Arr) :
    (upMulArr a b).src = upMulOb a.src b.src := by
  change ((Lmap a.src).arr b).src = _; rw [(Lmap a.src).src_arr, Lmap_ob]

private lemma upMulArr_tgt (a b : (upSheet U C).Arr) :
    (upMulArr a b).tgt = upMulOb a.tgt b.tgt := by
  change ((Rmap b.tgt).arr a).tgt = _; rw [(Rmap b.tgt).tgt_arr, Rmap_ob]

private lemma upMulArr_iso {a b : (upSheet U C).Arr} (ha : a.Iso) (hb : b.Iso) :
    (upMulArr a b).Iso :=
  arr_iso_comp (map_iso_arr (Rmap b.tgt) ha) (map_iso_arr (Lmap a.src) hb)
    (by rw [(Lmap a.src).tgt_arr, (Rmap b.tgt).src_arr, Lmap_ob, Rmap_ob])

private lemma upMulArr_comp {a b c d : (upSheet U C).Arr} (h : a.tgt = c.src) (k : b.tgt = d.src) :
    Arr.comp (upMulArr c d) (upMulArr a b) = upMulArr (Arr.comp c a) (Arr.comp d b) := by
  unfold upMulArr
  change Arr.comp (Arr.comp ((Rmap d.tgt).arr c) ((Lmap c.src).arr d))
      (Arr.comp ((Rmap b.tgt).arr a) ((Lmap a.src).arr b)) =
    Arr.comp ((Rmap d.tgt).arr (Arr.comp c a)) ((Lmap a.src).arr (Arr.comp d b))
  rw [(Rmap d.tgt).arr_comp' c a h (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
      (Lmap a.src).arr_comp' d b k (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)]
  rw [← h, k, arr_comp_assoc, arr_comp_assoc,
      ← arr_comp_assoc (h := (Lmap a.tgt).arr d) (g := (Rmap d.src).arr a),
      ← up_interchange a d]
  simp only [arr_comp_assoc]

private lemma upMulArr_add {a b : (upSheet U C).Arr} (h : a.Par b) (c : (upSheet U C).Arr) :
    upMulArr (a + b) c = upMulArr a c + upMulArr b c := by
  unfold upMulArr
  have hs : (a + b).src = a.src := rfl
  rw [hs, h.src, (Rmap c.tgt).arr_add' a b h (Map.Total.all _) (Map.Total.all _),
    arr_add_comp_par ⟨by rw [(Rmap c.tgt).src_arr, (Rmap c.tgt).src_arr, h.src],
                      by rw [(Rmap c.tgt).tgt_arr, (Rmap c.tgt).tgt_arr, h.tgt]⟩]

private lemma upMulArr_id (x y : (upSheet U C).Ob) :
    (upMulOb x y).id = upMulArr x.id y.id := by
  unfold upMulArr
  change (upMulOb x y).id = Arr.comp ((Rmap y).arr x.id) ((Lmap x).arr y.id)
  rw [(Rmap y).arr_id' x (Map.Total.all _), (Lmap x).arr_id' y (Map.Total.all _), Rmap_ob, Lmap_ob]
  exact arr_comp_id_right.symm

private lemma upMulArr_assoc (a b c : (upSheet U C).Arr) :
    upMulArr (upMulArr a b) c = upMulArr a (upMulArr b c) := by
  have base : ∀ {f g h : ∀ i, (C i).Arr},
      UP.FitsArr U f → UP.FitsArr U g → UP.FitsArr U h →
      upMulArr (upMulArr (uarr U f) (uarr U g)) (uarr U h) =
      upMulArr (uarr U f) (upMulArr (uarr U g) (uarr U h)) := fun hf hg hh => by
    rw [← upArr_mul hf hg, ← upArr_mul hg hh, ← upArr_mul (fitsArr_mul hf hg) hh,
      ← upArr_mul hf (fitsArr_mul hg hh)]
    exact (data U C).arr_congr (.of_forall fun i => mul_assoc _ _ _)
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  obtain ⟨t, g, ht, hg, mt, et⟩ := exists_fraction b
  obtain ⟨u, h, hu, hh, mu, eu⟩ := exists_fraction c
  have his := (arr_iso_iff_denom hs.1).mpr hs
  have hit := (arr_iso_iff_denom ht.1).mpr ht
  have hiu := (arr_iso_iff_denom hu.1).mpr hu
  have hassoc_ob : ∀ x y z : (upSheet U C).Ob, upMulOb (upMulOb x y) z = upMulOb x (upMulOb y z) :=
    fun x y z => by
      obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
      obtain ⟨Y, hy, rfl⟩ := (data U C).ob_lift y
      obtain ⟨Z, hz, rfl⟩ := (data U C).ob_lift z
      rw [← upMulOb_eq hx hy, ← upMulOb_eq hy hz, ← upMulOb_eq (fits_mul hx hy) hz,
        ← upMulOb_eq hx (fits_mul hy hz)]
      exact (data U C).ob_congr (.of_forall fun i => mul_assoc _ _ _)
  have hsrc : (upMulArr (upMulArr (uarr U s) (uarr U t)) (uarr U u)).tgt =
      (upMulArr (upMulArr a b) c).src := by
    simp only [upMulArr_tgt, upMulArr_src, ms, mt, mu]
  apply arr_epi_cancel (upMulArr_iso (upMulArr_iso his hit) hiu).2 hsrc
    (by simp only [upMulArr_tgt, upMulArr_src, ms, mt, mu, hassoc_ob])
    (by simp only [upMulArr_tgt, hassoc_ob])
  rw [upMulArr_comp (by simp only [upMulArr_tgt, upMulArr_src, ms, mt]) mu,
      upMulArr_comp ms mt, es, et, eu,
      base hs.1 ht.1 hu.1,
      upMulArr_comp ms (by simp only [upMulArr_tgt, upMulArr_src, mt, mu]),
      upMulArr_comp mt mu, es, et, eu]
  exact base hf hg hh

private lemma upMulArr_one (a : (upSheet U C).Arr) :
    upMulArr a upOneArr = a := by
  have hf1 : UP.FitsArr U (C := C) (fun _ => (1 : (C _).Arr)) :=
    ⟨fits_congr (fits_one (U := U) (C := C)) (.of_forall fun i => by change (1 : (C i).Ob) = (1 : (C i).Arr).src; rw [← Tensor.id_one]; rfl),
     fits_congr (fits_one (U := U) (C := C)) (.of_forall fun i => by change (1 : (C i).Ob) = (1 : (C i).Arr).tgt; rw [← Tensor.id_one]; rfl)⟩
  induction a using arr_induction with
  | base f hf =>
    have hu : uarr U (C := C) (fun _ => 1) = upOneArr := by
      have hid := (data U C).arr_id (fits_one (U := U) (C := C))
      change uarr U (fun _ => (1 : (C _).Ob).id) = upOneOb.id at hid
      rw [upOneArr, ← hid]
      exact (data U C).arr_congr (.of_forall fun _ => Tensor.id_one.symm)
    rw [← hu, ← upArr_mul hf hf1]
    exact (data U C).arr_congr (.of_forall fun _ => mul_one _)
  | step a s i m hs has =>
    have hmul_one : ∀ x : (upSheet U C).Ob, upMulOb x upOneOb = x := fun x => by
      obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
      rw [upOneOb, ← upMulOb_eq hx fits_one]
      exact (data U C).ob_congr (.of_forall fun _ => mul_one _)
    apply arr_epi_cancel (f := upMulArr a upOneArr) (g := a) i.2
      (by rw [upMulArr_src, upOneArr, show upOneOb.id.src = upOneOb from rfl, hmul_one]; exact m) m
      (by rw [upMulArr_tgt, upOneArr, show upOneOb.id.tgt = upOneOb from rfl, hmul_one])
    calc Arr.comp (upMulArr a upOneArr) s
        = Arr.comp (upMulArr a upOneArr) (upMulArr s upOneArr) := by rw [hs]
      _ = upMulArr (Arr.comp a s) (Arr.comp upOneArr upOneArr) := upMulArr_comp m rfl
      _ = Arr.comp a s := by rw [show Arr.comp upOneArr upOneArr = upOneArr from arr_comp_id_right, has]

private lemma upOneArr_mul (a : (upSheet U C).Arr) :
    upMulArr upOneArr a = a := by
  have hf1 : UP.FitsArr U (C := C) (fun _ => (1 : (C _).Arr)) :=
    ⟨fits_congr (fits_one (U := U) (C := C)) (.of_forall fun i => by change (1 : (C i).Ob) = (1 : (C i).Arr).src; rw [← Tensor.id_one]; rfl),
     fits_congr (fits_one (U := U) (C := C)) (.of_forall fun i => by change (1 : (C i).Ob) = (1 : (C i).Arr).tgt; rw [← Tensor.id_one]; rfl)⟩
  induction a using arr_induction with
  | base f hf =>
    have hu : uarr U (C := C) (fun _ => 1) = upOneArr := by
      have hid := (data U C).arr_id (fits_one (U := U) (C := C))
      change uarr U (fun _ => (1 : (C _).Ob).id) = upOneOb.id at hid
      rw [upOneArr, ← hid]
      exact (data U C).arr_congr (.of_forall fun _ => Tensor.id_one.symm)
    rw [← hu, ← upArr_mul hf1 hf]
    exact (data U C).arr_congr (.of_forall fun _ => one_mul _)
  | step a s i m hs has =>
    have hone_mul : ∀ x : (upSheet U C).Ob, upMulOb upOneOb x = x := fun x => by
      obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
      rw [upOneOb, ← upMulOb_eq fits_one hx]
      exact (data U C).ob_congr (.of_forall fun _ => one_mul _)
    apply arr_epi_cancel (f := upMulArr upOneArr a) (g := a) i.2
      (by rw [upMulArr_src, upOneArr, show upOneOb.id.src = upOneOb from rfl, hone_mul]; exact m) m
      (by rw [upMulArr_tgt, upOneArr, show upOneOb.id.tgt = upOneOb from rfl, hone_mul])
    calc Arr.comp (upMulArr upOneArr a) s
        = Arr.comp (upMulArr upOneArr a) (upMulArr upOneArr s) := by rw [hs]
      _ = upMulArr (Arr.comp upOneArr upOneArr) (Arr.comp a s) := upMulArr_comp rfl m
      _ = Arr.comp a s := by rw [show Arr.comp upOneArr upOneArr = upOneArr from arr_comp_id_right, has]

private def upBraid (x y : (upSheet U C).Ob) : (upSheet U C).Arr :=
  uarr U (fun i => Tensor.braid (rep x i) (rep y i))

private lemma upArr_braid {X Y : ∀ i, (C i).Ob} (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    uarr U (fun i => Tensor.braid (X i) (Y i)) = upBraid (uob U X) (uob U Y) :=
  ((data U C).arr_congr (((rep_uob hx).and (rep_uob hy)).mono fun i ⟨h1, h2⟩ => by
    rw [h1, h2])).symm

private lemma upBraid_on (x y : (upSheet U C).Ob) :
    Arr.On (upBraid x y) (upMulOb x y) (upMulOb y x) := by
  obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
  obtain ⟨Y, hy, rfl⟩ := (data U C).ob_lift y
  have h1 : (upBraid (uob U X) (uob U Y)).src = upMulOb (uob U X) (uob U Y) := by
    rw [← upArr_braid hx hy, ← upMulOb_eq hx hy]
    have hs := (data U C).src_arr (fun i => Tensor.braid (X i) (Y i))
    exact hs.trans ((data U C).ob_congr (.of_forall fun i => (Tensor.braid_on _ _).src))
  have h2 : (upBraid (uob U X) (uob U Y)).tgt = upMulOb (uob U Y) (uob U X) := by
    rw [← upArr_braid hx hy, ← upMulOb_eq hy hx]
    have ht := (data U C).tgt_arr (fun i => Tensor.braid (X i) (Y i))
    exact ht.trans ((data U C).ob_congr (.of_forall fun i => (Tensor.braid_on _ _).tgt))
  exact ⟨h1, h2⟩

private lemma fits_braid {X Y : ∀ i, (C i).Ob} (hx : UP.Fits U X) (hy : UP.Fits U Y) :
    UP.FitsArr U (fun i => Tensor.braid (X i) (Y i)) :=
  ⟨fits_congr (fits_mul hx hy) (.of_forall fun i => (Tensor.braid_on (X i) (Y i)).src.symm),
   fits_congr (fits_mul hy hx) (.of_forall fun i => (Tensor.braid_on (X i) (Y i)).tgt.symm)⟩

def instUPTensor : (upSheet U C).Tensor :=
  letI : Monoid (upSheet U C).Ob :=
    { one := upOneOb
      mul := upMulOb
      one_mul := fun x => by
        obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
        change upMulOb upOneOb (uob U X) = uob U X
        rw [upOneOb, ← upMulOb_eq fits_one hx]
        exact (data U C).ob_congr (.of_forall fun _ => one_mul _)
      mul_one := fun x => by
        obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
        change upMulOb (uob U X) upOneOb = uob U X
        rw [upOneOb, ← upMulOb_eq hx fits_one]
        exact (data U C).ob_congr (.of_forall fun _ => mul_one _)
      mul_assoc := fun x y z => by
        obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
        obtain ⟨Y, hy, rfl⟩ := (data U C).ob_lift y
        obtain ⟨Z, hz, rfl⟩ := (data U C).ob_lift z
        change upMulOb (upMulOb (uob U X) (uob U Y)) (uob U Z) = upMulOb (uob U X) (upMulOb (uob U Y) (uob U Z))
        rw [← upMulOb_eq hx hy, ← upMulOb_eq hy hz, ← upMulOb_eq (fits_mul hx hy) hz,
          ← upMulOb_eq hx (fits_mul hy hz)]
        exact (data U C).ob_congr (.of_forall fun _ => mul_assoc _ _ _) }
  letI : Monoid (upSheet U C).Arr :=
    { one := upOneArr
      mul := upMulArr
      one_mul := upOneArr_mul
      mul_one := upMulArr_one
      mul_assoc := upMulArr_assoc }
  { braid := upBraid
    src_mul := upMulArr_src
    tgt_mul := upMulArr_tgt
    id_one := rfl
    id_mul := upMulArr_id
    comp_mul_comp := fun h k => (upMulArr_comp h k).symm
    addMul := upMulArr_add
    braid_on := upBraid_on
    braid_braid := fun x y => by
      obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
      obtain ⟨Y, hy, rfl⟩ := (data U C).ob_lift y
      change Arr.comp (upBraid (uob U X) (uob U Y)) (upBraid (uob U Y) (uob U X)) = (upMulOb (uob U Y) (uob U X)).id
      rw [← upArr_braid hx hy, ← upArr_braid hy hx, ← upMulOb_eq hy hx,
        ← (data U C).arr_comp (f := fun i => Tensor.braid (Y i) (X i))
          (g := fun i => Tensor.braid (X i) (Y i)) (fits_braid hx hy) (fits_braid hy hx),
        ← (data U C).arr_id (fits_mul hy hx)]
      exact (data U C).arr_congr (.of_forall fun i => Tensor.braid_braid (X i) (Y i))
    braid_nat := fun a b => by
      have base : ∀ {f g : ∀ i, (C i).Arr}, UP.FitsArr U f → UP.FitsArr U g →
          Arr.comp (upBraid (uarr U f).tgt (uarr U g).tgt) (upMulArr (uarr U f) (uarr U g)) =
          Arr.comp (upMulArr (uarr U g) (uarr U f)) (upBraid (uarr U f).src (uarr U g).src) :=
        fun {f g} hf hg => by
          have ht1 : (uarr U f).tgt = uob U (fun i => (f i).tgt) := (data U C).tgt_arr _
          have ht2 : (uarr U g).tgt = uob U (fun i => (g i).tgt) := (data U C).tgt_arr _
          have hs1 : (uarr U f).src = uob U (fun i => (f i).src) := (data U C).src_arr _
          have hs2 : (uarr U g).src = uob U (fun i => (g i).src) := (data U C).src_arr _
          rw [ht1, ht2, hs1, hs2,
            ← upArr_braid hf.tgt hg.tgt, ← upArr_braid hf.src hg.src,
            ← upArr_mul hf hg, ← upArr_mul hg hf,
            ← (data U C).arr_comp (f := fun i => f i * g i) (g := fun i => Tensor.braid (f i).tgt (g i).tgt)
              (fits_braid hf.tgt hg.tgt) (fitsArr_mul hf hg),
            ← (data U C).arr_comp (f := fun i => Tensor.braid (f i).src (g i).src) (g := fun i => g i * f i)
              (fitsArr_mul hg hf) (fits_braid hf.src hg.src)]
          exact (data U C).arr_congr (.of_forall fun i => Tensor.braid_nat _ _)
      obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
      obtain ⟨t, g, ht, hg, mt, et⟩ := exists_fraction b
      have his := (arr_iso_iff_denom hs.1).mpr hs
      have hit := (arr_iso_iff_denom ht.1).mpr ht
      have hst := base hs.1 ht.1
      rw [ms, mt] at hst
      change Arr.comp (upBraid a.tgt b.tgt) (upMulArr a b) = Arr.comp (upMulArr b a) (upBraid a.src b.src)
      apply arr_epi_cancel (upMulArr_iso his hit).2
        (by rw [upMulArr_tgt, show ((upBraid a.tgt b.tgt).comp (upMulArr a b)).src = (upMulArr a b).src from rfl, upMulArr_src, ms, mt])
        (by rw [upMulArr_tgt, show ((upMulArr b a).comp (upBraid a.src b.src)).src = (upBraid a.src b.src).src from rfl, (upBraid_on a.src b.src).src, ms, mt])
        (by rw [show ((upBraid a.tgt b.tgt).comp (upMulArr a b)).tgt = (upBraid a.tgt b.tgt).tgt from rfl, (upBraid_on a.tgt b.tgt).tgt, show ((upMulArr b a).comp (upBraid a.src b.src)).tgt = (upMulArr b a).tgt from rfl, upMulArr_tgt])
      calc Arr.comp (Arr.comp (upBraid a.tgt b.tgt) (upMulArr a b)) (upMulArr (uarr U s) (uarr U t))
          = Arr.comp (upBraid a.tgt b.tgt) (upMulArr (Arr.comp a (uarr U s)) (Arr.comp b (uarr U t))) := by
            rw [arr_comp_assoc, upMulArr_comp ms mt]
        _ = Arr.comp (upBraid (uarr U f).tgt (uarr U g).tgt) (upMulArr (uarr U f) (uarr U g)) := by
            have ht1 : (uarr U f).tgt = a.tgt := by rw [← es]; rfl
            have ht2 : (uarr U g).tgt = b.tgt := by rw [← et]; rfl
            rw [es, et, ht1, ht2]
        _ = Arr.comp (upMulArr (uarr U g) (uarr U f)) (upBraid (uarr U f).src (uarr U g).src) :=
            base hf hg
        _ = Arr.comp (upMulArr (Arr.comp b (uarr U t)) (Arr.comp a (uarr U s)))
              (upBraid (uarr U s).src (uarr U t).src) := by
            have hs1 : (uarr U f).src = (uarr U s).src := by rw [← es]; rfl
            have hs2 : (uarr U g).src = (uarr U t).src := by rw [← et]; rfl
            rw [es, et, hs1, hs2]
        _ = Arr.comp (upMulArr b a) (Arr.comp (upMulArr (uarr U t) (uarr U s))
              (upBraid (uarr U s).src (uarr U t).src)) := by
            rw [← upMulArr_comp mt ms, arr_comp_assoc]
        _ = Arr.comp (upMulArr b a) (Arr.comp (upBraid a.src b.src) (upMulArr (uarr U s) (uarr U t))) := by
            rw [← hst]
        _ = Arr.comp (Arr.comp (upMulArr b a) (upBraid a.src b.src)) (upMulArr (uarr U s) (uarr U t)) :=
            arr_comp_assoc.symm
    braid_mul := fun x y z => by
      obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
      obtain ⟨Y, hy, rfl⟩ := (data U C).ob_lift y
      obtain ⟨Z, hz, rfl⟩ := (data U C).ob_lift z
      change upBraid (upMulOb (uob U X) (uob U Y)) (uob U Z) =
        Arr.comp (upMulArr (upBraid (uob U X) (uob U Z)) (uob U Y).id)
          (upMulArr (uob U X).id (upBraid (uob U Y) (uob U Z)))
      rw [← upMulOb_eq hx hy, ← upArr_braid (fits_mul hx hy) hz,
        ← upArr_braid hx hz, ← upArr_braid hy hz,
        ← (data U C).arr_id hx, ← (data U C).arr_id hy,
        ← upArr_mul (fits_braid hx hz) ⟨hy, hy⟩,
        ← upArr_mul ⟨hx, hx⟩ (fits_braid hy hz),
        ← (data U C).arr_comp (f := fun i => (X i).id * Tensor.braid (Y i) (Z i))
          (g := fun i => Tensor.braid (X i) (Z i) * (Y i).id)
          (fitsArr_mul (fits_braid hx hz) ⟨hy, hy⟩)
          (fitsArr_mul ⟨hx, hx⟩ (fits_braid hy hz))]
      exact (data U C).arr_congr (.of_forall fun i => Tensor.braid_mul (X i) (Y i) (Z i)) }

end Tensor


section LinearUP

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {C : ι → Sheet} [∀ i, (C i).Length] [∀ i, (C i).Tensor] [∀ i, HalfProductLength (C i)] [∀ i, (C i).Reg] {K : Type*} [Field K] [∀ i, (C i).Linear K]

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

private def upScaOb (a : K) (x : (upSheet U C).Ob) : (upSheet U C).Arr :=
  let X := ((data U C).ob_lift x).choose
  uarr U (fun i => (X i).sca a)

private lemma upScaOb_eq (a : K) {X : ∀ i, (C i).Ob} (hx : UP.Fits U X) :
    upScaOb (U := U) (C := C) a (uob U X) = uarr U (fun i => (X i).sca a) := by
  unfold upScaOb
  let Y := ((data U C).ob_lift (uob U X)).choose
  have hY : UP.Fits U Y ∧ uob U Y = uob U X := ((data U C).ob_lift (uob U X)).choose_spec
  have heq : ∀ᶠ i in (U : Filter ι), Y i = X i := (data U C).ob_reflect hY.1 hx hY.2
  change uarr U (fun i => (Y i).sca a) = uarr U (fun i => (X i).sca a)
  exact (data U C).arr_congr (heq.mono fun i hi => by rw [hi])

private lemma upScaOb_on (a : K) (x : (upSheet U C).Ob) :
    Arr.On (upScaOb (U := U) (C := C) a x) x x := by
  obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
  rw [upScaOb_eq a hx]
  refine ⟨?_, ?_⟩
  · rw [(data U C).src_arr]
    exact (data U C).ob_congr (.of_forall fun i => ((Linear.scalar a).on (X i)).src)
  · rw [(data U C).tgt_arr]
    exact (data U C).ob_congr (.of_forall fun i => ((Linear.scalar a).on (X i)).tgt)

private lemma fitsArr_sca (a : K) {X : ∀ i, (C i).Ob} (hx : UP.Fits U X) :
    UP.FitsArr U (fun i => (X i).sca a) := by
  obtain ⟨b, hb⟩ := hx
  exact ⟨⟨b, hb.mono fun i hi => by change ((Linear.scalar a).app (X i)).src.rk ≤ b; rw [((Linear.scalar a).on (X i)).src]; exact hi⟩,
         ⟨b, hb.mono fun i hi => by change ((Linear.scalar a).app (X i)).tgt.rk ≤ b; rw [((Linear.scalar a).on (X i)).tgt]; exact hi⟩⟩

def instUPLinear : (upSheet U C).Linear K where
  scalar a :=
    { app := upScaOb (U := U) (C := C) a
      on := upScaOb_on a
      natural := fun f => by
        have h := natural_extend (U := U) (C := C) (upIdMap (upSheet U C)) (upIdMap (upSheet U C))
          (upScaOb a) (upScaOb_on a) (fun g hg => by
            change Arr.comp (uarr U g) (upScaOb a (uarr U g).src) =
                   Arr.comp (upScaOb a (uarr U g).tgt) (uarr U g)
            rw [(data U C).src_arr, (data U C).tgt_arr,
                upScaOb_eq a hg.src, upScaOb_eq a hg.tgt,
                ← (data U C).arr_comp hg (fitsArr_sca a hg.src),
                ← (data U C).arr_comp (fitsArr_sca a hg.tgt) hg]
            exact (data U C).arr_congr (.of_forall fun i => (Linear.scalar a).natural (g i))) f
        exact h
      stable := fun x V hV => by
        obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
        obtain ⟨A, hA, rfl⟩ := (data U C).cut_lift V
        let B : ∀ i, (C i).Cut := fun i => A i ⊓ (X i).full
        have hB : UP.FitsCut U B :=
          UP.FitsCut.mono hA (.of_forall fun _ => inf_le_left)
        have hBeq : ucut U B = ucut U A := by
          change (data U C).cut (fun i => A i ⊓ (X i).full) = ucut U A
          rw [(data U C).cut_inf hA (UP.FitsCut.full hx), (data U C).cut_full hx]
          exact inf_of_le_left hV
        change (upScaOb a (uob U X)).map (ucut U A) ≤ ucut U A
        rw [upScaOb_eq a hx, ← hBeq, ← (data U C).cut_map (fitsArr_sca a hx) hB]
        have hmap_fits : UP.FitsCut U (fun i => ((X i).sca a).map (B i)) :=
          UP.FitsCut.mono hB (.of_forall fun i => (Linear.scalar a).stable (X i) (B i) inf_le_right)
        have hinf : ucut U (fun i => ((X i).sca a).map (B i)) ⊓ ucut U B =
            ucut U (fun i => ((X i).sca a).map (B i)) := by
          rw [← (data U C).cut_inf hmap_fits hB]
          exact (data U C).cut_congr (.of_forall fun i =>
            inf_of_le_left ((Linear.scalar a).stable (X i) (B i) inf_le_right))
        change ucut U (fun i => ((X i).sca a).map (B i)) ≤ ucut U B
        rw [← hinf]
        exact inf_le_right }
  add x a b := by
    obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
    change upScaOb (a + b) (uob U X) = upScaOb a (uob U X) + upScaOb b (uob U X)
    rw [upScaOb_eq (a + b) hx, upScaOb_eq a hx, upScaOb_eq b hx,
        ← (data U C).arr_add (fitsArr_sca a hx) (fitsArr_sca b hx)]
    exact (data U C).arr_congr (.of_forall fun i => Linear.add (X i) a b)
  mul x a b := by
    obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
    change upScaOb (a * b) (uob U X) = Arr.comp (upScaOb a (uob U X)) (upScaOb b (uob U X))
    rw [upScaOb_eq (a * b) hx, upScaOb_eq a hx, upScaOb_eq b hx,
        ← (data U C).arr_comp (fitsArr_sca a hx) (fitsArr_sca b hx)]
    exact (data U C).arr_congr (.of_forall fun i => Linear.mul (X i) a b)
  one x := by
    obtain ⟨X, hx, rfl⟩ := (data U C).ob_lift x
    change upScaOb 1 (uob U X) = (uob U X).id
    rw [upScaOb_eq 1 hx, ← (data U C).arr_id hx]
    exact (data U C).arr_congr (.of_forall fun i => Linear.one (X i))

end LinearUP

end UPP

end Conjectures.Cuts.WordGridUPT
