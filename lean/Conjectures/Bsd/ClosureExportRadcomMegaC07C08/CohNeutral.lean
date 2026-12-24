import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC06Faithful

/-!
Wide subcategories, neutral bundle sheet `Coh.N`, generic fiber functor
`Coh.νη`, tensor/length/ranked/product-length instances on `Coh.N`, and
restriction `Coh.Strong.n` of strong morphisms to neutral bundles.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C03/Slope/{Narrow,NarrowTensor,Balanced,Semi,Neutral,NeutralTensor,NarrowMap}.lean,
C03/Strong/N.lean, HeckeWeil/AR/Strike.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ## 1. Minimal `Arr`/`Ob`/`Charge` lemmas over `C03V2` -/

lemma arr_ext {D : Sheet} {f g : D.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (hr : ∀ x, f x = g x) : f = g := by
  cases f with | mk fs ft fr fg =>
  cases g with | mk gs gt gr gg =>
  simp only at hs ht
  subst hs ht
  congr 1
  ext x
  exact hr x

lemma arr_comp_id_left {D : Sheet} {f : D.Arr} : Arr.comp f.tgt.id f = f :=
  arr_ext rfl rfl fun x => D.pr_self f.tgt (D.tgt_rule f.good x)

lemma arr_comp_id_right {D : Sheet} {f : D.Arr} : Arr.comp f f.src.id = f :=
  arr_ext rfl rfl fun x => D.src_rule f.good x

lemma arr_comp_assoc {D : Sheet} {h g f : D.Arr} :
    Arr.comp (Arr.comp h g) f = Arr.comp h (Arr.comp g f) :=
  arr_ext rfl rfl fun _ => rfl

lemma arr_add_apply_par {D : Sheet} {f g : D.Arr} (hp : f.Par g) (x : D.El) :
    (f + g) x = f x + g x := by
  change f.run x + D.pr f.tgt (g.run (D.pr f.src x)) = f.run x + g.run x
  rw [hp.src, D.src_rule g.good x, hp.tgt, D.pr_self g.tgt (D.tgt_rule g.good x)]

lemma arr_add_comp_par {D : Sheet} {f g h : D.Arr} (hp : f.Par g) :
    Arr.comp (f + g) h = Arr.comp f h + Arr.comp g h :=
  arr_ext rfl rfl fun x =>
    (arr_add_apply_par hp (h x)).trans
      (arr_add_apply_par (f := Arr.comp f h) (g := Arr.comp g h) ⟨rfl, hp.tgt⟩ x).symm

lemma ob_incl_tgt {C : Sheet} [C.Reg] (X : C.Ob) (U : C.Cut) : (X.incl U).tgt = X :=
  Reg.incl_tgt X (U ⊓ X.full) inf_le_right

lemma ob_incl_mono {C : Sheet} [C.Reg] (X : C.Ob) (U : C.Cut) : (X.incl U).Mono :=
  Reg.incl_mono X (U ⊓ X.full) inf_le_right

lemma ob_incl_im {C : Sheet} [C.Reg] (X : C.Ob) (U : C.Cut) : (X.incl U).im = U ⊓ X.full :=
  Reg.incl_im X (U ⊓ X.full) inf_le_right

lemma ob_proj_src {C : Sheet} [C.Coker] (X : C.Ob) (U : C.Cut) : (X.proj U).src = X :=
  Coker.proj_src X (U ⊓ X.full) inf_le_right

lemma ob_proj_epi {C : Sheet} [C.Coker] (X : C.Ob) (U : C.Cut) : (X.proj U).Epi :=
  Coker.proj_epi X (U ⊓ X.full) inf_le_right

lemma ob_proj_ker {C : Sheet} [C.Coker] (X : C.Ob) (U : C.Cut) : (X.proj U).ker = U ⊓ X.full :=
  Coker.proj_ker X (U ⊓ X.full) inf_le_right

lemma arr_map_inf_src {C : Sheet} (f : C.Arr) (U : C.Cut) :
    f.map (U ⊓ f.src.full) = f.map U := by
  apply Cut.sg_injective
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨C.pr f.src x, ⟨C.adm_closed U.adm f.src x hx, C.pr_mem f.src x⟩, C.src_rule f.good x⟩

lemma arr_comap_inf_tgt {C : Sheet} (f : C.Arr) (U : C.Cut) :
    f.comap (U ⊓ f.tgt.full) = f.comap U := by
  apply Cut.sg_injective
  ext x
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, C.tgt_rule f.good x⟩⟩

lemma arr_im_comp {C : Sheet} (g f : C.Arr) : (Arr.comp g f).im = g.map f.im := by
  apply Cut.sg_injective
  ext y
  change (∃ x ∈ f.src.full, g (f x) = y) ↔ ∃ z ∈ f.im, g z = y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

lemma arr_ker_comp {C : Sheet} {g f : C.Arr} (mid : f.tgt = g.src) :
    (Arr.comp g f).ker = f.comap g.ker := by
  apply Cut.sg_injective
  ext x
  change (x ∈ f.src.full ∧ g (f x) = 0) ↔
    (x ∈ f.src.full ∧ f x ∈ g.src.full ∧ g (f x) = 0)
  constructor
  · rintro ⟨hx, hz⟩
    exact ⟨hx, mid ▸ C.tgt_rule f.good x, hz⟩
  · rintro ⟨hx, _, hz⟩
    exact ⟨hx, hz⟩

lemma arr_map_comap {C : Sheet} (f : C.Arr) (V : C.Cut) :
    f.map (f.comap V) = f.im ⊓ V := by
  apply Cut.sg_injective
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hy⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩

lemma arr_comap_map {C : Sheet} (f : C.Arr) (U : C.Cut) :
    f.comap (f.map U) = f.ker ⊔ (U ⊓ f.src.full) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨w, hw, hw'⟩ := hx.2
    have hwf : C.pr f.src w ∈ U ⊓ f.src.full :=
      ⟨C.adm_closed U.adm f.src w hw, C.pr_mem f.src w⟩
    refine AddSubgroup.mem_sup.mpr ⟨x - C.pr f.src w, ⟨f.src.full.sg.sub_mem hx.1 (C.pr_mem f.src w), ?_⟩,
      C.pr f.src w, hwf, sub_add_cancel _ _⟩
    change f.run (x - C.pr f.src w) = 0
    rw [map_sub, C.src_rule f.good w, hw', sub_self]
  · refine sup_le ?_ ?_
    · intro x hx
      exact ⟨hx.1, ⟨0, U.sg.zero_mem, by rw [map_zero, hx.2]⟩⟩
    · intro x hx
      exact ⟨hx.2, ⟨x, hx.1, rfl⟩⟩

lemma inf_full_ne' {C : Sheet} {X Y : C.Ob} {U : C.Cut} (hu : U ≤ X.full) (hne : X ≠ Y) :
    U ⊓ Y.full = ⊥ := by
  apply Cut.sg_injective
  ext x
  constructor
  · rintro ⟨hxU, hxY⟩
    have hxX : x ∈ X.full := hu hxU
    have eX : C.pr X x = x := C.pr_self X hxX
    rw [← eX, C.pr_ne hne hxY]
    rfl
  · rintro rfl
    exact ⟨U.sg.zero_mem, Y.full.sg.zero_mem⟩

lemma sup_inf_full_distrib' {C : Sheet} (U V : C.Cut) (X : C.Ob) :
    (U ⊔ V) ⊓ X.full = (U ⊓ X.full) ⊔ (V ⊓ X.full) := by
  apply le_antisymm
  · rintro x ⟨hsup, hx⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hsup
    have hpr : C.pr X (a + b) = a + b := C.pr_self X hx
    refine AddSubgroup.mem_sup.mpr ⟨C.pr X a, ⟨C.adm_closed U.adm X a ha, C.pr_mem X a⟩,
      C.pr X b, ⟨C.adm_closed V.adm X b hb, C.pr_mem X b⟩, ?_⟩
    rw [← map_add, hpr]
  · exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)

/-! ## 2. Wide subcategories (`C03/Slope/Narrow.lean`, `NarrowTensor.lean`) -/

class Wide {C : Sheet} [C.Ab] (P : C.Ob → Prop) : Prop where
  zero : P 0
  plus {X Y : C.Ob} : P X → P Y → P (HasPlus.plus X Y)
  kernel (f : C.Arr) : P f.src → P f.tgt → P (f.src.sub f.ker)
  cokernel (f : C.Arr) : P f.src → P f.tgt → P (f.tgt.quot f.im)

class WideTensor {C : Sheet} [C.Tensor] (P : C.Ob → Prop) : Prop where
  one : P 1
  mul {X Y : C.Ob} : P X → P Y → P (X * Y)

class WideTag {C : Sheet} [C.Tensor] [C.Tag] (P : C.Ob → Prop) : Prop where
  tag {X : C.Ob} : P X → ∀ r : ℝ, P (X.tag r)

structure CutNarrow {C : Sheet} [C.Ab] (P : C.Ob → Prop) (U : C.Cut) : Prop where
  out (X : C.Ob) : ¬ P X → U ⊓ X.full = ⊥
  sub {X : C.Ob} : P X → P (X.sub U)

private lemma incl_restrict {C : Sheet} [C.Reg] (X : C.Ob) (U : C.Cut) :
    X.incl (U ⊓ X.full) = X.incl U := by
  unfold Ob.incl
  congr 1
  exact inf_of_le_left inf_le_right

private lemma proj_restrict {C : Sheet} [C.Coker] (X : C.Ob) (U : C.Cut) :
    X.proj (U ⊓ X.full) = X.proj U := by
  unfold Ob.proj
  congr 1
  exact inf_of_le_left inf_le_right

lemma Wide.sub_iff_quot {C : Sheet} [C.Ab] {P : C.Ob → Prop} [Wide P]
    {X : C.Ob} {U : C.Cut} (p : P X) : P (X.sub U) ↔ P (X.quot U) := by
  constructor
  · intro h
    have hc := Wide.cokernel (P := P) (X.incl U) h (by rwa [ob_incl_tgt])
    rwa [ob_incl_tgt, ob_incl_im, Ob.quot, proj_restrict] at hc
  · intro h
    have hk := Wide.kernel (P := P) (X.proj U) (by rwa [ob_proj_src]) h
    rwa [ob_proj_src, ob_proj_ker, Ob.sub, incl_restrict] at hk

lemma CutNarrow.quot {C : Sheet} [C.Ab] {P : C.Ob → Prop} [Wide P]
    {X : C.Ob} {U : C.Cut} (h : CutNarrow P U) (p : P X) : P (X.quot U) :=
  (Wide.sub_iff_quot p).mp (h.sub p)

lemma CutNarrow.bot {C : Sheet} [C.Ab] {P : C.Ob → Prop} [Wide P] :
    CutNarrow P (⊥ : C.Cut) where
  out _ _ := bot_inf_eq _
  sub {X} p := by
    have hk := Wide.kernel (P := P) X.id p p
    have hsrc : X.id.src = X := rfl
    have hker : X.id.ker = ⊥ := by
      apply Cut.sg_injective
      ext x
      constructor
      · intro h
        have hx : x ∈ X.full := h.1
        have hz : C.pr X x = 0 := h.2
        rw [C.pr_self X hx] at hz
        exact hz
      · rintro rfl
        exact ⟨X.full.sg.zero_mem, map_zero _⟩
    rw [hker, hsrc] at hk
    exact hk

lemma cutNarrow_iff {C : Sheet} [C.Ab] {P : C.Ob → Prop} [Wide P]
    {X : C.Ob} {U : C.Cut} (p : P X) (hu : U ≤ X.full) :
    CutNarrow P U ↔ P (X.sub U) := by
  refine ⟨fun h => h.sub p, fun h => ⟨?_, ?_⟩⟩
  · intro Y hn
    exact inf_full_ne' hu (by rintro rfl; exact hn p)
  · intro Y q
    by_cases e : X = Y
    · subst Y; exact h
    · have hsub : Y.sub (U ⊓ Y.full) = Y.sub U := congrArg Arr.src (incl_restrict Y U)
      rw [← hsub, inf_full_ne' hu e]
      exact (CutNarrow.bot (P := P)).sub q

lemma CutNarrow.full {C : Sheet} [C.Ab] {P : C.Ob → Prop} [Wide P]
    {X : C.Ob} (p : P X) : CutNarrow P X.full := by
  rw [cutNarrow_iff p le_rfl]
  have hk := Wide.kernel (P := P) (X.zero X) p p
  have hsrc : (X.zero X).src = X := rfl
  have hker : (X.zero X).ker = X.full := by
    apply Cut.sg_injective
    ext x
    exact ⟨fun h => h.1, fun hx => ⟨hx, rfl⟩⟩
  rw [hker, hsrc] at hk
  exact hk

lemma CutNarrow.im {C : Sheet} [C.Ab] {P : C.Ob → Prop} [Wide P]
    (f : C.Arr) (ps : P f.src) (pt : P f.tgt) : CutNarrow P f.im := by
  rw [cutNarrow_iff pt f.im_le_full, Wide.sub_iff_quot pt]
  exact Wide.cokernel f ps pt

lemma CutNarrow.ker {C : Sheet} [C.Ab] {P : C.Ob → Prop} [Wide P]
    (f : C.Arr) (ps : P f.src) (pt : P f.tgt) : CutNarrow P f.ker := by
  rw [cutNarrow_iff ps f.ker_le_full]
  exact Wide.kernel f ps pt

lemma CutNarrow.map {C : Sheet} [C.Ab] {P : C.Ob → Prop} [Wide P]
    {U : C.Cut} (h : CutNarrow P U) (f : C.Arr) (ps : P f.src) (pt : P f.tgt) :
    CutNarrow P (f.map U) := by
  have hi := CutNarrow.im (P := P) (Arr.comp f (f.src.incl U)) (h.sub ps) pt
  rwa [arr_im_comp, ob_incl_im, arr_map_inf_src] at hi

lemma CutNarrow.comap {C : Sheet} [C.Ab] {P : C.Ob → Prop} [Wide P]
    {U : C.Cut} (h : CutNarrow P U) (f : C.Arr) (ps : P f.src) (pt : P f.tgt) :
    CutNarrow P (f.comap U) := by
  have hk := CutNarrow.ker (P := P) (Arr.comp (f.tgt.proj U) f) ps (h.quot pt)
  rwa [arr_ker_comp (ob_proj_src f.tgt U).symm, ob_proj_ker, arr_comap_inf_tgt] at hk

lemma CutNarrow.inf {C : Sheet} [C.Ab] {P : C.Ob → Prop} [Wide P]
    {U V : C.Cut} (h : CutNarrow P U) (k : CutNarrow P V) :
    CutNarrow P (U ⊓ V) where
  out X hn := by rw [inf_right_comm, h.out X hn, bot_inf_eq]
  sub {X} p := by
    have ps : P (X.incl U).src := h.sub p
    have pt : P (X.incl U).tgt := by rwa [ob_incl_tgt]
    have hm := ((k.comap (X.incl U) ps pt).map (X.incl U) ps pt).sub p
    have hsub : X.sub ((U ⊓ V) ⊓ X.full) = X.sub (U ⊓ V) := congrArg Arr.src (incl_restrict X (U ⊓ V))
    rwa [arr_map_comap, ob_incl_im, inf_right_comm, hsub] at hm

lemma CutNarrow.sup {C : Sheet} [C.Ab] {P : C.Ob → Prop} [Wide P]
    {U V : C.Cut} (h : CutNarrow P U) (k : CutNarrow P V) :
    CutNarrow P (U ⊔ V) where
  out X hn := by rw [sup_inf_full_distrib', h.out X hn, k.out X hn, sup_idem]
  sub {X} p := by
    have ps : P (X.proj U).src := by rwa [ob_proj_src]
    have pt : P (X.proj U).tgt := h.quot p
    have hm := ((k.map (X.proj U) ps pt).comap (X.proj U) ps pt).sub p
    have hsub : X.sub ((U ⊔ V) ⊓ X.full) = X.sub (U ⊔ V) := congrArg Arr.src (incl_restrict X (U ⊔ V))
    rwa [arr_comap_map, ob_proj_src, ob_proj_ker, ← sup_inf_full_distrib', hsub] at hm

lemma CutNarrow.finite {C : Sheet} [C.Ab] {P : C.Ob → Prop}
    {U : C.Cut} (h : CutNarrow P U) :
    ∃ s : Finset (Subtype P), ∀ x ∈ U, ∑ X ∈ s, C.pr X.val x = x := by
  classical
  obtain ⟨s, hs⟩ := C.adm_finite U.adm
  refine ⟨s.subtype P, fun x hx => ?_⟩
  rw [Finset.sum_subtype_eq_sum_filter (fun X => C.pr X x), Finset.sum_filter_of_ne, hs x hx]
  intro X _ ne
  by_contra hn
  have hmem : C.pr X x ∈ U ⊓ X.full := ⟨C.adm_closed U.adm X x hx, C.pr_mem X x⟩
  rw [h.out X hn] at hmem
  exact ne hmem

def narrowSheet (C : Sheet) [C.Ab] (P : C.Ob → Prop) [Wide P] : Sheet where
  Ob := Subtype P
  El := C.El
  adm U := ∃ h : C.adm U, CutNarrow P ⟨U, h⟩
  fiber X := C.fiber X.val
  pr X := C.pr X.val
  arrows X Y := C.arrows X.val Y.val
  zero := ⟨0, Wide.zero⟩
  plus X Y := ⟨HasPlus.plus X.val Y.val, Wide.plus X.property Y.property⟩
  fst X Y := C.fst X.val Y.val
  snd X Y := C.snd X.val Y.val
  inl X Y := C.inl X.val Y.val
  inr X Y := C.inr X.val Y.val
  adm_bot := ⟨C.adm_bot, by
    have he : (⟨⊥, C.adm_bot⟩ : C.Cut) = ⊥ := Cut.sg_injective rfl
    rw [he]; exact CutNarrow.bot⟩
  adm_inf := fun {U V} ⟨a, h⟩ ⟨b, k⟩ => ⟨C.adm_inf a b, by
    have he : (⟨U ⊓ V, C.adm_inf a b⟩ : C.Cut) = (⟨U, a⟩ : C.Cut) ⊓ ⟨V, b⟩ := Cut.sg_injective rfl
    rw [he]; exact h.inf k⟩
  adm_sup := fun {U V} ⟨a, h⟩ ⟨b, k⟩ => ⟨C.adm_sup a b, by
    have he : (⟨U ⊔ V, C.adm_sup a b⟩ : C.Cut) = (⟨U, a⟩ : C.Cut) ⊔ ⟨V, b⟩ := Cut.sg_injective rfl
    rw [he]; exact h.sup k⟩
  adm_fiber X := ⟨C.adm_fiber X.val, by
    have he : (⟨C.fiber X.val, C.adm_fiber X.val⟩ : C.Cut) = X.val.full := Cut.sg_injective rfl
    rw [he]; exact CutNarrow.full X.property⟩
  pr_mem X := C.pr_mem X.val
  pr_self X := C.pr_self X.val
  pr_ne h := C.pr_ne (fun e => h (Subtype.ext e))
  adm_closed hu X := C.adm_closed hu.choose X.val
  adm_finite hu := hu.choose_spec.finite
  src_rule := C.src_rule
  tgt_rule := C.tgt_rule
  adm_map := fun {X Y f U} hf ⟨a, h⟩ => ⟨C.adm_map hf a, by
    have he : (⟨U.map f, C.adm_map hf a⟩ : C.Cut) = Arr.map ⟨X.val, Y.val, f, hf⟩ ⟨U, a⟩ :=
      Cut.sg_injective rfl
    rw [he]; exact h.map ⟨X.val, Y.val, f, hf⟩ X.property Y.property⟩
  adm_comap := fun {X Y f V} hf ⟨a, h⟩ => ⟨C.adm_comap hf a, by
    have he : (⟨C.fiber X.val ⊓ AddSubgroup.comap f V, C.adm_comap hf a⟩ : C.Cut) =
        Arr.comap ⟨X.val, Y.val, f, hf⟩ ⟨V, a⟩ :=
      Cut.sg_injective rfl
    rw [he]; exact h.comap ⟨X.val, Y.val, f, hf⟩ X.property Y.property⟩
  id_rule X := C.id_rule X.val
  comp_rule := C.comp_rule
  fiber_zero := C.fiber_zero
  fst_rule X Y := C.fst_rule X.val Y.val
  snd_rule X Y := C.snd_rule X.val Y.val
  inl_rule X Y := C.inl_rule X.val Y.val
  inr_rule X Y := C.inr_rule X.val Y.val
  fst_pair X Y := C.fst_pair X.val Y.val
  snd_pair X Y := C.snd_pair X.val Y.val
  pair_fst_snd X Y := C.pair_fst_snd X.val Y.val
  graph_rule X Y f s t h := C.graph_rule X.val Y.val f s t h.choose

namespace Narrow

variable {C : Sheet} [C.Ab] {P : C.Ob → Prop} [Wide P]

def widenOb (X : (narrowSheet C P).Ob) : C.Ob := X.1
def widenArr (f : (narrowSheet C P).Arr) : C.Arr := ⟨f.src.1, f.tgt.1, f.run, f.good⟩
def widenCut (U : (narrowSheet C P).Cut) : C.Cut := ⟨U.sg, U.adm.choose⟩

def narrowOb (X : C.Ob) (p : P X) : (narrowSheet C P).Ob := ⟨X, p⟩
def narrowArr (f : C.Arr) (ps : P f.src) (pt : P f.tgt) : (narrowSheet C P).Arr :=
  ⟨⟨f.src, ps⟩, ⟨f.tgt, pt⟩, f.run, f.good⟩
def narrowCut (U : C.Cut) (h : CutNarrow P U) : (narrowSheet C P).Cut := ⟨U.sg, ⟨U.adm, h⟩⟩

lemma widenOb_inj : Function.Injective (widenOb (C := C) (P := P)) := Subtype.val_injective
lemma widenCut_inj : Function.Injective (widenCut (C := C) (P := P)) := by
  rintro ⟨s, hs⟩ ⟨t, ht⟩ h
  have : s = t := congrArg Cut.sg h
  subst this
  rfl
lemma widenArr_inj : Function.Injective (widenArr (C := C) (P := P)) := by
  rintro ⟨s1, t1, r1, g1⟩ ⟨s2, t2, r2, g2⟩ h
  have hs : s1 = s2 := Subtype.ext (congrArg Arr.src h)
  have ht : t1 = t2 := Subtype.ext (congrArg Arr.tgt h)
  have hr : r1 = r2 := congrArg Arr.run h
  subst hs ht hr
  rfl

def incl (C : Sheet) [C.Ab] (P : C.Ob → Prop) [Wide P] : (narrowSheet C P).Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := widenOb
  arr := widenArr
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl

instance instTotalIncl : (incl C P).Total := ⟨fun _ => trivial⟩

instance instPPIncl : (incl C P).PP where
  cut := widenCut
  bot := rfl
  sup _ _ := rfl
  full _ _ := rfl
  inf _ _ _ _ _ _ := rfl
  map _ _ _ _ _ := rfl
  comap _ _ _ _ _ := rfl

instance instAbNarrow : (narrowSheet C P).Ab where
  incl A S h := narrowArr (Reg.incl (widenOb A) (widenCut S) (show widenCut S ≤ (widenOb A).full from h))
    (by
      have hp := S.adm.choose_spec.sub A.2
      have h' : widenCut S ≤ (widenOb A).full := h
      have he : (widenOb A).incl (widenCut S) = Reg.incl (widenOb A) (widenCut S) h' := by
        unfold Ob.incl
        congr 1
        exact inf_of_le_left h'
      change P (Reg.incl (widenOb A) (widenCut S) h').src
      rw [← he]; exact hp)
    (by
      rw [Reg.incl_tgt]; exact A.2)
  incl_tgt A S h := widenOb_inj (Reg.incl_tgt (widenOb A) (widenCut S) (show widenCut S ≤ (widenOb A).full from h))
  incl_mono A S h := widenCut_inj (Reg.incl_mono (widenOb A) (widenCut S) (show widenCut S ≤ (widenOb A).full from h))
  incl_im A S h := widenCut_inj (Reg.incl_im (widenOb A) (widenCut S) (show widenCut S ≤ (widenOb A).full from h))
  proj A S h := narrowArr (Coker.proj (widenOb A) (widenCut S) (show widenCut S ≤ (widenOb A).full from h))
    (by
      rw [Coker.proj_src]; exact A.2)
    (by
      have hp := S.adm.choose_spec.quot A.2
      have h' : widenCut S ≤ (widenOb A).full := h
      have he : (widenOb A).proj (widenCut S) = Coker.proj (widenOb A) (widenCut S) h' := by
        unfold Ob.proj
        congr 1
        exact inf_of_le_left h'
      change P (Coker.proj (widenOb A) (widenCut S) h').tgt
      rw [← he]; exact hp)
  proj_src A S h := widenOb_inj (Coker.proj_src (widenOb A) (widenCut S) (show widenCut S ≤ (widenOb A).full from h))
  proj_epi A S h := widenCut_inj (Coker.proj_epi (widenOb A) (widenCut S) (show widenCut S ≤ (widenOb A).full from h))
  proj_ker A S h := widenCut_inj (Coker.proj_ker (widenOb A) (widenCut S) (show widenCut S ≤ (widenOb A).full from h))

instance instTensorNarrow [C.Tensor] [WideTensor P] : (narrowSheet C P).Tensor :=
  letI : Monoid (narrowSheet C P).Ob :=
    { one := ⟨1, WideTensor.one⟩
      mul := fun a b => ⟨a.1 * b.1, WideTensor.mul a.2 b.2⟩
      one_mul := fun a => widenOb_inj (one_mul a.1)
      mul_one := fun a => widenOb_inj (mul_one a.1)
      mul_assoc := fun a b c => widenOb_inj (mul_assoc a.1 b.1 c.1) }
  letI : Monoid (narrowSheet C P).Arr :=
    { one := narrowArr 1 (by rw [← Tensor.id_one]; exact WideTensor.one)
        (by rw [← Tensor.id_one]; exact WideTensor.one)
      mul := fun a b => narrowArr (widenArr a * widenArr b)
        (by rw [Tensor.src_mul]; exact WideTensor.mul a.src.2 b.src.2)
        (by rw [Tensor.tgt_mul]; exact WideTensor.mul a.tgt.2 b.tgt.2)
      one_mul := fun a => widenArr_inj (one_mul (widenArr a))
      mul_one := fun a => widenArr_inj (mul_one (widenArr a))
      mul_assoc := fun a b c => widenArr_inj (mul_assoc (widenArr a) (widenArr b) (widenArr c)) }
  { braid := fun X Y => narrowArr (Tensor.braid X.1 Y.1)
      (by rw [(Tensor.braid_on X.1 Y.1).src]; exact WideTensor.mul X.2 Y.2)
      (by rw [(Tensor.braid_on X.1 Y.1).tgt]; exact WideTensor.mul Y.2 X.2)
    src_mul := fun f g => widenOb_inj (Tensor.src_mul (widenArr f) (widenArr g))
    tgt_mul := fun f g => widenOb_inj (Tensor.tgt_mul (widenArr f) (widenArr g))
    id_one := widenArr_inj (Tensor.id_one (C := C))
    id_mul := fun X Y => widenArr_inj (Tensor.id_mul X.1 Y.1)
    comp_mul_comp := fun {f g h k} h1 h2 =>
      widenArr_inj (Tensor.comp_mul_comp (f := widenArr f) (g := widenArr g)
        (h := widenArr h) (k := widenArr k) (congrArg widenOb h1) (congrArg widenOb h2))
    addMul := fun {f g} p h =>
      widenArr_inj (Tensor.addMul (f := widenArr f) (g := widenArr g)
        ⟨congrArg widenOb p.src, congrArg widenOb p.tgt⟩ (widenArr h))
    braid_on := fun X Y => ⟨widenOb_inj (Tensor.braid_on X.1 Y.1).src, widenOb_inj (Tensor.braid_on X.1 Y.1).tgt⟩
    braid_braid := fun X Y => widenArr_inj (Tensor.braid_braid X.1 Y.1)
    braid_nat := fun f g => widenArr_inj (Tensor.braid_nat (widenArr f) (widenArr g))
    braid_mul := fun X Y Z => widenArr_inj (Tensor.braid_mul X.1 Y.1 Z.1) }

private lemma narrow_im_mul [C.Tensor] [WideTensor P] [C.Rectangle]
    (f g : (narrowSheet C P).Arr) :
    CutNarrow P (widenArr f).im → CutNarrow P (widenArr g).im →
    CutNarrow P ((widenArr f).im * (widenArr g).im) := fun _ _ => by
  have h := (f * g).im.adm.choose_spec
  have heq : widenCut (f * g).im = (widenArr f).im * (widenArr g).im := by
    change (widenArr f * widenArr g).im = (widenArr f).im * (widenArr g).im
    rw [Arr.im, Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl]; rfl
  exact heq ▸ h

private lemma narrow_mul_widen [C.Tensor] [WideTensor P] [C.Rectangle]
    (U V : (narrowSheet C P).Cut) :
    CutNarrow P (widenCut U * widenCut V) := by
  classical
  have hsplit : ∀ W : (narrowSheet C P).Cut,
      ∃ s : Finset (narrowSheet C P).Ob, widenCut W = s.sup fun X => widenCut (W ⊓ X.full) := fun W => by
    obtain ⟨s, hs⟩ := (narrowSheet C P).adm_finite W.adm
    refine ⟨s, Cut.sg_injective ?_⟩
    have hsup : ∀ t : Finset (narrowSheet C P).Ob,
        ∀ x, x ∈ (t.sup fun X => widenCut (W ⊓ X.full)).sg ↔
          ∃ a : (narrowSheet C P).Ob → C.El,
            (∀ i ∈ t, a i ∈ widenCut (W ⊓ i.full)) ∧ ∑ i ∈ t, a i = x := fun t => by
      induction t using Finset.induction_on with
      | empty =>
        intro x; simp only [Finset.sup_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
          Finset.sum_empty, true_and]
        exact ⟨fun hx => ⟨fun _ => 0, (show x = 0 from hx).symm⟩,
          fun ⟨_, ha⟩ => ha ▸ (⊥ : C.Cut).sg.zero_mem⟩
      | insert X t hXt ih =>
        intro x; rw [Finset.sup_insert]
        constructor
        · intro hx
          obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hx
          obtain ⟨a, ha, rfl⟩ := (ih v).mp hv
          refine ⟨fun i => if i = X then u else a i, ?_, ?_⟩
          · intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi'
            · dsimp only; rw [ite_eq_left rfl]; exact hu
            · have hne : i ≠ X := fun he => hXt (he ▸ hi')
              dsimp only; rw [ite_eq_right hne]; exact ha i hi'
          · rw [Finset.sum_insert hXt, ite_eq_left rfl]
            congr 1; refine Finset.sum_congr rfl fun i hi' => ?_
            exact ite_eq_right (fun he : i = X => hXt (he ▸ hi'))
        · rintro ⟨a, ha, rfl⟩
          rw [Finset.sum_insert hXt]
          refine AddSubgroup.mem_sup.mpr ⟨a X, ha X (Finset.mem_insert_self _ _),
            ∑ i ∈ t, a i, (ih _).mpr ⟨a, fun i hi => ha i (Finset.mem_insert_of_mem hi), rfl⟩, rfl⟩
    ext x; rw [hsup]
    constructor
    · intro hx
      refine ⟨fun i => C.pr i.1 x, fun i _ => ⟨C.adm_closed W.adm.choose i.1 x hx, C.pr_mem i.1 x⟩, ?_⟩
      exact hs x hx
    · rintro ⟨a, ha, rfl⟩
      exact W.sg.sum_mem fun i hi => (ha i hi).1
  obtain ⟨s, hs⟩ := hsplit U
  obtain ⟨t, ht⟩ := hsplit V
  rw [hs, ht]
  have hsupL : ∀ (s' : Finset (narrowSheet C P).Ob),
      CutNarrow P (s'.sup (fun X => widenCut (U ⊓ X.full)) * t.sup (fun Y => widenCut (V ⊓ Y.full))) := by
    intro s'; induction s' using Finset.induction_on with
    | empty => simp [Rectangle.bot_mul]; exact CutNarrow.bot
    | insert X s' _ ih =>
      rw [Finset.sup_insert, Rectangle.sup_mul]
      refine (?_ : CutNarrow P _).sup ih
      have hrow : ∀ t' : Finset (narrowSheet C P).Ob,
          CutNarrow P (widenCut (U ⊓ X.full) * t'.sup (fun Y => widenCut (V ⊓ Y.full))) := by
        intro t'; induction t' using Finset.induction_on with
        | empty => simp [Rectangle.mul_bot]; exact CutNarrow.bot
        | insert Y t' _ iht =>
          rw [Finset.sup_insert, Rectangle.mul_sup]
          refine (?_ : CutNarrow P _).sup iht
          have hfx : (X.incl (U ⊓ X.full)).im = U ⊓ X.full := by rw [ob_incl_im, inf_of_le_left inf_le_right]
          have hfy : (Y.incl (V ⊓ Y.full)).im = V ⊓ Y.full := by rw [ob_incl_im, inf_of_le_left inf_le_right]
          have hwx : (widenArr (X.incl (U ⊓ X.full))).im = widenCut (U ⊓ X.full) := congrArg widenCut hfx
          have hwy : (widenArr (Y.incl (V ⊓ Y.full))).im = widenCut (V ⊓ Y.full) := congrArg widenCut hfy
          rw [← hwx, ← hwy]
          exact narrow_im_mul _ _ (hwx ▸ (U ⊓ X.full).adm.choose_spec) (hwy ▸ (V ⊓ Y.full).adm.choose_spec)
      exact hrow t
  exact hsupL s

instance instRectangleNarrow [C.Tensor] [WideTensor P] [C.Rectangle] :
    (narrowSheet C P).Rectangle :=
  letI : Monoid (narrowSheet C P).Cut :=
    { one := ⟨(1 : C.Cut).sg, ⟨(1 : C.Cut).adm,
        show CutNarrow P (1 : C.Cut) from Rectangle.full_one (C := C) ▸ CutNarrow.full WideTensor.one⟩⟩
      mul := fun a b => ⟨(widenCut a * widenCut b).sg, ⟨(widenCut a * widenCut b).adm, narrow_mul_widen a b⟩⟩
      one_mul := fun a => widenCut_inj (one_mul (widenCut a))
      mul_one := fun a => widenCut_inj (mul_one (widenCut a))
      mul_assoc := fun a b c => widenCut_inj (mul_assoc (widenCut a) (widenCut b) (widenCut c)) }
  { full_one := widenCut_inj (Rectangle.full_one (C := C))
    full_mul := fun X Y => widenCut_inj (Rectangle.full_mul X.1 Y.1)
    bot_mul := fun U => widenCut_inj (Rectangle.bot_mul (widenCut U))
    mul_bot := fun U => widenCut_inj (Rectangle.mul_bot (widenCut U))
    sup_mul := fun U V W => widenCut_inj (Rectangle.sup_mul (widenCut U) (widenCut V) (widenCut W))
    mul_sup := fun U V W => widenCut_inj (Rectangle.mul_sup (widenCut U) (widenCut V) (widenCut W))
    map_mul := fun {f g U V} u v => widenCut_inj (Rectangle.map_mul (f := widenArr f) (g := widenArr g) u v)
    map_swap := fun {X Y U V} u v => widenCut_inj (Rectangle.map_swap (X := X.1) (Y := Y.1) u v) }

end Narrow

/-! ## 3. Map composition & PP helpers -/

def mapComp {C D E : Sheet} (G : D.Map E) (F : C.Map D) [G.Total] [F.Total] : C.Map E where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := G.ob (F.ob X)
  arr f := G.arr (F.arr f)
  src_arr f := by rw [G.src_arr, F.src_arr]
  tgt_arr f := by rw [G.tgt_arr, F.tgt_arr]
  arr_id' X _ := by rw [F.arr_id' X (Map.Total.all X), G.arr_id' (F.ob X) (Map.Total.all _)]
  arr_add' f g hp _ _ := by
    rw [F.arr_add' f g hp (Map.Total.all _) (Map.Total.all _),
        G.arr_add' _ _ ⟨by rw [F.src_arr, F.src_arr, hp.src], by rw [F.tgt_arr, F.tgt_arr, hp.tgt]⟩
          (Map.Total.all _) (Map.Total.all _)]
  arr_comp' g f hm _ _ _ := by
    rw [F.arr_comp' g f hm (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
        G.arr_comp' _ _ (by rw [F.tgt_arr, F.src_arr, hm]) (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)]

instance instTotalMapComp {C D E : Sheet} (G : D.Map E) (F : C.Map D)
    [G.Total] [F.Total] : (mapComp G F).Total :=
  ⟨fun _ => trivial⟩

instance instPPMapComp {C D E : Sheet} (G : D.Map E) (F : C.Map D)
    [G.Total] [F.Total] [G.PP] [F.PP] : (mapComp G F).PP where
  cut U := Map.PP.cut (F := G) (Map.PP.cut (F := F) U)
  bot := by rw [Map.PP.bot (F := F), Map.PP.bot (F := G)]
  sup U V := by rw [Map.PP.sup (F := F), Map.PP.sup (F := G)]
  full X _ := by
    rw [Map.PP.full (F := F) X (Map.Total.all X), Map.PP.full (F := G) (F.ob X) (Map.Total.all _)]
    rfl
  inf U V {X} _ hu hv := by
    have hFU : Map.PP.cut (F := F) U ≤ (F.ob X).full := by
      have h := Map.PP.inf (F := F) U X.full (X := X) (Map.Total.all X) hu le_rfl
      rw [inf_of_le_left hu, Map.PP.full (F := F) X (Map.Total.all X)] at h
      exact h ▸ inf_le_right
    have hFV : Map.PP.cut (F := F) V ≤ (F.ob X).full := by
      have h := Map.PP.inf (F := F) V X.full (X := X) (Map.Total.all X) hv le_rfl
      rw [inf_of_le_left hv, Map.PP.full (F := F) X (Map.Total.all X)] at h
      exact h ▸ inf_le_right
    rw [Map.PP.inf (F := F) U V (X := X) (Map.Total.all X) hu hv,
        Map.PP.inf (F := G) _ _ (X := F.ob X) (Map.Total.all _) hFU hFV]
  map f U _ _ hu := by
    have hFU : Map.PP.cut (F := F) U ≤ (F.arr f).src.full := by
      rw [F.src_arr]
      have h := Map.PP.inf (F := F) U f.src.full (X := f.src) (Map.Total.all f.src) hu le_rfl
      rw [inf_of_le_left hu, Map.PP.full (F := F) f.src (Map.Total.all _)] at h
      exact h ▸ inf_le_right
    rw [Map.PP.map (F := F) f U (Map.Total.all f.src) (Map.Total.all f.tgt) hu,
        Map.PP.map (F := G) (F.arr f) _ (Map.Total.all _) (Map.Total.all _) hFU]
    rfl
  comap f V _ _ hv := by
    have hFV : Map.PP.cut (F := F) V ≤ (F.arr f).tgt.full := by
      rw [F.tgt_arr]
      have h := Map.PP.inf (F := F) V f.tgt.full (X := f.tgt) (Map.Total.all f.tgt) hv le_rfl
      rw [inf_of_le_left hv, Map.PP.full (F := F) f.tgt (Map.Total.all _)] at h
      exact h ▸ inf_le_right
    rw [Map.PP.comap (F := F) f V (Map.Total.all f.src) (Map.Total.all f.tgt) hv,
        Map.PP.comap (F := G) (F.arr f) _ (Map.Total.all _) (Map.Total.all _) hFV]
    rfl

lemma pp_cut_bot {C D : Sheet} (F : C.Map D) [F.PP] : Map.PP.cut (F := F) ⊥ = ⊥ :=
  Map.PP.bot (F := F)

lemma pp_cut_sup {C D : Sheet} (F : C.Map D) [F.PP] (U V : C.Cut) :
    Map.PP.cut (F := F) (U ⊔ V) = Map.PP.cut (F := F) U ⊔ Map.PP.cut (F := F) V :=
  Map.PP.sup (F := F) U V

lemma pp_cut_full {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] (X : C.Ob) :
    Map.PP.cut (F := F) X.full = (F.ob X).full :=
  Map.PP.full (F := F) X (Map.Total.all X)

lemma pp_cut_mono {C D : Sheet} (F : C.Map D) [F.PP] {U V : C.Cut} (h : U ≤ V) :
    Map.PP.cut (F := F) U ≤ Map.PP.cut (F := F) V := by
  have hs : U ⊔ V = V := sup_of_le_right h
  have := Map.PP.sup (F := F) U V
  rw [hs] at this
  exact this ▸ le_sup_left

lemma pp_cut_inf {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] {U V : C.Cut} {X : C.Ob}
    (hu : U ≤ X.full) (hv : V ≤ X.full) :
    Map.PP.cut (F := F) (U ⊓ V) = Map.PP.cut (F := F) U ⊓ Map.PP.cut (F := F) V :=
  Map.PP.inf (F := F) U V (Map.Total.all X) hu hv

lemma pp_cut_map {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] (f : C.Arr) {U : C.Cut}
    (hu : U ≤ f.src.full) :
    Map.PP.cut (F := F) (f.map U) = (F.arr f).map (Map.PP.cut (F := F) U) :=
  Map.PP.map (F := F) f U (Map.Total.all f.src) (Map.Total.all f.tgt) hu

lemma pp_cut_comap {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] (f : C.Arr) {V : C.Cut}
    (hv : V ≤ f.tgt.full) :
    Map.PP.cut (F := F) (f.comap V) = (F.arr f).comap (Map.PP.cut (F := F) V) :=
  Map.PP.comap (F := F) f V (Map.Total.all f.src) (Map.Total.all f.tgt) hv

lemma pp_cut_im {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] (f : C.Arr) :
    Map.PP.cut (F := F) f.im = (F.arr f).im := by
  have h := pp_cut_map F f (le_rfl : f.src.full ≤ f.src.full)
  rw [pp_cut_full F f.src, ← F.src_arr f] at h
  exact h

lemma pp_cut_ker {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] (f : C.Arr) :
    Map.PP.cut (F := F) f.ker = (F.arr f).ker := by
  have h := pp_cut_comap F f (bot_le : (⊥ : C.Cut) ≤ f.tgt.full)
  rw [pp_cut_bot F] at h
  exact h

/-! ## 4. Neutral bundles & `Coh.N` (`C03/Slope/Balanced`, `Semi`, `Neutral`) -/

abbrev Coh.NWith (W : Coh) [Wide W.Neutral] : Sheet := narrowSheet W.C W.Neutral

abbrev Coh.NInclWith (W : Coh) [Wide W.Neutral] : (Coh.NWith W).Map W.C := Narrow.incl W.C W.Neutral

def Coh.nuEtaWith (W : Coh) [Wide W.Neutral] : (Coh.NWith W).Map W.G := mapComp W.η (Coh.NInclWith W)

instance instNuEtaTotal (W : Coh) [Wide W.Neutral] : (Coh.nuEtaWith W).Total :=
  inferInstanceAs (mapComp W.η (Coh.NInclWith W)).Total

instance instNuEtaPP (W : Coh) [Wide W.Neutral] : (Coh.nuEtaWith W).PP :=
  inferInstanceAs (mapComp W.η (Coh.NInclWith W)).PP

def cutSupp {C : Sheet} (U : C.Cut) : Finset C.Ob :=
  letI := Classical.decEq C.Ob
  letI := Classical.propDecidable
  (C.adm_finite U.adm).choose.filter fun X => U ⊓ X.full ≠ ⊥

lemma mem_cutSupp_iff {C : Sheet} (U : C.Cut) (X : C.Ob) :
    X ∈ cutSupp U ↔ U ⊓ X.full ≠ ⊥ := by
  classical
  simp only [cutSupp, Finset.mem_filter, and_iff_right_iff_imp]
  intro hne
  by_contra hnot
  apply hne
  apply Cut.sg_injective
  ext x
  constructor
  · rintro ⟨hxU, hxX⟩
    have hs := (C.adm_finite U.adm).choose_spec x hxU
    have hpr : C.pr X x = ∑ Y ∈ (C.adm_finite U.adm).choose, C.pr X (C.pr Y x) := by
      conv_lhs => rw [← hs]
      exact map_sum (C.pr X) _ _
    have hzero : ∑ Y ∈ (C.adm_finite U.adm).choose, C.pr X (C.pr Y x) = 0 :=
      Finset.sum_eq_zero fun Y hY => C.pr_ne (fun e => hnot (e ▸ hY)) (C.pr_mem Y x)
    rw [C.pr_self X hxX] at hpr
    exact hpr.trans hzero
  · rintro rfl
    exact ⟨U.sg.zero_mem, X.full.sg.zero_mem⟩

lemma cutSupp_mono {C : Sheet} {U V : C.Cut} (h : U ≤ V) :
    cutSupp U ⊆ cutSupp V := by
  intro X hX
  rw [mem_cutSupp_iff] at hX ⊢
  intro he
  exact hX (le_bot_iff.mp ((inf_le_inf_right _ h).trans he.le))

private lemma cutSupp_single {C : Sheet} {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    cutSupp U ⊆ {X} := by
  intro Y hY
  rw [mem_cutSupp_iff] at hY
  simp only [Finset.mem_singleton]
  by_contra hne
  exact hY (inf_full_ne' h (Ne.symm hne))

def fiberSum {C : Sheet} (e : C.Ob → C.Cut → ℝ) (U : C.Cut) : ℝ :=
  ∑ X ∈ cutSupp U, e X (U ⊓ X.full)

lemma fiberSum_subset {C : Sheet} (e : C.Ob → C.Cut → ℝ) (hz : ∀ X, e X ⊥ = 0)
    {U : C.Cut} {s : Finset C.Ob} (h : cutSupp U ⊆ s) :
    fiberSum e U = ∑ X ∈ s, e X (U ⊓ X.full) :=
  Finset.sum_subset h fun X _ hx => by
    rw [mem_cutSupp_iff, not_not] at hx; rw [hx, hz]

private lemma fiberSum_single {C : Sheet} (e : C.Ob → C.Cut → ℝ) (hz : ∀ X, e X ⊥ = 0)
    {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    fiberSum e U = e X U := by
  rw [fiberSum_subset e hz (cutSupp_single h), Finset.sum_singleton, inf_of_le_left h]

private lemma fiberSum_bot {C : Sheet} (e : C.Ob → C.Cut → ℝ) (_hz : ∀ X, e X ⊥ = 0) :
    fiberSum e ⊥ = 0 := by
  have : cutSupp (⊥ : C.Cut) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun X hX => by
    rw [mem_cutSupp_iff, bot_inf_eq] at hX; exact hX rfl
  simp [fiberSum, this]

def pullCharge {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] (q : D.Charge) : C.Charge :=
  let e : C.Ob → C.Cut → ℝ := fun _ U => q (Map.PP.cut (F := F) U)
  have _hz : ∀ X, e X ⊥ = 0 := fun _ => by change q (Map.PP.cut (F := F) ⊥) = 0; rw [pp_cut_bot, q.zero]
  { eval := fiberSum e
    zero := fiberSum_bot e _hz
    val := fun U V => by
      have exp : ∀ {A : C.Cut}, A ≤ U ⊔ V → fiberSum e A = ∑ X ∈ cutSupp (U ⊔ V), e X (A ⊓ X.full) :=
        fun h => fiberSum_subset e _hz (cutSupp_mono h)
      rw [exp (inf_le_left.trans le_sup_left), exp le_rfl, exp le_sup_left, exp le_sup_right,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [sup_inf_full_distrib', inf_inf_distrib_right]
      change q (Map.PP.cut (F := F) ((U ⊓ X.full) ⊓ (V ⊓ X.full))) +
          q (Map.PP.cut (F := F) ((U ⊓ X.full) ⊔ (V ⊓ X.full))) =
        q (Map.PP.cut (F := F) (U ⊓ X.full)) + q (Map.PP.cut (F := F) (V ⊓ X.full))
      rw [pp_cut_inf F inf_le_right inf_le_right, pp_cut_sup F]
      exact q.val _ _
    map := fun f U h => by
      rw [fiberSum_single e _hz (f.map_le_full U), fiberSum_single e _hz (inf_le_left.trans h),
        fiberSum_single e _hz h]
      change q (Map.PP.cut (F := F) (f.map U)) + q (Map.PP.cut (F := F) (U ⊓ f.ker)) =
        q (Map.PP.cut (F := F) U)
      rw [pp_cut_map F f h, pp_cut_inf F h f.ker_le_full, pp_cut_ker F f]
      exact q.map (F.arr f) (by
        have h1 : Map.PP.cut (F := F) U ≤ Map.PP.cut (F := F) f.src.full := pp_cut_mono F h
        rwa [pp_cut_full F f.src, ← F.src_arr f] at h1) }

lemma pullCharge_apply {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] (q : D.Charge)
    {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    pullCharge F q U = q (Map.PP.cut (F := F) U) := by
  unfold pullCharge
  exact fiberSum_single (fun _ A => q (Map.PP.cut (F := F) A))
    (fun _ => by rw [pp_cut_bot, q.zero]) h

instance instNLength (W : Coh) [Wide W.Neutral] : (Coh.NWith W).Length where
  toCharge := pullCharge (Coh.nuEtaWith W) (Length.charge W.G)
  mono U V h := by
    let e : (Coh.NWith W).Ob → (Coh.NWith W).Cut → ℝ :=
      fun _ A => (Length.charge W.G) (Map.PP.cut (F := Coh.nuEtaWith W) A)
    have hz : ∀ X, e X ⊥ = 0 := fun _ => by
      change (Length.charge W.G) (Map.PP.cut (F := Coh.nuEtaWith W) ⊥) = 0
      rw [pp_cut_bot, (Length.charge W.G).zero]
    change fiberSum e U ≤ fiberSum e V
    rw [fiberSum_subset e hz (cutSupp_mono h), fiberSum]
    exact Finset.sum_le_sum fun X _ =>
      Length.mono (pp_cut_mono (Coh.nuEtaWith W) (inf_le_inf_right X.full h))

end Conjectures.Bsd.RadcomMegaC07C08
