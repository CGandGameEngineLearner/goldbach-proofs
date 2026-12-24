import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltFreshFixed.CatBase

/-!
Tensor, Rectangle, flatness, exchange, and Map helper lemmas for
Conjectures.Bsd.ClosureTiltFreshFixed.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.Cat

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

section AbFactor

variable {C : Sheet} [C.Ab] {X Y : C.Ob} {U V : C.Cut}

theorem plus_apply {a b : C.Arr} (x : C.El) :
    (HasPlus.plus a b) x =
      C.inl a.tgt b.tgt (a (C.fst a.src b.src x)) + C.inr a.tgt b.tgt (b (C.snd a.src b.src x)) := by
  exact arrAdd_apply (Arr.comp (a.tgt.inl b.tgt) (Arr.comp a (a.src.fst b.src)))
    (Arr.comp (a.tgt.inr b.tgt) (Arr.comp b (a.src.snd b.src))) ⟨rfl, rfl⟩ x

theorem factor_of_im_le {f g : C.Arr} (h : g.tgt = f.tgt) (hm : f.Mono)
    (hle : g.im ≤ f.im) :
    ∃ k : C.Arr, Arr.On k g.src f.src ∧ Arr.comp f k = g := by
  let φ : C.El →+ C.El :=
    { toFun := fun x =>
        if hx : g x ∈ f.im then Classical.choose (mem_im.mp hx) else 0
      map_zero' := by
        have h0 : g 0 ∈ f.im := by rw [g.run.map_zero]; exact AddSubgroup.zero_mem _
        rw [dite_eq_left h0]
        have hs := Classical.choose_spec (mem_im.mp h0)
        have hk : Classical.choose (mem_im.mp h0) ∈ f.ker :=
          mem_ker.mpr ⟨hs.1, by change f.run _ = 0; rw [hs.2, g.run.map_zero]⟩
        rw [hm] at hk; exact hk
      map_add' := fun a b => by
        have ha : g a ∈ f.im := hle ⟨C.pr g.src a, C.pr_mem _ _, apply_pr_src g a⟩
        have hb : g b ∈ f.im := hle ⟨C.pr g.src b, C.pr_mem _ _, apply_pr_src g b⟩
        have hab : g (a + b) ∈ f.im := hle ⟨C.pr g.src (a + b), C.pr_mem _ _, apply_pr_src g (a + b)⟩
        rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hab]
        have hfa := (Classical.choose_spec (mem_im.mp ha)).2
        have hfb := (Classical.choose_spec (mem_im.mp hb)).2
        have hfab := (Classical.choose_spec (mem_im.mp hab)).2
        have hk : Classical.choose (mem_im.mp hab) -
            (Classical.choose (mem_im.mp ha) + Classical.choose (mem_im.mp hb)) ∈ f.ker := by
          refine ⟨(C.fiber f.src).sub_mem (Classical.choose_spec (mem_im.mp hab)).1
            ((C.fiber f.src).add_mem (Classical.choose_spec (mem_im.mp ha)).1
              (Classical.choose_spec (mem_im.mp hb)).1), ?_⟩
          change f.run (Classical.choose (mem_im.mp hab) -
            (Classical.choose (mem_im.mp ha) + Classical.choose (mem_im.mp hb))) = 0
          rw [f.run.map_sub, f.run.map_add, hfab, hfa, hfb, g.run.map_add, sub_self]
        rw [hm, mem_bot, sub_eq_zero] at hk; exact hk }
  have hsrc : ∀ x, φ (C.pr g.src x) = φ x := fun x => by
    change (if hx : g (C.pr g.src x) ∈ f.im then Classical.choose (mem_im.mp hx) else 0) =
      (if hx : g x ∈ f.im then Classical.choose (mem_im.mp hx) else 0)
    simp only [apply_pr_src g x]
  have htgt : ∀ x, φ x ∈ C.fiber f.src := fun x => by
    have hx : g x ∈ f.im := hle ⟨C.pr g.src x, C.pr_mem _ _, apply_pr_src g x⟩
    change (if h : g x ∈ f.im then Classical.choose (mem_im.mp h) else 0) ∈ _
    rw [dite_eq_left hx]; exact (Classical.choose_spec (mem_im.mp hx)).1
  have hfk : ∀ x, f (φ x) = g x := fun x => by
    have hx : g x ∈ f.im := hle ⟨C.pr g.src x, C.pr_mem _ _, apply_pr_src g x⟩
    change f (if h : g x ∈ f.im then Classical.choose (mem_im.mp h) else 0) = g x
    rw [dite_eq_left hx]; exact (Classical.choose_spec (mem_im.mp hx)).2
  have hadm : C.adm ((C.fiber g.src).map (C.inl g.src f.src + (C.inr g.src f.src).comp φ)) := by
    let p : C.Arr := g.src.id.pair g
    let q : C.Arr := HasPlus.plus g.src.id f
    have heq : (C.fiber g.src).map (C.inl g.src f.src + (C.inr g.src f.src).comp φ) =
        (q.comap p.im).sg := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩
        have hmem_z : C.inl g.src f.src x + C.inr g.src f.src (φ x) ∈ C.fiber (C.plus g.src f.src) :=
          (C.fiber _).add_mem (C.tgt_rule (C.inl_rule _ _) x) (C.tgt_rule (C.inr_rule _ _) (φ x))
        refine ⟨hmem_z, x, hx, ?_⟩
        change p x = q (C.inl g.src f.src x + C.inr g.src f.src (φ x))
        rw [pair_apply g.src.id g rfl x, plus_apply]
        change C.inl g.src g.tgt (C.pr g.src x) + C.inr g.src g.tgt (g x) =
          C.inl g.src f.tgt (C.pr g.src (C.fst g.src f.src (C.inl g.src f.src x + C.inr g.src f.src (φ x)))) +
          C.inr g.src f.tgt (f (C.snd g.src f.src (C.inl g.src f.src x + C.inr g.src f.src (φ x))))
        rw [C.fst_pair, C.snd_pair, pr_eq_self g.src hx, pr_eq_self g.src hx,
          apply_pr_src f (φ x), hfk x, h]
      · rintro ⟨hz, x, hx, hqp⟩
        have hq' := (plus_apply (a := g.src.id) (b := f) z).symm.trans hqp.symm
        rw [pair_apply g.src.id g rfl x] at hq'
        change C.inl g.src f.tgt (C.pr g.src (C.fst g.src f.src z)) +
            C.inr g.src f.tgt (f (C.snd g.src f.src z)) =
          C.inl g.src g.tgt (C.pr g.src x) + C.inr g.src g.tgt (g x) at hq'
        rw [← h] at hq'
        have hfst := congrArg (C.fst g.src g.tgt) hq'
        rw [C.fst_pair, C.fst_pair, pr_eq_self g.src (C.pr_mem _ _), pr_eq_self g.src (C.pr_mem _ _),
          pr_eq_self g.src hx] at hfst
        have hsnd := congrArg (C.snd g.src g.tgt) hq'
        rw [C.snd_pair, C.snd_pair, pr_eq_self g.tgt (h.symm ▸ apply_mem_tgt f _),
          pr_eq_self g.tgt (apply_mem_tgt g _)] at hsnd
        have hfx_eq : C.fst g.src f.src z = x := by
          have := C.tgt_rule (C.fst_rule g.src f.src) z
          rwa [pr_eq_self g.src this] at hfst
        have hs_mem : C.snd g.src f.src z ∈ C.fiber f.src := C.tgt_rule (C.snd_rule g.src f.src) z
        have hk : C.snd g.src f.src z - φ x ∈ f.ker := by
          refine ⟨(C.fiber f.src).sub_mem hs_mem (htgt x), ?_⟩
          change f.run _ = 0
          rw [map_sub, hsnd, hfk x, sub_self]
        rw [hm, mem_bot, sub_eq_zero] at hk
        refine ⟨x, hx, ?_⟩
        change C.inl g.src f.src x + C.inr g.src f.src (φ x) = z
        rw [← hk, ← hfx_eq, C.pair_fst_snd]; exact pr_eq_self (C.plus g.src f.src) hz
    rw [heq]; exact (q.comap p.im).adm
  let k : C.Arr := ⟨g.src, f.src, φ, C.graph_rule g.src f.src φ hsrc htgt hadm⟩
  exact ⟨k, ⟨rfl, rfl⟩, arr_ext rfl h.symm hfk⟩

end AbFactor

section TensorAndMap

variable {C D : Sheet}

section TensorBasic
variable [C.Tensor] {X Y Z W : C.Ob} {f g h k : C.Arr}

private lemma id_src (X : C.Ob) : X.id.src = X := rfl
private lemma id_tgt (X : C.Ob) : X.id.tgt = X := rfl

theorem on_mul (hf : Arr.On f X Y) (hg : Arr.On g Z W) : Arr.On (f * g) (X * Z) (Y * W) :=
  ⟨by rw [Tensor.src_mul, hf.src, hg.src], by rw [Tensor.tgt_mul, hf.tgt, hg.tgt]⟩

theorem id_mul (X Y : C.Ob) : (X * Y).id = X.id * Y.id := Tensor.id_mul X Y

theorem comp_mul_comp (h1 : g.tgt = f.src) (h2 : k.tgt = h.src) :
    Arr.comp f g * Arr.comp h k = Arr.comp (f * h) (g * k) :=
  Tensor.comp_mul_comp h1 h2

theorem mul_eq_comp_left (f : C.Arr) (g : C.Arr) :
    f * g = Arr.comp (f * g.tgt.id) (f.src.id * g) := by
  rw [← comp_mul_comp rfl rfl, comp_id, id_comp]

theorem mul_eq_comp_right (f : C.Arr) (g : C.Arr) :
    f * g = Arr.comp (f.tgt.id * g) (f * g.src.id) := by
  rw [← comp_mul_comp rfl rfl, id_comp, comp_id]

theorem swap_on (X Y : C.Ob) : Arr.On (X.swap Y) (X * Y) (Y * X) :=
  Tensor.braid_on X Y

theorem swap_swap (X Y : C.Ob) : Arr.comp (X.swap Y) (Y.swap X) = (Y * X).id :=
  Tensor.braid_braid X Y

theorem swap_iso (X Y : C.Ob) : (X.swap Y).Iso :=
  ⟨mono_of_comp_eq_id (by rw [(swap_on Y X).src, (swap_on X Y).tgt])
     (by rw [(swap_on X Y).src]; exact swap_swap Y X),
   epi_of_comp_eq_id (by rw [(swap_on X Y).src, (swap_on Y X).tgt])
     (by rw [(swap_on X Y).tgt]; exact swap_swap X Y)⟩

theorem swap_nat (f g : C.Arr) :
    Arr.comp (f.tgt.swap g.tgt) (f * g) = Arr.comp (g * f) (f.src.swap g.src) :=
  Tensor.braid_nat f g

theorem flat_left_exact (hX : X.Flat) (hex : Exact f g) : Exact (X.id * f) (X.id * g) := by
  have h1 := hX hex
  have e1 : Arr.comp (g.tgt.swap X) (g * X.id) = Arr.comp (X.id * g) (g.src.swap X) := by
    simpa only [id_src, id_tgt] using swap_nat g X.id
  have e2 : Arr.comp (f.tgt.swap X) (f * X.id) = Arr.comp (X.id * f) (f.src.swap X) := by
    simpa only [id_src, id_tgt] using swap_nat f X.id
  refine ⟨by simp only [Tensor.tgt_mul, Tensor.src_mul, id_src, id_tgt, hex.mid], ?_⟩
  have hsw_s := swap_iso f.src X
  have hsw_gs := swap_iso g.src X
  have hsw_g := swap_iso g.tgt X
  have him : (X.id * f).im = (f.tgt.swap X).map (f * X.id).im := by
    rw [← map_full (f := X.id * f) rfl, ← map_full (f := f * X.id) rfl]
    rw [← map_comp (f.tgt.swap X) (f * X.id) (by simp only [Tensor.tgt_mul, id_tgt, (swap_on _ _).src]), e2]
    rw [map_comp (X.id * f) (f.src.swap X) (by simp only [Tensor.src_mul, id_src, (swap_on _ _).tgt])]
    have hf_epi : (f.src.swap X).map (f * X.id).src.full = (X.id * f).src.full := by
      rw [show (f * X.id).src.full = (f.src.swap X).src.full by
            rw [Tensor.src_mul, id_src, (swap_on _ _).src],
          map_full rfl, hsw_s.2, (swap_on _ _).tgt, Tensor.src_mul, id_src]
    rw [hf_epi]
  have hker : (X.id * g).ker = (f.tgt.swap X).map (g * X.id).ker := by
    have hm_g : (g.tgt.swap X).Mono := hsw_g.1
    apply cut_ext; intro x; constructor
    · rintro ⟨hx, hgx⟩
      have hx' : x ∈ (g.src.swap X).im := by
        rw [hsw_gs.2, (swap_on g.src X).tgt]
        change x ∈ (C.fiber (X * g.src)).toAddSubmonoid
        rw [Tensor.src_mul, id_src] at hx
        exact hx
      obtain ⟨y, hy, rfl⟩ := hx'
      refine ⟨y, ⟨by
        change y ∈ C.fiber (g * X.id).src
        rw [Tensor.src_mul, id_src, ← hex.mid]
        rw [(swap_on g.src X).src] at hy
        exact hex.mid ▸ hy, ?_⟩, by rw [hex.mid]⟩
      have hswap : (g.tgt.swap X) ((g * X.id) y) = (X.id * g) ((g.src.swap X) y) :=
        congrArg (fun k : C.Arr => k y) e1
      have h0 : (g.tgt.swap X) ((g * X.id) y) = 0 := hswap.trans hgx
      have hm_tgt : (g * X.id) y ∈ C.fiber (g.tgt * X) := by
        simpa only [Tensor.tgt_mul, id_tgt] using apply_mem_tgt (g * X.id) y
      have hk : (g * X.id) y ∈ (g.tgt.swap X).ker :=
        ⟨by rw [(swap_on _ _).src]; exact hm_tgt, h0⟩
      rw [hm_g] at hk; exact hk
    · rintro ⟨y, ⟨hy, hgy⟩, rfl⟩
      have hyt : y ∈ C.fiber (g * X.id).src := hy
      have hy_sw : (f.tgt.swap X) y = (g.src.swap X) y := by rw [hex.mid]
      refine ⟨by
        rw [hy_sw, Tensor.src_mul, id_src, ← (swap_on g.src X).tgt]
        exact apply_mem_tgt (g.src.swap X) y, ?_⟩
      have hswap : (g.tgt.swap X) ((g * X.id) y) = (X.id * g) ((g.src.swap X) y) :=
        congrArg (fun k : C.Arr => k y) e1
      change (X.id * g).run ((f.tgt.swap X) y) = 0
      rw [hy_sw, ← hswap, show (g * X.id).run y = 0 from hgy, map_zero (g.tgt.swap X).run]
  rw [him, hker, h1.eq]

omit [C.Tensor] in
theorem exact_zero_left [C.Ab] [C.StrictZero] (f : C.Arr) :
    Exact (f.src.zero f.src) f ↔ f.Mono := by
  constructor
  · intro h; rw [Arr.Mono, ← h.eq]; exact im_zero _ _
  · intro h; exact ⟨rfl, (im_zero _ _).trans h.symm⟩

theorem zero_mul_arr (X Y Z : C.Ob) : X.zero Y * Z.id = (X * Z).zero (Y * Z) := by
  have hp : (X.zero Y).Par (X.zero Y) := ⟨rfl, rfl⟩
  have h0 : X.zero Y + X.zero Y = X.zero Y :=
    arr_ext rfl rfl fun x => by rw [arrAdd_apply _ _ hp x]; exact add_zero 0
  have hadd := Tensor.add_mul hp Z.id
  rw [h0] at hadd
  have hpar : (X.zero Y * Z.id).Par (X.zero Y * Z.id) := ⟨rfl, rfl⟩
  apply arr_ext (by rw [Tensor.src_mul, id_src]; rfl) (by rw [Tensor.tgt_mul, id_tgt]; rfl)
  intro x
  have hx := congrArg (fun k : C.Arr => k x) hadd
  rw [arrAdd_apply _ _ hpar x] at hx
  exact left_eq_add.mp hx

theorem id_mul_zero (Z X Y : C.Ob) : Z.id * X.zero Y = (Z * X).zero (Z * Y) := by
  have hb : Arr.comp (Y.swap Z) (X.zero Y * Z.id) = Arr.comp (Z.id * X.zero Y) (X.swap Z) := by
    have := swap_nat (X.zero Y) Z.id
    rwa [id_src, id_tgt, show (X.zero Y).src = X from rfl, show (X.zero Y).tgt = Y from rfl] at this
  have h3 : Arr.comp (Y.swap Z) (Arr.comp (X.zero Y * Z.id) (Z.swap X)) = Z.id * X.zero Y := by
    rw [← comp_assoc, hb, comp_assoc, swap_swap,
      show Arr.comp (Z.id * X.zero Y) (Z * X).id = Z.id * X.zero Y from by
        have hs : (Z.id * X.zero Y).src = Z * X := by rw [Tensor.src_mul, id_src]; rfl
        rw [← hs]; exact comp_id (Z.id * X.zero Y)]
  rw [← h3, zero_mul_arr]
  apply arr_ext
    (show (Z.swap X).src = Z * X from (swap_on Z X).src)
    (show (Y.swap Z).tgt = Z * Y from (swap_on Y Z).tgt)
  intro x
  change (Y.swap Z) 0 = 0
  exact map_zero (Y.swap Z).run

theorem flat_mono [C.Ab] [C.StrictZero] (hX : X.Flat) (hm : f.Mono) : (f * X.id).Mono := by
  have hex : Exact (f.src.zero f.src) f := (exact_zero_left f).mpr hm
  have h1 := hX hex
  rw [zero_mul_arr] at h1
  rw [Arr.Mono, ← h1.eq]; exact im_zero _ _

theorem flat_left_mono [C.Ab] [C.StrictZero] (hX : X.Flat) (hm : f.Mono) : (X.id * f).Mono := by
  have hex : Exact (f.src.zero f.src) f := (exact_zero_left f).mpr hm
  have h1 := flat_left_exact hX hex
  rw [id_mul_zero] at h1
  rw [Arr.Mono, ← h1.eq]; exact im_zero _ _

theorem flat_shortExact [C.Ab] [C.StrictZero] [C.RightExact] (hX : X.Flat) (h : ShortExact f g) :
    ShortExact (f * X.id) (g * X.id) :=
  ⟨hX h.toExact, flat_mono hX h.mono, RightExact.epi X h.epi⟩

theorem flat_left_shortExact [C.Ab] [C.StrictZero] [C.RightExact] (hX : X.Flat) (h : ShortExact f g) :
    ShortExact (X.id * f) (X.id * g) := by
  refine ⟨flat_left_exact hX h.toExact, flat_left_mono hX h.mono, ?_⟩
  have h1 : (g * X.id).Epi := RightExact.epi X h.epi
  have hc : Arr.comp (g.tgt.swap X) (g * X.id) = Arr.comp (X.id * g) (g.src.swap X) := by
    simpa only [id_src, id_tgt] using swap_nat g X.id
  have he : (Arr.comp (g.tgt.swap X) (g * X.id)).Epi :=
    epi_comp (swap_iso g.tgt X).2 h1 (by rw [Tensor.tgt_mul, id_tgt, (swap_on _ _).src])
  rw [hc] at he
  exact epi_of_comp_epi (by rw [Tensor.src_mul, id_src, (swap_on _ _).tgt]) he

theorem map_mul_cut [C.Rectangle] {U V : C.Cut} (hU : U ≤ f.src.full) (hV : V ≤ g.src.full) :
    (f * g).map (U * V) = f.map U * g.map V :=
  Rectangle.map_mul hU hV

theorem mul_mono_left [C.Rectangle] {U V W : C.Cut} (h : U ≤ V) : U * W ≤ V * W :=
  sup_eq_right.mp (by rw [← Rectangle.sup_mul, sup_eq_right.mpr h])

theorem mul_mono_right [C.Rectangle] {U V W : C.Cut} (h : V ≤ W) : U * V ≤ U * W :=
  sup_eq_right.mp (by rw [← Rectangle.mul_sup, sup_eq_right.mpr h])

theorem mul_le_full_cut [C.Rectangle] {U V : C.Cut} (hU : U ≤ X.full) (hV : V ≤ Y.full) :
    U * V ≤ (X * Y).full := by
  rw [Rectangle.full_mul]
  exact (mul_mono_left hU).trans (mul_mono_right hV)

theorem im_mul_id [C.Rectangle] (f : C.Arr) (X : C.Ob) :
    (f * X.id).im = f.im * X.full := by
  rw [Arr.im, Tensor.src_mul, Rectangle.full_mul, map_mul_cut le_rfl le_rfl,
    show X.id.map X.id.src.full = X.full from map_id le_rfl]
  rfl

theorem im_id_mul [C.Rectangle] (X : C.Ob) (f : C.Arr) :
    (X.id * f).im = X.full * f.im := by
  rw [Arr.im, Tensor.src_mul, Rectangle.full_mul, map_mul_cut le_rfl le_rfl,
    show X.id.map X.id.src.full = X.full from map_id le_rfl]
  rfl

theorem ker_proj_mul_id [C.Ab] [C.Rectangle] [C.StrictZero] (hY : Y.Flat) {U : C.Cut} (hU : U ≤ X.full) :
    (X.proj U * Y.id).ker = U * Y.full := by
  have hex := hY (shortExact_sub_quot hU).toExact
  rw [← hex.eq, im_mul_id, incl_im hU]

theorem ker_id_mul_proj [C.Ab] [C.Rectangle] [C.StrictZero] (hX : X.Flat) {V : C.Cut} (hV : V ≤ Y.full) :
    (X.id * Y.proj V).ker = X.full * V := by
  have hex := flat_left_exact hX (shortExact_sub_quot hV).toExact
  rw [← hex.eq, im_id_mul, incl_im hV]

theorem map_id_mul_eq [C.Ab] [C.Rectangle] {U : C.Cut} (hU : U ≤ Y.full) :
    (X.id * Y.incl U).map (X.full * (Y.sub U).full) = X.full * U := by
  rw [map_mul_cut (f := X.id) (g := Y.incl U)
      (show X.full ≤ X.id.src.full from le_rfl)
      (show (Y.sub U).full ≤ (Y.incl U).src.full from le_rfl),
    map_id le_rfl, map_incl_full hU]

theorem map_mul_id_eq [C.Ab] [C.Rectangle] {U : C.Cut} (hU : U ≤ X.full) :
    (X.incl U * Y.id).map ((X.sub U).full * Y.full) = U * Y.full := by
  rw [map_mul_cut (f := X.incl U) (g := Y.id)
      (show (X.sub U).full ≤ (X.incl U).src.full from le_rfl)
      (show Y.full ≤ Y.id.src.full from le_rfl),
    map_incl_full hU, map_id le_rfl]

theorem exchange_mono_flat [C.Ab] [C.Rectangle] [C.StrictZero]
    {L M A : C.Ob} {ι : C.Arr} {U : C.Cut}
    (hι : Arr.On ι L M) (hm : ι.Mono) (hL : L.Flat) (hM : M.Flat)
    (hU : U ≤ A.full) (hQ : (A.quot U).Flat) :
    (ι.im * A.full) ⊓ (M.full * U) = (ι * A.id).map (L.full * U) := by
  have h1 : Arr.comp (M.id * A.proj U) (ι * A.id) = ι * A.proj U := by
    rw [← comp_mul_comp hι.tgt ((id_tgt A).trans (proj_src A U).symm),
      ← hι.tgt, id_comp, show A.id = (A.proj U).src.id by rw [proj_src], comp_id]
  have h2 : Arr.comp (ι * (A.quot U).id) (L.id * A.proj U) = ι * A.proj U := by
    rw [← comp_mul_comp ((id_tgt L).trans hι.src.symm) rfl,
      ← hι.src, comp_id, show (A.quot U).id = (A.proj U).tgt.id from rfl, id_comp]
  have hcomap : (ι * A.id).comap (M.full * U) = L.full * U := by
    rw [← ker_id_mul_proj hM hU, Arr.ker, ← comap_comp (M.id * A.proj U) (ι * A.id)
      (by simp only [Tensor.src_mul, Tensor.tgt_mul, id_src, id_tgt, hι.tgt, proj_src]), h1, ← h2]
    rw [comap_comp (ι * (A.quot U).id) (L.id * A.proj U)
      (by simp only [Tensor.src_mul, Tensor.tgt_mul, id_src, id_tgt, hι.src]; rfl)]
    have hmono : (ι * (A.quot U).id).Mono := flat_mono hQ hm
    change (L.id * A.proj U).comap (ι * (A.quot U).id).ker = L.full * U
    rw [hmono]
    exact ker_id_mul_proj hL hU
  calc (ι.im * A.full) ⊓ (M.full * U)
      = (M.full * U) ⊓ (ι * A.id).im := by rw [im_mul_id, inf_comm]
    _ = (ι * A.id).map ((ι * A.id).comap (M.full * U)) := (map_comap _ _).symm
    _ = (ι * A.id).map (L.full * U) := by rw [hcomap]

end TensorBasic

section MapBasic

variable [C.Ab] [D.Ab] (F : C.Map D) [F.Total] [F.PP]

theorem map_arr_id (X : C.Ob) : F.arr X.id = (F.ob X).id :=
  F.arr_id' X (Map.Total.all X)

theorem map_arr_comp {f g : C.Arr} (hgf : f.tgt = g.src) :
    F.arr (Arr.comp g f) = Arr.comp (F.arr g) (F.arr f) :=
  F.arr_comp' g f hgf (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)

theorem map_arr_on {X Y : C.Ob} {f : C.Arr} (hf : Arr.On f X Y) : Arr.On (F.arr f) (F.ob X) (F.ob Y) :=
  ⟨by rw [F.src_arr, hf.src], by rw [F.tgt_arr, hf.tgt]⟩

theorem map_cut_bot : F.cut ⊥ = ⊥ := Map.PP.bot

theorem map_cut_sup (U V : C.Cut) : F.cut (U ⊔ V) = F.cut U ⊔ F.cut V := Map.PP.sup U V

theorem map_cut_full (X : C.Ob) : F.cut X.full = (F.ob X).full :=
  Map.PP.full X (Map.Total.all X)

theorem map_cut_mono {U V : C.Cut} (h : U ≤ V) : F.cut U ≤ F.cut V := by
  have hs := sup_eq_right.mpr h
  exact sup_eq_right.mp (by rw [← map_cut_sup F, hs])

theorem map_cut_le_full {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    F.cut U ≤ (F.ob X).full :=
  (map_cut_mono F h).trans_eq (map_cut_full F X)

theorem map_cut_inf {X : C.Ob} {U V : C.Cut} (hU : U ≤ X.full) (hV : V ≤ X.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V :=
  Map.PP.inf U V (Map.Total.all X) hU hV

theorem map_cut_map (f : C.Arr) {U : C.Cut} (hU : U ≤ f.src.full) :
    F.cut (f.map U) = (F.arr f).map (F.cut U) :=
  Map.PP.map f U (Map.Total.all _) (Map.Total.all _) hU

theorem map_cut_comap (f : C.Arr) {U : C.Cut} (hU : U ≤ f.tgt.full) :
    F.cut (f.comap U) = (F.arr f).comap (F.cut U) :=
  Map.PP.comap f U (Map.Total.all _) (Map.Total.all _) hU

theorem map_cut_im (f : C.Arr) : F.cut f.im = (F.arr f).im := by
  rw [Arr.im, map_cut_map F f le_rfl, map_cut_full F, Arr.im, F.src_arr]

theorem map_cut_ker (f : C.Arr) : F.cut f.ker = (F.arr f).ker := by
  rw [Arr.ker, map_cut_comap F f bot_le, map_cut_bot F, Arr.ker]

theorem map_arr_mono {f : C.Arr} (hm : f.Mono) : (F.arr f).Mono := by
  rw [Arr.Mono, ← map_cut_ker F, hm, map_cut_bot F]

theorem map_arr_epi {f : C.Arr} (he : f.Epi) : (F.arr f).Epi := by
  rw [Arr.Epi, ← map_cut_im F, he, map_cut_full F, F.tgt_arr]

theorem map_arr_iso {f : C.Arr} (hi : f.Iso) : (F.arr f).Iso :=
  ⟨map_arr_mono F hi.1, map_arr_epi F hi.2⟩

theorem map_shortExact {f g : C.Arr} (h : ShortExact f g) : ShortExact (F.arr f) (F.arr g) :=
  ⟨⟨by rw [F.tgt_arr, F.src_arr, h.mid],
    by rw [← map_cut_im F, h.eq, map_cut_ker F]⟩,
   map_arr_mono F h.mono, map_arr_epi F h.epi⟩

end MapBasic

section MapTensor

variable [C.Ab] [D.Ab] [C.Tensor] [D.Tensor] [C.Rectangle] [D.Rectangle]
  [C.Tag] [D.Tag] (F : C.Map D) [F.Total] [F.PP] [F.Sym] [F.Strict]

theorem map_ob_one : F.ob 1 = 1 := by
  have hu : F.unit = 1 := Map.StrictMul.unit_one
  have := (Map.splits F).unit_on.src
  change F.unit.src = F.ob 1 at this
  rw [hu] at this
  exact this.symm.trans (by
    have h1 : (1 : D.Arr).src = (1 : D.Ob) := by
      have := Tensor.id_one (C := D); rw [← this]; rfl
    exact h1)

theorem map_ob_mul (X Y : C.Ob) : F.ob (X * Y) = F.ob X * F.ob Y := by
  have h1 : (F.split X Y).src = F.ob (X * Y) := (F.splits.split_on X Y).src
  have h2 := Map.StrictMul.split_id (F := F) X Y (Map.Total.all X) (Map.Total.all Y)
  rw [h2] at h1
  exact h1.symm

theorem map_arr_mul (f g : C.Arr) : F.arr (f * g) = F.arr f * F.arr g := by
  have h := Map.Sym.natural (F := F) f g
    (Map.Total.all _) (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)
  have hs1 := Map.StrictMul.split_id (F := F) f.src g.src (Map.Total.all _) (Map.Total.all _)
  have hs2 := Map.StrictMul.split_id (F := F) f.tgt g.tgt (Map.Total.all _) (Map.Total.all _)
  change Arr.comp (F.arr f * F.arr g) (F.split f.src g.src) =
    Arr.comp (F.split f.tgt g.tgt) (F.arr (f * g)) at h
  rw [hs1, hs2] at h
  have h1 : Arr.comp (F.arr f * F.arr g) (F.ob f.src * F.ob g.src).id = F.arr f * F.arr g := by
    simpa [Tensor.src_mul, F.src_arr] using comp_id (F.arr f * F.arr g)
  have h2 : Arr.comp (F.ob f.tgt * F.ob g.tgt).id (F.arr (f * g)) = F.arr (f * g) := by
    simpa [F.tgt_arr, map_ob_mul F, Tensor.tgt_mul] using id_comp (F.arr (f * g))
  rw [h1, h2] at h
  exact h.symm

theorem map_arr_incl {X : C.Ob} {U : C.Cut} (hU : U ≤ X.full) :
    F.arr (X.incl U) = (F.ob X).incl (F.cut U) :=
  Map.StrictSub.incl X U (Map.Total.all _) (Map.Total.all _) hU

theorem map_arr_proj {X : C.Ob} {U : C.Cut} (hU : U ≤ X.full) :
    F.arr (X.proj U) = (F.ob X).proj (F.cut U) :=
  Map.StrictQuot.proj X U (Map.Total.all _) (Map.Total.all _) hU

end MapTensor

end TensorAndMap

end Conjectures.Bsd.TiltFresh.Cat

