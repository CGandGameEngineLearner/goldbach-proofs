import Conjectures.Bsd.ClosureStFinishService.LocLoss

/-
Cancel/into/outOf/inv, stack bundle/rank/degree, Coh isogenies,
pre/post subquotients, local iso/epi, sharp isogenies, and shortfall helpers.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
Cat/Cancel, C03/Coh/{Sub,Mul}, C03/Loc/Loss/{Generic,Equality,Interval},
C04/Slot/{Local,Sharp,SharpCut,SharpLoss,Shortfall}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.LocalAux

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ### into / outOf / inv / subMap / quotMap -/

section CancelAux
variable {C : Sheet} {A B D : C.Ob} {f g i p : C.Arr}

theorem mono_inj_on (hm : i.Mono) {x y : C.El}
    (hx : x ∈ i.src.full) (hy : y ∈ i.src.full) (he : i x = i y) : x = y := by
  have hd : i (x - y) = 0 := by
    change i.run (x - y) = 0; rw [i.run.map_sub, show i.run x = i.run y from he, sub_self]
  have hk : x - y ∈ i.ker := Arr.mem_ker.mpr ⟨by
    rw [sub_eq_add_neg]; exact i.src.full.sg.add_mem hx (i.src.full.sg.neg_mem hy), hd⟩
  rw [hm] at hk
  exact sub_eq_zero.mp (mem_cut_bot.mp hk)

theorem into_exists (hm : i.Mono) (ht : f.tgt = i.tgt) (hle : f.im ≤ i.im) :
    ∃ g : C.Arr, Arr.On g f.src i.src ∧ Arr.comp i g = f := by
  classical
  have ex : ∀ x, ∃ y, y ∈ i.src.full ∧ i y = f x := fun x =>
    Arr.mem_im.mp (hle (f.apply_mem_im x))
  let pick : C.El → C.El := fun x => (ex x).choose
  have hmem : ∀ x, pick x ∈ i.src.full := fun x => (ex x).choose_spec.1
  have hval : ∀ x, i (pick x) = f x := fun x => (ex x).choose_spec.2
  let g_fun : C.El →+ C.El :=
    { toFun := pick
      map_zero' := mono_inj_on hm (hmem 0) i.src.full.zero_mem
        (by rw [hval 0, map_zero f.run, map_zero i.run])
      map_add' := fun x y => mono_inj_on hm (hmem (x + y))
        (i.src.full.sg.add_mem (hmem x) (hmem y))
        (by rw [hval (x + y), map_add f.run, map_add i.run, hval x, hval y]) }
  have hsrc : ∀ x, g_fun (C.pr f.src x) = g_fun x := fun x =>
    mono_inj_on hm (hmem (f.src.id x)) (hmem x)
      (by change i (pick (f.src.id x)) = i (pick x); rw [hval, hval, Arr.apply_id rfl])
  have htgt : ∀ x, g_fun x ∈ C.fiber i.src := fun x => hmem x
  have hzip_fs : ∀ {X Y : C.Ob} {z : C.El}, z ∈ (X.plus Y).full →
      zip X Y (X.fst Y z) (X.snd Y z) = z := fun {X Y z} hz => by
    have := congrArg (fun a : C.Arr => a z) (inl_fst_add_inr_snd X Y)
    rw [Ob.id_apply hz] at this
    exact (Arr.add_apply (f := (X.inl Y).comp (X.fst Y)) (g := (X.inr Y).comp (X.snd Y))
      ⟨rfl, rfl⟩ z).symm.trans this
  have hgr_eq : (f.copair (-i)).ker.sg =
      (C.fiber f.src).map (C.inl f.src i.src + (C.inr f.src i.src).comp g_fun) := by
    apply AddSubgroup.ext
    intro z
    constructor
    · intro hz
      have hzf : z ∈ (f.src.plus i.src).full := by
        have := (Arr.mem_ker.mp hz).1
        rwa [src_copair, show (-i).src = i.src from rfl] at this
      have h0 : (f.copair (-i)) z = 0 := (Arr.mem_ker.mp hz).2
      let x := f.src.fst i.src z
      let y := f.src.snd i.src z
      have hz_eq : zip f.src i.src x y = z := hzip_fs hzf
      have hxy : f x = i y := by
        rw [← hz_eq, copair_apply (g := -i) ht] at h0
        change f (f.src.fst i.src (zip f.src i.src x y)) +
            -(i (f.src.snd i.src (zip f.src i.src x y))) = 0 at h0
        rw [fst_zip, snd_zip, Arr.apply_id rfl, Arr.apply_id rfl, ← sub_eq_add_neg, sub_eq_zero] at h0
        exact h0
      have hy_mem : y ∈ i.src.full := by
        have := (f.src.snd i.src).apply_mem z; rwa [Ob.tgt_snd] at this
      have hx_mem : x ∈ f.src.full := by
        have := (f.src.fst i.src).apply_mem z; rwa [Ob.tgt_fst] at this
      have hy_eq : pick x = y := mono_inj_on hm (hmem x) hy_mem (by rw [hval x, hxy])
      refine ⟨x, hx_mem, ?_⟩
      change zip f.src i.src x (pick x) = z
      rw [hy_eq, hz_eq]
    · rintro ⟨x, hx, rfl⟩
      have hmem_z : zip f.src i.src x (pick x) ∈ (f.copair (-i)).src.full := by
        rw [src_copair, show (-i).src = i.src from rfl]
        exact zip_mem f.src i.src x (pick x)
      refine Arr.mem_ker.mpr ⟨hmem_z, ?_⟩
      change (f.copair (-i)) (zip f.src i.src x (pick x)) = 0
      rw [copair_apply (g := -i) ht]
      change f (f.src.fst i.src (zip f.src i.src x (pick x))) +
          -(i (f.src.snd i.src (zip f.src i.src x (pick x)))) = 0
      rw [fst_zip, snd_zip, Arr.apply_id rfl, Arr.apply_id rfl, hval x, add_neg_cancel]
  have hgood : g_fun ∈ C.arrows f.src i.src :=
    C.graph_rule f.src i.src g_fun hsrc htgt (hgr_eq ▸ (f.copair (-i)).ker.adm)
  let g : C.Arr := ⟨f.src, i.src, g_fun, hgood⟩
  refine ⟨g, ⟨rfl, rfl⟩, Arr.ext rfl ht.symm fun x => ?_⟩
  rw [Arr.comp_apply]
  exact hval x

theorem comp_into (hm : i.Mono) (ht : f.tgt = i.tgt) (hle : f.im ≤ i.im) :
    Arr.comp i (f.into i) = f := by
  have hu : ∃! g, Arr.On g f.src i.src ∧ Arr.comp i g = f := by
    obtain ⟨g, hgon, hgeq⟩ := into_exists hm ht hle
    refine ⟨g, ⟨hgon, hgeq⟩, fun g' ⟨hg'on, hg'eq⟩ => ?_⟩
    exact mono_cancel_left hm hg'on.tgt hgon.tgt (hg'eq.trans hgeq.symm)
  exact Arr.pick_spec hu

theorem outOf_comp (he : p.Epi) (hs : f.src = p.src) (hle : p.ker ≤ f.ker) :
    Arr.comp (f.outOf p) p = f := by
  have hu : ∃! g, Arr.On g p.tgt f.tgt ∧ Arr.comp g p = f := by
    obtain ⟨g, hgon, hgeq, _⟩ := outOf_exists he hs hle
    refine ⟨g, ⟨hgon, hgeq⟩, fun g' ⟨hg'on, hg'eq⟩ => ?_⟩
    exact epi_cancel_right he hg'on.src hgon.src (hg'eq.trans hgeq.symm)
  exact Arr.pick_spec hu

theorem iso_comp_inv (hf : f.Iso) : Arr.comp f f.inv = f.tgt.id :=
  comp_into hf.1 (by rw [Ob.tgt_id]) (by rw [Ob.im_id, hf.2])

theorem iso_inv_comp (hf : f.Iso) : Arr.comp f.inv f = f.src.id := by
  apply mono_cancel_left hf.1 (by rw [Arr.tgt_comp, Arr.tgt_inv])
    (by rw [Ob.tgt_id])
  rw [← Arr.comp_assoc, iso_comp_inv hf, Arr.id_comp rfl, Arr.comp_id rfl]

theorem iso_inv_iso (hf : f.Iso) : f.inv.Iso :=
  ⟨mono_of_left_inv (g := f) (by rw [Arr.src_inv]; exact iso_comp_inv hf),
   epi_of_right_inv (g := f) (by rw [Arr.tgt_inv]; exact iso_inv_comp hf)⟩

theorem comp_subMap [C.Reg] {U V : C.Cut} (hu : U ≤ f.src.full) (hv : V ≤ f.tgt.full)
    (hle : f.map U ≤ V) :
    Arr.comp (f.tgt.incl V) (f.subMap U V) = Arr.comp f (f.src.incl U) := by
  apply comp_into (f.tgt.mono_incl V) (by rw [Arr.tgt_comp, Ob.tgt_incl])
  rw [Ob.im_incl hv, Arr.im_comp, Ob.im_incl hu]
  exact hle

theorem quotMap_comp [C.Ab] {U V : C.Cut} (hu : U ≤ f.src.full) (hv : V ≤ f.tgt.full)
    (hle : f.map U ≤ V) :
    Arr.comp (f.quotMap U V) (f.src.proj U) = Arr.comp (f.tgt.proj V) f := by
  apply outOf_comp (f.src.epi_proj U) (by rw [Arr.src_comp, Ob.src_proj])
  rw [Ob.ker_proj hu, Arr.ker_comp (Ob.src_proj f.tgt V).symm, Ob.ker_proj hv]
  exact (arr_map_le_iff_le_comap f hu).mp hle

theorem mono_quotMap [C.Ab] {U V : C.Cut} (hu : U ≤ f.src.full) (hv : V ≤ f.tgt.full)
    (heq : f.comap V = U) : (f.quotMap U V).Mono := by
  have hle : f.map U ≤ V := (arr_map_le_iff_le_comap f hu).mpr heq.ge
  have hsq := quotMap_comp hu hv hle
  change (f.quotMap U V).ker = ⊥
  rw [← le_bot_iff]
  intro y hy
  have hym : y ∈ (f.src.proj U).im := by
    rw [f.src.epi_proj U, Ob.tgt_proj]
    have h1 := (Arr.mem_ker.mp hy).1
    rwa [Arr.src_quotMap] at h1
  obtain ⟨x, hx, rfl⟩ := Arr.mem_im.mp hym
  have h0 : f.tgt.proj V (f x) = 0 := by
    have := (Arr.mem_ker.mp hy).2
    rw [← Arr.comp_apply, hsq, Arr.comp_apply] at this
    exact this
  have hx' : x ∈ f.src.full := by rwa [← Ob.src_proj f.src U]
  have hfx' : f x ∈ (f.tgt.proj V).src.full := by rw [Ob.src_proj]; exact f.apply_mem x
  have hmem : x ∈ f.comap V := Arr.mem_comap.mpr ⟨hx', by
    have hk : f x ∈ (f.tgt.proj V).ker := Arr.mem_ker.mpr ⟨hfx', h0⟩
    rwa [Ob.ker_proj hv] at hk⟩
  rw [heq, ← Ob.ker_proj hu] at hmem
  exact mem_cut_bot.mpr (Arr.mem_ker.mp hmem).2

theorem epi_quotMap [C.Ab] {U V : C.Cut} (hu : U ≤ f.src.full) (hv : V ≤ f.tgt.full)
    (hle : f.map U ≤ V) (he : f.Epi) : (f.quotMap U V).Epi := by
  have hsq := quotMap_comp hu hv hle
  have hc : (Arr.comp (f.tgt.proj V) f).Epi :=
    epi_comp (f.tgt.epi_proj V) he (Ob.src_proj f.tgt V).symm
  rw [← hsq] at hc
  exact le_antisymm (f.quotMap U V).im_le_full (hc.ge.trans (by
    rw [Arr.im_comp]; exact (f.quotMap U V).map_le_im _))

private theorem zip_fst_snd_eq {X Y : C.Ob} {z : C.El} (hz : z ∈ (X.plus Y).full) :
    zip X Y (X.fst Y z) (X.snd Y z) = z := by
  have := congrArg (fun a : C.Arr => a z) (inl_fst_add_inr_snd X Y)
  rw [Ob.id_apply hz] at this
  exact (Arr.add_apply (f := (X.inl Y).comp (X.fst Y)) (g := (X.inr Y).comp (X.snd Y))
    ⟨rfl, rfl⟩ z).symm.trans this

private theorem mono_plus_iff {f g : C.Arr} :
    (HasPlus.plus f g).Mono ↔ f.Mono ∧ g.Mono := by
  constructor
  · intro hm
    constructor
    · change f.ker = ⊥; rw [← le_bot_iff]; intro x hx
      have hz : zip f.src g.src x 0 ∈ (HasPlus.plus f g).ker :=
        Arr.mem_ker.mpr ⟨by rw [src_arr_plus]; exact zip_mem f.src g.src x 0, by
          rw [arr_plus_apply, fst_zip, snd_zip,
              Ob.id_apply (Arr.mem_ker.mp hx).1, Ob.id_apply g.src.full.zero_mem,
              (Arr.mem_ker.mp hx).2, g.run.map_zero, zip_zero_zero]⟩
      rw [hm] at hz
      have h0 : zip f.src g.src x 0 = zip f.src g.src 0 0 := by
        rw [mem_cut_bot.mp hz, zip_zero_zero]
      exact mem_cut_bot.mpr ((zip_eq_iff (Arr.mem_ker.mp hx).1 g.src.full.zero_mem
        f.src.full.zero_mem g.src.full.zero_mem).mp h0).1
    · change g.ker = ⊥; rw [← le_bot_iff]; intro y hy
      have hz : zip f.src g.src 0 y ∈ (HasPlus.plus f g).ker :=
        Arr.mem_ker.mpr ⟨by rw [src_arr_plus]; exact zip_mem f.src g.src 0 y, by
          rw [arr_plus_apply, fst_zip, snd_zip,
              Ob.id_apply f.src.full.zero_mem, Ob.id_apply (Arr.mem_ker.mp hy).1,
              f.run.map_zero, (Arr.mem_ker.mp hy).2, zip_zero_zero]⟩
      rw [hm] at hz
      have h0 : zip f.src g.src 0 y = zip f.src g.src 0 0 := by
        rw [mem_cut_bot.mp hz, zip_zero_zero]
      exact mem_cut_bot.mpr ((zip_eq_iff f.src.full.zero_mem (Arr.mem_ker.mp hy).1
        f.src.full.zero_mem g.src.full.zero_mem).mp h0).2
  · rintro ⟨hf, hg⟩
    change (HasPlus.plus f g).ker = ⊥; rw [← le_bot_iff]; intro z hz
    have hzf : z ∈ (f.src.plus g.src).full := (Arr.mem_ker.mp hz).1
    have h0 : zip f.tgt g.tgt (f (f.src.fst g.src z)) (g (f.src.snd g.src z)) = zip f.tgt g.tgt 0 0 := by
      rw [← arr_plus_apply, (Arr.mem_ker.mp hz).2, zip_zero_zero]
    obtain ⟨h1, h2⟩ := (zip_eq_iff (f.apply_mem _) (g.apply_mem _)
      f.tgt.full.zero_mem g.tgt.full.zero_mem).mp h0
    have hf_m : f.src.fst g.src z ∈ f.src.full := by
      have := (f.src.fst g.src).apply_mem z; rwa [Ob.tgt_fst] at this
    have hg_m : f.src.snd g.src z ∈ g.src.full := by
      have := (f.src.snd g.src).apply_mem z; rwa [Ob.tgt_snd] at this
    have hx0 : f.src.fst g.src z = 0 := mem_cut_bot.mp (hf.le (Arr.mem_ker.mpr ⟨hf_m, h1⟩))
    have hy0 : f.src.snd g.src z = 0 := mem_cut_bot.mp (hg.le (Arr.mem_ker.mpr ⟨hg_m, h2⟩))
    exact mem_cut_bot.mpr (by rw [← zip_fst_snd_eq hzf, hx0, hy0, zip_zero_zero])

private theorem epi_plus_iff {f g : C.Arr} :
    (HasPlus.plus f g).Epi ↔ f.Epi ∧ g.Epi := by
  constructor
  · intro he
    constructor
    · refine le_antisymm f.im_le_full fun x hx => ?_
      have hz_im : zip f.tgt g.tgt x 0 ∈ (HasPlus.plus f g).im := by
        rw [he, tgt_arr_plus]; exact zip_mem f.tgt g.tgt x 0
      obtain ⟨z, hz, hze⟩ := Arr.mem_im.mp hz_im
      rw [arr_plus_apply] at hze
      have hf_m : f.src.fst g.src z ∈ f.src.full := by
        have := (f.src.fst g.src).apply_mem z; rwa [Ob.tgt_fst] at this
      exact Arr.mem_im.mpr ⟨f.src.fst g.src z, hf_m,
        ((zip_eq_iff (f.apply_mem _) (g.apply_mem _) hx g.tgt.full.zero_mem).mp hze).1⟩
    · refine le_antisymm g.im_le_full fun y hy => ?_
      have hz_im : zip f.tgt g.tgt 0 y ∈ (HasPlus.plus f g).im := by
        rw [he, tgt_arr_plus]; exact zip_mem f.tgt g.tgt 0 y
      obtain ⟨z, hz, hze⟩ := Arr.mem_im.mp hz_im
      rw [arr_plus_apply] at hze
      have hg_m : f.src.snd g.src z ∈ g.src.full := by
        have := (f.src.snd g.src).apply_mem z; rwa [Ob.tgt_snd] at this
      exact Arr.mem_im.mpr ⟨f.src.snd g.src z, hg_m,
        ((zip_eq_iff (f.apply_mem _) (g.apply_mem _) f.tgt.full.zero_mem hy).mp hze).2⟩
  · rintro ⟨hf, hg⟩
    refine le_antisymm (HasPlus.plus f g).im_le_full fun z hz => ?_
    have hzf : z ∈ (f.tgt.plus g.tgt).full := by rwa [← tgt_arr_plus]
    have h1_m : f.tgt.fst g.tgt z ∈ f.im := by
      rw [hf]; have := (f.tgt.fst g.tgt).apply_mem z; rwa [Ob.tgt_fst] at this
    have h2_m : f.tgt.snd g.tgt z ∈ g.im := by
      rw [hg]; have := (f.tgt.snd g.tgt).apply_mem z; rwa [Ob.tgt_snd] at this
    obtain ⟨x, hx, hxe⟩ := Arr.mem_im.mp h1_m
    obtain ⟨y, hy, hye⟩ := Arr.mem_im.mp h2_m
    refine Arr.mem_im.mpr ⟨zip f.src g.src x y, by rw [src_arr_plus]; exact zip_mem f.src g.src x y, ?_⟩
    rw [arr_plus_apply, fst_zip, snd_zip, Ob.id_apply hx, Ob.id_apply hy, hxe, hye, zip_fst_snd_eq hzf]

end CancelAux

/-! ### Stack compatibility helpers (avoiding CatStackA/B/C Sheet.Stack.plus clash) -/

section StackCompat
variable {C D : Sheet} [C.Ab] [D.Ab] {ι : Type*} [Fintype ι]

private theorem ob_sum_apply (X Y : C.Ob) (t : Finset ι) (f : ι → C.Arr) (x : C.El) :
    X.sum Y t f x = ∑ i ∈ t, Y.id (f i (X.id x)) := by
  change (∑ i ∈ t, (Y.id.comp ((f i).comp X.id)).run) x = _
  rw [AddMonoidHom.finsetSum_apply]; rfl

private theorem ob_sumAll_apply (X Y : C.Ob) (f : ι → C.Arr) (x : C.El) :
    X.sumAll Y f x = ∑ i, Y.id (f i (X.id x)) := by
  have heq : X.sumAll Y f = X.sum Y Finset.univ f := by
    unfold Ob.sumAll
    exact congrArg (fun s : Finset ι => X.sum Y s f) (Finset.ext fun i => by simp)
  rw [heq]; exact ob_sum_apply X Y Finset.univ f x

private def stackBox (s : C.Stack ι) (U : ι → C.Cut) : C.Cut :=
  if h : (Finset.univ : Finset ι).Nonempty then
    s.total.full ⊓ Finset.univ.inf' h (fun i => (s.pr i).comap (U i))
  else
    s.total.full

omit [C.Ab] in
private theorem stack_mono_inc (s : C.Stack ι) (i : ι) : (s.inc i).Mono :=
  mono_of_left_inv (g := s.pr i) (by rw [s.pr_inc i, (s.inc_on i).src])

private theorem stack_sum_inc_pr_apply (s : C.Stack ι) {x : C.El} (hx : x ∈ s.total.full) :
    ∑ i, s.inc i (s.pr i x) = x := by
  have := congrArg (fun a : C.Arr => a x) s.sum_inc_pr
  rw [ob_sumAll_apply, Ob.id_apply hx] at this
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [Arr.comp_apply, Arr.id_apply_apply (s.inc_on i).tgt (s.pr i x)]

private theorem stack_box_le_full (s : C.Stack ι) (U : ι → C.Cut) :
    stackBox s U ≤ s.total.full := by
  unfold stackBox; split_ifs; exact inf_le_left; exact le_rfl

private theorem stack_le_box_iff (s : C.Stack ι) {W : C.Cut} (hw : W ≤ s.total.full) {U : ι → C.Cut} :
    W ≤ stackBox s U ↔ ∀ i, (s.pr i).map W ≤ U i := by
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · simp only [stackBox, dif_pos h, le_inf_iff, hw, true_and, Finset.le_inf'_iff,
      Finset.mem_univ, forall_const]
    exact forall_congr' fun i => (arr_map_le_iff_le_comap (s.pr i) ((s.pr_on i).src.symm ▸ hw)).symm
  · have hemp : IsEmpty ι := ⟨fun i => h ⟨i, Finset.mem_univ i⟩⟩
    rw [stackBox, dif_neg h]
    exact ⟨fun _ i => (hemp.false i).elim, fun _ => hw⟩

private theorem stack_map_inc_le_box (s : C.Stack ι) (U : ι → C.Cut) (i : ι) :
    (s.inc i).map (U i) ≤ stackBox s U := by
  rw [stack_le_box_iff s ((s.inc_on i).tgt ▸ (s.inc i).map_le_full (U i))]
  intro j
  rw [← Arr.map_comp]
  by_cases h : j = i
  · subst h
    rw [s.pr_inc j, Ob.map_id]; exact inf_le_left
  · rw [s.pr_inc_ne h]
    intro y hy
    obtain ⟨u, _, rfl⟩ := Arr.mem_map.mp hy
    rw [Ob.zero_apply]
    exact (U j).sg.zero_mem

private theorem stack_map_pr_box (s : C.Stack ι) {U : ι → C.Cut}
    (h : ∀ i, U i ≤ (s.part i).full) (i : ι) :
    (s.pr i).map (stackBox s U) = U i := by
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  refine le_antisymm ?_ ?_
  · rw [arr_map_le_iff_le_comap (s.pr i) ((s.pr_on i).src.symm ▸ stack_box_le_full s U)]
    simpa only [stackBox, dif_pos hne] using
      (inf_le_right.trans (Finset.inf'_le (f := fun j => (s.pr j).comap (U j)) (Finset.mem_univ i)))
  · calc U i = (s.pr i).map ((s.inc i).map (U i)) := by
          rw [← Arr.map_comp, s.pr_inc i, Ob.map_id, inf_eq_left.mpr (h i)]
      _ ≤ (s.pr i).map (stackBox s U) := (s.pr i).map_mono (stack_map_inc_le_box s U i)

private def stackMap (s : C.Stack ι) (F : C.Map D) [F.Total] [F.PP] : D.Stack ι where
  total := F.ob s.total
  part i := F.ob (s.part i)
  inc i := F.arr (s.inc i)
  pr i := F.arr (s.pr i)
  inc_on i := ⟨by rw [F.src_arr, (s.inc_on i).src], by rw [F.tgt_arr, (s.inc_on i).tgt]⟩
  pr_on i := ⟨by rw [F.src_arr, (s.pr_on i).src], by rw [F.tgt_arr, (s.pr_on i).tgt]⟩
  pr_inc i := by
    rw [← arr_compT F ((s.inc_on i).tgt.trans (s.pr_on i).src.symm), s.pr_inc i, arr_idT F]
  pr_inc_ne h := by
    rw [← arr_compT F ((s.inc_on _).tgt.trans (s.pr_on _).src.symm), s.pr_inc_ne h, arr_zeroT F]
  sum_inc_pr := by
    have hsum : ∀ t : Finset ι,
        F.arr (s.total.sum s.total t (fun i => Arr.comp (s.inc i) (s.pr i))) =
        (F.ob s.total).sum (F.ob s.total) t (fun i => Arr.comp (F.arr (s.inc i)) (F.arr (s.pr i))) := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty =>
        change F.arr (s.total.zero s.total) = (F.ob s.total).zero (F.ob s.total)
        exact arr_zeroT F s.total s.total
      | @insert i t hi ih =>
        have h1 : s.total.sum s.total (insert i t) (fun j => Arr.comp (s.inc j) (s.pr j)) =
            Arr.comp (s.inc i) (s.pr i) + s.total.sum s.total t (fun j => Arr.comp (s.inc j) (s.pr j)) :=
          Arr.ext (by rw [Arr.src_add, Arr.src_comp, (s.pr_on i).src]; rfl)
            (by rw [Arr.tgt_add, Arr.tgt_comp, (s.inc_on i).tgt]; rfl) fun x => by
            rw [ob_sum_apply, Finset.sum_insert hi,
                Arr.add_apply (f := Arr.comp (s.inc i) (s.pr i))
                  (g := s.total.sum s.total t (fun j => Arr.comp (s.inc j) (s.pr j)))
                  ⟨(s.pr_on i).src, (s.inc_on i).tgt⟩,
                ob_sum_apply]
            congr 1
            rw [Arr.comp_apply, Arr.comp_apply,
                Ob.id_apply ((s.inc_on i).tgt ▸ (s.inc i).apply_mem _),
                Arr.apply_id (s.pr_on i).src]
        have h2 : (F.ob s.total).sum (F.ob s.total) (insert i t) (fun j => Arr.comp (F.arr (s.inc j)) (F.arr (s.pr j))) =
            Arr.comp (F.arr (s.inc i)) (F.arr (s.pr i)) +
              (F.ob s.total).sum (F.ob s.total) t (fun j => Arr.comp (F.arr (s.inc j)) (F.arr (s.pr j))) :=
          Arr.ext (by rw [Arr.src_add, Arr.src_comp, F.src_arr, (s.pr_on i).src]; rfl)
            (by rw [Arr.tgt_add, Arr.tgt_comp, F.tgt_arr, (s.inc_on i).tgt]; rfl) fun x => by
            rw [ob_sum_apply, Finset.sum_insert hi,
                Arr.add_apply (f := Arr.comp (F.arr (s.inc i)) (F.arr (s.pr i)))
                  (g := (F.ob s.total).sum (F.ob s.total) t (fun j => Arr.comp (F.arr (s.inc j)) (F.arr (s.pr j))))
                  ⟨by rw [Arr.src_comp, F.src_arr, (s.pr_on i).src]; rfl,
                   by rw [Arr.tgt_comp, F.tgt_arr, (s.inc_on i).tgt]; rfl⟩,
                ob_sum_apply]
            congr 1
            have hm_inc : (F.arr (s.inc i)) ((F.arr (s.pr i)) ((F.ob s.total).id x)) ∈ (F.ob s.total).full := by
              have hmem := (F.arr (s.inc i)).apply_mem ((F.arr (s.pr i)) ((F.ob s.total).id x))
              rwa [F.tgt_arr, (s.inc_on i).tgt] at hmem
            rw [Arr.comp_apply, Arr.comp_apply, Ob.id_apply hm_inc,
                Arr.apply_id (by rw [F.src_arr, (s.pr_on i).src])]
        have hpar : (Arr.comp (s.inc i) (s.pr i)).Par
            (s.total.sum s.total t (fun j => Arr.comp (s.inc j) (s.pr j))) :=
          ⟨by rw [Arr.src_comp, (s.pr_on i).src]; rfl,
           by rw [Arr.tgt_comp, (s.inc_on i).tgt]; rfl⟩
        rw [h1, h2, arr_addT F hpar,
            arr_compT F ((s.pr_on i).tgt.trans (s.inc_on i).src.symm), ih]
    have hs := hsum Finset.univ
    have he1 : s.total.sumAll s.total (fun i => Arr.comp (s.inc i) (s.pr i)) =
        s.total.sum s.total Finset.univ (fun i => Arr.comp (s.inc i) (s.pr i)) := by
      unfold Ob.sumAll; exact congrArg (fun u => s.total.sum s.total u _) (Finset.ext fun i => by simp)
    have he2 : (F.ob s.total).sumAll (F.ob s.total) (fun i => Arr.comp (F.arr (s.inc i)) (F.arr (s.pr i))) =
        (F.ob s.total).sum (F.ob s.total) Finset.univ (fun i => Arr.comp (F.arr (s.inc i)) (F.arr (s.pr i))) := by
      unfold Ob.sumAll; exact congrArg (fun u => (F.ob s.total).sum (F.ob s.total) u _) (Finset.ext fun i => by simp)
    rw [he2, ← hs, ← he1, s.sum_inc_pr, arr_idT F]

private theorem stack_box_eq_sup (s : C.Stack ι) {U : ι → C.Cut}
    (h : ∀ i, U i ≤ (s.part i).full) :
    stackBox s U = Finset.univ.sup (fun i => (s.inc i).map (U i)) := by
  refine le_antisymm ?_ (Finset.sup_le fun i _ => stack_map_inc_le_box s U i)
  intro x hx
  have hxf : x ∈ s.total.full := stack_box_le_full s U hx
  rw [← stack_sum_inc_pr_apply s hxf]
  have hsum_mem : ∀ t : Finset ι, (∀ i ∈ t, s.inc i (s.pr i x) ∈ t.sup (fun j => (s.inc j).map (U j))) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      intro j hj
      rw [Finset.sup_insert]
      rcases Finset.mem_insert.mp hj with rfl | hjt
      · have hne : (Finset.univ : Finset ι).Nonempty := ⟨j, Finset.mem_univ j⟩
        have hmem_j : s.pr j x ∈ U j := by
          simp only [stackBox, dif_pos hne] at hx
          exact (Arr.mem_comap.mp (Finset.inf'_le (f := fun k => (s.pr k).comap (U k)) (Finset.mem_univ j) hx.2)).2
        exact (le_sup_left : (s.inc j).map (U j) ≤ _) (Arr.mem_map_of_mem (s.inc j) hmem_j)
      · exact (le_sup_right : t.sup (fun k => (s.inc k).map (U k)) ≤ _) (ih j hjt)
  have hfin : ∀ t : Finset ι, (∀ i ∈ t, s.inc i (s.pr i x) ∈ t.sup (fun j => (s.inc j).map (U j))) →
      ∑ i ∈ t, s.inc i (s.pr i x) ∈ t.sup (fun j => (s.inc j).map (U j)) := by
    intro t ht
    exact (t.sup (fun j => (s.inc j).map (U j))).sg.sum_mem ht
  exact hfin Finset.univ (hsum_mem Finset.univ)

private theorem stack_charge_box (s : C.Stack ι) (q : C.Charge) {U : ι → C.Cut}
    (h : ∀ i, U i ≤ (s.part i).full) :
    q (stackBox s U) = ∑ i, q (U i) := by
  classical
  have hsup : ∀ t : Finset ι, q (t.sup fun i => (s.inc i).map (U i)) = ∑ i ∈ t, q (U i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [q.zero]
    | @insert i t hi ih =>
      rw [Finset.sup_insert, Finset.sum_insert hi]
      have hdisj : (s.inc i).map (U i) ⊓ t.sup (fun j => (s.inc j).map (U j)) = ⊥ := by
        rw [← le_bot_iff]
        intro x ⟨hxi, hxt⟩
        have hpr0 : s.pr i x = 0 := by
          have hm : (s.pr i).map (t.sup fun j => (s.inc j).map (U j)) ≤ ⊥ := by
            rw [arr_map_le_iff_le_comap (s.pr i)
              ((s.pr_on i).src.symm ▸ Finset.sup_le fun j _ => (s.inc_on j).tgt ▸ (s.inc j).map_le_full _)]
            refine Finset.sup_le fun j hj => ?_
            rw [← arr_map_le_iff_le_comap (s.pr i) ((s.pr_on i).src.symm ▸ (s.inc_on j).tgt ▸ (s.inc j).map_le_full _),
                ← Arr.map_comp, s.pr_inc_ne (show i ≠ j from fun e => hi (e ▸ hj))]
            intro y hy; obtain ⟨u, _, rfl⟩ := Arr.mem_map.mp hy; exact mem_cut_bot.mpr rfl
          exact mem_cut_bot.mp (hm (Arr.mem_map_of_mem (s.pr i) hxt))
        obtain ⟨u, hu, rfl⟩ := Arr.mem_map.mp hxi
        have hpi : s.pr i (s.inc i u) = u := by
          have := congrArg (fun a : C.Arr => a u) (s.pr_inc i)
          rwa [Arr.comp_apply, Ob.id_apply (h i hu)] at this
        rw [hpi] at hpr0
        rw [hpr0, (s.inc i).run.map_zero]
        exact mem_cut_bot.mpr rfl
      have hv := q.val ((s.inc i).map (U i)) (t.sup fun j => (s.inc j).map (U j))
      rw [hdisj, q.zero, zero_add] at hv
      have hmi : q ((s.inc i).map (U i)) = q (U i) :=
        charge_map_mono_arr q (stack_mono_inc s i) ((s.inc_on i).src.symm ▸ h i)
      linarith
  rw [stack_box_eq_sup s h, hsup]

private theorem stack_charge_total (s : C.Stack ι) (q : C.Charge) :
    q.obj s.total = ∑ i, q.obj (s.part i) := by
  have hfull : stackBox s (fun i => (s.part i).full) = s.total.full := by
    refine le_antisymm (stack_box_le_full s _) ?_
    rw [stack_le_box_iff s le_rfl]
    intro i; exact (s.pr_on i).tgt ▸ (s.pr i).map_le_full _
  change q s.total.full = ∑ i, q (s.part i).full
  rw [← hfull, stack_charge_box s q (fun _ => le_rfl)]

private theorem stack_len_box [C.Length] (s : C.Stack ι) {U : ι → C.Cut}
    (h : ∀ i, U i ≤ (s.part i).full) :
    len (stackBox s U) = ∑ i, len (U i) :=
  stack_charge_box s (Length.charge C) h

private theorem stack_rk_total [C.Length] (s : C.Stack ι) :
    s.total.rk = ∑ i, (s.part i).rk :=
  stack_charge_total s (Length.charge C)

private theorem stack_pr_diag (s t : C.Stack ι) {a : ι → C.Arr}
    (on : ∀ i, Arr.On (a i) (s.part i) (t.part i)) (i : ι) :
    Arr.comp (t.pr i) (s.diag t a) = Arr.comp (a i) (s.pr i) := by
  refine Arr.ext (by rw [Arr.src_comp, Arr.src_comp, (s.pr_on i).src]; rfl)
    (by rw [Arr.tgt_comp, Arr.tgt_comp, (t.pr_on i).tgt, (on i).tgt]) fun x => ?_
  rw [Arr.comp_apply, Arr.comp_apply]
  change t.pr i (s.total.sumAll t.total (fun j => Arr.comp (t.inc j) (Arr.comp (a j) (s.pr j))) x) = _
  rw [ob_sumAll_apply, map_sum (t.pr i).run]
  rw [Finset.sum_eq_single i]
  · rw [Ob.id_apply (by rw [← (t.inc_on i).tgt]; exact (t.inc i).apply_mem _), Arr.comp_apply, Arr.comp_apply]
    have hpi := congrArg (fun r : C.Arr => r (a i (s.pr i (s.total.id x)))) (t.pr_inc i)
    rw [Arr.comp_apply] at hpi
    have hmem_a : a i (s.pr i (s.total.id x)) ∈ (t.part i).full := by
      have := (a i).apply_mem (s.pr i (s.total.id x)); rwa [(on i).tgt] at this
    exact hpi.trans ((Ob.id_apply hmem_a).trans (congrArg (a i).run (Arr.apply_id (s.pr_on i).src x)))
  · intro j _ hji
    rw [Ob.id_apply ((t.inc_on j).tgt ▸ (t.inc j).apply_mem _), Arr.comp_apply, Arr.comp_apply]
    have hpi := congrArg (fun r : C.Arr => r (a j (s.pr j (s.total.id x)))) (t.pr_inc_ne hji.symm)
    rw [Arr.comp_apply, Ob.zero_apply] at hpi
    exact hpi
  · intro hni; exact False.elim (hni (Finset.mem_univ i))

private theorem stack_diag_inc (s t : C.Stack ι) {a : ι → C.Arr}
    (on : ∀ i, Arr.On (a i) (s.part i) (t.part i)) (i : ι) :
    Arr.comp (s.diag t a) (s.inc i) = Arr.comp (t.inc i) (a i) := by
  refine Arr.ext (by rw [Arr.src_comp, Arr.src_comp, (s.inc_on i).src, (on i).src])
    (by rw [Arr.tgt_comp, Arr.tgt_comp, (t.inc_on i).tgt]; rfl) fun x => ?_
  change s.total.sumAll t.total (fun j => Arr.comp (t.inc j) (Arr.comp (a j) (s.pr j))) (s.inc i x) =
    t.inc i (a i x)
  rw [ob_sumAll_apply, Finset.sum_eq_single i]
  · rw [Ob.id_apply ((t.inc_on i).tgt ▸ (t.inc i).apply_mem _),
        Arr.comp_apply, Arr.comp_apply, Arr.id_apply_apply (s.inc_on i).tgt]
    have hpi := congrArg (fun r : C.Arr => r x) (s.pr_inc i)
    rw [Arr.comp_apply] at hpi
    rw [hpi, Arr.apply_id (on i).src]
  · intro j _ hji
    rw [Ob.id_apply ((t.inc_on j).tgt ▸ (t.inc j).apply_mem _),
        Arr.comp_apply, Arr.comp_apply, Arr.id_apply_apply (s.inc_on i).tgt]
    have hpi := congrArg (fun r : C.Arr => r x) (s.pr_inc_ne hji)
    rw [Arr.comp_apply, Ob.zero_apply] at hpi
    rw [hpi, (a j).run.map_zero, (t.inc j).run.map_zero]
  · intro hni; exact False.elim (hni (Finset.mem_univ i))

private theorem stack_charge_diag (s t : C.Stack ι) (q : C.Charge) {a : ι → C.Arr}
    (on : ∀ i, Arr.On (a i) (s.part i) (t.part i)) :
    q (s.diag t a).im = ∑ i, q (a i).im := by
  have him : (s.diag t a).im = stackBox t (fun i => (a i).im) := by
    have hle : ∀ i, (a i).im ≤ (t.part i).full := fun i => (on i).tgt ▸ (a i).im_le_full
    refine le_antisymm ?_ ?_
    · rw [stack_le_box_iff t (s.diag t a).im_le_full]
      intro i
      rw [← Arr.im_comp, stack_pr_diag s t on i, Arr.im_comp]
      exact (a i).map_le_im _
    · rw [stack_box_eq_sup t hle]
      refine Finset.sup_le fun i _ => ?_
      rw [← Arr.im_comp, ← stack_diag_inc s t on i, Arr.im_comp]
      exact (s.diag t a).map_le_im _
  rw [him, stack_charge_box t q (fun i => (on i).tgt ▸ (a i).im_le_full)]

end StackCompat

/-! ### Stack bundle, rank, and degree -/

section StackCoh
variable {W : Coh} {ι : Type*} [Fintype ι]

theorem bundle_stack_iff (s : W.C.Stack ι) :
    W.Bundle s.total ↔ ∀ i, W.Bundle (s.part i) := by
  constructor
  · intro h i
    exact bundle_of_mono h (s.inc_on i) (stack_mono_inc s i)
  · intro h
    rw [W.bundle_iff]
    intro U hu he
    apply le_bot_iff.mp
    intro x hx
    have hpr : ∀ i, s.pr i x = 0 := fun i => by
      have hm : (s.pr i).map U ≤ (s.part i).full := (s.pr_on i).tgt ▸ (s.pr i).map_le_full U
      have hcut : W.η.cut ((s.pr i).map U) = ⊥ := by
        rw [cut_mapT W.η ((s.pr_on i).src.symm ▸ hu), he, Arr.map_bot]
      have hbot := (W.bundle_iff (s.part i)).mp (h i) hm hcut
      exact mem_cut_bot.mp (hbot.le (Arr.mem_map_of_mem (s.pr i) hx))
    have hx' : x = 0 := by
      rw [← stack_sum_inc_pr_apply s (hu hx)]
      exact Finset.sum_eq_zero fun i _ => by rw [hpr i, (s.inc i).run.map_zero]
    rw [hx']
    exact mem_cut_bot.mpr rfl

theorem r_stack [W.Strict] (s : W.C.Stack ι) :
    W.r s.total = ∑ i, W.r (s.part i) :=
  stack_rk_total (stackMap s W.η)

theorem d_stack (s : W.C.Stack ι) :
    W.d s.total = ∑ i, W.d (s.part i) :=
  stack_charge_total s W.charge

theorem deg_stack_box [W.Strict] (s : W.C.Stack ι) (y : ι → W.G.Cut)
    (hy : ∀ i, W.Reg (s.part i) (y i)) :
    W.deg s.total (stackBox (stackMap s W.η) y) = ∑ i, W.deg (s.part i) (y i) := by
  have hle : ∀ i, W.sat (s.part i) (y i) ≤ (s.part i).full := fun i => reg_sat_le (hy i)
  have hcut : W.η.cut (stackBox s (fun i => W.sat (s.part i) (y i))) =
      stackBox (stackMap s W.η) y := by
    have hmap : W.η.cut (stackBox s (fun i => W.sat (s.part i) (y i))) ≤
        stackBox (stackMap s W.η) y := by
      rw [stack_le_box_iff (stackMap s W.η)
        ((cut_mono W.η (stack_box_le_full s _)).trans_eq (cut_fullT W.η s.total))]
      intro i
      change (W.η.arr (s.pr i)).map (W.η.cut (stackBox s _)) ≤ y i
      rw [← cut_mapT W.η ((s.pr_on i).src.symm ▸ stack_box_le_full s _),
          stack_map_pr_box s hle i, reg_eta_sat (hy i)]
    refine eq_of_len_eq hmap ?_
    have h1 := stack_len_box (stackMap s W.η) (fun i => (hy i).le)
    rw [← r_sub W (stack_box_le_full s _), h1]
    have h2 : W.r (s.total.sub (stackBox s (fun i => W.sat (s.part i) (y i)))) =
        ∑ i, W.r ((s.part i).sub (W.sat (s.part i) (y i))) := by
      let U : ι → W.C.Cut := fun j => W.sat (s.part j) (y j)
      let B : W.C.Cut := stackBox s U
      have hsub_on : ∀ {f : W.C.Arr} {A B : W.C.Ob} (hf : Arr.On f A B) {U V : W.C.Cut},
          U ≤ A.full → V ≤ B.full → f.map U ≤ V →
          Arr.comp (B.incl V) (f.subMap U V) = Arr.comp f (A.incl U) := by
        intro f A B hf U V hu hv hmap
        obtain ⟨rfl, rfl⟩ := hf
        exact comp_subMap hu hv hmap
      have hpr_sq : ∀ i, Arr.comp ((s.part i).incl (U i)) ((s.pr i).subMap B (U i)) =
          Arr.comp (s.pr i) (s.total.incl B) := fun i =>
        hsub_on (s.pr_on i) (stack_box_le_full s U) (hle i) (by rw [stack_map_pr_box s hle i])
      have hinc_sq : ∀ i, Arr.comp (s.total.incl B) ((s.inc i).subMap (U i) B) =
          Arr.comp (s.inc i) ((s.part i).incl (U i)) := fun i =>
        hsub_on (s.inc_on i) (hle i) (stack_box_le_full s U) (stack_map_inc_le_box s U i)
      let t : W.C.Stack ι := {
        total := s.total.sub B
        part := fun i => (s.part i).sub (U i)
        inc := fun i => (s.inc i).subMap (U i) B
        pr := fun i => (s.pr i).subMap B (U i)
        inc_on := fun i => ⟨by rw [Arr.src_subMap, (s.inc_on i).src],
                            by rw [Arr.tgt_subMap, (s.inc_on i).tgt]⟩
        pr_on := fun i => ⟨by rw [Arr.src_subMap, (s.pr_on i).src],
                           by rw [Arr.tgt_subMap, (s.pr_on i).tgt]⟩
        pr_inc := fun i => by
          apply mono_cancel_left ((s.part i).mono_incl (U i))
            (by rw [Arr.tgt_comp, Arr.tgt_subMap, (s.pr_on i).tgt, Ob.src_incl])
            (by rw [Ob.tgt_id, Ob.src_incl])
          rw [← Arr.comp_assoc, hpr_sq i, Arr.comp_assoc, hinc_sq i, ← Arr.comp_assoc,
              s.pr_inc i,
              Arr.id_comp (Ob.tgt_incl (s.part i) (U i)),
              Arr.comp_id (Ob.src_incl (s.part i) (U i))]
        pr_inc_ne := fun {i j} hne => by
          apply mono_cancel_left ((s.part i).mono_incl (U i))
            (by rw [Arr.tgt_comp, Arr.tgt_subMap, (s.pr_on i).tgt, Ob.src_incl])
            (by rw [Ob.tgt_zero, Ob.src_incl])
          rw [← Arr.comp_assoc, hpr_sq i, Arr.comp_assoc, hinc_sq j, ← Arr.comp_assoc,
              s.pr_inc_ne hne, Arr.zero_comp, Arr.comp_zero,
              Ob.src_incl (s.part j) (U j), Ob.tgt_incl (s.part i) (U i)]
        sum_inc_pr := by
          apply mono_cancel_left (s.total.mono_incl B) rfl (by rw [Ob.tgt_id, Ob.src_incl])
          have hstep : ∀ i, Arr.comp (s.total.incl B) (Arr.comp ((s.inc i).subMap (U i) B) ((s.pr i).subMap B (U i))) =
              Arr.comp (Arr.comp (s.inc i) (s.pr i)) (s.total.incl B) := fun i => by
            rw [← Arr.comp_assoc, hinc_sq i, Arr.comp_assoc, hpr_sq i, ← Arr.comp_assoc]
          refine Arr.ext rfl rfl fun x => ?_
          rw [Arr.comp_apply, Arr.comp_apply, ob_sumAll_apply, map_sum (s.total.incl B).run,
              Arr.apply_id (Ob.src_incl s.total B),
              show (s.total.incl B) x = s.total.id ((s.total.incl B) x) from
                (Arr.id_apply_apply (Ob.tgt_incl s.total B) x).symm]
          have hsid := congrArg (fun a : W.C.Arr => a ((s.total.incl B) x)) s.sum_inc_pr
          rw [ob_sumAll_apply] at hsid
          rw [← hsid]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsi := congrArg (fun a : W.C.Arr => a x) (hstep i)
          rw [Arr.comp_apply, Arr.comp_apply] at hsi
          have h1 := Arr.apply_id (f := Arr.comp ((s.inc i).subMap (U i) B) ((s.pr i).subMap B (U i)))
            (by rw [Arr.src_comp, Arr.src_subMap, (s.pr_on i).src]) x
          have h2 := Arr.id_apply_apply (f := Arr.comp (s.inc i) (s.pr i))
            (by rw [Arr.tgt_comp, (s.inc_on i).tgt]) ((s.total.incl B) x)
          rw [Arr.id_apply_apply (Ob.tgt_incl s.total B),
              Arr.apply_id (Ob.src_incl s.total B), h1, h2]
          simpa [Arr.comp_apply] using hsi
      }
      exact r_stack t
    rw [h2]
    exact Finset.sum_congr rfl fun i _ => by rw [r_sub W (hle i), reg_eta_sat (hy i)]
  have hsat : W.Saturated s.total (stackBox s (fun i => W.sat (s.part i) (y i))) := by
    apply saturated_of_le W (stack_box_le_full s _)
    intro U hu he
    rw [stack_le_box_iff s hu]
    intro i
    rw [saturated_le_iff (reg_saturated (hy i)) ((s.pr_on i).tgt ▸ (s.pr i).map_le_full U),
        cut_mapT W.η ((s.pr_on i).src.symm ▸ hu), reg_eta_sat (hy i)]
    have hpr := stack_map_pr_box (stackMap s W.η) (fun j => (hy j).le) i
    change (W.η.arr (s.pr i)).map (W.η.cut U) ≤ y i
    rw [← hpr]
    exact (W.η.arr (s.pr i)).map_mono (he.trans_eq hcut)
  rw [Coh.deg, saturated_sat_eq hsat hcut, stack_charge_box s W.charge hle]
  rfl

end StackCoh

/-! ### Coh.Isogeny helpers -/

section IsogenyAux
variable {W : Coh} {A B C D : W.C.Ob} {f g : W.C.Arr} {X Y : W.G.Cut}

theorem isogeny_mono (h : Coh.Isogeny W A B f) : f.Mono :=
  cohIsogeny_mono ⟨h.source, h.target, h.on, h.generic⟩

theorem isogeny_r_eq (h : Coh.Isogeny W A B f) : W.r A = W.r B := by
  have h1 := Arr.Mono.len_eq h.generic.1
  have h2 := Arr.Epi.len_eq h.generic.2
  rw [W.η.src_arr, h.on.src] at h1
  rw [W.η.tgt_arr, h.on.tgt] at h2
  exact h1.symm.trans h2

theorem isogeny_loss [W.Strict] (h : Coh.Isogeny W A B f) : cohLoss W f = W.d B - W.d A :=
  cohIsogeny_loss ⟨h.source, h.target, h.on, h.generic⟩

theorem isogeny_d_le [W.Strict] (h : Coh.Isogeny W A B f) : W.d A ≤ W.d B := by
  have := cohLoss_nonneg W h.on h.target
  rw [isogeny_loss h] at this
  linarith

theorem isogeny_iso [W.Strict] (h : Coh.Isogeny W A B f) (hd : W.d B ≤ W.d A) : f.Iso := by
  refine ⟨isogeny_mono h, ?_⟩
  have hl : cohLoss W f = 0 := by
    have := cohLoss_nonneg W h.on h.target
    rw [isogeny_loss h] at this ⊢; linarith
  have hs : W.Saturated B f.im := (cohLoss_eq_zero W h.on h.target).mp hl
  have hf : W.η.cut f.im = (W.η.ob B).full := by
    rw [cut_imT W.η f, h.generic.2, W.η.tgt_arr, h.on.tgt]
  exact (saturated_eq_of_eta hs (saturated_full W B) (hf.trans (cut_fullT W.η B).symm)).trans
    (congrArg Ob.full h.on.tgt.symm)

theorem isogeny_of_iso (hf : Arr.On f A B) (ha : W.Bundle A) (i : f.Iso) :
    Coh.Isogeny W A B f :=
  ⟨ha, (bundle_iso_iff hf i).mp ha, hf, ⟨mono_arrT W.η i.1, epi_arrT W.η i.2⟩⟩

theorem isogeny_comp (hg : Coh.Isogeny W B C g) (hf : Coh.Isogeny W A B f) :
    Coh.Isogeny W A C (Arr.comp g f) :=
  ⟨hf.source, hg.target, hg.on.comp hf.on, by
    have hmid : (W.η.arr f).tgt = (W.η.arr g).src := by
      rw [W.η.tgt_arr, W.η.src_arr, hf.on.tgt, hg.on.src]
    rw [arr_compT W.η (hf.on.tgt.trans hg.on.src.symm)]
    exact ⟨mono_comp hg.generic.1 hf.generic.1 hmid, epi_comp hg.generic.2 hf.generic.2 hmid⟩⟩

theorem isogeny_plus [W.Strict] (hf : Coh.Isogeny W A B f) (hg : Coh.Isogeny W C D g) :
    Coh.Isogeny W (A.plus C) (B.plus D) (HasPlus.plus f g) := by
  refine ⟨bundle_plus hf.source hg.source, bundle_plus hf.target hg.target,
    arr_plus_on hf.on hg.on, ?_⟩
  rw [arr_plusT W.η]
  exact ⟨mono_plus_iff.mpr ⟨hf.generic.1, hg.generic.1⟩,
         epi_plus_iff.mpr ⟨hf.generic.2, hg.generic.2⟩⟩

theorem isogeny_mul [W.Strict] (hf : Coh.Isogeny W A B f) (hg : Coh.Isogeny W C D g) :
    Coh.Isogeny W (A * C) (B * D) (f * g) := by
  refine ⟨hf.source.mul hg.source, hf.target.mul hg.target,
    ⟨by rw [src_mul, hf.on.src, hg.on.src], by rw [tgt_mul, hf.on.tgt, hg.on.tgt]⟩, ?_⟩
  rw [arr_mulT W.η]
  have h1 : Arr.comp ((W.η.arr f).inv * (W.η.arr g).inv) (W.η.arr f * W.η.arr g) =
      (W.η.arr f * W.η.arr g).src.id := by
    rw [← comp_mul_comp (Arr.src_inv _).symm (Arr.src_inv _).symm,
        iso_inv_comp hf.generic, iso_inv_comp hg.generic, ← id_mul, src_mul]
  have h2 : Arr.comp (W.η.arr f * W.η.arr g) ((W.η.arr f).inv * (W.η.arr g).inv) =
      (W.η.arr f * W.η.arr g).tgt.id := by
    rw [← comp_mul_comp (Arr.tgt_inv _) (Arr.tgt_inv _),
        iso_comp_inv hf.generic, iso_comp_inv hg.generic, ← id_mul, tgt_mul]
  exact ⟨mono_of_left_inv (g := (W.η.arr f).inv * (W.η.arr g).inv) h1,
         epi_of_right_inv (g := (W.η.arr f).inv * (W.η.arr g).inv) h2⟩

theorem isogeny_reg_map [W.Strict] (hf : Coh.Isogeny W A B f) (hx : W.Reg A X) :
    W.Reg B ((W.η.arr f).map X) :=
  reg_map hx hf.target hf.on

theorem isogeny_reg_comap [W.Strict] (hf : Coh.Isogeny W A B f) (hy : W.Reg B Y) :
    W.Reg A ((W.η.arr f).comap Y) :=
  reg_comap hy hf.source hf.on

theorem isogeny_deg_map_diff [W.Strict] (hf : Coh.Isogeny W A B f) (hx : W.Reg A X) :
    W.deg B ((W.η.arr f).map X) - W.deg A X = cohCutLoss W f X ⊥ := by
  rw [cohCutLoss_eq W hf.on, bundle_deg_bot hf.target, sub_zero, sup_bot_eq,
      Arr.comap_bot, hf.generic.1, inf_bot_eq, bundle_deg_bot hf.source, zero_add]

theorem isogeny_deg_map_diff_sub [W.Strict] (hf : Coh.Isogeny W A B f)
    {X' : W.G.Cut} (hx : W.Reg A X) (hx' : W.Reg A X') (hle : X ≤ X') :
    W.deg B ((W.η.arr f).map X') - W.deg A X' -
      (W.deg B ((W.η.arr f).map X) - W.deg A X) =
    cohCutLoss W f X' ((W.η.arr f).map X) := by
  rw [cohCutLoss_eq W hf.on,
      sup_eq_left.mpr ((W.η.arr f).map_mono hle),
      Arr.Mono.comap_map hf.generic.1 (by rw [W.η.src_arr, hf.on.src]; exact hx.le),
      inf_eq_right.mpr hle]
  ring

theorem isogeny_deg_map_diff_mono [W.Strict] (hf : Coh.Isogeny W A B f)
    {X' : W.G.Cut} (hx : W.Reg A X) (hx' : W.Reg A X') (hle : X ≤ X') :
    W.deg B ((W.η.arr f).map X) - W.deg A X ≤
      W.deg B ((W.η.arr f).map X') - W.deg A X' := by
  rw [← sub_nonneg, isogeny_deg_map_diff_sub hf hx hx' hle]
  exact cohCutLoss_nonneg W hf.on hx' (isogeny_reg_map hf hx)

end IsogenyAux

/-! ### Coh.pre / post subquotients -/

section PrePost
variable (W : Coh)

def cohPre (A : W.C.Ob) (X : W.G.Cut) : W.C.Ob := A.sub (W.sat A X)
def cohPost (A : W.C.Ob) (X : W.G.Cut) : W.C.Ob := A.quot (W.sat A X)
def cohPreMap (f : W.C.Arr) (X Y : W.G.Cut) : W.C.Arr :=
  f.subMap (W.sat f.src X) (W.sat f.tgt Y)
def cohPostMap (f : W.C.Arr) (X Y : W.G.Cut) : W.C.Arr :=
  f.quotMap (W.sat f.src X) (W.sat f.tgt Y)

variable {W} [W.Strict] {A B D : W.C.Ob} {f g : W.C.Arr} {X Y Z : W.G.Cut}

private theorem bundle_sub_coh {A : W.C.Ob} (ha : W.Bundle A) {U : W.C.Cut} :
    W.Bundle (A.sub U) := by
  rw [W.bundle_iff]
  intro V hv he
  have hV : (A.incl U).map V ≤ A.full := by
    have hm := (A.incl U).map_le_full V
    rwa [Ob.tgt_incl] at hm
  have hcut : W.η.cut ((A.incl U).map V) = ⊥ := by
    rw [cut_mapT W.η ((Ob.src_incl A U).symm ▸ hv), he, Arr.map_bot]
  have hbot : (A.incl U).map V = ⊥ := (W.bundle_iff A).mp ha hV hcut
  exact le_bot_iff.mp (((arr_map_le_iff_le_comap (A.incl U) ((Ob.src_incl A U).symm ▸ hv)).mp le_rfl).trans_eq
    (by rw [hbot, arr_comap_bot, A.mono_incl U]))

theorem reg_bundle_pre (h : W.Reg A X) : W.Bundle (cohPre W A X) := bundle_sub_coh h.bundle
theorem reg_bundle_post (h : W.Reg A X) : W.Bundle (cohPost W A X) := (reg_saturated h).bundle
theorem reg_r_pre (h : W.Reg A X) : W.r (cohPre W A X) = len X := by
  rw [cohPre, r_sub W (reg_sat_le h), reg_eta_sat h]
theorem reg_d_pre (h : W.Reg A X) : W.d (cohPre W A X) = W.deg A X := d_sub W (reg_sat_le h)
theorem reg_r_post (h : W.Reg A X) : W.r (cohPost W A X) = W.r A - len X := by
  rw [cohPost, r_quot W (reg_sat_le h), reg_eta_sat h]
theorem reg_d_post (h : W.Reg A X) : W.d (cohPost W A X) = W.d A - W.deg A X := d_quot W (reg_sat_le h)
theorem reg_ker_proj_post (h : W.Reg A X) : (A.proj (W.sat A X)).ker = W.sat A X :=
  Ob.ker_proj (reg_sat_le h)

theorem preMap_on (hf : Arr.On f A B) (X Y : W.G.Cut) :
    Arr.On (cohPreMap W f X Y) (cohPre W A X) (cohPre W B Y) := by
  constructor <;> simp [cohPreMap, cohPre, hf.src, hf.tgt]

theorem postMap_on (hf : Arr.On f A B) (X Y : W.G.Cut) :
    Arr.On (cohPostMap W f X Y) (cohPost W A X) (cohPost W B Y) := by
  constructor <;> simp [cohPostMap, cohPost, hf.src, hf.tgt]

theorem reg_map_sat_le (hx : W.Reg A X) (hy : W.Reg B Y) (hf : Arr.On f A B)
    (hle : (W.η.arr f).map X ≤ Y) : f.map (W.sat A X) ≤ W.sat B Y := by
  rw [reg_le_sat_iff hy (hf.tgt ▸ f.map_le_full _), reg_eta_map_sat hx hf.src]; exact hle

theorem inc_preMap (hf : Arr.On f A B) (hx : W.Reg A X) (hy : W.Reg B Y)
    (hle : (W.η.arr f).map X ≤ Y) :
    Arr.comp (B.incl (W.sat B Y)) (cohPreMap W f X Y) = Arr.comp f (A.incl (W.sat A X)) := by
  have hs : f.map (W.sat f.src X) ≤ W.sat f.tgt Y := by
    rw [hf.src, hf.tgt]; exact reg_map_sat_le hx hy hf hle
  unfold cohPreMap; rw [← hf.src, ← hf.tgt]
  exact comp_subMap (hf.src.symm ▸ reg_sat_le hx) (hf.tgt.symm ▸ reg_sat_le hy) hs

theorem postMap_proj (hf : Arr.On f A B) (hx : W.Reg A X) (hy : W.Reg B Y)
    (hle : (W.η.arr f).map X ≤ Y) :
    Arr.comp (cohPostMap W f X Y) (A.proj (W.sat A X)) = Arr.comp (B.proj (W.sat B Y)) f := by
  have hs : f.map (W.sat f.src X) ≤ W.sat f.tgt Y := by
    rw [hf.src, hf.tgt]; exact reg_map_sat_le hx hy hf hle
  unfold cohPostMap; rw [← hf.src, ← hf.tgt]
  exact quotMap_comp (hf.src.symm ▸ reg_sat_le hx) (hf.tgt.symm ▸ reg_sat_le hy) hs

theorem preMap_id (hx : W.Reg A X) : cohPreMap W A.id X X = (cohPre W A X).id := by
  apply mono_cancel_left (A.mono_incl (W.sat A X))
    (by rw [(preMap_on (id_on A) X X).tgt, cohPre, Ob.src_incl])
    (by rw [Ob.tgt_id, cohPre, Ob.src_incl])
  rw [inc_preMap (id_on A) hx hx (by rw [arr_idT W.η, Ob.map_id, inf_eq_left.mpr hx.le]),
      Arr.id_comp (Ob.tgt_incl A (W.sat A X)),
      Arr.comp_id (show (A.incl (W.sat A X)).src = cohPre W A X from Ob.src_incl A (W.sat A X))]

theorem postMap_id (hx : W.Reg A X) : cohPostMap W A.id X X = (cohPost W A X).id := by
  apply epi_cancel_right (A.epi_proj (W.sat A X))
    (by rw [(postMap_on (id_on A) X X).src, cohPost, Ob.tgt_proj])
    (by rw [Ob.src_id, cohPost, Ob.tgt_proj])
  rw [postMap_proj (id_on A) hx hx (by rw [arr_idT W.η, Ob.map_id, inf_eq_left.mpr hx.le]),
      Arr.comp_id (Ob.src_proj A (W.sat A X)),
      Arr.id_comp (show (A.proj (W.sat A X)).tgt = cohPost W A X from Ob.tgt_proj A (W.sat A X))]

theorem preMap_comp (hf : Arr.On f A B) (hg : Arr.On g B D)
    (hx : W.Reg A X) (hy : W.Reg B Y) (hz : W.Reg D Z)
    (h1 : (W.η.arr f).map X ≤ Y) (h2 : (W.η.arr g).map Y ≤ Z) :
    cohPreMap W (Arr.comp g f) X Z = Arr.comp (cohPreMap W g Y Z) (cohPreMap W f X Y) := by
  have h12 : (W.η.arr (Arr.comp g f)).map X ≤ Z := by
    rw [arr_compT W.η (hf.tgt.trans hg.src.symm), Arr.map_comp]
    exact ((W.η.arr g).map_mono h1).trans h2
  apply mono_cancel_left (D.mono_incl (W.sat D Z))
    (by rw [(preMap_on (hg.comp hf) X Z).tgt, cohPre, Ob.src_incl])
    (by rw [Arr.tgt_comp, (preMap_on hg Y Z).tgt, cohPre, Ob.src_incl])
  calc Arr.comp (D.incl (W.sat D Z)) (cohPreMap W (Arr.comp g f) X Z)
      = Arr.comp (Arr.comp g f) (A.incl (W.sat A X)) := inc_preMap (hg.comp hf) hx hz h12
    _ = Arr.comp g (Arr.comp f (A.incl (W.sat A X))) := Arr.comp_assoc _ _ _
    _ = Arr.comp g (Arr.comp (B.incl (W.sat B Y)) (cohPreMap W f X Y)) := by
          rw [inc_preMap hf hx hy h1]
    _ = Arr.comp (Arr.comp g (B.incl (W.sat B Y))) (cohPreMap W f X Y) := (Arr.comp_assoc _ _ _).symm
    _ = Arr.comp (Arr.comp (D.incl (W.sat D Z)) (cohPreMap W g Y Z)) (cohPreMap W f X Y) := by
          rw [inc_preMap hg hy hz h2]
    _ = Arr.comp (D.incl (W.sat D Z)) (Arr.comp (cohPreMap W g Y Z) (cohPreMap W f X Y)) :=
          Arr.comp_assoc _ _ _

theorem postMap_comp (hf : Arr.On f A B) (hg : Arr.On g B D)
    (hx : W.Reg A X) (hy : W.Reg B Y) (hz : W.Reg D Z)
    (h1 : (W.η.arr f).map X ≤ Y) (h2 : (W.η.arr g).map Y ≤ Z) :
    cohPostMap W (Arr.comp g f) X Z = Arr.comp (cohPostMap W g Y Z) (cohPostMap W f X Y) := by
  have h12 : (W.η.arr (Arr.comp g f)).map X ≤ Z := by
    rw [arr_compT W.η (hf.tgt.trans hg.src.symm), Arr.map_comp]
    exact ((W.η.arr g).map_mono h1).trans h2
  apply epi_cancel_right (A.epi_proj (W.sat A X))
    (by rw [(postMap_on (hg.comp hf) X Z).src, cohPost, Ob.tgt_proj])
    (by rw [Arr.src_comp, (postMap_on hf X Y).src, cohPost, Ob.tgt_proj])
  calc Arr.comp (cohPostMap W (Arr.comp g f) X Z) (A.proj (W.sat A X))
      = Arr.comp (D.proj (W.sat D Z)) (Arr.comp g f) := postMap_proj (hg.comp hf) hx hz h12
    _ = Arr.comp (Arr.comp (D.proj (W.sat D Z)) g) f := (Arr.comp_assoc _ _ _).symm
    _ = Arr.comp (Arr.comp (cohPostMap W g Y Z) (B.proj (W.sat B Y))) f := by
          rw [postMap_proj hg hy hz h2]
    _ = Arr.comp (cohPostMap W g Y Z) (Arr.comp (B.proj (W.sat B Y)) f) := Arr.comp_assoc _ _ _
    _ = Arr.comp (cohPostMap W g Y Z) (Arr.comp (cohPostMap W f X Y) (A.proj (W.sat A X))) := by
          rw [postMap_proj hf hx hy h1]
    _ = Arr.comp (Arr.comp (cohPostMap W g Y Z) (cohPostMap W f X Y)) (A.proj (W.sat A X)) :=
          (Arr.comp_assoc _ _ _).symm

private theorem mono_len_map_eq {C : Sheet} [C.Length] {a : C.Arr} (hm : a.Mono)
    {U : C.Cut} (hu : U ≤ a.src.full) : len (a.map U) = len U := by
  rw [Arr.len_map hu, gap, hm, inf_bot_eq, Cut.len_bot, sub_zero]

private theorem epi_of_len_ge {a : W.G.Arr} (h : a.tgt.rk ≤ len a.im) : a.Epi :=
  Arr.epi_of_le (by rwa [← Arr.len_im])

private theorem mono_of_len_ge {a : W.G.Arr} (h : a.src.rk ≤ len a.im) : a.Mono :=
  Arr.mono_of_le (by rwa [← Arr.len_im])

theorem isogeny_preMap (hf : Coh.Isogeny W A B f) (hx : W.Reg A X)
    (he : (W.η.arr f).map X = Y) :
    Coh.Isogeny W (cohPre W A X) (cohPre W B Y) (cohPreMap W f X Y) := by
  have hy : W.Reg B Y := he ▸ isogeny_reg_map hf hx
  have hsq := inc_preMap hf.on hx hy he.le
  have hm : (W.η.arr (cohPreMap W f X Y)).Mono := mono_arrT W.η (by
    have hm' : (Arr.comp f (A.incl (W.sat A X))).Mono :=
      mono_comp (isogeny_mono hf) (A.mono_incl _) ((Ob.tgt_incl A _).trans hf.on.src.symm)
    rw [← hsq] at hm'
    exact le_bot_iff.mp ((Arr.ker_le_ker_comp _ _).trans hm'.le))
  refine ⟨reg_bundle_pre hx, reg_bundle_pre hy, preMap_on hf.on X Y, hm, epi_of_len_ge ?_⟩
  rw [Arr.len_im, Arr.Mono.len_eq hm, W.η.src_arr, W.η.tgt_arr, (preMap_on hf.on X Y).src,
      (preMap_on hf.on X Y).tgt, rk_eta W (cohPre W A X), rk_eta W (cohPre W B Y),
      reg_r_pre hx, reg_r_pre hy, ← he,
      mono_len_map_eq hf.generic.1 (by rw [W.η.src_arr, hf.on.src]; exact hx.le)]

theorem isogeny_postMap (hf : Coh.Isogeny W A B f) (hx : W.Reg A X)
    (he : (W.η.arr f).map X = Y) :
    Coh.Isogeny W (cohPost W A X) (cohPost W B Y) (cohPostMap W f X Y) := by
  have hy : W.Reg B Y := he ▸ isogeny_reg_map hf hx
  have hcomap : f.comap (W.sat B Y) = W.sat A X := by
    rw [← reg_sat_comap hy hf.on, ← he,
        Arr.Mono.comap_map hf.generic.1 (by rw [W.η.src_arr, hf.on.src]; exact hx.le)]
  have hm : (cohPostMap W f X Y).Mono := by
    have hsat_a := reg_sat_le hx; have hsat_b := reg_sat_le hy
    unfold cohPostMap
    exact mono_quotMap (hf.on.src.symm ▸ hsat_a) (hf.on.tgt.symm ▸ hsat_b)
      (by rwa [hf.on.src, hf.on.tgt])
  have hmg : (W.η.arr (cohPostMap W f X Y)).Mono := mono_arrT W.η hm
  refine ⟨reg_bundle_post hx, reg_bundle_post hy, postMap_on hf.on X Y, hmg, epi_of_len_ge ?_⟩
  rw [Arr.len_im, Arr.Mono.len_eq hmg, W.η.src_arr, W.η.tgt_arr, (postMap_on hf.on X Y).src,
      (postMap_on hf.on X Y).tgt, rk_eta W (cohPost W A X), rk_eta W (cohPost W B Y),
      reg_r_post hx, reg_r_post hy, isogeny_r_eq hf, ← he,
      mono_len_map_eq hf.generic.1 (by rw [W.η.src_arr, hf.on.src]; exact hx.le)]

end PrePost

/-! ### LocalIso / LocalEpi / Sharp / Shortfall -/

section PlaceSharp
variable {W : Coh} [W.Strict] {v w : W.Place} {A B C D : W.C.Ob}
  {f g i j : W.C.Arr} {d lo hi lo' hi' : ℝ} {X Y : W.G.Cut}

omit [W.Strict] in
theorem localIso_localEpi (hf : v.LocalIso f) : v.LocalEpi f := fun d hd => (hf d hd).2

theorem localIso_of_iso (v : W.Place) (hf : f.Iso) : v.LocalIso f := fun d _ => by
  have h1 : Arr.comp (v.redArr d f.inv) (v.redArr d f) = (v.red d f.src).id := by
    rw [← redArr_comp v d (Arr.src_inv f).symm, iso_inv_comp hf, redArr_id]
  have h2 : Arr.comp (v.redArr d f) (v.redArr d f.inv) = (v.red d f.tgt).id := by
    rw [← redArr_comp v d (Arr.tgt_inv f), iso_comp_inv hf, redArr_id]
  exact ⟨mono_of_left_inv (g := v.redArr d f.inv) (by rwa [src_redArr]),
         epi_of_right_inv (g := v.redArr d f.inv) (by rwa [tgt_redArr])⟩

theorem localIso_comp (hg : v.LocalIso g) (hf : v.LocalIso f) (mid : f.tgt = g.src) :
    v.LocalIso (Arr.comp g f) := fun d hd => by
  have hmid : (v.redArr d f).tgt = (v.redArr d g).src := by
    rw [tgt_redArr, src_redArr, mid]
  rw [redArr_comp v d mid]
  exact ⟨mono_comp (hg d hd).1 (hf d hd).1 hmid, epi_comp (hg d hd).2 (hf d hd).2 hmid⟩

theorem localEpi_comp (hg : v.LocalEpi g) (hf : v.LocalEpi f) (mid : f.tgt = g.src) :
    v.LocalEpi (Arr.comp g f) := fun d hd => by
  have hmid : (v.redArr d f).tgt = (v.redArr d g).src := by
    rw [tgt_redArr, src_redArr, mid]
  rw [redArr_comp v d mid]; exact epi_comp (hg d hd) (hf d hd) hmid

theorem localEpi_of_epi (v : W.Place) (hf : f.Epi) : v.LocalEpi f := fun d _ =>
  epi_id_mul hf (v.tape d)

theorem localIso_plus (hf : v.LocalIso f) (hg : v.LocalIso g) :
    v.LocalIso (HasPlus.plus f g) := fun d hd => by
  have hj := iso_mulPlus (v.tape d) f.tgt g.tgt
  have hsrc := iso_mulPlus (v.tape d) f.src g.src
  have hsq := mulPlus_nat_on (id_on (v.tape d)) f.on_self g.on_self
  have hd_iso : (HasPlus.plus (v.redArr d f) (v.redArr d g)).Iso :=
    ⟨mono_plus_iff.mpr ⟨(hf d hd).1, (hg d hd).1⟩,
     epi_plus_iff.mpr ⟨(hf d hd).2, (hg d hd).2⟩⟩
  have hred : v.redArr d (HasPlus.plus f g) =
      Arr.comp (mulPlus (v.tape d) f.tgt g.tgt).inv
        (Arr.comp (HasPlus.plus (v.redArr d f) (v.redArr d g)) (mulPlus (v.tape d) f.src g.src)) := by
    calc v.redArr d (HasPlus.plus f g)
        = Arr.comp (mulPlus (v.tape d) f.tgt g.tgt).inv
            (Arr.comp (mulPlus (v.tape d) f.tgt g.tgt) (v.redArr d (HasPlus.plus f g))) := by
              rw [← Arr.comp_assoc, iso_inv_comp hj,
                  Arr.id_comp (by rw [tgt_redArr, tgt_arr_plus, src_mulPlus]; rfl)]
      _ = Arr.comp (mulPlus (v.tape d) f.tgt g.tgt).inv
            (Arr.comp (HasPlus.plus (v.redArr d f) (v.redArr d g)) (mulPlus (v.tape d) f.src g.src)) := by
              rw [show v.redArr d (HasPlus.plus f g) = (v.tape d).id * HasPlus.plus f g from rfl, hsq]
              rfl
  rw [hred]
  have hi := iso_inv_iso hj
  have hm1 : (mulPlus (v.tape d) f.src g.src).tgt = (HasPlus.plus (v.redArr d f) (v.redArr d g)).src := by
    rw [tgt_mulPlus, src_arr_plus, src_redArr, src_redArr]; rfl
  have hm2 : (Arr.comp (HasPlus.plus (v.redArr d f) (v.redArr d g)) (mulPlus (v.tape d) f.src g.src)).tgt =
      (mulPlus (v.tape d) f.tgt g.tgt).inv.src := by
    rw [Arr.tgt_comp, tgt_arr_plus, tgt_redArr, tgt_redArr, Arr.src_inv, tgt_mulPlus]; rfl
  exact ⟨mono_comp hi.1 (mono_comp hd_iso.1 hsrc.1 hm1) hm2,
         epi_comp hi.2 (epi_comp hd_iso.2 hsrc.2 hm1) hm2⟩

theorem epi_generic_of_red (hd : 0 < d) (ht : f.tgt = B) (hb : W.Bundle B)
    (hf : (v.redArr d f).Epi) : (W.η.arr f).Epi := by
  apply epi_of_len_ge
  rw [W.η.tgt_arr, ht, rk_eta]
  apply le_of_mul_le_mul_left _ (mul_pos v.pos hd)
  have hnn := placeDefect_nonneg v hd.le ht hb
  rw [placeDefect, sub_nonneg, epi_im_eq_tgt hf, tgt_redArr, ht,
      show W.charge (v.red d B).full = W.d (v.red d B) from rfl,
      d_red v hd.le hb, ← Arr.len_im] at hnn
  exact hnn

theorem localEpi_generic (hf : v.LocalEpi f) (ht : f.tgt = B) (hb : W.Bundle B) :
    (W.η.arr f).Epi :=
  epi_generic_of_red zero_lt_one ht hb (hf 1 zero_le_one)

theorem mono_generic_of_red (hd : 0 < d) (hf : Arr.On f A B) (ha : W.Bundle A) (hb : W.Bundle B)
    (hm : (v.redArr d f).Mono) : (W.η.arr f).Mono := by
  apply mono_of_len_ge
  rw [W.η.src_arr, hf.src, rk_eta]
  apply le_of_mul_le_mul_left _ (mul_pos v.pos hd)
  have hnn := placeDefect_nonneg v hd.le hf.tgt hb
  rw [placeDefect, sub_nonneg, d_im W (by rw [src_redArr, hf.src]) hm,
      d_red v hd.le ha, ← Arr.len_im] at hnn
  exact hnn

theorem localIso_generic (hf : v.LocalIso f) (on : Arr.On f A B)
    (ha : W.Bundle A) (hb : W.Bundle B) : (W.η.arr f).Iso :=
  ⟨mono_generic_of_red zero_lt_one on ha hb (hf 1 zero_le_one).1,
   localEpi_generic (localIso_localEpi hf) on.tgt hb⟩

theorem localIso_isogeny (hf : v.LocalIso f) (on : Arr.On f A B)
    (ha : W.Bundle A) (hb : W.Bundle B) : Coh.Isogeny W A B f :=
  ⟨ha, hb, on, localIso_generic hf on ha hb⟩

theorem localEpi_localIso (hf : v.LocalEpi f) (on : Arr.On f A B)
    (ha : W.Bundle A) (hb : W.Bundle B) (rk : W.r A ≤ W.r B) : v.LocalIso f := by
  have he : (W.η.arr f).Epi := localEpi_generic hf on.tgt hb
  have hm : (W.η.arr f).Mono := by
    apply mono_of_len_ge
    rw [W.η.src_arr, on.src, rk_eta]
    have hle := Arr.Epi.len_eq he
    rw [W.η.tgt_arr, on.tgt, rk_eta] at hle
    rw [Arr.len_im, hle]; exact rk
  have hi : Coh.Isogeny W A B f := ⟨ha, hb, on, hm, he⟩
  intro d hd
  have him : (v.redArr d f).im = (v.red d B).full := by
    rw [epi_im_eq_tgt (hf d hd), tgt_redArr, on.tgt]
  have heq := charge_arr_add_ker W.charge (v.redArr d f)
  rw [src_redArr, on.src, show W.charge.arr (v.redArr d f) = W.charge (v.redArr d f).im from rfl,
      him,
      show W.charge (v.red d B).full = W.d (v.red d B) from rfl,
      show W.charge.obj (v.red d A) = W.d (v.red d A) from rfl,
      d_red v hd ha, d_red v hd hb, isogeny_r_eq hi] at heq
  have hk0 : W.charge (v.redArr d f).ker = 0 := by linarith
  have hk : (v.redArr d f).ker = ⊥ := by
    by_contra hne
    have hkl : (v.redArr d f).ker ≤ (v.red d A).full := by
      rw [← on.src, ← src_redArr]; exact (v.redArr d f).ker_le_full
    have hpos := charge_pos W hkl (tor_cut (tor_red v hd A) hkl) hne
    linarith
  exact ⟨hk, hf d hd⟩

private theorem epi_im_comp {C : Sheet} {g f : C.Arr} (he : f.Epi) (mid : f.tgt = g.src) :
    (Arr.comp g f).im = g.im := by
  rw [Arr.im_comp, show f.im = f.tgt.full from he, mid, Arr.map_full rfl]

private theorem map_power_le (v : W.Place) (h : ℝ) {A B : W.C.Ob} {f : W.C.Arr} (hf : Arr.On f A B) :
    f.map (v.power h A) ≤ v.power h B := by
  rw [Coh.Place.power, ← Arr.im_comp, ← incoming_nat v hf]
  exact Arr.im_comp_le_im _ _

private theorem map_power_of_epi (v : W.Place) (h : ℝ) {A B : W.C.Ob} {f : W.C.Arr}
    (hf : Arr.On f A B) (he : f.Epi) :
    f.map (v.power h A) = v.power h B := by
  rw [Coh.Place.power, ← Arr.im_comp, ← incoming_nat v hf]
  exact epi_im_comp (epi_id_mul he (v.line (-h)))
    (by unfold Coh.Place.shiftArr Coh.Place.incoming; rw [tgt_mul, src_mul, Ob.tgt_id, Ob.src_id, (incl_on W _ 1).src, hf.tgt])

omit [W.Strict] in
private theorem shiftCut_im (v : W.Place) (t : ℝ) (f : W.C.Arr) :
    v.shiftCut t f.im = (v.shiftArr t f).im := by
  unfold Coh.Place.shiftCut Coh.Place.shiftArr
  rw [im_mul, Ob.im_id]

omit [W.Strict] in
private theorem shiftCut_le_full (v : W.Place) (t : ℝ) {A : W.C.Ob} {U : W.C.Cut} (hu : U ≤ A.full) :
    v.shiftCut t U ≤ (v.shift t A).full := by
  unfold Coh.Place.shiftCut Coh.Place.shift
  rw [full_mul]
  exact cut_mul_mono le_rfl hu

private theorem charge_shiftCut (v : W.Place) (t : ℝ) {A : W.C.Ob} (ha : W.Tor A)
    {U : W.C.Cut} (hu : U ≤ A.full) : W.charge (v.shiftCut t U) = W.charge U := by
  unfold Coh.Place.shiftCut
  rw [charge_full_mul W (line_bundle v t) hu, line_r v t, one_mul,
      tor_cut ha hu, Cut.len_bot, mul_zero, add_zero]

theorem redArr_zero_iff (v : W.Place) (d : ℝ) (hf : Arr.On f A B) :
    v.redArr d f = (v.red d A).zero (v.red d B) ↔ f.im ≤ v.power d B := by
  rw [Arr.eq_zero_iff_im (redArr_on v hf), im_redArr v d hf.tgt,
      Arr.map_eq_bot_iff (by rw [src_reduce]; exact hf.tgt ▸ f.im_le_full),
      ← (exact_reduce v d B).eq]
  rfl

theorem epi_redArr_criterion (v : W.Place) (d : ℝ) (ht : f.tgt = B) :
    (v.redArr d f).Epi ↔ v.power d B ⊔ f.im = B.full := by
  have heq : (v.reduce d B).comap (v.redArr d f).im = v.power d B ⊔ f.im := by
    rw [im_redArr v d ht, Arr.comap_map, inf_eq_left.mpr (by rw [src_reduce]; exact ht ▸ f.im_le_full),
        ← (exact_reduce v d B).eq]
    rfl
  have hfull : (v.reduce d B).comap (v.red d B).full = B.full := by
    rw [Arr.comap_full (tgt_reduce v d B), src_reduce]
  constructor
  · intro h
    rw [← heq, show (v.redArr d f).im = (v.red d B).full by rw [epi_im_eq_tgt h, tgt_redArr, ht], hfull]
  · intro h
    have h1 : (v.reduce d B).comap (v.redArr d f).im = (v.reduce d B).comap (v.red d B).full :=
      heq.trans (h.trans hfull.symm)
    have h2 : (v.redArr d f).im = (v.red d B).full := by
      have hm := congrArg (v.reduce d B).map h1
      rwa [Arr.map_comap, Arr.map_comap,
        inf_eq_right.mpr (by rw [epi_im_eq_tgt (epi_reduce v d B), tgt_reduce, ← ht, ← tgt_redArr]; exact (v.redArr d f).im_le_full),
        inf_eq_right.mpr (by rw [epi_im_eq_tgt (epi_reduce v d B), tgt_reduce])] at hm
    change (v.redArr d f).im = (v.redArr d f).tgt.full
    rwa [tgt_redArr, ht]

theorem sharp_of_defect (hf : Coh.Isogeny W A B f) (p : 0 ≤ lo) (l : lo ≤ hi)
    (lower : f.im ≤ v.power lo B) (e : placeDefect v hi f = cohLoss W f) :
    v.Sharp A B f lo hi :=
  ⟨hf, p, l, lower,
   (defect_eq_loss_iff_of_epi v (p.trans l) hf.on.tgt hf.target hf.generic.2).mp e⟩

theorem sharp_of_iso (v : W.Place) (on : Arr.On f A B) (ha : W.Bundle A) (i : f.Iso) :
    v.Sharp A B f 0 0 := by
  have hi := isogeny_of_iso on ha i
  have hp0 : v.power 0 B = B.full := by
    change (v.incoming 0 B).im = B.full
    rw [(exact_reduce v 0 B).eq]
    have hd0 : W.charge (v.red 0 B).full = 0 := by
      change W.d (v.red 0 B) = 0
      rw [d_red v le_rfl hi.target, mul_zero, zero_mul]
    have hbot : (v.red 0 B).full = ⊥ := by
      by_contra hne
      have := charge_pos W le_rfl (tor_cut (tor_red v le_rfl B) le_rfl) hne
      linarith
    exact le_antisymm (by have := (v.reduce 0 B).ker_le_full; rwa [src_reduce] at this) fun x hx =>
      Arr.mem_ker.mpr ⟨by rwa [src_reduce],
        mem_cut_bot.mp (hbot ▸ (tgt_reduce v 0 B ▸ (v.reduce 0 B).apply_mem x))⟩
  exact ⟨hi, le_rfl, le_rfl,
   by rw [epi_im_eq_tgt i.2, on.tgt, hp0],
   by rw [epi_im_eq_tgt i.2, on.tgt, hp0]⟩

theorem sharp_defect_eq_loss (hf : v.Sharp A B f lo hi) (u : hi ≤ d) :
    placeDefect v d f = cohLoss W f :=
  placeDefect_eq_loss_of_power v (hf.hi_nonneg.trans u) hf.on.tgt hf.target
    ((power_anti v hf.hi_nonneg u B).trans hf.upper)

theorem sharp_cutDefect_eq_loss (hf : v.Sharp A B f lo hi) (u : hi ≤ d)
    (hx : W.Reg A X) (hy : W.Reg B Y) (l : Y ≤ (W.η.arr f).map X) :
    placeCutDefect v d f X Y = cohCutLoss W f X Y :=
  cutDefect_eq_loss v (hf.hi_nonneg.trans u) hf.on hx hy
    (by rw [hf.generic.1]; exact bot_le) l (sharp_defect_eq_loss hf u)

theorem sharp_cutLoss_mem (hf : v.Sharp A B f lo hi)
    (hx : W.Reg A X) (hy : W.Reg B Y) (l : Y ≤ (W.η.arr f).map X) :
    cohCutLoss W f X Y ∈ Set.Icc (v.weight * lo * (len X - len Y))
      (v.weight * hi * (len X - len Y)) := by
  have hgap : gap ((W.η.arr f).map X) Y = len X - len Y := by
    rw [gap, inf_eq_right.mpr l,
        mono_len_map_eq hf.generic.1 (by rw [W.η.src_arr, hf.on.src]; exact hx.le)]
  rw [← sharp_cutDefect_eq_loss hf le_rfl hx hy l, ← hgap]
  refine ⟨?_, cutDefect_le_loss v hf.hi_nonneg hf.on hx hy |> fun _ => ?_⟩
  · refine le_trans ?_ (placeCutDefect_mono v hf.nonneg hf.le hf.on ⟨hx.toHost, Or.inr hx⟩ ⟨hy.toHost, Or.inr hy⟩)
    rw [placeCutDefect_eq v lo hf.on,
        (redArr_zero_iff v lo hf.on).mpr hf.lower]
    have hmap0 : ((v.red lo A).zero (v.red lo B)).map (v.spec lo A X) = ⊥ := by
      refine le_bot_iff.mp fun y hy' => ?_
      obtain ⟨u, _, rfl⟩ := Arr.mem_map.mp hy'
      rw [Ob.zero_apply]; exact mem_cut_bot.mpr rfl
    rw [hmap0, Charge.gap, bot_inf_eq, W.charge.zero]
    linarith
  · rw [placeCutDefect_eq v hi hf.on]
    have hnn : 0 ≤ W.charge.gap ((v.redArr hi f).map (v.spec hi A X)) (v.spec hi B Y) := by
      rw [Charge.gap, sub_nonneg]
      have hle_m := (v.redArr hi f).map_le_full (v.spec hi A X)
      rw [tgt_redArr, hf.on.tgt] at hle_m
      exact charge_strict_mono_le (tor_strict (tor_red v hf.hi_nonneg B)) hle_m inf_le_left
    linarith

theorem sharp_deg_mem (hf : v.Sharp A B f lo hi) (hx : W.Reg A X)
    (e : (W.η.arr f).map X = Y) :
    W.deg B Y - W.deg A X ∈ Set.Icc (v.weight * lo * len X) (v.weight * hi * len X) := by
  rw [← e, isogeny_deg_map_diff hf.toIsogeny hx]
  simpa only [Cut.len_bot, sub_zero] using sharp_cutLoss_mem hf hx (bundle_reg_bot hf.target) bot_le

theorem sharp_deg_interval (hf : v.Sharp A B f lo hi)
    {X' Y' : W.G.Cut} (hx : W.Reg A X) (hx' : W.Reg A X') (le : X ≤ X')
    (e : (W.η.arr f).map X = Y) (e' : (W.η.arr f).map X' = Y') :
    W.deg B Y' - W.deg A X' - (W.deg B Y - W.deg A X) ∈
      Set.Icc (v.weight * lo * (len X' - len X)) (v.weight * hi * (len X' - len X)) := by
  rw [← e, ← e', isogeny_deg_map_diff_sub hf.toIsogeny hx hx' le]
  have h := sharp_cutLoss_mem hf hx' (isogeny_reg_map hf.toIsogeny hx) ((W.η.arr f).map_mono le)
  rwa [mono_len_map_eq hf.generic.1 (by rw [W.η.src_arr, hf.on.src]; exact hx.le)] at h

theorem sharp_d_mem (hf : v.Sharp A B f lo hi) :
    W.d B - W.d A ∈ Set.Icc (v.weight * lo * W.r A) (v.weight * hi * W.r A) := by
  have := sharp_deg_mem hf (bundle_reg_full hf.source) rfl
  rw [Arr.map_full (by rw [W.η.src_arr, hf.on.src]), hf.generic.2, W.η.tgt_arr, hf.on.tgt,
      deg_full, deg_full] at this
  exact this

theorem sharp_localIso (hf : v.Sharp A B f lo hi) (c : w.Coprime v) : w.LocalIso f := by
  refine localEpi_localIso (fun d p => ?_) hf.on hf.source hf.target (isogeny_r_eq hf.toIsogeny).le
  rw [epi_redArr_criterion w d hf.on.tgt]
  exact le_antisymm (sup_le (power_le_full w d B) (hf.on.tgt ▸ f.im_le_full))
    ((coprime_sup c p hf.hi_nonneg B).ge.trans (sup_le_sup_left hf.upper _))

theorem sharp_of_square_epi (hf : v.Sharp A B f lo hi) (hg : Coh.Isogeny W C D g)
    (ti : Arr.On i A C) (tj : Arr.On j B D) (ei : i.Epi) (ej : j.Epi)
    (sq : Arr.comp g i = Arr.comp j f) : v.Sharp C D g lo hi := by
  have img : g.im = j.map f.im := by
    rw [← epi_im_comp ei (ti.tgt.trans hg.on.src.symm), sq, Arr.im_comp]
  refine ⟨hg, hf.nonneg, hf.le, ?_, ?_⟩ <;>
    rw [img, ← map_power_of_epi v _ tj ej]
  · exact j.map_mono hf.lower
  · exact j.map_mono hf.upper

theorem sharp_of_square_sat_mono (hf : v.Sharp A B f lo hi) (hg : Coh.Isogeny W C D g)
    (ti : Arr.On i C A) (tj : Arr.On j D B) (mj : j.Mono)
    (si : W.Saturated A i.im) (sj : W.Saturated B j.im)
    (sq : Arr.comp j g = Arr.comp f i) : v.Sharp C D g lo hi := by
  have hmj : ∀ d, 0 ≤ d → (v.redArr d j).Mono := fun d hd => by
    have hfac := comp_into (B.mono_incl j.im) (tj.tgt.trans (Ob.tgt_incl B j.im).symm)
      (by rw [Ob.im_incl (tj.tgt ▸ j.im_le_full)])
    let iso := j.into (B.incl j.im)
    have hiso : iso.Iso := ⟨le_bot_iff.mp ((Arr.ker_le_ker_comp (B.incl j.im) iso).trans (hfac.symm ▸ mj).le),
      le_antisymm iso.im_le_full fun x hx => by
        have hxb : x ∈ (B.sub j.im).full := by
          have := hx; rwa [Arr.tgt_into j (B.incl j.im), Ob.src_incl] at this
        have hx' : (B.incl j.im).run x ∈ j.im := by
          have heq : (B.incl j.im).im = j.im := Ob.im_incl (U := j.im) (tj.tgt ▸ j.im_le_full)
          have hm := (B.incl j.im).apply_mem_im x
          rwa [heq] at hm
        obtain ⟨y, hy, hye⟩ := Arr.mem_im.mp hx'
        refine Arr.mem_im.mpr ⟨y, by rwa [Arr.src_into], mono_inj_on (B.mono_incl j.im)
          (by have := iso.apply_mem y; rwa [Arr.tgt_into, Ob.src_incl] at this)
          (by rwa [Ob.src_incl]) ?_⟩
        rw [← Arr.comp_apply, hfac, hye]⟩
    have hm_incl : (v.redArr d (B.incl j.im)).Mono := by
      -- reuse CohSpec flat_id_mul_mono_tape via exactness of sub/quot
      have hse_a : ShortExact (B.incl j.im) (B.proj j.im) := B.shortExact j.im
      have hbl : W.Below (v.line (-d)) 1 := below_line_neg v hd
      have hse_t : ShortExact (W.incl (v.line (-d)) 1) (v.tapeProj d) :=
        ⟨⟨by rw [(incl_on W _ 1).tgt, src_tapeProj], by
            rw [tapeProj_eq_proj, Ob.ker_proj (power_le_full v d 1), Coh.Place.power,
                Coh.Place.incoming, im_mul, Ob.im_id, full_one, mul_one]⟩,
         below_mono_incl hbl, epi_tapeProj v d⟩
      have hm_quot := flat_mono_mul_id sj.bundle.flat (below_mono_incl hbl)
      have he_sub := RightExact.epi (B.sub j.im) (epi_tapeProj v d)
      have hex_A := RightExact.exact B hse_t.toExact hse_t.epi
      have hex_line := exact_id_mul_of_epi hse_a.toExact hse_a.epi (v.line (-d))
      have hm_one := flat_mono_id_mul W.bundle_one.flat (B.mono_incl j.im)
      change (v.redArr d (B.incl j.im)).ker = ⊥; rw [← le_bot_iff]; intro x hx
      have hx_mem : x ∈ (v.tape d * B.sub j.im).full := by
        simpa [Coh.Place.redArr, src_mul, Ob.src_id, Ob.src_incl] using (Arr.mem_ker.mp hx).1
      have hx0 : ((v.tape d).id * B.incl j.im) x = 0 := (Arr.mem_ker.mp hx).2
      obtain ⟨y, hy_mem, rfl⟩ := Arr.epi_iff.mp he_sub (by simpa [tgt_mul, tgt_tapeProj, Ob.tgt_id] using hx_mem)
      have hy_A : (v.tapeProj d * B.id) (((1 : W.C.Ob).id * B.incl j.im) y) = 0 := by
        have h1 := comp_mul_comp (f := v.tapeProj d) (g := (1 : W.C.Ob).id) (h := B.id) (k := B.incl j.im)
          (by rw [Ob.tgt_id, src_tapeProj]) (by rw [Ob.tgt_incl, Ob.src_id])
        have h2 := comp_mul_comp (f := (v.tape d).id) (g := v.tapeProj d) (h := B.incl j.im) (k := (B.sub j.im).id)
          (by rw [tgt_tapeProj, Ob.src_id]) (by rw [Ob.tgt_id, Ob.src_incl])
        rw [Arr.comp_id (src_tapeProj v d), Arr.id_comp (Ob.tgt_incl B j.im)] at h1
        rw [Arr.id_comp (tgt_tapeProj v d), Arr.comp_id (Ob.src_incl B j.im)] at h2
        simpa [Arr.comp_apply] using (congrArg (fun a : W.C.Arr => a y) (h1.symm.trans h2)).trans hx0
      have hy_ker : ((1 : W.C.Ob).id * B.incl j.im) y ∈ (v.tapeProj d * B.id).ker :=
        Arr.mem_ker.mpr ⟨by simpa [src_mul, tgt_mul, Ob.src_id, Ob.tgt_id, src_tapeProj, Ob.tgt_incl] using
          ((1 : W.C.Ob).id * B.incl j.im).apply_mem y, hy_A⟩
      rw [← hex_A.eq] at hy_ker
      obtain ⟨z, hz_mem, hz_eq⟩ := Arr.mem_im.mp hy_ker
      have hz_proj : (W.incl (v.line (-d)) 1 * (B.quot j.im).id) (((v.line (-d)).id * B.proj j.im) z) = 0 := by
        have h1 := comp_mul_comp (f := W.incl (v.line (-d)) 1) (g := (v.line (-d)).id) (h := (B.quot j.im).id) (k := B.proj j.im)
          (by rw [Ob.tgt_id, (incl_on W _ 1).src]) (by rw [Ob.tgt_proj, Ob.src_id])
        have h2 := comp_mul_comp (f := (1 : W.C.Ob).id) (g := W.incl (v.line (-d)) 1) (h := B.proj j.im) (k := B.id)
          (by rw [(incl_on W _ 1).tgt, Ob.src_id]) (by rw [Ob.tgt_id, Ob.src_proj])
        rw [Arr.comp_id (incl_on W _ 1).src, Arr.id_comp (Ob.tgt_proj B j.im)] at h1
        rw [Arr.id_comp (incl_on W _ 1).tgt, Arr.comp_id (Ob.src_proj B j.im)] at h2
        have hpi : Arr.comp (B.proj j.im) (B.incl j.im) = (B.sub j.im).zero (B.quot j.im) :=
          Arr.ext (by rw [Arr.src_comp, Ob.src_incl, Ob.src_zero])
            (by rw [Arr.tgt_comp, Ob.tgt_proj, Ob.tgt_zero]) fun a => by
              have hm : (B.incl j.im) a ∈ (B.proj j.im).ker := hse_a.eq ▸ (B.incl j.im).apply_mem_im a
              exact (Arr.mem_ker.mp hm).2
        have h0 : Arr.comp ((1 : W.C.Ob).id * B.proj j.im) ((1 : W.C.Ob).id * B.incl j.im) =
            ((1 : W.C.Ob).id * B.incl j.im).src.zero ((1 : W.C.Ob).id * B.proj j.im).tgt := by
          rw [← id_mul_comp 1 hse_a.mid, hpi, mul_zero_arr, src_mul, tgt_mul, Ob.src_id, Ob.tgt_id,
              Ob.src_incl, Ob.tgt_proj]
        calc (W.incl (v.line (-d)) 1 * (B.quot j.im).id) (((v.line (-d)).id * B.proj j.im) z)
            = ((1 : W.C.Ob).id * B.proj j.im) ((W.incl (v.line (-d)) 1 * B.id) z) :=
                congrArg (fun a : W.C.Arr => a z) (h1.symm.trans h2)
          _ = ((1 : W.C.Ob).id * B.proj j.im) (((1 : W.C.Ob).id * B.incl j.im) y) := by rw [hz_eq]
          _ = 0 := by have := congrArg (fun a : W.C.Arr => a y) h0; rwa [Arr.comp_apply, Ob.zero_apply] at this
      have hz_k : ((v.line (-d)).id * B.proj j.im) z = 0 :=
        mem_cut_bot.mp (hm_quot.le (Arr.mem_ker.mpr ⟨by
          simpa [src_mul, tgt_mul, Ob.src_id, Ob.tgt_id, (incl_on W _ 1).src, Ob.tgt_proj] using
            ((v.line (-d)).id * B.proj j.im).apply_mem z, hz_proj⟩))
      obtain ⟨u, _, hu_eq⟩ := Arr.mem_im.mp (by
        rw [hex_line.eq]; exact Arr.mem_ker.mpr ⟨by
          simpa [src_mul, Ob.src_id, Ob.src_proj, (incl_on W _ 1).src] using hz_mem, hz_k⟩)
      have hsq_u : Arr.comp (W.incl (v.line (-d)) 1 * B.id) ((v.line (-d)).id * B.incl j.im) =
          Arr.comp ((1 : W.C.Ob).id * B.incl j.im) (W.incl (v.line (-d)) 1 * (B.sub j.im).id) := by
        have a := comp_mul_comp (f := W.incl (v.line (-d)) 1) (g := (v.line (-d)).id) (h := B.id) (k := B.incl j.im)
          (by rw [Ob.tgt_id, (incl_on W _ 1).src]) (by rw [Ob.tgt_incl, Ob.src_id])
        have b := comp_mul_comp (f := (1 : W.C.Ob).id) (g := W.incl (v.line (-d)) 1) (h := B.incl j.im) (k := (B.sub j.im).id)
          (by rw [(incl_on W _ 1).tgt, Ob.src_id]) (by rw [Ob.tgt_id, Ob.src_incl])
        rw [Arr.comp_id (incl_on W _ 1).src, Arr.id_comp (Ob.tgt_incl B j.im)] at a
        rw [Arr.id_comp (incl_on W _ 1).tgt, Arr.comp_id (Ob.src_incl B j.im)] at b
        exact a.symm.trans b
      have hy_eq : ((1 : W.C.Ob).id * B.incl j.im) y =
          ((1 : W.C.Ob).id * B.incl j.im) ((W.incl (v.line (-d)) 1 * (B.sub j.im).id) u) := by
        calc _ = (W.incl (v.line (-d)) 1 * B.id) z := hz_eq.symm
          _ = (W.incl (v.line (-d)) 1 * B.id) (((v.line (-d)).id * B.incl j.im) u) := by rw [hu_eq]
          _ = _ := congrArg (fun a : W.C.Arr => a u) hsq_u
      have hy_u := mono_inj_on hm_one
        (by rw [src_mul, Ob.src_id, Ob.src_incl]; rwa [src_mul, src_tapeProj] at hy_mem)
        (by have hm := (W.incl (v.line (-d)) 1 * (B.sub j.im).id).apply_mem u
            rwa [tgt_mul, (incl_on W _ 1).tgt, Ob.tgt_id, ← Ob.src_incl B j.im, ← Ob.src_id 1, ← src_mul] at hm)
        hy_eq
      have hti : Arr.comp (v.tapeProj d) (W.incl (v.line (-d)) 1) = (v.line (-d)).zero (v.tape d) :=
        Arr.ext (by rw [Arr.src_comp, (incl_on W _ 1).src, Ob.src_zero])
          (by rw [Arr.tgt_comp, tgt_tapeProj, Ob.tgt_zero]) fun a => by
            have hm : (W.incl (v.line (-d)) 1) a ∈ (v.tapeProj d).ker :=
              hse_t.eq ▸ (W.incl (v.line (-d)) 1).apply_mem_im a
            exact (Arr.mem_ker.mp hm).2
      have hzero : Arr.comp (v.tapeProj d * (B.sub j.im).id) (W.incl (v.line (-d)) 1 * (B.sub j.im).id) =
          (W.incl (v.line (-d)) 1 * (B.sub j.im).id).src.zero (v.tapeProj d * (B.sub j.im).id).tgt := by
        have hmc := comp_mul_comp (f := v.tapeProj d) (g := W.incl (v.line (-d)) 1)
          (h := (B.sub j.im).id) (k := (B.sub j.im).id) (by rw [(incl_on W _ 1).tgt, src_tapeProj]) rfl
        rw [← hmc, hti, Arr.id_comp (Ob.tgt_id (B.sub j.im)), zero_mul_arr, src_mul, tgt_mul,
            (incl_on W _ 1).src, tgt_tapeProj]
      rw [hy_u]
      exact mem_cut_bot.mpr (by have := congrArg (fun a : W.C.Arr => a u) hzero; rwa [Arr.comp_apply, Ob.zero_apply] at this)
    rw [← hfac, redArr_comp v d (by rw [Arr.tgt_into, Ob.src_incl])]
    exact mono_comp hm_incl (localIso_of_iso v hiso d hd).1
      (by rw [tgt_redArr, src_redArr, Arr.tgt_into, Ob.src_incl])
  refine ⟨hg, hf.nonneg, hf.le, ?_, ?_⟩
  · rw [← redArr_zero_iff v lo hg.on]
    apply mono_cancel_left (hmj lo hf.nonneg)
      (by rw [tgt_redArr, src_redArr, hg.on.tgt, tj.src])
      (by rw [Ob.tgt_zero, src_redArr, tj.src])
    rw [← redArr_comp v lo (hg.on.tgt.trans tj.src.symm), sq,
        redArr_comp v lo (ti.tgt.trans hf.on.src.symm),
        (redArr_zero_iff v lo hf.on).mpr hf.lower,
        Arr.zero_comp, Arr.comp_zero]
    simp only [src_redArr, ti.src, tgt_redArr, tj.tgt]
  · have pb : f.comap j.im = i.im := by
      apply saturated_eq_of_eta (saturated_comap sj hf.on) si
      rw [cut_comapT W.η (hf.on.tgt.symm ▸ sj.le), cut_imT W.η, cut_imT W.η,
          ← epi_im_comp hg.generic.2 (by rw [W.η.tgt_arr, W.η.src_arr, hg.on.tgt, tj.src]),
          ← arr_compT W.η (hg.on.tgt.trans tj.src.symm), sq,
          arr_compT W.η (ti.tgt.trans hf.on.src.symm), Arr.im_comp,
          Arr.Mono.comap_map hf.generic.1 (by
            have hm := cut_mono W.η i.im_le_full
            rwa [cut_imT W.η, cut_fullT W.η, ti.tgt, ← hf.on.src, ← W.η.src_arr] at hm)]
    have hmap_iff : ∀ {U V : W.C.Cut}, U ≤ j.src.full → V ≤ j.src.full →
        (j.map U ≤ j.map V ↔ U ≤ V) := fun hu hv =>
      ⟨fun h => by
        rw [← Arr.Mono.comap_map mj hu, ← Arr.Mono.comap_map mj hv]
        exact j.comap_mono h, fun h => j.map_mono h⟩
    rw [← hmap_iff (tj.src.symm ▸ power_le_full v hi D) (tj.src.symm ▸ hg.on.tgt ▸ g.im_le_full),
        ← Arr.im_comp, sq, Arr.im_comp, ← pb, Arr.map_comap]
    exact le_inf ((map_power_le v hi tj).trans hf.upper) (j.map_le_im _)

theorem sharp_preMap (hf : v.Sharp A B f lo hi) (hx : W.Reg A X) (e : (W.η.arr f).map X = Y) :
    v.Sharp (cohPre W A X) (cohPre W B Y) (cohPreMap W f X Y) lo hi := by
  have hy : W.Reg B Y := e ▸ isogeny_reg_map hf.toIsogeny hx
  exact sharp_of_square_sat_mono hf (isogeny_preMap hf.toIsogeny hx e)
    (A.incl_on (W.sat A X)) (B.incl_on (W.sat B Y)) (B.mono_incl _)
    (by rw [Ob.im_incl (reg_sat_le hx)]; exact reg_saturated hx)
    (by rw [Ob.im_incl (reg_sat_le hy)]; exact reg_saturated hy)
    (inc_preMap hf.on hx hy e.le)

theorem sharp_postMap (hf : v.Sharp A B f lo hi) (hx : W.Reg A X) (e : (W.η.arr f).map X = Y) :
    v.Sharp (cohPost W A X) (cohPost W B Y) (cohPostMap W f X Y) lo hi := by
  have hy : W.Reg B Y := e ▸ isogeny_reg_map hf.toIsogeny hx
  exact sharp_of_square_epi hf (isogeny_postMap hf.toIsogeny hx e)
    (A.proj_on (W.sat A X)) (B.proj_on (W.sat B Y)) (A.epi_proj _) (B.epi_proj _)
    (postMap_proj hf.on hx hy e.le)

theorem defect_square (m : f.tgt = j.src) (n : i.tgt = g.src)
    (e : (W.η.arr i).Epi) (a : (W.η.arr j).Mono)
    (ri : (v.redArr d i).Epi) (rj : (v.redArr d j).Mono)
    (sq : Arr.comp j f = Arr.comp g i) :
    placeDefect v d f = placeDefect v d g := by
  have hlen : len (W.η.arr f) = len (W.η.arr g) := by
    have h1 := Arr.Mono.len_comp a (by rw [W.η.tgt_arr, W.η.src_arr, m])
    have h2 := Arr.Epi.len_comp e (by rw [W.η.tgt_arr, W.η.src_arr, n])
    rw [← arr_compT W.η m, sq, arr_compT W.η n] at h1
    exact h1.symm.trans h2
  have hred : W.charge (v.redArr d f).im = W.charge (v.redArr d g).im := by
    have hle_im : (v.redArr d f).im ≤ (v.redArr d j).src.full := by
      rw [src_redArr, ← m, ← tgt_redArr]; exact (v.redArr d f).im_le_full
    have h1 := charge_map_mono_arr W.charge rj hle_im
    rw [← Arr.im_comp, ← redArr_comp v d m, sq, redArr_comp v d n,
        epi_im_comp ri (by rw [tgt_redArr, src_redArr, n])] at h1
    exact h1.symm
  unfold placeDefect
  rw [hlen, hred]

theorem isSharp_d_square (hf : v.IsSharp A B f) (hg : v.IsSharp C D g)
    (ti : Arr.On i A C) (tj : Arr.On j B D)
    (ri : v.LocalIso i) (rj : v.LocalIso j)
    (sq : Arr.comp j f = Arr.comp g i) :
    W.d B - W.d A = W.d D - W.d C := by
  obtain ⟨_, h, f'⟩ := hf
  obtain ⟨_, k, g'⟩ := hg
  have hd : 0 ≤ max h k := f'.hi_nonneg.trans (le_max_left _ _)
  rw [← isogeny_loss f'.toIsogeny, ← isogeny_loss g'.toIsogeny,
      ← sharp_defect_eq_loss f' (le_max_left h k),
      ← sharp_defect_eq_loss g' (le_max_right h k)]
  exact defect_square (f'.on.tgt.trans tj.src.symm) (ti.tgt.trans g'.on.src.symm)
    (localEpi_generic (localIso_localEpi ri) ti.tgt g'.source)
    (localIso_generic rj tj f'.target g'.target).1
    (ri (max h k) hd).2 (rj (max h k) hd).1 sq

theorem cokerCharge_le (hf : Arr.On f A B) (hg : Arr.On g C D) (hj : Arr.On j B D)
    (sq : Arr.comp j f = Arr.comp g i) (epi : j.Epi) (hb : W.Tor B) :
    W.d D - W.charge g.im ≤ W.d B - W.charge f.im := by
  have incl : f.im ≤ j.comap g.im := by
    rw [← arr_map_le_iff_le_comap j (hj.src.symm ▸ hf.tgt ▸ f.im_le_full), ← Arr.im_comp, sq]
    exact Arr.im_comp_le_im g i
  have hcomp := charge_strict_mono_le (tor_strict hb) (hj.src ▸ j.comap_le_full g.im) incl
  rw [charge_comap W.charge (hj.tgt.symm ▸ hg.tgt ▸ g.im_le_full),
      epi_im_eq_tgt epi, hj.tgt, inf_eq_left.mpr (hg.tgt ▸ g.im_le_full)] at hcomp
  have he := charge_arr_add_ker W.charge j
  rw [show W.charge.arr j = W.charge j.im from rfl, epi_im_eq_tgt epi, hj.tgt, hj.src] at he
  change W.d D + W.charge j.ker = W.d B at he
  linarith

theorem placeShortfall_le (p : 0 ≤ d) (hf : Arr.On f A B) (hg : Arr.On g C D)
    (hi : Arr.On i A C) (hj : Arr.On j B D) (sq : Arr.comp j f = Arr.comp g i)
    (epi : (v.redArr d j).Epi) :
    placeShortfall v d g ≤ placeShortfall v d f := by
  rw [placeShortfall_eq v hf.tgt, placeShortfall_eq v hg.tgt]
  exact cokerCharge_le (redArr_on v hf) (redArr_on v hg) (redArr_on v hj)
    (by rw [← redArr_comp v d (hf.tgt.trans hj.src.symm), sq, redArr_comp v d (hi.tgt.trans hg.src.symm)])
    epi (tor_red v p B)

theorem placeShortfall_eq_of_square (hf : Arr.On f A B) (hg : Arr.On g C D)
    (hi : Arr.On i A C) (hj : Arr.On j B D) (sq : Arr.comp j f = Arr.comp g i)
    (e : (v.redArr d i).Epi) (iso : (v.redArr d j).Iso) :
    placeShortfall v d g = placeShortfall v d f := by
  have heq : (v.redArr d j).map (v.redArr d f).im = (v.redArr d g).im := by
    rw [← Arr.im_comp, ← redArr_comp v d (hf.tgt.trans hj.src.symm), sq,
        redArr_comp v d (hi.tgt.trans hg.src.symm), epi_im_comp e (by rw [tgt_redArr, src_redArr, hi.tgt, hg.src])]
  have eqd := d_iso W (redArr_on v hj) iso
  rw [placeShortfall_eq v hf.tgt, placeShortfall_eq v hg.tgt, eqd, ← heq,
      charge_map_mono_arr W.charge iso.1 (by rw [src_redArr, hj.src, ← hf.tgt, ← tgt_redArr]; exact (v.redArr d f).im_le_full)]

omit [W.Strict] in
private theorem id_mul_sumAll {Z : W.C.Ob} {ι : Type*} [Fintype ι] (X Y : W.C.Ob) (f : ι → W.C.Arr)
    (hf : ∀ i, Arr.On (f i) X Y) :
    Z.id * (X.sumAll Y f) = (Z * X).sumAll (Z * Y) (fun i => Z.id * f i) := by
  have hsum : ∀ (t : Finset ι), Z.id * (X.sum Y t f) = (Z * X).sum (Z * Y) t (fun i => Z.id * f i) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty =>
      rw [show X.sum Y ∅ f = X.zero Y from Arr.ext rfl rfl fun x => by simp [ob_sum_apply, Ob.zero_apply],
          show (Z * X).sum (Z * Y) ∅ (fun i => Z.id * f i) = (Z * X).zero (Z * Y) from
            Arr.ext rfl rfl fun x => by simp [ob_sum_apply, Ob.zero_apply],
          mul_zero_arr, Ob.src_id, Ob.tgt_id]
    | @insert a s ha ih =>
      have hp1 : (Arr.comp Y.id (Arr.comp (f a) X.id)).Par (X.sum Y s f) :=
        ⟨by rw [Arr.src_comp, Arr.src_comp, Ob.src_id]; rfl,
         by rw [Arr.tgt_comp, Ob.tgt_id]; rfl⟩
      have hp2 : (Arr.comp (Z * Y).id (Arr.comp (Z.id * f a) (Z * X).id)).Par ((Z * X).sum (Z * Y) s (fun i => Z.id * f i)) :=
        ⟨by rw [Arr.src_comp, Arr.src_comp, Ob.src_id]; rfl,
         by rw [Arr.tgt_comp, Ob.tgt_id]; rfl⟩
      have hadd : X.sum Y (insert a s) f = Arr.comp Y.id (Arr.comp (f a) X.id) + X.sum Y s f :=
        Arr.ext rfl rfl fun x => by
          rw [ob_sum_apply, Finset.sum_insert ha, Arr.add_apply hp1, ob_sum_apply,
              Arr.comp_apply, Arr.comp_apply]
      have hadd2 : (Z * X).sum (Z * Y) (insert a s) (fun i => Z.id * f i) =
          Arr.comp (Z * Y).id (Arr.comp (Z.id * f a) (Z * X).id) + (Z * X).sum (Z * Y) s (fun i => Z.id * f i) :=
        Arr.ext rfl rfl fun x => by
          rw [ob_sum_apply, Finset.sum_insert ha, Arr.add_apply hp2, ob_sum_apply,
              Arr.comp_apply, Arr.comp_apply]
      rw [hadd, hadd2, mul_add_arr Z.id hp1, ih,
          Arr.comp_id (hf a).src, Arr.id_comp (hf a).tgt,
          Arr.comp_id (by rw [src_mul, Ob.src_id, (hf a).src]),
          Arr.id_comp (by rw [tgt_mul, Ob.tgt_id, (hf a).tgt])]
  have he1 : X.sumAll Y f = X.sum Y Finset.univ f :=
    congrArg (fun u : Finset ι => X.sum Y u f) (Finset.ext fun i => by simp)
  have he2 : (Z * X).sumAll (Z * Y) (fun i => Z.id * f i) = (Z * X).sum (Z * Y) Finset.univ (fun i => Z.id * f i) :=
    congrArg (fun u : Finset ι => (Z * X).sum (Z * Y) u (fun i => Z.id * f i)) (Finset.ext fun i => by simp)
  rw [he1, he2]; exact hsum Finset.univ

private def stackMulLeft (Z : W.C.Ob) {ι : Type*} [Fintype ι] (s : W.C.Stack ι) : W.C.Stack ι where
  part i := Z * s.part i
  total := Z * s.total
  inc i := Z.id * s.inc i
  pr i := Z.id * s.pr i
  inc_on i := ⟨by rw [src_mul, Ob.src_id, (s.inc_on i).src], by rw [tgt_mul, Ob.tgt_id, (s.inc_on i).tgt]⟩
  pr_on i := ⟨by rw [src_mul, Ob.src_id, (s.pr_on i).src], by rw [tgt_mul, Ob.tgt_id, (s.pr_on i).tgt]⟩
  pr_inc i := by
    rw [← id_mul_comp Z ((s.inc_on i).tgt.trans (s.pr_on i).src.symm), s.pr_inc i, id_mul]
  pr_inc_ne hne := by
    rw [← id_mul_comp Z ((s.inc_on _).tgt.trans (s.pr_on _).src.symm), s.pr_inc_ne hne,
        mul_zero_arr, Ob.src_id, Ob.tgt_id]
  sum_inc_pr := by
    have := id_mul_sumAll (Z := Z) s.total s.total (fun i => Arr.comp (s.inc i) (s.pr i))
      (fun i => (s.inc_on i).comp (s.pr_on i))
    rw [s.sum_inc_pr, ← id_mul] at this
    rw [this]
    refine congrArg (fun u => (Z * s.total).sumAll (Z * s.total) u) (funext fun i => ?_)
    exact (id_mul_comp Z ((s.pr_on i).tgt.trans (s.inc_on i).src.symm)).symm

theorem placeShortfall_diag {ι : Type*} [Fintype ι] (s t : W.C.Stack ι)
    {a : ι → W.C.Arr} (on : ∀ i, Arr.On (a i) (s.part i) (t.part i)) (d : ℝ) :
    placeShortfall v d (s.diag t a) = ∑ i, placeShortfall v d (a i) := by
  let s' := stackMulLeft (v.tape d) s
  let t' := stackMulLeft (v.tape d) t
  have ty : ∀ i, Arr.On (v.redArr d (a i)) (s'.part i) (t'.part i) := fun i => redArr_on v (on i)
  have ae : v.redArr d (s.diag t a) = s'.diag t' (fun i => v.redArr d (a i)) := by
    unfold Coh.Place.redArr Sheet.Stack.diag
    rw [id_mul_sumAll (Z := v.tape d) s.total t.total
          (fun i => Arr.comp (Arr.comp (t.inc i) (a i)) (s.pr i))
          (fun i => ((t.inc_on i).comp (on i)).comp (s.pr_on i))]
    refine congrArg (fun u => s'.total.sumAll t'.total u) (funext fun i => ?_)
    rw [id_mul_comp (v.tape d) (by rw [Arr.src_comp, (on i).src, (s.pr_on i).tgt]),
        id_mul_comp (v.tape d) ((on i).tgt.trans (t.inc_on i).src.symm)]
    rfl
  rw [placeShortfall_eq v (show (s.diag t a).tgt = t.total from rfl)]
  change W.charge.obj t'.total - W.charge (v.redArr d (s.diag t a)).im = _
  rw [ae, stack_charge_total t' W.charge, stack_charge_diag s' t' W.charge ty, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [placeShortfall_eq v (on i).tgt]; rfl

theorem placeShortfall_add {k : ℝ} (p : 0 ≤ d) (q : 0 ≤ k)
    (hf : Arr.On f A B) (hb : W.Bundle B) :
    placeShortfall v (d + k) f ≤ placeShortfall v d f + placeShortfall v k f := by
  have hk := add_nonneg p q
  have ht : d ≤ d + k := by linarith
  have kt : k ≤ d + k := by linarith
  have hi : (v.down (d + k) k B).map (v.redArr (d + k) f).im = (v.redArr k f).im := by
    rw [← Arr.im_comp, down_redArr v q kt hf,
        epi_im_comp (epi_down v (d + k) k A) (by rw [tgt_down v q kt A, src_redArr, hf.src])]
  have lo : (v.up d (d + k) B).map (v.shiftCut (d - (d + k)) (v.redArr d f).im) ≤
      (v.redArr (d + k) f).im ⊓ (v.down (d + k) k B).ker := by
    refine le_inf ?_ ?_
    · rw [shiftCut_im, ← Arr.im_comp, up_redArr v p ht hf]
      exact Arr.im_comp_le_im _ _
    · have eq := (exact_up_down v p ht B).eq
      rw [add_sub_cancel_left] at eq
      rw [← eq]; exact Arr.map_le_im _ _
  have hle := charge_strict_mono_le (tor_strict (tor_red v hk B))
    (inf_le_left.trans (by rw [← hf.tgt, ← tgt_redArr]; exact (v.redArr (d + k) f).im_le_full)) lo
  rw [charge_map_mono_arr W.charge (mono_up v p ht hb)
        (by rw [(up_rule v p ht B).1.src]; exact shiftCut_le_full _ _ (by rw [← hf.tgt, ← tgt_redArr]; exact (v.redArr d f).im_le_full)),
      charge_shiftCut v (d - (d + k)) (tor_red v p B) (by rw [← hf.tgt, ← tgt_redArr]; exact (v.redArr d f).im_le_full)] at hle
  simp only [placeShortfall_eq v hf.tgt, d_red v hk hb, d_red v p hb, d_red v q hb]
  rw [← hi, charge_map_eq_gap W.charge (by rw [down_src, ← hf.tgt, ← tgt_redArr]; exact (v.redArr (d + k) f).im_le_full), Charge.gap]
  linarith

theorem placeShortfall_le_of_small (hf : Arr.On f A B) (hb : W.Bundle B)
    {δ R : ℝ} (hδ : 0 < δ)
    (small : ∀ e : ℝ, 0 ≤ e → e ≤ δ → placeShortfall v e f ≤ R * e) (p : 0 ≤ d) :
    placeShortfall v d f ≤ R * d := by
  obtain ⟨n, hle⟩ := Archimedean.arch d hδ
  induction n generalizing d with
  | zero => exact small d p (hle.trans (by simpa using hδ.le))
  | succ n ih =>
    rcases le_total d δ with a | a
    · exact small d p a
    have q := sub_nonneg.mpr a
    have l : d - δ ≤ n • δ := by rw [succ_nsmul] at hle; linarith
    rw [← sub_add_cancel d δ, mul_add]
    exact (placeShortfall_add q hδ.le hf hb).trans (add_le_add (ih q l) (small δ hδ.le le_rfl))

end PlaceSharp

end Conjectures.Bsd.ClosureStFinishService.LocalAux
