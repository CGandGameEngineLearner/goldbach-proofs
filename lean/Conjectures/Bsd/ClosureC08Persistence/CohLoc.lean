import Conjectures.Bsd.ClosureC08Persistence.SheetOps

/-
Minimal Coh, Line, Place, tape, and reduction helpers for proving
Conjectures.Bsd.RadcomProviders1.PhaseRF.LocalTheory.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C03/Coh/{Basic,Force,Integral,Line,Roof}, C03/Loc/{Step,Killed,Reduction,Red,RedPlus}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC08PersistenceAux

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ### Coh basics -/

section CohBasic
variable {W : Coh} {A B : W.C.Ob} {U V : W.C.Cut} {f g : W.C.Arr}

theorem rk_eta (A : W.C.Ob) : (W.η.ob A).rk = W.r A := rfl
theorem r_nonneg (A : W.C.Ob) : 0 ≤ W.r A := Cut.len_nonneg _
theorem tor_iff (A : W.C.Ob) : W.Tor A ↔ (W.η.ob A).full = ⊥ := Cut.len_eq_zero
theorem tor_iff_zero [W.Strict] (A : W.C.Ob) : W.Tor A ↔ W.η.ob A = 0 :=
  (tor_iff A).trans (full_eq_bot_iff _)
theorem tor_zero [W.Strict] : W.Tor 0 := (tor_iff 0).mpr (full_ob_zero W.η)
theorem r_zero [W.Strict] : W.r 0 = 0 := tor_zero

theorem d_zero : W.d 0 = 0 := W.charge.obj_zero

theorem d_shortExact (h : ShortExact f g) : W.d f.tgt = W.d f.src + W.d g.tgt :=
  W.charge.shortExact h

theorem d_im (hf : f.src = A) (m : f.Mono) : W.charge f.im = W.d A := by
  rw [← hf]; exact W.charge.arr_mono m

theorem r_mono (hf : Arr.On f A B) (m : f.Mono) : W.r A ≤ W.r B := by
  have := Arr.Mono.rk_le (mono_arrT W.η m)
  rwa [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt, rk_eta, rk_eta] at this

theorem r_epi (hf : Arr.On f A B) (e : f.Epi) : W.r B ≤ W.r A := by
  have := Arr.Epi.rk_le (epi_arrT W.η e)
  rwa [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt, rk_eta, rk_eta] at this

theorem rk_one_G : (1 : W.G.Ob).rk = 1 := by
  change len (1 : W.G.Ob).full = 1
  rw [full_one]
  exact ProductLength.len_one

theorem r_one [W.Strict] : W.r 1 = 1 := by
  rw [← rk_eta, ob_oneT W.η]
  exact rk_one_G

theorem tor_of_epi (h : W.Tor A) (hf : Arr.On f A B) (e : f.Epi) : W.Tor B :=
  le_antisymm ((r_epi hf e).trans_eq h) (r_nonneg B)

theorem tor_cut (h : W.Tor A) (hu : U ≤ A.full) : W.η.cut U = ⊥ :=
  le_bot_iff.mp ((cut_mono W.η hu).trans_eq ((cut_fullT W.η A).trans ((tor_iff A).mp h)))

theorem tor_eta [W.Strict] (h : W.Tor A) : W.η.ob A = 0 := (tor_iff_zero A).mp h

theorem tor_eta_arr_zero [W.Strict] (h : W.Tor A) (ht : f.tgt = A) :
    W.η.arr f = (W.η.ob f.src).zero 0 := by
  rw [← tor_eta h]
  refine (Arr.eq_zero_iff_im ⟨W.η.src_arr f, W.η.tgt_arr f ▸ congrArg W.η.ob ht⟩).mpr ?_
  have := (W.η.arr f).im_le_full
  rwa [W.η.tgt_arr, ht, tor_eta h, Ob.full_zero, le_bot_iff] at this

theorem tor_plus (hA : W.Tor A) (hB : W.Tor B) : W.Tor (A.plus B) := by
  have m := mono_arrT W.η (mono_inl A B)
  have e := epi_arrT W.η (epi_snd A B)
  have k : (W.η.arr (A.inl B)).im = (W.η.arr (A.snd B)).ker := by
    rw [← cut_imT, ← cut_kerT, (exact_inl_snd A B).eq]
  have ex : Exact (W.η.arr (A.inl B)) (W.η.arr (A.snd B)) :=
    ⟨by rw [W.η.tgt_arr, W.η.src_arr, tgt_inl, src_snd], k⟩
  have hlen := Exact.rk_eq ex
  rw [W.η.tgt_arr, Arr.Mono.len_eq m, Arr.Epi.len_eq e, W.η.src_arr, W.η.tgt_arr,
    src_inl, tgt_inl, tgt_snd] at hlen
  change W.r (A.plus B) = 0
  rw [← rk_eta, hlen, rk_eta, rk_eta, hA, hB, add_zero]

theorem charge_pos (h : U ≤ A.full) (e : W.η.cut U = ⊥) (hU : U ≠ ⊥) : 0 < W.charge U := by
  have hsub : W.d (A.sub U) = W.charge U := by
    have := W.charge.arr_mono (Ob.mono_incl (X := A) (U := U))
    rw [Charge.arr, Ob.im_incl h, Charge.obj, Ob.src_incl] at this
    exact this.symm
  rw [← hsub]
  apply W.tor_pos
  · rw [Coh.Tor]
    have m := mono_arrT W.η (Ob.mono_incl (X := A) (U := U))
    have hlen := Arr.Mono.len_eq m
    rw [W.η.src_arr, Ob.src_incl, ← Arr.len_im, ← cut_imT, Ob.im_incl h, e, Cut.len_bot] at hlen
    exact hlen.symm
  · intro E
    apply hU
    have := Arr.map_full (f := A.incl U) (Ob.src_incl A U)
    rw [E, Arr.map_bot, Ob.im_incl h] at this
    exact this.symm

theorem charge_lt {U V : W.C.Cut} (l : U < V) (h : V ≤ A.full)
    (e : W.η.cut U = W.η.cut V) : W.charge U < W.charge V := by
  have u : U ≤ A.full := l.le.trans h
  have ne : (A.proj U).map V ≠ ⊥ := by
    rw [Ne, Arr.map_eq_bot_iff (by rw [Ob.src_proj]; exact h), Ob.ker_proj u]
    exact l.not_ge
  have eq : W.η.cut ((A.proj U).map V) = ⊥ := by
    rw [cut_mapT W.η (by rw [Ob.src_proj]; exact h), ← e,
      ← cut_mapT W.η (by rw [Ob.src_proj]; exact u), Ob.map_proj_self, cut_botT W.η]
  have pos := charge_pos ((A.proj U).map_le_full V) eq ne
  have hm := W.charge.map (A.proj U) (U := V) (by rw [Ob.src_proj]; exact h)
  rw [Ob.ker_proj u, inf_eq_right.mpr l.le] at hm
  linarith

theorem charge_strict (h : U ≤ A.full) (e : W.η.cut U = ⊥) : W.charge.Strict U := by
  intro L l R r hLR
  apply charge_lt hLR (le_trans r h)
  rw [le_bot_iff.mp ((cut_mono W.η l).trans_eq e), le_bot_iff.mp ((cut_mono W.η r).trans_eq e)]

theorem tor_strict (h : W.Tor A) : W.charge.Strict A.full :=
  charge_strict le_rfl (tor_cut h le_rfl)

theorem bundle_eq_zero [W.Strict] (h : W.Bundle A) (t : W.Tor A) : A = 0 :=
  (full_eq_bot_iff A).mp ((W.bundle_iff A).mp h le_rfl (tor_cut t le_rfl))

theorem bundle_r_pos [W.Strict] (h : W.Bundle A) (ne : A ≠ 0) : 0 < W.r A :=
  (r_nonneg A).lt_of_ne' fun t => ne (bundle_eq_zero h t)

theorem bundle_zero : W.Bundle 0 :=
  (W.bundle_iff 0).mpr fun _ l _ => le_bot_iff.mp (l.trans_eq Ob.full_zero)

theorem bundle_of_mono (h : W.Bundle B) (hf : Arr.On f A B) (m : f.Mono) :
    W.Bundle A := by
  rw [W.bundle_iff]
  intro U u e
  have hmap : f.map U = ⊥ :=
    (W.bundle_iff B).mp h (by rw [← hf.tgt]; exact f.map_le_full U)
      (by rw [cut_mapT W.η (hf.src.symm ▸ u), e, Arr.map_bot])
  exact le_bot_iff.mp (((Arr.map_eq_bot_iff (hf.src.symm ▸ u)).mp hmap).trans_eq m)

theorem bundle_plus (hA : W.Bundle A) (hB : W.Bundle B) : W.Bundle (A.plus B) := by
  rw [W.bundle_iff]
  intro U u e
  have h1 : (A.fst B).map U = ⊥ :=
    (W.bundle_iff A).mp hA ((A.fst B).map_le_full U)
      (by rw [cut_mapT W.η u, e, Arr.map_bot])
  have h2 : (A.snd B).map U = ⊥ :=
    (W.bundle_iff B).mp hB ((A.snd B).map_le_full U)
      (by rw [cut_mapT W.η u, e, Arr.map_bot])
  apply bot_unique
  intro z hz
  have hf : A.fst B z = 0 := mem_cut_bot.mp (h1 ▸ Arr.mem_map_of_mem _ hz)
  have hs : A.snd B z = 0 := mem_cut_bot.mp (h2 ▸ Arr.mem_map_of_mem _ hz)
  rw [← unzip A B (u hz), hf, hs, zip_zero_zero]
  exact (⊥ : W.C.Cut).zero_mem

theorem bundle_iso_iff (hf : Arr.On f A B) (i : f.Iso) :
    W.Bundle A ↔ W.Bundle B := by
  constructor
  · intro hA
    rw [W.bundle_iff]
    intro U u e
    have hpre : f.comap U = ⊥ := by
      refine (W.bundle_iff A).mp hA (hf.src ▸ f.comap_le_full U) ?_
      rw [cut_comapT W.η (hf.tgt.symm ▸ u), e, Arr.comap_bot]
      exact mono_arrT W.η i.1
    have := Arr.map_comap_of_le (f := f) (V := U) (by rw [i.2, hf.tgt]; exact u)
    rw [hpre, Arr.map_bot] at this
    exact this.symm
  · intro hB; exact bundle_of_mono hB hf i.1

theorem bundle_ext (hb : W.Bundle B) (hf : Arr.On f A B) (hg : Arr.On g A B)
    (e : W.η.arr f = W.η.arr g) : f = g := by
  have par : f.Par g := ⟨hf.src.trans hg.src.symm, hf.tgt.trans hg.tgt.symm⟩
  have sub_z : (f - g).im = ⊥ := by
    refine (W.bundle_iff B).mp hb (by rw [← hf.tgt]; exact (f - g).im_le_full) ?_
    rw [cut_imT, show f - g = f + -g from rfl,
      arr_addT W.η (f := f) (g := -g) par,
      arr_negT W.η, e, Arr.add_neg_arr, Ob.im_zero]
  have hz : f - g = A.zero B :=
    (Arr.eq_zero_iff_im ⟨by rw [Arr.src_sub, hf.src], by rw [Arr.tgt_sub, hf.tgt]⟩).mpr sub_z
  have eq := congrArg (fun a => a + g) hz
  have parz : (A.zero B).Par g := ⟨hg.src.symm, hg.tgt.symm⟩
  rw [show f - g = f + -g from rfl,
    Arr.add_assoc_of (f := f) (g := -g) (h := g) par ⟨rfl, rfl⟩,
    Arr.add_comm_of (f := -g) (g := g) ⟨rfl, rfl⟩, Arr.add_neg_arr,
    Arr.add_zero_arr, Arr.add_comm_of parz, Arr.add_zero_arr] at eq
  exact eq

end CohBasic

/-! ### Strict Coh, roofs, force_proj_tor, lines -/

section CohStrict
variable {W : Coh} [W.Strict] {A B : W.C.Ob} {U : W.C.Cut} {f g : W.C.Arr}

theorem roof_tgt (A : W.C.Ob) : (W.roof A).tgt = A := Coh.Strict.roof_tgt A
theorem roof_on (A : W.C.Ob) : Arr.On (W.roof A) (W.roof A).src A := ⟨rfl, roof_tgt A⟩
theorem roof_src (A : W.C.Ob) : W.Bundle (W.roof A).src := Coh.Strict.roof_src A
theorem roof_epi (A : W.C.Ob) : (W.roof A).Epi := Coh.Strict.roof_epi A
theorem roof_id (h : W.Bundle A) : W.roof A = A.id := Coh.Strict.roof_id h
theorem roof_plus (A B : W.C.Ob) : W.roof (A.plus B) = HasPlus.plus (W.roof A) (W.roof B) :=
  Coh.Strict.roof_plus A B
theorem roof_quot (u : U ≤ A.full) (h : ¬ W.Bundle (A.quot U)) :
    W.roof (A.quot U) = Arr.comp (A.proj U) (W.roof A) :=
  Coh.Strict.roof_quot u h
theorem roof_mul (h : ¬ W.Bundle (A * B)) : W.roof (A * B) = W.roof A * W.roof B :=
  Coh.Strict.roof_mul h

theorem compare (hf : Arr.On f A B) (i : f.Iso) (e : W.η.arr f = (W.η.ob A).id)
    (sq : ¬ W.Bundle A → Arr.comp f (W.roof A) = W.roof B) : f = A.id := by
  obtain ⟨rfl, rfl⟩ := hf
  exact Coh.Strict.compare i e sq

theorem compare_tgt (hf : Arr.On f A B) (i : f.Iso) (e : W.η.arr f = (W.η.ob B).id)
    (sq : ¬ W.Bundle A → Arr.comp f (W.roof A) = W.roof B) : f = B.id := by
  have a : W.η.ob A = W.η.ob B := by
    have := congrArg Arr.src e
    rwa [W.η.src_arr, hf.src, Ob.src_id] at this
  have t := compare hf i (by rwa [a]) sq
  rw [← hf.tgt, t, Ob.tgt_id]

theorem eta_swap_eq (g : (W.η.ob A).Apart (W.η.ob B)) :
    W.η.arr (A.swap B) = (W.η.ob (A * B)).id := by
  have hs := Map.Sym.swap (F := W.η) A B (dom_all W.η A) (dom_all W.η B)
  have h1 : (inferInstance : W.η.Sym).split A B = (W.η.ob A * W.η.ob B).id :=
    Map.StrictMul.split_id A B (dom_all W.η A) (dom_all W.η B)
  have h2 : (inferInstance : W.η.Sym).split B A = (W.η.ob B * W.η.ob A).id :=
    Map.StrictMul.split_id B A (dom_all W.η B) (dom_all W.η A)
  rw [h1, h2,
      Arr.comp_id (swap_on _ _).src, Arr.id_comp (by rw [W.η.tgt_arr, (swap_on _ _).tgt, ob_mulT])] at hs
  rw [← hs, show (W.η.ob A).swap (W.η.ob B) = (W.η.ob A * W.η.ob B).id from g, ob_mulT]

theorem apart_of_roof_apart (g : (W.η.ob A).Apart (W.η.ob B))
    (k : (W.roof A).src.Apart (W.roof B).src) : A.Apart B := by
  refine compare (swap_on A B) (iso_swap A B) (eta_swap_eq g) fun n => ?_
  have n' : ¬ W.Bundle (B * A) := by
    rw [← bundle_iso_iff (swap_on A B) (iso_swap A B)]; exact n
  have eq_ob : (W.roof A).src * (W.roof B).src = (W.roof B).src * (W.roof A).src := by
    have := congrArg Arr.tgt (show (W.roof A).src.swap (W.roof B).src = ((W.roof A).src * (W.roof B).src).id from k)
    rw [(swap_on _ _).tgt, Ob.tgt_id] at this
    exact this.symm
  rw [roof_mul n, roof_mul n']
  have sn := swap_nat (W.roof A) (W.roof B)
  rw [roof_tgt, roof_tgt] at sn
  rw [sn, show (W.roof A).src.swap (W.roof B).src = ((W.roof A).src * (W.roof B).src).id from k,
      Arr.comp_id (by rw [src_mul, eq_ob])]

theorem bundle_apart (hA : W.Bundle A) (hB : W.Bundle B)
    (g : (W.η.ob A).Apart (W.η.ob B)) : A.Apart B :=
  compare (swap_on A B) (iso_swap A B) (eta_swap_eq g) (fun n => (n (hA.mul hB)).elim)

theorem line_central {L : W.C.Ob} (l : W.Line L) (X : W.C.Ob) :
    L.Apart X := by
  apply apart_of_roof_apart
  · rw [l.eta]; exact one_apart (W.η.ob X)
  · rw [roof_id l.bundle, Ob.src_id]
    exact bundle_apart l.bundle (roof_src X) (by rw [l.eta]; exact one_apart _)

omit [W.Strict] in
theorem lift_on (A B : W.C.Ob) (g : W.G.Arr) : Arr.On (W.lift A B g) A B := by
  unfold Coh.lift
  split
  · rename_i h; exact h.lift.choose_spec.1
  · exact zero_on A B

omit [W.Strict] in
theorem integral_eta_lift {g : W.G.Arr} (h : W.Integral A B g) :
    W.η.arr (W.lift A B g) = g := by
  unfold Coh.lift
  rw [dite_eq_left h]
  exact h.lift.choose_spec.2

omit [W.Strict] in
theorem incl_on (A B : W.C.Ob) : Arr.On (W.incl A B) A B := lift_on A B _

omit [W.Strict] in
theorem below_eta_incl (h : W.Below A B) :
    W.η.arr (W.incl A B) = (W.η.ob A).id :=
  integral_eta_lift h.toIntegral

omit [W.Strict] in
theorem below_mono_incl (h : W.Below A B) : (W.incl A B).Mono := by
  have hk : (W.incl A B).ker ≤ A.full :=
    (W.incl A B).ker_le_full.trans_eq (congrArg Ob.full (incl_on A B).src)
  refine (W.bundle_iff A).mp h.left hk ?_
  rw [cut_kerT, below_eta_incl h, Ob.ker_id]

theorem outOf_exists {C : Sheet} {p q : C.Arr} (hq : q.Epi) (hs : p.src = q.src)
    (hk : q.ker ≤ p.ker) : ∃ r : C.Arr, Arr.On r q.tgt p.tgt ∧ Arr.comp r q = p ∧
      (p.Epi → q.ker = p.ker → r.Iso) := by
  have hi : q.im = q.tgt.full := hq
  have hex (y : C.El) : ∃ x ∈ q.src.full, q x = q.tgt.id y :=
    Arr.mem_im.mp (hi ▸ q.tgt.id_mem y)
  let pick (y : C.El) : C.El := (hex y).choose
  have pick_mem (y : C.El) : pick y ∈ q.src.full := (hex y).choose_spec.1
  have pick_eq (y : C.El) : q (pick y) = q.tgt.id y := (hex y).choose_spec.2
  have p_eq_of_q {x₁ x₂ : C.El} (h₁ : x₁ ∈ q.src.full) (h₂ : x₂ ∈ q.src.full)
      (he : q x₁ = q x₂) : p x₁ = p x₂ := by
    have hd : x₁ - x₂ ∈ q.ker :=
      Arr.mem_ker.mpr ⟨q.src.full.sub_mem h₁ h₂, by rw [q.run.map_sub, he, sub_self]⟩
    have hp0 := (Arr.mem_ker.mp (hk hd)).2
    rwa [p.run.map_sub, sub_eq_zero] at hp0
  let r_fun : C.El →+ C.El :=
    { toFun := fun y => p (pick y)
      map_zero' := p_eq_of_q (pick_mem 0) q.src.full.zero_mem
        (by rw [pick_eq, map_zero, map_zero]) |>.trans (map_zero p.run)
      map_add' := fun y₁ y₂ => by
        have := p_eq_of_q (pick_mem (y₁ + y₂)) (q.src.full.add_mem (pick_mem y₁) (pick_mem y₂))
          (by rw [pick_eq, map_add, map_add, pick_eq, pick_eq])
        rwa [map_add] at this }
  have hsrc : ∀ y, r_fun (C.pr q.tgt y) = r_fun y := fun y =>
    p_eq_of_q (pick_mem (q.tgt.id y)) (pick_mem y)
      (by rw [pick_eq, pick_eq]; exact Ob.id_apply (q.tgt.id_mem y))
  have htgt : ∀ y, r_fun y ∈ C.fiber p.tgt := fun y => p.apply_mem (pick y)
  have hgr_eq : (q.src.full.sg).map (q.pair p).run =
      (C.fiber q.tgt).map (C.inl q.tgt p.tgt + (C.inr q.tgt p.tgt).comp r_fun) := by
    apply AddSubgroup.ext
    intro z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨q x, q.apply_mem x, ?_⟩
      change q.tgt.inl p.tgt (q x) + q.tgt.inr p.tgt (p (pick (q x))) = (q.pair p) x
      have hp' := p_eq_of_q (pick_mem (q x)) hx
        (by rw [pick_eq, Arr.id_apply_apply rfl])
      rw [hp', pair_apply hs.symm]
      rfl
    · rintro ⟨y, hy, rfl⟩
      refine ⟨pick y, pick_mem y, ?_⟩
      change (q.pair p) (pick y) = q.tgt.inl p.tgt y + q.tgt.inr p.tgt (p (pick y))
      rw [pair_apply hs.symm, zip, pick_eq, Ob.id_apply hy]
  have hgood : r_fun ∈ C.arrows q.tgt p.tgt :=
    C.graph_rule q.tgt p.tgt r_fun hsrc htgt (hgr_eq ▸ (q.pair p).im.adm)
  let r : C.Arr := ⟨q.tgt, p.tgt, r_fun, hgood⟩
  have hsq : Arr.comp r q = p := by
    refine Arr.ext hs.symm rfl fun x => ?_
    change p (pick (q x)) = p x
    exact p_eq_of_q (pick_mem (q x)) (q.src.id_mem x)
      (by rw [pick_eq, Arr.id_apply_apply rfl, Arr.apply_id (f := q) rfl x]) |>.trans (Arr.apply_id hs x)
  refine ⟨r, ⟨rfl, rfl⟩, hsq, fun hpe hkeq => ?_⟩
  refine ⟨?_, ?_⟩
  · apply bot_unique
    intro y hy
    have hy' := Arr.mem_ker.mp hy
    have hpm : pick y ∈ p.ker := ⟨hs ▸ pick_mem y, hy'.2⟩
    have hqm : pick y ∈ q.ker := hkeq.symm ▸ hpm
    have hz : q.tgt.id y = 0 := by rw [← pick_eq y, (Arr.mem_ker.mp hqm).2]
    exact mem_cut_bot.mpr ((Ob.id_apply hy'.1).symm.trans hz)
  · apply le_antisymm r.im_le_full
    intro w hw
    have : w ∈ (Arr.comp r q).im := by rw [hsq, epi_im_full hpe]; exact hw
    exact Arr.im_comp_le_im r q this

theorem force_proj_tor {p : W.C.Arr} (hp : Arr.On p A B) (e : p.Epi) (k : p.ker = U)
    (t : W.Tor B) (r : ¬ W.Bundle B → W.roof B = Arr.comp p (W.roof A)) :
    p = A.proj U := by
  have u : U ≤ A.full := by rw [← k, ← hp.src]; exact p.ker_le_full
  have k' : (A.proj U).ker = p.ker := (Ob.ker_proj u).trans k.symm
  obtain ⟨q, hq_on, hq_sq, hq_iso⟩ := outOf_exists e (by rw [Ob.src_proj, hp.src]) k'.symm.le
  have hqi : q.Iso := hq_iso (Ob.epi_proj A U) k'.symm
  have t0 : W.Tor p.tgt := hp.tgt.symm ▸ t
  have hqb : W.η.arr q = (W.η.ob p.tgt).id := by
    have h1 := tor_eta_arr_zero (tor_of_epi t0 hq_on hqi.2) hq_on.tgt
    rw [hq_on.src, tor_eta t0] at h1
    rw [h1, tor_eta t0]
    exact Arr.ext rfl rfl fun x => by
      rw [Ob.zero_apply]
      have hz : (0 : W.G.Ob).id x ∈ (⊥ : W.G.Cut) := Ob.full_zero ▸ (0 : W.G.Ob).id_mem x
      exact (mem_cut_bot.mp hz).symm
  have hqeq := compare hq_on hqi hqb
    (fun nb => by
      have nb' : ¬ W.Bundle (A.quot U) := by
        rw [← bundle_iso_iff (show q.On p.tgt (A.quot U) from hq_on) hqi]; exact nb
      rw [show p.tgt = B from hp.tgt] at nb ⊢
      have hsq' : Arr.comp q (W.roof B) = W.roof (A.quot U) := by
        rw [r nb, ← Arr.comp_assoc, hq_sq, roof_quot u nb']
      exact hsq')
  rw [hqeq, Arr.id_comp rfl] at hq_sq
  exact hq_sq

end CohStrict

/-! ### Place, tape, reduction, and strict additivity -/

section PlaceRed
variable {W : Coh} [W.Strict] (v : W.Place)

theorem line_bundle (t : ℝ) : W.Bundle (v.line t) := (v.isLine t).bundle
theorem line_eta (t : ℝ) : W.η.ob (v.line t) = 1 := (v.isLine t).eta
theorem line_r (t : ℝ) : W.r (v.line t) = 1 := by
  change (W.η.ob (v.line t)).rk = 1
  rw [line_eta v t]
  exact rk_one_G

theorem below_line_neg {h : ℝ} (hp : 0 ≤ h) : W.Below (v.line (-h)) 1 := by
  rw [← v.zero]
  exact v.mono (neg_nonpos.mpr hp)

theorem tape_eq_quot (h : ℝ) : v.tape h = (1 : W.C.Ob).quot (v.power h 1) := by
  unfold Coh.Place.tape Coh.band Coh.Place.power Coh.Place.incoming
  rw [id_one, mul_one]

theorem tapeProj_eq_proj (h : ℝ) : v.tapeProj h = (1 : W.C.Ob).proj (v.power h 1) := by
  unfold Coh.Place.tapeProj Coh.bandProj Coh.Place.power Coh.Place.incoming
  rw [id_one, mul_one]

theorem epi_tapeProj (h : ℝ) : (v.tapeProj h).Epi := by
  rw [tapeProj_eq_proj]; exact Ob.epi_proj 1 _

theorem src_tapeProj (h : ℝ) : (v.tapeProj h).src = 1 := by
  rw [tapeProj_eq_proj]; exact Ob.src_proj 1 _

theorem tgt_tapeProj (h : ℝ) : (v.tapeProj h).tgt = v.tape h := rfl

theorem tapeProj_on (h : ℝ) : Arr.On (v.tapeProj h) 1 (v.tape h) :=
  ⟨src_tapeProj v h, tgt_tapeProj v h⟩

theorem power_le_full (h : ℝ) (A : W.C.Ob) : v.power h A ≤ A.full := by
  unfold Coh.Place.power Coh.Place.incoming
  have ht : (W.incl (v.line (-h)) 1 * A.id).tgt = A := by
    rw [tgt_mul, (incl_on _ 1).tgt, Ob.tgt_id, one_mul]
  exact (W.incl (v.line (-h)) 1 * A.id).im_le_full.trans_eq (congrArg Ob.full ht)

theorem ker_tapeProj (h : ℝ) : (v.tapeProj h).ker = v.power h 1 := by
  rw [tapeProj_eq_proj]; exact Ob.ker_proj (power_le_full v h 1)

theorem exact_tapeProj (h : ℝ) : Exact (v.incoming h 1) (v.tapeProj h) :=
  ⟨by rw [Coh.Place.incoming, id_one, mul_one, (incl_on _ 1).tgt, src_tapeProj],
   (ker_tapeProj v h).symm⟩

theorem src_reduce (h : ℝ) (A : W.C.Ob) : (v.reduce h A).src = A := by
  rw [Coh.Place.reduce, src_mul, src_tapeProj, Ob.src_id, one_mul]

theorem tgt_reduce (h : ℝ) (A : W.C.Ob) : (v.reduce h A).tgt = v.red h A := by
  rw [Coh.Place.reduce, tgt_mul, tgt_tapeProj, Ob.tgt_id]; rfl

theorem reduce_on (h : ℝ) (A : W.C.Ob) : Arr.On (v.reduce h A) A (v.red h A) :=
  ⟨src_reduce v h A, tgt_reduce v h A⟩

theorem epi_reduce (h : ℝ) (A : W.C.Ob) : (v.reduce h A).Epi :=
  RightExact.epi A (epi_tapeProj v h)

theorem exact_reduce (h : ℝ) (A : W.C.Ob) : Exact (v.incoming h A) (v.reduce h A) := by
  have hex : Exact (W.incl (v.line (-h)) 1) (v.tapeProj h) := by
    simpa only [Coh.Place.incoming, id_one, mul_one] using exact_tapeProj v h
  exact RightExact.exact A hex (epi_tapeProj v h)

theorem src_redArr (h : ℝ) (f : W.C.Arr) : (v.redArr h f).src = v.red h f.src :=
  src_mul _ _

theorem tgt_redArr (h : ℝ) (f : W.C.Arr) : (v.redArr h f).tgt = v.red h f.tgt :=
  tgt_mul _ _

theorem redArr_on {h : ℝ} {A B : W.C.Ob} {f : W.C.Arr} (hf : Arr.On f A B) :
    Arr.On (v.redArr h f) (v.red h A) (v.red h B) :=
  ⟨by rw [src_redArr, hf.src], by rw [tgt_redArr, hf.tgt]⟩

theorem redArr_id (h : ℝ) (A : W.C.Ob) : v.redArr h A.id = (v.red h A).id :=
  (id_mul (v.tape h) A).symm

theorem redArr_neg (h : ℝ) (f : W.C.Arr) : v.redArr h (-f) = -(v.redArr h f) :=
  mul_neg_arr _ _

theorem redArr_comp (h : ℝ) {g f : W.C.Arr} (mid : f.tgt = g.src) :
    v.redArr h (Arr.comp g f) = Arr.comp (v.redArr h g) (v.redArr h f) :=
  id_mul_comp (v.tape h) mid

theorem redArr_reduce (h : ℝ) {A B : W.C.Ob} {f : W.C.Arr} (hf : Arr.On f A B) :
    Arr.comp (v.redArr h f) (v.reduce h A) = Arr.comp (v.reduce h B) f := by
  unfold Coh.Place.redArr Coh.Place.reduce
  rw [← comp_mul_comp (by rw [tgt_tapeProj, Ob.src_id]) (by rw [Ob.tgt_id, hf.src]),
      Arr.id_comp (tgt_tapeProj v h), Arr.comp_id hf.src,
      mul_eq_comp (v.tapeProj h) f, src_tapeProj, id_one, one_mul, hf.tgt]

theorem map_reduce (h : ℝ) {A : W.C.Ob} {U : W.C.Cut} (hu : U ≤ A.full) :
    (v.reduce h A).map U = (v.tape h).full * U := by
  calc (v.tapeProj h * A.id).map U
      = (v.tapeProj h * A.id).map ((1 : W.C.Ob).full * U) := by rw [full_one, one_mul]
    _ = (v.tapeProj h).map (1 : W.C.Ob).full * A.id.map U :=
        map_mul_cut (by rw [src_tapeProj]) (by rw [Ob.src_id]; exact hu)
    _ = (v.tape h).full * U := by
        rw [Arr.map_full (src_tapeProj v h), epi_im_full (epi_tapeProj v h),
            tgt_tapeProj, Ob.map_id, inf_eq_left.mpr hu]

theorem im_redArr (h : ℝ) {B : W.C.Ob} {f : W.C.Arr} (ht : f.tgt = B) :
    (v.redArr h f).im = (v.reduce h B).map f.im := by
  rw [map_reduce v h (ht ▸ f.im_le_full), Coh.Place.redArr, im_mul, Ob.im_id]

theorem map_redArr_reduce (h : ℝ) {A B : W.C.Ob} {f : W.C.Arr} (hf : Arr.On f A B) (U : W.C.Cut) :
    (v.redArr h f).map ((v.reduce h A).map U) = (v.reduce h B).map (f.map U) := by
  rw [← Arr.map_comp, redArr_reduce v h hf, Arr.map_comp]

theorem incoming_nat {h : ℝ} {A B : W.C.Ob} {f : W.C.Arr} (hf : Arr.On f A B) :
    Arr.comp (v.incoming h B) (v.shiftArr (-h) f) = Arr.comp f (v.incoming h A) := by
  unfold Coh.Place.incoming Coh.Place.shiftArr
  calc Arr.comp (W.incl (v.line (-h)) 1 * B.id) ((v.line (-h)).id * f)
      = Arr.comp (W.incl (v.line (-h)) 1) (v.line (-h)).id * Arr.comp B.id f :=
        (comp_mul_comp (by rw [Ob.tgt_id, (incl_on _ 1).src]) hf.tgt).symm
    _ = W.incl (v.line (-h)) 1 * f := by rw [Arr.comp_id (incl_on _ 1).src, Arr.id_comp hf.tgt]
    _ = Arr.comp (1 : W.C.Ob).id (W.incl (v.line (-h)) 1) * Arr.comp f A.id := by
        rw [Arr.id_comp (incl_on _ 1).tgt, Arr.comp_id hf.src]
    _ = Arr.comp ((1 : W.C.Ob).id * f) (W.incl (v.line (-h)) 1 * A.id) :=
        comp_mul_comp (incl_on _ 1).tgt (by rw [Ob.tgt_id, hf.src])
    _ = Arr.comp f (W.incl (v.line (-h)) 1 * A.id) := by rw [id_one, one_mul]

theorem power_mul (h : ℝ) (A B : W.C.Ob) : v.power h (A * B) = v.power h A * B.full := by
  unfold Coh.Place.power Coh.Place.incoming
  rw [id_mul A B, ← mul_assoc, im_mul, Ob.im_id]

omit [W.Strict] in
theorem flat_mono_mul_id {X : W.C.Ob} {f : W.C.Arr} (hX : X.Flat) (hf : f.Mono) :
    (f * X.id).Mono := by
  have ex : Exact ((0 : W.C.Ob).zero f.src) f := ⟨Ob.tgt_zero _ _, by rw [Ob.im_zero, hf]⟩
  have ex' := hX ex
  have hz : ((0 : W.C.Ob).zero f.src * X.id).im = ⊥ := by
    rw [zero_mul_arr, Ob.im_zero]
  exact ex'.eq.symm.trans hz

theorem mono_incoming {h : ℝ} (hp : 0 ≤ h) {A : W.C.Ob} (ha : W.Bundle A) :
    (v.incoming h A).Mono :=
  flat_mono_mul_id ha.flat (below_mono_incl (below_line_neg v hp))

theorem eta_incoming {h : ℝ} (hp : 0 ≤ h) (A : W.C.Ob) :
    W.η.arr (v.incoming h A) = (W.η.ob A).id := by
  unfold Coh.Place.incoming
  rw [arr_mulT W.η, below_eta_incl (below_line_neg v hp), line_eta v (-h),
      id_one, arr_idT W.η, one_mul]

theorem killed_tape {h : ℝ} (hp : 0 ≤ h) : v.Killed h (v.tape h) := by
  refine ⟨hp, ?_⟩
  have nat := incoming_nat v (h := h) (tapeProj_on v h)
  have he : (v.shiftArr (-h) (v.tapeProj h)).Epi := by
    have hc : v.shiftArr (-h) (v.tapeProj h) = v.tapeProj h * (v.line (-h)).id :=
      commute_of_apart (line_central (v.isLine (-h)) _) (line_central (v.isLine (-h)) _)
    rw [hc]
    exact RightExact.epi (v.line (-h)) (epi_tapeProj v h)
  have h1 : (Arr.comp (v.incoming h (v.tape h)) (v.shiftArr (-h) (v.tapeProj h))).im =
      v.power h (v.tape h) := by
    have htgt : (v.shiftArr (-h) (v.tapeProj h)).tgt = (v.incoming h (v.tape h)).src := by
      rw [Coh.Place.shiftArr, Coh.Place.incoming, tgt_mul, src_mul, Ob.tgt_id, tgt_tapeProj,
        (incl_on _ 1).src, Ob.src_id]
    rw [Arr.im_comp, epi_im_full he, htgt, Arr.map_full rfl]
    rfl
  rw [← h1, nat, Arr.im_comp]
  change (v.tapeProj h).map (v.power h 1) = ⊥
  rw [← ker_tapeProj v h, Arr.map_ker]

theorem killed_red {h : ℝ} (hp : 0 ≤ h) (A : W.C.Ob) : v.Killed h (v.red h A) := by
  have kt := killed_tape v hp
  refine ⟨kt.nonneg, ?_⟩
  rw [Coh.Place.red, power_mul, kt.power, bot_mul_cut]

theorem tor_red {h : ℝ} (hp : 0 ≤ h) (A : W.C.Ob) : W.Tor (v.red h A) := by
  have kr := killed_red v hp A
  refine (tor_iff (v.red h A)).mpr ?_
  have := congrArg W.η.cut kr.power
  rw [cut_botT W.η] at this
  rw [Coh.Place.power, cut_imT, eta_incoming v hp, Ob.im_id] at this
  exact this

theorem d_red {h : ℝ} (hp : 0 ≤ h) {A : W.C.Ob} (ha : W.Bundle A) :
    W.d (v.red h A) = v.weight * h * W.r A := by
  have se : ShortExact (v.incoming h A) (v.reduce h A) :=
    ⟨exact_reduce v h A, mono_incoming v hp ha, epi_reduce v h A⟩
  have e := d_shortExact se
  have hs : (v.incoming h A).src = v.shift (-h) A := by
    rw [Coh.Place.incoming, src_mul, (incl_on _ 1).src, Ob.src_id]; rfl
  have ht : (v.incoming h A).tgt = A := by
    rw [Coh.Place.incoming, tgt_mul, (incl_on _ 1).tgt, Ob.tgt_id, one_mul]
  rw [tgt_reduce, hs, ht] at e
  have ds : W.d (v.shift (-h) A) = W.d A + v.weight * (-h) * W.r A := by
    rw [Coh.Place.shift, W.d_mul (line_bundle v (-h)) A, v.d_line (-h), line_r v (-h), one_mul]
  linarith

theorem tape_zero : v.tape 0 = 0 := by
  have kt := tor_red v le_rfl 1
  have h1 : v.red 0 1 = v.tape 0 := mul_one _
  have hd := d_red v le_rfl W.bundle_one
  rw [h1, mul_zero, zero_mul] at hd
  rw [h1] at kt
  exact (full_eq_bot_iff _).mp (by_contra fun hn => (W.tor_pos kt hn).ne' hd)

theorem red_zero (A : W.C.Ob) : v.red 0 A = 0 := by
  rw [Coh.Place.red, tape_zero v]
  have hf : (0 * A).full = ⊥ := by rw [full_mul, Ob.full_zero, bot_mul_cut]
  exact (full_eq_bot_iff _).mp hf

theorem red_ne_zero {h : ℝ} (hp : 0 < h) {A : W.C.Ob} (ha : W.Bundle A) (hne : A ≠ 0) :
    v.red h A ≠ 0 := by
  intro hz
  have hd : 0 < W.d (v.red h A) := by
    rw [d_red v hp.le ha]
    exact mul_pos (mul_pos v.pos hp) (bundle_r_pos ha hne)
  rw [hz, d_zero] at hd
  exact hd.false

theorem red_not_bundle {h : ℝ} (hp : 0 ≤ h) {A : W.C.Ob} (hne : v.red h A ≠ 0) :
    ¬ W.Bundle (v.red h A) :=
  fun b => hne (bundle_eq_zero b (tor_red v hp A))

theorem roof_tape {h : ℝ} (hp : 0 < h) : W.roof (v.tape h) = v.tapeProj h := by
  have hne : v.tape h ≠ 0 := by
    have := red_ne_zero v hp W.bundle_one (fun h1 => by
      have hr := r_one (W := W); rw [h1, r_zero] at hr; exact zero_ne_one hr)
    rwa [Coh.Place.red, mul_one] at this
  have nb : ¬ W.Bundle (v.tape h) := by
    have := red_not_bundle v hp.le (by rwa [Coh.Place.red, mul_one])
    rwa [Coh.Place.red, mul_one] at this
  rw [tape_eq_quot] at nb ⊢
  rw [roof_quot (power_le_full v h 1) nb, roof_id W.bundle_one, Arr.comp_id (Ob.src_proj 1 _),
      tapeProj_eq_proj]

theorem central_tape {h : ℝ} (hp : 0 ≤ h) (X : W.C.Ob) : (v.tape h).Apart X := by
  rcases hp.eq_or_lt with rfl | pos
  · rw [tape_zero v]; exact zero_apart X
  · apply apart_of_roof_apart
    · rw [tor_eta (by have := tor_red v pos.le 1; rwa [Coh.Place.red, mul_one] at this)]
      exact zero_apart _
    · rw [roof_tape v pos, src_tapeProj]
      exact one_apart _

theorem reduce_eq_proj {h : ℝ} (hp : 0 ≤ h) (A : W.C.Ob) :
    v.reduce h A = A.proj (v.power h A) := by
  refine force_proj_tor (reduce_on v h A) (epi_reduce v h A) (exact_reduce v h A).eq.symm
    (tor_red v hp A) fun nb => ?_
  have pos : 0 < h := hp.lt_of_ne' (by rintro rfl; exact nb (red_zero v A ▸ bundle_zero))
  have hmul : W.roof (v.red h A) = W.roof (v.tape h) * W.roof A := roof_mul nb
  rw [hmul, roof_tape v pos, Coh.Place.reduce,
      mul_eq_comp (v.tapeProj h) (W.roof A), roof_tgt, src_tapeProj, id_one, one_mul]

theorem red_eq_quot {h : ℝ} (hp : 0 ≤ h) (A : W.C.Ob) :
    v.red h A = A.quot (v.power h A) := by
  rw [← tgt_reduce v h A, reduce_eq_proj v hp A]
  rfl

theorem killed_red_eq {h : ℝ} {A : W.C.Ob} (k : v.Killed h A) : v.red h A = A := by
  rw [red_eq_quot v k.nonneg A, k.power]
  exact congrArg Arr.tgt (StrictZero.proj_bot A)

theorem killed_reduce_eq {h : ℝ} {A : W.C.Ob} (k : v.Killed h A) : v.reduce h A = A.id := by
  rw [reduce_eq_proj v k.nonneg A, k.power, StrictZero.proj_bot]

theorem killed_redArr_eq {h : ℝ} {A B : W.C.Ob} {f : W.C.Arr}
    (a : v.Killed h A) (b : v.Killed h B) (hf : Arr.On f A B) :
    v.redArr h f = f := by
  apply epi_cancel_right (epi_reduce v h A) (by rw [src_redArr, hf.src, tgt_reduce])
    (by rw [hf.src, tgt_reduce, killed_red_eq v a])
  rw [redArr_reduce v h hf, killed_reduce_eq v a, killed_reduce_eq v b,
      Arr.comp_id hf.src, Arr.id_comp hf.tgt]

theorem power_anti {h k : ℝ} (hp : 0 ≤ k) (le : k ≤ h) (A : W.C.Ob) :
    v.power h A ≤ v.power k A := by
  have h1 : W.Below (v.line (-h)) (v.line (-k)) := v.mono (neg_le_neg le)
  have h2 : W.Below (v.line (-k)) 1 := below_line_neg v hp
  have hcomp : Arr.comp (W.incl (v.line (-k)) 1) (W.incl (v.line (-h)) (v.line (-k))) =
      W.incl (v.line (-h)) 1 := by
    refine bundle_ext W.bundle_one ((incl_on _ 1).comp (incl_on _ _)) (incl_on _ 1) ?_
    rw [arr_compT W.η ((incl_on _ _).tgt.trans (incl_on _ 1).src.symm),
        below_eta_incl h1, below_eta_incl h2, below_eta_incl (below_line_neg v (hp.trans le)),
        line_eta v (-h), line_eta v (-k)]
    exact Arr.id_comp (f := (1 : W.G.Ob).id) (Ob.tgt_id 1)
  have hinc : v.incoming h A = Arr.comp (v.incoming k A) (W.incl (v.line (-h)) (v.line (-k)) * A.id) := by
    unfold Coh.Place.incoming
    rw [← comp_mul_comp ((incl_on _ _).tgt.trans (incl_on _ 1).src.symm) (Ob.src_id A),
        Arr.id_comp (Ob.tgt_id A), hcomp]
  unfold Coh.Place.power
  rw [hinc]
  exact Arr.im_comp_le_im _ _

theorem killed_of_le {h k : ℝ} {A : W.C.Ob} (a : v.Killed k A) (le : k ≤ h) : v.Killed h A :=
  ⟨a.nonneg.trans le, le_bot_iff.mp ((power_anti v a.nonneg le A).trans_eq a.power)⟩

theorem red_comm {h k : ℝ} (hp : 0 ≤ h) (A : W.C.Ob) :
    v.red k (v.red h A) = v.red h (v.red k A) := by
  have eq : v.tape k * v.tape h = v.tape h * v.tape k := by
    have := congrArg Arr.tgt (show (v.tape h).swap (v.tape k) = (v.tape h * v.tape k).id from
      central_tape v hp (v.tape k))
    rw [(swap_on _ _).tgt, Ob.tgt_id] at this
    exact this
  calc v.red k (v.red h A)
      = (v.tape k * v.tape h) * A := (mul_assoc _ _ _).symm
    _ = (v.tape h * v.tape k) * A := by rw [eq]
    _ = v.red h (v.red k A) := mul_assoc _ _ _

theorem redArr_comm {h k : ℝ} (hp : 0 ≤ h) (f : W.C.Arr) :
    v.redArr k (v.redArr h f) = v.redArr h (v.redArr k f) := by
  have eq_id : (v.tape k).id * (v.tape h).id = (v.tape h).id * (v.tape k).id :=
    commute_of_apart
      (by rw [Ob.src_id, Ob.src_id]; exact swap_apart_symm (central_tape v hp (v.tape k)))
      (by rw [Ob.tgt_id, Ob.tgt_id]; exact swap_apart_symm (central_tape v hp (v.tape k)))
  calc v.redArr k (v.redArr h f)
      = ((v.tape k).id * (v.tape h).id) * f := (mul_assoc _ _ _).symm
    _ = ((v.tape h).id * (v.tape k).id) * f := by rw [eq_id]
    _ = v.redArr h (v.redArr k f) := mul_assoc _ _ _

theorem red_red_of_le {h k : ℝ} (pk : 0 ≤ k) (le : k ≤ h) (A : W.C.Ob) :
    v.red k (v.red h A) = v.red k A := by
  have kh : v.Killed h (v.red k A) := killed_of_le v (killed_red v pk A) le
  have eq : v.tape k * v.tape h = v.tape h * v.tape k := by
    have := congrArg Arr.tgt (show (v.tape h).swap (v.tape k) = (v.tape h * v.tape k).id from
      central_tape v (pk.trans le) (v.tape k))
    rw [(swap_on _ _).tgt, Ob.tgt_id] at this
    exact this
  calc v.red k (v.red h A)
      = v.tape k * (v.tape h * A) := rfl
    _ = (v.tape k * v.tape h) * A := (mul_assoc _ _ _).symm
    _ = (v.tape h * v.tape k) * A := by rw [eq]
    _ = v.red h (v.red k A) := mul_assoc _ _ _
    _ = v.red k A := killed_red_eq v kh

theorem redArr_redArr_of_le {h k : ℝ} (pk : 0 ≤ k) (le : k ≤ h) (f : W.C.Arr) :
    v.redArr k (v.redArr h f) = v.redArr k f := by
  have ph : 0 ≤ h := pk.trans le
  have eq_id : (v.tape k).id * (v.tape h).id = (v.tape h).id * (v.tape k).id :=
    commute_of_apart
      (by rw [Ob.src_id, Ob.src_id]; exact swap_apart_symm (central_tape v ph (v.tape k)))
      (by rw [Ob.tgt_id, Ob.tgt_id]; exact swap_apart_symm (central_tape v ph (v.tape k)))
  have ks : v.Killed h (v.redArr k f).src := by
    rw [src_redArr]; exact killed_of_le v (killed_red v pk _) le
  have kt : v.Killed h (v.redArr k f).tgt := by
    rw [tgt_redArr]; exact killed_of_le v (killed_red v pk _) le
  calc v.redArr k (v.redArr h f)
      = (v.tape k).id * ((v.tape h).id * f) := rfl
    _ = ((v.tape k).id * (v.tape h).id) * f := (mul_assoc _ _ _).symm
    _ = ((v.tape h).id * (v.tape k).id) * f := by rw [eq_id]
    _ = v.redArr h (v.redArr k f) := mul_assoc _ _ _
    _ = v.redArr k f := killed_redArr_eq v ks kt ⟨rfl, rfl⟩

theorem red_zero_ob (h : ℝ) : v.red h 0 = 0 := by
  apply (full_eq_bot_iff _).mp
  unfold Coh.Place.red
  rw [full_mul, Ob.full_zero, mul_bot_cut]

theorem roof_red_bundle {h : ℝ} (hp : 0 < h) {A : W.C.Ob} (ha : W.Bundle A) :
    W.roof (v.red h A) = v.reduce h A := by
  by_cases z : A = 0
  · subst A
    rw [red_zero_ob v h, roof_id bundle_zero]
    exact (killed_reduce_eq v ⟨hp.le, le_bot_iff.mp (Ob.full_zero ▸ power_le_full v h 0)⟩).symm
  · have nb := red_not_bundle v hp.le (red_ne_zero v hp ha z)
    rw [red_eq_quot v hp.le A] at nb ⊢
    rw [roof_quot (power_le_full v h A) nb, roof_id ha, Arr.comp_id (Ob.src_proj A _),
        reduce_eq_proj v hp.le A]

def HasRoofRed (v : W.Place) (A : W.C.Ob) : Prop :=
  ∀ {k : ℝ}, 0 < k → W.roof (v.red k A) = Arr.comp (v.reduce k A) (W.roof A)

theorem hasRoofRed_bundle {A : W.C.Ob} (ha : W.Bundle A) : HasRoofRed v A := by
  intro k hk
  rw [roof_red_bundle v hk ha, roof_id ha, Arr.comp_id (src_reduce v k A)]

theorem hasRoofRed_red {h : ℝ} (ph : 0 ≤ h) {A : W.C.Ob} (ha : W.Bundle A) :
    HasRoofRed v (v.red h A) := by
  intro k hk
  by_cases z : A = 0
  · subst A
    rw [red_zero_ob v h, red_zero_ob v k, roof_id bundle_zero, Arr.comp_id (src_reduce v k 0)]
    exact (killed_reduce_eq v ⟨hk.le, le_bot_iff.mp (Ob.full_zero ▸ power_le_full v k 0)⟩).symm
  · rcases ph.eq_or_lt with rfl | pos
    · rw [red_zero v A, red_zero_ob v k, roof_id bundle_zero, Arr.comp_id (src_reduce v k 0)]
      exact (killed_reduce_eq v ⟨hk.le, le_bot_iff.mp (Ob.full_zero ▸ power_le_full v k 0)⟩).symm
    · have hne : v.red k (v.red h A) ≠ 0 := by
        rcases le_total k h with le | le
        · rw [red_red_of_le v hk.le le A]
          exact red_ne_zero v hk ha z
        · rw [killed_red_eq v (killed_of_le v (killed_red v pos.le A) le)]
          exact red_ne_zero v pos ha z
      have nb := red_not_bundle v hk.le hne
      rw [red_eq_quot v hk.le (v.red h A)] at nb ⊢
      rw [roof_quot (power_le_full v k (v.red h A)) nb, reduce_eq_proj v hk.le (v.red h A)]

theorem tape_mulPlus_of {h : ℝ} (hp : 0 ≤ h) {A B : W.C.Ob}
    (ha : HasRoofRed v A) (hb : HasRoofRed v B) :
    mulPlus (v.tape h) A B = (v.red h (A.plus B)).id := by
  refine compare (mulPlus_on (v.tape h) A B) (iso_mulPlus (v.tape h) A B) ?_ fun nb => ?_
  · have t1 := tor_red v hp A
    have t2 := tor_red v hp B
    have t3 : W.Tor ((v.red h A).plus (v.red h B)) := tor_plus t1 t2
    have h1 := tor_eta_arr_zero t3 (tgt_mulPlus (v.tape h) A B)
    have h0 : W.η.ob (v.tape h * A.plus B) = 0 := tor_eta (tor_red v hp (A.plus B))
    have h0r : W.η.ob (v.red h (A.plus B)) = 0 := h0
    rw [h1, src_mulPlus, h0, h0r]
    exact Arr.ext rfl rfl fun x => by
      rw [Ob.zero_apply]
      have hz : (0 : W.G.Ob).id x ∈ (⊥ : W.G.Cut) := Ob.full_zero ▸ (0 : W.G.Ob).id_mem x
      exact (mem_cut_bot.mp hz).symm
  · rcases hp.eq_or_lt with rfl | pos
    · exact absurd (red_zero v (A.plus B) ▸ bundle_zero) nb
    · rw [red_eq_quot v hp (A.plus B)] at nb ⊢
      rw [roof_quot (power_le_full v h (A.plus B)) nb, ← reduce_eq_proj v hp (A.plus B)]
      have hrb_plus : W.roof ((v.red h A).plus (v.red h B)) =
          HasPlus.plus (Arr.comp (v.reduce h A) (W.roof A)) (Arr.comp (v.reduce h B) (W.roof B)) := by
        rw [roof_plus, ha pos, hb pos]
      rw [roof_plus]
      change (mulPlus (v.tape h) A B).comp
          ((v.reduce h (A.plus B)).comp (HasPlus.plus (W.roof A) (W.roof B))) =
        W.roof ((v.red h A).plus (v.red h B))
      rw [hrb_plus]
      have nat := mulPlus_nat_on (tapeProj_on v h) (roof_on A) (roof_on B)
      have h1m : mulPlus 1 (W.roof A).src (W.roof B).src = ((W.roof A).src.plus (W.roof B).src).id := by
        unfold mulPlus
        rw [id_one, one_mul, one_mul, pair_fst_snd_id]
      rw [h1m, Arr.comp_id (by rw [src_arr_plus, src_mul, src_mul, src_tapeProj, one_mul, one_mul])] at nat
      have heq1 : v.tapeProj h * HasPlus.plus (W.roof A) (W.roof B) =
          Arr.comp (v.reduce h (A.plus B)) (HasPlus.plus (W.roof A) (W.roof B)) := by
        rw [mul_eq_comp (v.tapeProj h) (HasPlus.plus (W.roof A) (W.roof B)),
            src_tapeProj, id_one, one_mul, tgt_arr_plus, roof_tgt, roof_tgt]; rfl
      rw [heq1] at nat
      have heq2 : v.tapeProj h * W.roof A = Arr.comp (v.reduce h A) (W.roof A) := by
        rw [mul_eq_comp (v.tapeProj h) (W.roof A), src_tapeProj, id_one, one_mul, roof_tgt]; rfl
      have heq3 : v.tapeProj h * W.roof B = Arr.comp (v.reduce h B) (W.roof B) := by
        rw [mul_eq_comp (v.tapeProj h) (W.roof B), src_tapeProj, id_one, one_mul, roof_tgt]; rfl
      rw [heq2, heq3] at nat
      exact nat

theorem tape_mulPlus {h : ℝ} (hp : 0 ≤ h) {A B : W.C.Ob} (ha : W.Bundle A) (hb : W.Bundle B) :
    mulPlus (v.tape h) A B = (v.red h (A.plus B)).id :=
  tape_mulPlus_of v hp (hasRoofRed_bundle v ha) (hasRoofRed_bundle v hb)

theorem red_plus {h : ℝ} (hp : 0 ≤ h) {A B : W.C.Ob} (ha : W.Bundle A) (hb : W.Bundle B) :
    v.red h (A.plus B) = (v.red h A).plus (v.red h B) := by
  have := congrArg Arr.tgt (tape_mulPlus v hp ha hb).symm
  rwa [Ob.tgt_id, tgt_mulPlus] at this

theorem redArr_fst {h : ℝ} (hp : 0 ≤ h) {A B : W.C.Ob} (ha : W.Bundle A) (hb : W.Bundle B) :
    v.redArr h (A.fst B) = (v.red h A).fst (v.red h B) := by
  have e := (fst_mulPlus (v.tape h) A B).symm
  rw [tape_mulPlus v hp ha hb, Arr.comp_id (by rw [src_fst]; exact (red_plus v hp ha hb).symm)] at e
  exact e

theorem redArr_snd {h : ℝ} (hp : 0 ≤ h) {A B : W.C.Ob} (ha : W.Bundle A) (hb : W.Bundle B) :
    v.redArr h (A.snd B) = (v.red h A).snd (v.red h B) := by
  have e := (snd_mulPlus (v.tape h) A B).symm
  rw [tape_mulPlus v hp ha hb, Arr.comp_id (by rw [src_snd]; exact (red_plus v hp ha hb).symm)] at e
  exact e

theorem redArr_pair_of {h : ℝ} (hp : 0 ≤ h) {f g : W.C.Arr}
    (ha : HasRoofRed v f.tgt) (hb : HasRoofRed v g.tgt) (hs : f.src = g.src) :
    v.redArr h (f.pair g) = (v.redArr h f).pair (v.redArr h g) := by
  have e := mulPlus_pair (Z := v.tape h) hs
  rw [tape_mulPlus_of v hp ha hb, Arr.id_comp (by rw [tgt_mul, Ob.tgt_id, tgt_pair]; rfl)] at e
  exact e

theorem redArr_pair {h : ℝ} (hp : 0 ≤ h) {f g : W.C.Arr}
    (ha : W.Bundle f.tgt) (hb : W.Bundle g.tgt) (hs : f.src = g.src) :
    v.redArr h (f.pair g) = (v.redArr h f).pair (v.redArr h g) :=
  redArr_pair_of v hp (hasRoofRed_bundle v ha) (hasRoofRed_bundle v hb) hs

theorem map_reduce_graph_of {h : ℝ} (hp : 0 ≤ h) {f : W.C.Arr}
    (ha : HasRoofRed v f.src) (hb : HasRoofRed v f.tgt) :
    (v.reduce h (f.src.plus f.tgt)).map f.graph = (v.redArr h f).graph := by
  rw [Arr.graph, ← im_redArr v h (B := f.src.plus f.tgt) (by rw [tgt_pair, Ob.tgt_id]),
      redArr_pair_of v hp (by rwa [Ob.tgt_id]) hb (Ob.src_id f.src), redArr_id, Arr.graph, src_redArr]

theorem map_reduce_graph {h : ℝ} (hp : 0 ≤ h) {f : W.C.Arr}
    (ha : W.Bundle f.src) (hb : W.Bundle f.tgt) :
    (v.reduce h (f.src.plus f.tgt)).map f.graph = (v.redArr h f).graph :=
  map_reduce_graph_of v hp (hasRoofRed_bundle v ha) (hasRoofRed_bundle v hb)

end PlaceRed

end Conjectures.Bsd.ClosureC08PersistenceAux
