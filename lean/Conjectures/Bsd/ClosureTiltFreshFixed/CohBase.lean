import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltFreshFixed.CatBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CatTensor

/-!
Coherent category helpers (rank, degree, torsion, bundles, saturation,
rational cuts, supermodularity, tensor saturation, `SameRat`, and CRT
`sum_gap_map_le`) for `Conjectures.Bsd.ClosureTiltFreshFixed`.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.CohH

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.TiltFresh.Cat
open scoped Classical

section ChargeBasic

variable {C : Sheet} {q : C.Charge} {A B : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem charge_map_add (q : C.Charge) (f : C.Arr) {U : C.Cut} (hU : U ≤ f.src.full) :
    q (f.map U) + q (U ⊓ f.ker) = q U :=
  q.map f hU

theorem charge_map_mono (q : C.Charge) (hm : f.Mono) {U : C.Cut} (hU : U ≤ f.src.full) :
    q (f.map U) = q U := by
  have h := charge_map_add q f hU
  rw [hm, inf_bot_eq, q.zero, add_zero] at h
  exact h

theorem charge_im_mono (q : C.Charge) (hm : f.Mono) : q f.im = q f.src.full :=
  charge_map_mono q hm le_rfl

theorem charge_obj_iso (q : C.Charge) (hi : f.Iso) : q f.src.full = q f.tgt.full := by
  have h := charge_im_mono q hi.1
  rw [hi.2] at h; exact h.symm

theorem charge_obj_sub [C.Ab] (q : C.Charge) {U : C.Cut} (hU : U ≤ A.full) :
    q (A.sub U).full = q U := by
  have h := charge_im_mono q (incl_mono A U)
  rw [incl_im hU] at h; exact h.symm

theorem charge_obj_quot [C.Ab] (q : C.Charge) {U : C.Cut} (hU : U ≤ A.full) :
    q (A.quot U).full = q A.full - q U := by
  have h := charge_map_add q (A.proj U) (show A.full ≤ (A.proj U).src.full by rw [proj_src])
  rw [map_full (proj_src A U), proj_epi A U, proj_ker hU, inf_eq_right.mpr hU] at h
  change q (A.quot U).full + q U = q A.full at h; linarith

theorem charge_map_proj [C.Ab] (q : C.Charge) {U V : C.Cut} (hU : U ≤ A.full) (hV : V ≤ A.full) :
    q ((A.proj U).map V) = q.gap V U := by
  have h := charge_map_add q (A.proj U) (show V ≤ (A.proj U).src.full by rw [proj_src]; exact hV)
  rw [proj_ker hU] at h
  change q ((A.proj U).map V) = q V - q (V ⊓ U)
  linarith

theorem charge_gap_map (q : C.Charge) (f : C.Arr) {U V : C.Cut} (hU : U ≤ f.src.full) :
    q.gap (f.map U) (f.map V) = q U - q (U ⊓ f.comap (f.map V)) := by
  have h1 := charge_map_add q f hU
  have h2 := charge_map_add q f (show U ⊓ f.comap (f.map V) ≤ f.src.full from
    inf_le_left.trans hU)
  have hinf : f.map (U ⊓ f.comap (f.map V)) = f.map U ⊓ f.map V := by
    apply Cat.cut_ext; intro x; constructor
    · rintro ⟨y, ⟨hyU, _, hfy⟩, rfl⟩; exact ⟨⟨y, hyU, rfl⟩, hfy⟩
    · rintro ⟨⟨y, hyU, rfl⟩, hxV⟩; exact ⟨y, ⟨hyU, hU hyU, hxV⟩, rfl⟩
  have hk : (U ⊓ f.comap (f.map V)) ⊓ f.ker = U ⊓ f.ker := by
    rw [inf_assoc, inf_eq_right.mpr (ker_le_comap f (f.map V))]
  rw [hinf, hk] at h2
  change q (f.map U) - q (f.map U ⊓ f.map V) = _
  linarith

theorem charge_gap_eq_sup (q : C.Charge) (U V : C.Cut) :
    q.gap U V = q (U ⊔ V) - q V := by
  have hv := q.val U V
  change q U - q (U ⊓ V) = _
  linarith

theorem charge_shortExact [C.Ab] (q : C.Charge) (h : ShortExact f g) :
    q f.tgt.full = q f.src.full + q g.tgt.full := by
  have h1 := charge_map_add q g (show g.src.full ≤ g.src.full from le_rfl)
  rw [map_full rfl, h.epi, inf_eq_right.mpr (ker_le_full g), ← h.eq,
    charge_im_mono q h.mono] at h1
  rw [h.mid]; linarith

theorem charge_obj_plus [C.Ab] (q : C.Charge) (A B : C.Ob) :
    q (HasPlus.plus A B).full = q A.full + q B.full := by
  have hex : ShortExact (A.inl B) (A.snd B) := by
    refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
    · apply Cat.cut_ext; intro z; constructor
      · rintro ⟨x, _, rfl⟩
        refine ⟨C.tgt_rule (C.inl_rule A B) x, ?_⟩
        change C.snd A B (C.inl A B x) = 0
        have := C.snd_pair A B x 0
        rw [map_zero, add_zero, C.pr_self B (C.fiber B).zero_mem] at this
        exact this
      · rintro ⟨hz, hsnd⟩
        refine ⟨C.fst A B z, C.tgt_rule (C.fst_rule A B) z, ?_⟩
        have := C.pair_fst_snd A B z
        change C.snd A B z = 0 at hsnd
        rw [hsnd, map_zero, add_zero, pr_eq_self (C.plus A B) hz] at this
        exact this
    · apply le_bot_iff.mp; intro x hx
      have h1 := C.fst_pair A B x 0
      rw [map_zero, add_zero] at h1
      have hfx : C.inl A B x = 0 := hx.2
      rw [hfx, map_zero] at h1
      rw [pr_eq_self A hx.1] at h1
      exact h1.symm
    · apply le_antisymm (im_le_full _); intro y hy
      refine ⟨C.inr A B y, C.tgt_rule (C.inr_rule A B) y, ?_⟩
      have := C.snd_pair A B 0 y
      rw [map_zero, zero_add, pr_eq_self B hy] at this
      exact this
  exact charge_shortExact q hex

end ChargeBasic

section GenericLen

variable {G : Sheet} [G.Ab] [G.Length] [G.Ranked] {X Y : G.Ob} {U V : G.Cut} {f : G.Arr}

theorem g_rk_nonneg (X : G.Ob) : 0 ≤ X.rk := Cut.len_nonneg X.full

theorem g_len_map_mono (hm : f.Mono) {U : G.Cut} (hU : U ≤ f.src.full) :
    len (f.map U) = len U :=
  charge_map_mono (Length.charge G) hm hU

theorem g_len_map_le (f : G.Arr) {U : G.Cut} (hU : U ≤ f.src.full) :
    len (f.map U) ≤ len U := by
  have h := charge_map_add (Length.charge G) f hU
  have hnn : 0 ≤ len (U ⊓ f.ker) := Cut.len_nonneg _
  change len (f.map U) + len (U ⊓ f.ker) = len U at h
  linarith

theorem g_len_sub {U : G.Cut} (hU : U ≤ X.full) : (X.sub U).rk = len U :=
  charge_obj_sub (Length.charge G) hU

theorem g_len_quot {U : G.Cut} (hU : U ≤ X.full) : (X.quot U).rk = X.rk - len U :=
  charge_obj_quot (Length.charge G) hU

end GenericLen

section CohBasic

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut} {f g : W.C.Arr}

theorem rk_eta (A : W.C.Ob) : (W.η.ob A).rk = W.r A := rfl

theorem r_nonneg (A : W.C.Ob) : 0 ≤ W.r A := g_rk_nonneg (W.η.ob A)

theorem r_zero : W.r 0 = 0 := by
  have : (W.η.ob 0).full = ⊥ := by
    rw [← map_cut_full W.η 0, full_zero, map_cut_bot W.η]
  change len (W.η.ob 0).full = 0; rw [this, Cut.len_bot]

theorem r_one [W.Strict] : W.r 1 = 1 := by
  have h1 : W.η.ob 1 = 1 := map_ob_one W.η
  change len (W.η.ob 1).full = 1
  rw [h1, Rectangle.full_one, ProductLength.len_one]

theorem r_mul [W.Strict] (A B : W.C.Ob) : W.r (A * B) = W.r A * W.r B := by
  change len (W.η.ob (A * B)).full = len (W.η.ob A).full * len (W.η.ob B).full
  rw [map_ob_mul W.η, Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl]

theorem r_sub (hU : U ≤ A.full) : W.r (A.sub U) = len (W.η.cut U) := by
  have hm := map_arr_mono W.η (incl_mono A U)
  have he : W.η.cut U = (W.η.arr (A.incl U)).im := by
    rw [← map_cut_im W.η, incl_im hU]
  rw [he, Arr.im, g_len_map_mono hm le_rfl, W.η.src_arr]; rfl

theorem r_quot (hU : U ≤ A.full) : W.r (A.quot U) = W.r A - len (W.η.cut U) := by
  have hs := charge_shortExact (Length.charge W.G) (map_shortExact W.η (shortExact_sub_quot hU))
  rw [W.η.tgt_arr, W.η.src_arr, W.η.tgt_arr, incl_tgt, show (A.incl U).src = A.sub U from rfl,
    show (A.proj U).tgt = A.quot U from rfl] at hs
  change W.r A = W.r (A.sub U) + W.r (A.quot U) at hs
  rw [r_sub W hU] at hs; linarith

theorem tor_sub (hU : U ≤ A.full) : W.Tor (A.sub U) ↔ W.η.cut U = ⊥ := by
  change W.r (A.sub U) = 0 ↔ _
  rw [r_sub W hU, ← Cut.len_bot (C := W.G)]
  exact ⟨fun h => (eq_of_len_eq bot_le h.symm).symm, congrArg len⟩

theorem d_zero : W.d 0 = 0 := by
  change W.charge (0 : W.C.Ob).full = 0; rw [full_zero, W.charge.zero]

theorem d_iso (hi : f.Iso) : W.d f.src = W.d f.tgt := charge_obj_iso W.charge hi

theorem d_im (hs : f.src = A) (hm : f.Mono) : W.charge f.im = W.d A := by
  subst hs; exact charge_im_mono W.charge hm

theorem d_sub (hU : U ≤ A.full) : W.d (A.sub U) = W.charge U := charge_obj_sub W.charge hU

theorem d_quot (hU : U ≤ A.full) : W.d (A.quot U) = W.d A - W.charge U :=
  charge_obj_quot W.charge hU

theorem d_shortExact (h : ShortExact f g) : W.d f.tgt = W.d f.src + W.d g.tgt :=
  charge_shortExact W.charge h

theorem d_plus (A B : W.C.Ob) : W.d (HasPlus.plus A B) = W.d A + W.d B :=
  charge_obj_plus W.charge A B

theorem charge_pos (hU : U ≤ A.full) (he : W.η.cut U = ⊥) (hne : U ≠ ⊥) : 0 < W.charge U := by
  rw [← d_sub W hU]
  apply W.tor_pos ((tor_sub W hU).mpr he)
  intro hbot; apply hne
  have := map_incl_full hU
  rw [hbot, map_bot] at this; exact this.symm

theorem charge_lt (hlt : U < V) (hV : V ≤ A.full) (he : W.η.cut U = W.η.cut V) :
    W.charge U < W.charge V := by
  have hU := hlt.le.trans hV
  have hne : (A.proj U).map V ≠ ⊥ := by
    intro hbot
    have hle := (map_eq_bot_iff (show V ≤ (A.proj U).src.full by rw [proj_src]; exact hV)).mp hbot
    rw [proj_ker hU] at hle; exact hlt.not_ge hle
  have heq : W.η.cut ((A.proj U).map V) = ⊥ := by
    rw [map_cut_map W.η (A.proj U) (show V ≤ (A.proj U).src.full by rw [proj_src]; exact hV), ← he,
      ← map_cut_map W.η (A.proj U) (show U ≤ (A.proj U).src.full by rw [proj_src]; exact hU),
      (map_eq_bot_iff (show U ≤ (A.proj U).src.full by rw [proj_src]; exact hU)).mpr
        (by rw [proj_ker hU]), map_cut_bot W.η]
  have hp := charge_pos W (map_le_full (A.proj U) V) heq hne
  rw [charge_map_proj W.charge hU hV] at hp
  change 0 < W.charge V - W.charge (V ⊓ U) at hp
  rw [inf_eq_right.mpr hlt.le, sub_pos] at hp
  exact hp

theorem charge_le (hle : U ≤ V) (hV : V ≤ A.full) (he : W.η.cut U = W.η.cut V) :
    W.charge U ≤ W.charge V := by
  rcases hle.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (charge_lt W lt hV he).le

theorem eq_of_charge_le (hle : U ≤ V) (hV : V ≤ A.full) (he : W.η.cut U = W.η.cut V)
    (hge : W.charge V ≤ W.charge U) : U = V :=
  hle.eq_or_lt.resolve_right fun lt => hge.not_gt (charge_lt W lt hV he)

theorem tor_cut (h : W.Tor A) (hU : U ≤ A.full) : W.η.cut U = ⊥ :=
  (tor_sub W hU).mp (by
    have hm := map_arr_mono W.η (incl_mono A U)
    have hr := g_len_map_mono hm le_rfl
    have hle : len (W.η.arr (A.incl U)).im ≤ len (W.η.ob A).full :=
      len_mono (by simpa [W.η.tgt_arr, incl_tgt] using im_le_full (W.η.arr (A.incl U)))
    exact le_antisymm (by
      change len (W.η.ob (A.sub U)).full ≤ 0
      rw [show (W.η.ob (A.sub U)).full = (W.η.arr (A.incl U)).src.full by
        rw [W.η.src_arr]; rfl, ← hr]
      exact hle.trans_eq h) (r_nonneg W _))

theorem tor_charge_mono (h : W.Tor A) {U V : W.C.Cut} (hUV : U ≤ V) (hV : V ≤ A.full) :
    W.charge U ≤ W.charge V :=
  charge_le W hUV hV ((tor_cut W h (hUV.trans hV)).trans (tor_cut W h hV).symm)

theorem tor_charge_lt (h : W.Tor A) {U V : W.C.Cut} (hUV : U < V) (hV : V ≤ A.full) :
    W.charge U < W.charge V :=
  charge_lt W hUV hV ((tor_cut W h (hUV.le.trans hV)).trans (tor_cut W h hV).symm)

theorem tor_charge_nonneg (h : W.Tor A) (hU : U ≤ A.full) : 0 ≤ W.charge U := by
  rw [← W.charge.zero]; exact tor_charge_mono W h bot_le hU

theorem tor_charge_eq_of_le (h : W.Tor A) {U V : W.C.Cut} (hUV : U ≤ V) (hV : V ≤ A.full)
    (he : W.charge V ≤ W.charge U) : U = V :=
  eq_of_charge_le W hUV hV ((tor_cut W h (hUV.trans hV)).trans (tor_cut W h hV).symm) he

theorem bundle_cut_eq_bot (h : W.Bundle A) (hU : U ≤ A.full) (he : W.η.cut U = ⊥) : U = ⊥ :=
  (W.bundle_iff A).mp h hU he

theorem bundle_map_eq_bot (h : W.Bundle B) (ht : f.tgt = B) (hU : U ≤ f.src.full)
    (he : W.η.cut U = ⊥) : f.map U = ⊥ :=
  bundle_cut_eq_bot W h (ht ▸ map_le_full f U) (by rw [map_cut_map W.η f hU, he, map_bot])

theorem bundle_le_ker (h : W.Bundle B) (ht : f.tgt = B) (hU : U ≤ f.src.full)
    (he : W.η.cut U ≤ (W.η.arr f).ker) : U ≤ f.ker := by
  rw [← (Cat.map_eq_bot_iff hU)]
  apply bundle_cut_eq_bot W h (ht ▸ map_le_full f U)
  rwa [map_cut_map W.η f hU, Cat.map_eq_bot_iff (by rw [W.η.src_arr]; exact map_cut_le_full W.η hU)]

theorem bundle_of_mono (h : W.Bundle B) (hf : Arr.On f A B) (hm : f.Mono) : W.Bundle A := by
  rw [← hf.src, W.bundle_iff]; intro U hU he
  exact (mono_map_inj hm hU bot_le (by rw [bundle_map_eq_bot W h hf.tgt hU he, map_bot]))

theorem bundle_sub (h : W.Bundle A) (U : W.C.Cut) : W.Bundle (A.sub U) :=
  bundle_of_mono W h (incl_on A U) (incl_mono A U)

theorem bundle_of_iso (h : W.Bundle A) (hf : Arr.On f A B) (hi : f.Iso) : W.Bundle B :=
  bundle_of_mono W h (hf.src ▸ hf.tgt ▸ inv_on hi) (inv_iso hi).1

theorem bundle_mono (h : W.Bundle A) (hs : f.src = A) (hm : (W.η.arr f).Mono) : f.Mono :=
  bundle_cut_eq_bot W h (hs ▸ ker_le_full f) (by rw [map_cut_ker W.η, hm])

theorem bundle_shortExact (h : ShortExact f g) (hl : W.Bundle f.src) (hr : W.Bundle g.tgt) :
    W.Bundle f.tgt := by
  rw [W.bundle_iff]; intro U hU he
  have hU' : U ≤ g.src.full := h.mid ▸ hU
  have hle : U ≤ g.ker :=
    (map_eq_bot_iff hU').mp (bundle_map_eq_bot W hr rfl hU' he)
  rw [← h.eq] at hle
  have hcom : f.comap U = ⊥ :=
    bundle_cut_eq_bot W hl (comap_le_full f U)
      (by rw [map_cut_comap W.η f hU, he]; exact (map_arr_mono W.η h.mono))
  rw [← map_comap_of_le hle, hcom, map_bot]

theorem bundle_of_sub_quot (h1 : W.Bundle (A.sub U)) (h2 : W.Bundle (A.quot U))
    (hU : U ≤ A.full) : W.Bundle A := by
  simpa [incl_tgt] using bundle_shortExact W (shortExact_sub_quot hU) h1 h2

theorem bundle_iso_iff (hf : Arr.On f A B) (hi : f.Iso) : W.Bundle A ↔ W.Bundle B :=
  ⟨fun h => bundle_of_iso W h hf hi, fun h => bundle_of_mono W h hf hi.1⟩

end CohBasic

end Conjectures.Bsd.TiltFresh.CohH
