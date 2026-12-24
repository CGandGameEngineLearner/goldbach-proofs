import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltFreshFixed.CatBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CatTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.CohBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CohSat
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagCut
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagDense

/-!
Elementary flag lattice modifications `modAt` at a place `v`, their degree,
regularity, excess bounds (positivity, Lipschitz, freshness via CRT), and
tensor multiplicativity for `Conjectures.Bsd.ClosureTiltFreshFixed`.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.Mod

open Filter Topology
open scoped BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.ShaFiniteness.F (atCut atCut_le)
open Conjectures.Bsd.TiltFresh.Cat Conjectures.Bsd.TiltFresh.CohH
open Conjectures.Bsd.TiltFresh.Geom
open scoped Classical

variable {W : Coh} [W.Strict]

section LineAndTape

variable (v : W.Place)

theorem bundle_line (t : ℝ) : W.Bundle (v.line t) := (v.isLine t).bundle
theorem eta_line (t : ℝ) : W.η.ob (v.line t) = 1 := (v.isLine t).eta
theorem r_line (t : ℝ) : W.r (v.line t) = 1 := by
  change (W.η.ob (v.line t)).rk = 1
  rw [eta_line v]; change len (1 : W.G.Ob).full = 1; rw [Rectangle.full_one, ProductLength.len_one]

theorem bundle_ext {A B : W.C.Ob} {f g : W.C.Arr} (hB : W.Bundle B)
    (hf : Arr.On f A B) (hg : Arr.On g A B) (he : W.η.arr f = W.η.arr g) : f = g := by
  have hp : f.Par g := ⟨hf.src.trans hg.src.symm, hf.tgt.trans hg.tgt.symm⟩
  have hsub_on : Arr.On (f - g) A B := ⟨hf.src, hf.tgt⟩
  have hz : f - g = A.zero B := by
    apply eq_zero_of_im_bot hsub_on
    apply bundle_cut_eq_bot W hB (hsub_on.tgt ▸ im_le_full (f - g))
    rw [map_cut_im W.η]
    have hsub : W.η.arr (f - g) = W.η.arr f - W.η.arr g := by
      have hneg : W.η.arr (-g) = -W.η.arr g := by
        have h0 : W.η.arr (g + (-g)) = W.η.arr g + W.η.arr (-g) :=
          W.η.arr_add' g (-g) ⟨rfl, rfl⟩ (Map.Total.all _) (Map.Total.all _)
        have hg0 : g + (-g) = g.src.zero g.tgt := arr_ext rfl rfl fun x => by
          rw [arrAdd_apply g (-g) ⟨rfl, rfl⟩ x, neg_apply, add_neg_cancel]; rfl
        have hz0 : W.η.arr (g.src.zero g.tgt) = (W.η.ob g.src).zero (W.η.ob g.tgt) := by
          let z0 := g.src.zero g.tgt
          have hz1 : z0 + z0 = z0 :=
            arr_ext rfl rfl fun x => by rw [arrAdd_apply z0 z0 ⟨rfl, rfl⟩ x]; exact add_zero 0
          have hz2 := W.η.arr_add' z0 z0 ⟨rfl, rfl⟩ (Map.Total.all _) (Map.Total.all _)
          rw [hz1] at hz2
          apply arr_ext (W.η.src_arr _) (W.η.tgt_arr _); intro x
          have hx := congrArg (fun k : W.G.Arr => k x) hz2
          rw [arrAdd_apply (W.η.arr z0) (W.η.arr z0) ⟨rfl, rfl⟩ x] at hx
          exact (left_eq_add.mp hx).trans (Cat.zero_apply _ _ x).symm
        rw [hg0, hz0] at h0
        apply arr_ext (by rw [W.η.src_arr]; exact (W.η.src_arr g).symm ▸ rfl)
          (by rw [W.η.tgt_arr]; exact (W.η.tgt_arr g).symm ▸ rfl); intro x
        have hx := congrArg (fun k : W.G.Arr => k x) h0
        rw [Cat.zero_apply, arrAdd_apply (W.η.arr g) (W.η.arr (-g))
          ⟨by rw [W.η.src_arr, W.η.src_arr]; rfl, by rw [W.η.tgt_arr, W.η.tgt_arr]; rfl⟩ x] at hx
        rw [neg_apply]
        exact eq_neg_of_add_eq_zero_right hx.symm
      change W.η.arr (f + (-g)) = W.η.arr f + (-W.η.arr g)
      rw [W.η.arr_add' f (-g) hp (Map.Total.all _) (Map.Total.all _), hneg]
    rw [hsub, he]
    have h0 : W.η.arr g - W.η.arr g = (W.η.arr g).src.zero (W.η.arr g).tgt :=
      arr_ext rfl rfl fun x => by rw [sub_apply _ _ ⟨rfl, rfl⟩ x, sub_self]; rfl
    rw [h0, im_zero]
  apply arr_ext (hf.src.trans hg.src.symm) (hf.tgt.trans hg.tgt.symm); intro x
  have hx := congrArg (fun k : W.C.Arr => k x) hz
  rw [sub_apply f g hp x, Cat.zero_apply] at hx
  exact sub_eq_zero.mp hx

def lineIncl {s t : ℝ} (hst : s ≤ t) : W.C.Arr := W.incl (v.line s) (v.line t)

theorem lineIncl_on {s t : ℝ} (hst : s ≤ t) : Arr.On (lineIncl v hst) (v.line s) (v.line t) := by
  have hb := v.mono hst
  have hdif : W.Integral (v.line s) (v.line t) (W.η.ob (v.line s)).id := hb.toIntegral
  unfold lineIncl Coh.incl Coh.lift
  rw [dite_eq_left hdif]
  exact hdif.lift.choose_spec.1

theorem eta_lineIncl {s t : ℝ} (hst : s ≤ t) :
    W.η.arr (lineIncl v hst) = (W.η.ob (v.line s)).id := by
  have hdif : W.Integral (v.line s) (v.line t) (W.η.ob (v.line s)).id := (v.mono hst).toIntegral
  unfold lineIncl Coh.incl Coh.lift
  rw [dite_eq_left hdif]
  exact hdif.lift.choose_spec.2

theorem lineIncl_mono {s t : ℝ} (hst : s ≤ t) : (lineIncl v hst).Mono :=
  bundle_mono W (bundle_line v s) (lineIncl_on v hst).src (by rw [eta_lineIncl]; exact mono_id _)

theorem lineIncl_refl (s : ℝ) : lineIncl v (le_refl s) = (v.line s).id :=
  bundle_ext (bundle_line v s) (lineIncl_on v le_rfl) (on_id _)
    (by rw [eta_lineIncl, map_arr_id W.η])

theorem lineIncl_comp {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) :
    Arr.comp (lineIncl v hst) (lineIncl v hrs) = lineIncl v (hrs.trans hst) := by
  refine bundle_ext (bundle_line v t)
    (on_comp (lineIncl_on v hst) (lineIncl_on v hrs)) (lineIncl_on v (hrs.trans hst)) ?_
  rw [map_arr_comp W.η (by rw [(lineIncl_on v hrs).tgt, (lineIncl_on v hst).src]),
    eta_lineIncl, eta_lineIncl, eta_lineIncl, eta_line v, eta_line v]
  exact id_comp (1 : W.G.Ob).id

theorem lineIncl_mul_eq {s t : ℝ} (hst : s ≤ t) :
    lineIncl v hst = (v.line t).id * lineIncl v (show s - t ≤ 0 by linarith) := by
  have h1 : v.line t * v.line (s - t) = v.line s := by rw [← v.add]; ring_nf
  have h3 : Arr.On ((v.line t).id * lineIncl v (show s - t ≤ 0 by linarith)) (v.line s) (v.line t) := by
    have := on_mul (on_id (v.line t)) (lineIncl_on v (show s - t ≤ 0 by linarith))
    rwa [h1, v.zero, mul_one] at this
  refine bundle_ext (bundle_line v t) (lineIncl_on v hst) h3 ?_
  rw [eta_lineIncl, map_arr_mul W.η, map_arr_id W.η, eta_lineIncl, eta_line v, eta_line v, eta_line v,
    ← id_mul, mul_one]

theorem power_eq_im (h : ℝ) : v.power h 1 = (W.incl (v.line (-h)) 1).im := by
  unfold Coh.Place.power Coh.Place.incoming
  rw [im_mul_id, Rectangle.full_one, mul_one]

theorem tape_eq_quot (h : ℝ) : v.tape h = (1 : W.C.Ob).quot (v.power h 1) := by
  unfold Coh.Place.tape Coh.band; rw [power_eq_im]

theorem tapeProj_eq_proj (h : ℝ) : v.tapeProj h = (1 : W.C.Ob).proj (v.power h 1) := by
  unfold Coh.Place.tapeProj Coh.bandProj; rw [power_eq_im]

theorem power_le_one (h : ℝ) (hh : 0 ≤ h) : v.power h 1 ≤ (1 : W.C.Ob).full := by
  rw [power_eq_im]
  have hli : (W.incl (v.line (-h)) 1).tgt = 1 := by
    have := (lineIncl_on v (show -h ≤ 0 by linarith)).tgt
    unfold lineIncl at this; rwa [v.zero] at this
  have := im_le_full (W.incl (v.line (-h)) 1)
  rwa [hli] at this

theorem tor_tape {h : ℝ} (hh : 0 ≤ h) : W.Tor (v.tape h) := by
  rw [tape_eq_quot]
  have hle : v.power h 1 ≤ (1 : W.C.Ob).full := power_le_one v h hh
  change W.r ((1 : W.C.Ob).quot (v.power h 1)) = 0
  rw [r_quot W hle, r_one W]
  have heta : W.η.cut (v.power h 1) = (1 : W.G.Ob).full := by
    rw [power_eq_im, map_cut_im W.η]
    have hli : W.incl (v.line (-h)) 1 = lineIncl v (show -h ≤ 0 by linarith) := by
      unfold lineIncl; rw [v.zero]
    rw [hli, eta_lineIncl, eta_line v]
    exact epi_id 1
  rw [heta, Rectangle.full_one, ProductLength.len_one, sub_self]

theorem d_tape {h : ℝ} (hh : 0 ≤ h) : W.d (v.tape h) = v.weight * h := by
  have hle : v.power h 1 ≤ (1 : W.C.Ob).full := power_le_one v h hh
  have hli : W.incl (v.line (-h)) 1 = lineIncl v (show -h ≤ 0 by linarith) := by
    unfold lineIncl; rw [v.zero]
  have h1 : W.charge (v.power h 1) = W.d (v.line (-h)) := by
    rw [power_eq_im, hli]
    exact d_im W (lineIncl_on v (show -h ≤ 0 by linarith)).src (lineIncl_mono v (show -h ≤ 0 by linarith))
  rw [tape_eq_quot, d_quot W hle, h1, v.d_line (-h)]
  have h0 : W.d 1 = 0 := by have := v.d_line 0; rw [v.zero, mul_zero] at this; exact this
  rw [h0]; ring

theorem ker_reduce {h : ℝ} (hh : 0 ≤ h) (A : W.C.Ob) (hA : W.Bundle A) :
    (v.reduce h A).ker = v.power h 1 * A.full := by
  rw [Coh.Place.reduce, tapeProj_eq_proj]
  exact ker_proj_mul_id hA.flat (power_le_one v h hh)

theorem coprime_crt {w : W.Place} (hc : v.Coprime w) {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k)
    {A : W.C.Ob} (hA : W.Bundle A) {J : W.C.Cut} (hJ : J ≤ A.full) :
    (J ⊓ (v.reduce h A).ker) ⊔ (J ⊓ (w.reduce k A).ker) = J := by
  rw [ker_reduce v hh A hA, ker_reduce w hk A hA]
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  have hsup : v.power h 1 * J ⊔ w.power k 1 * J = J := by
    rw [← Rectangle.sup_mul, hc hh hk, Rectangle.full_one, one_mul]
  conv_lhs => rw [← hsup]
  refine sup_le_sup ?_ ?_
  · refine le_inf ?_ (mul_mono_right hJ)
    calc v.power h 1 * J ≤ (1 : W.C.Ob).full * J := mul_mono_left (power_le_one v h hh)
      _ = J := by rw [Rectangle.full_one, one_mul]
  · refine le_inf ?_ (mul_mono_right hJ)
    calc w.power k 1 * J ≤ (1 : W.C.Ob).full * J := mul_mono_left (power_le_one w k hk)
      _ = J := by rw [Rectangle.full_one, one_mul]

theorem charge_line_mul {t : ℝ} {A : W.C.Ob} {U : W.C.Cut} (hU : U ≤ A.full) :
    W.charge ((v.line t).full * U) = W.charge U + v.weight * t * len (W.η.cut U) := by
  have hmul : (v.line t).full * U = ((v.line t).id * A.incl U).im := by
    rw [Arr.im, Tensor.src_mul, Rectangle.full_mul,
      map_mul_cut (f := (v.line t).id) (g := A.incl U) le_rfl le_rfl,
      show (v.line t).id.src = v.line t from rfl, show (A.incl U).src = A.sub U from rfl,
      map_id le_rfl, map_incl_full hU]
  have hsrc : ((v.line t).id * A.incl U).src = v.line t * A.sub U := by
    rw [Tensor.src_mul]; rfl
  rw [hmul, d_im W hsrc (flat_left_mono (bundle_line v t).flat (incl_mono A U)),
    W.d_mul (bundle_line v t), r_line v, v.d_line t, d_sub W hU, r_sub W hU]
  ring

theorem d_tape_mul_bundle {h : ℝ} (hh : 0 ≤ h) {B : W.C.Ob} (hB : W.Bundle B) :
    W.d (v.tape h * B) = v.weight * h * W.r B := by
  have hd_eq : W.d (v.tape h * B) = W.d (B * v.tape h) := by
    have := d_iso W (swap_iso (v.tape h) B)
    rwa [(swap_on _ _).src, (swap_on _ _).tgt] at this
  rw [hd_eq, W.d_mul hB, tor_tape v hh, mul_zero, add_zero, d_tape v hh, mul_comm]

theorem charge_reduce_map_sat {h : ℝ} (hh : 0 ≤ h) {A : W.C.Ob} {U : W.C.Cut}
    (hS : W.Saturated A U) (hA : W.Bundle A) :
    W.charge ((v.reduce h A).map U) = v.weight * h * len (W.η.cut U) := by
  have hU : U ≤ A.full := hS.le
  have hmap : (v.reduce h A).map U = (v.tape h).full * U := by
    rw [Coh.Place.reduce, tapeProj_eq_proj]
    have heq : ((1 : W.C.Ob).proj (v.power h 1) * A.id).map ((1 : W.C.Ob).full * U) =
        ((1 : W.C.Ob).proj (v.power h 1)).map (1 : W.C.Ob).full * A.id.map U :=
      map_mul_cut (by rw [proj_src]) hU
    rw [Rectangle.full_one, one_mul] at heq
    rw [heq, show (1 : W.C.Cut) = (1 : W.C.Ob).full from Rectangle.full_one.symm,
      map_full (proj_src 1 _), proj_epi 1 _, map_id hU, tape_eq_quot]; rfl
  rw [hmap]
  have hex_r : Exact (A.incl U * (v.tape h).id) (A.proj U * (v.tape h).id) :=
    RightExact.exact (v.tape h) (shortExact_sub_quot hU).toExact (proj_epi A U)
  have hepi_r : (A.proj U * (v.tape h).id).Epi := RightExact.epi (v.tape h) (proj_epi A U)
  have hc := charge_map_add W.charge (A.proj U * (v.tape h).id) le_rfl
  rw [map_full rfl, hepi_r, inf_eq_right.mpr (ker_le_full _), ← hex_r.eq] at hc
  have hc_im : W.charge ((v.tape h).full * U) = W.charge (U * (v.tape h).full) := by
    have hsw : (A.swap (v.tape h)).map (U * (v.tape h).full) = (v.tape h).full * U :=
      Rectangle.map_swap hU le_rfl
    rw [← hsw]
    exact charge_map_mono W.charge (swap_iso A (v.tape h)).1 (by rw [(swap_on _ _).src, Rectangle.full_mul]; exact mul_mono_left hU)
  rw [hc_im, ← (show (A.incl U * (v.tape h).id).im = U * (v.tape h).full by rw [im_mul_id, incl_im hU])]
  have hd_tgt : W.charge (A.proj U * (v.tape h).id).tgt.full = W.d (A.quot U * v.tape h) := by
    rw [Tensor.tgt_mul]; rfl
  have hd_src : W.charge (A.proj U * (v.tape h).id).src.full = W.d (A * v.tape h) := by
    rw [Tensor.src_mul, proj_src]; rfl
  rw [hd_tgt, hd_src] at hc
  have h1 : W.d (A * v.tape h) = v.weight * h * W.r A := by
    rw [W.d_mul hA, tor_tape v hh, mul_zero, add_zero, d_tape v hh, mul_comm]
  have h2 : W.d (A.quot U * v.tape h) = v.weight * h * (W.r A - len (W.η.cut U)) := by
    rw [W.d_mul hS.bundle, tor_tape v hh, mul_zero, add_zero, d_tape v hh, r_quot W hU, mul_comm]
  linarith

theorem line_quot_ker {s t : ℝ} (hst : s ≤ t) (A : W.C.Ob) (hA : W.Bundle A) :
    let q := (v.line t).id * v.reduce (t - s) A
    Arr.On q (v.line t * A) (v.line t * (v.tape (t - s) * A)) ∧
    q.ker = (lineIncl v hst * A.id).im := by
  have hh : 0 ≤ t - s := sub_nonneg.mpr hst
  refine ⟨⟨by simp [Tensor.src_mul, Coh.Place.reduce, tapeProj_eq_proj, proj_src]; rfl,
           by simp [Tensor.tgt_mul, Coh.Place.reduce, tapeProj_eq_proj, tape_eq_quot]; rfl⟩, ?_⟩
  have hli_inc : W.incl (v.line (-(t - s))) 1 = lineIncl v (show s - t ≤ 0 by linarith) := by
    unfold lineIncl; rw [v.zero, show -(t - s) = s - t by ring]
  have hts : ShortExact (lineIncl v (show s - t ≤ 0 by linarith)) (v.tapeProj (t - s)) := by
    refine ⟨⟨?_, ?_⟩, lineIncl_mono v _, by rw [tapeProj_eq_proj]; exact proj_epi 1 _⟩
    · have := (lineIncl_on v (show s - t ≤ 0 by linarith)).tgt
      rw [v.zero] at this; rw [this, tapeProj_eq_proj, proj_src]
    · rw [tapeProj_eq_proj, proj_ker (power_le_one v (t - s) hh), power_eq_im, hli_inc]
  have hA_ex : Exact (lineIncl v (show s - t ≤ 0 by linarith) * A.id) (v.reduce (t - s) A) := by
    unfold Coh.Place.reduce; exact hA.flat hts.toExact
  have hL_ex := flat_left_exact (bundle_line v t).flat hA_ex
  rw [Arr.ker]
  change ((v.line t).id * v.reduce (t - s) A).ker = _
  rw [← hL_ex.eq]
  have heq : (v.line t).id * (lineIncl v (show s - t ≤ 0 by linarith) * A.id) =
      lineIncl v hst * A.id := by
    rw [← mul_assoc, ← lineIncl_mul_eq v hst]
  rw [heq]

end LineAndTape

end Conjectures.Bsd.TiltFresh.Mod
