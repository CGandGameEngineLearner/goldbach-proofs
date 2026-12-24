import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltFreshFixed.CatBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CatTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.CohBase

/-!
Saturation, regularity, supermodularity, tensor saturation, and CRT
sum_gap_map_le for Conjectures.Bsd.ClosureTiltFreshFixed.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.CohH

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.TiltFresh.Cat
open scoped Classical

section CohSat

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut} {f g : W.C.Arr}

theorem sat_le_iff (h : W.Saturated A U) (hV : V ≤ A.full) :
    V ≤ U ↔ W.η.cut V ≤ W.η.cut U := by
  refine ⟨fun k => map_cut_mono W.η k, fun e => ?_⟩
  rw [← proj_ker h.le]
  exact bundle_le_ker W h.bundle rfl (by rw [proj_src]; exact hV)
    (by rwa [← map_cut_ker W.η, proj_ker h.le])

theorem saturated_of_le (hU : U ≤ A.full)
    (h : ∀ ⦃V⦄, V ≤ A.full → W.η.cut V ≤ W.η.cut U → V ≤ U) : W.Saturated A U := by
  refine ⟨hU, (W.bundle_iff _).mpr ?_⟩
  intro V hV he
  have hV' : V ≤ (A.proj U).tgt.full := hV
  rw [← epi_map_comap (proj_epi A U) hV']
  rw [Cat.map_eq_bot_iff (show (A.proj U).comap V ≤ (A.proj U).src.full from comap_le_full _ _), proj_ker hU]
  apply h (by have := comap_le_full (A.proj U) V; rwa [proj_src] at this)
  rw [map_cut_comap W.η (A.proj U) hV', he]
  change (W.η.arr (A.proj U)).ker ≤ W.η.cut U
  rw [← map_cut_ker W.η, proj_ker hU]

theorem saturated_bot (h : W.Bundle A) : W.Saturated A ⊥ := by
  refine ⟨bot_le, ?_⟩
  obtain ⟨T, hT, he, hb⟩ := W.exists_torsion (A.quot ⊥)
  have hb0 := h
  refine saturated_of_le W bot_le ?_ |>.bundle
  intro V hV hle
  rw [map_cut_bot W.η, le_bot_iff] at hle
  exact (bundle_cut_eq_bot W h hV hle).le

theorem saturated_full (A : W.C.Ob) : W.Saturated A A.full :=
  saturated_of_le W le_rfl fun _ h _ => h

theorem sat_eq_of_saturated (h : W.Saturated A U) (he : W.η.cut U = X) : W.sat A X = U := by
  subst he
  have hex : ∃ V, W.Saturated A V ∧ W.η.cut V = W.η.cut U := ⟨U, h, rfl⟩
  have hs := Classical.epsilon_spec hex
  exact le_antisymm ((sat_le_iff W h hs.1.le).mpr hs.2.le) ((sat_le_iff W hs.1 h.le).mpr hs.2.ge)

theorem sat_inf_saturated (h : W.Saturated A U) (k : W.Saturated A V) : W.Saturated A (U ⊓ V) :=
  saturated_of_le W (inf_le_left.trans h.le) fun Z hZ he => by
    rw [map_cut_inf W.η h.le k.le] at he
    exact le_inf ((sat_le_iff W h hZ).mpr (he.trans inf_le_left))
      ((sat_le_iff W k hZ).mpr (he.trans inf_le_right))

theorem exists_saturated (hU : U ≤ A.full) :
    ∃ V, W.Saturated A V ∧ W.η.cut V = W.η.cut U := by
  obtain ⟨T, hT, he, hb⟩ := W.exists_torsion (A.quot U)
  have hS : W.Saturated (A.quot U) T := ⟨hT, hb⟩
  refine ⟨(A.proj U).comap T, ?_, ?_⟩
  · apply saturated_of_le W (by have := comap_le_full (A.proj U) T; rwa [proj_src] at this)
    intro V hV hle
    have hV' : V ≤ (A.proj U).src.full := by rw [proj_src]; exact hV
    rw [← map_le_iff_le_comap hV', sat_le_iff W hS (map_le_full _ _)]
    have : W.η.cut ((A.proj U).comap T) = W.η.cut U := by
      rw [map_cut_comap W.η (A.proj U) hT, he]
      change (W.η.arr (A.proj U)).ker = W.η.cut U
      rw [← map_cut_ker W.η, proj_ker hU]
    rw [this] at hle
    have hbot : (W.η.arr (A.proj U)).map (W.η.cut V) = ⊥ :=
      (Cat.map_eq_bot_iff (by rw [W.η.src_arr]; exact map_cut_le_full W.η hV')).mpr
        (by rw [← map_cut_ker W.η, proj_ker hU]; exact hle)
    rw [map_cut_map W.η (A.proj U) hV', hbot]; exact bot_le
  · rw [map_cut_comap W.η (A.proj U) hT, he]
    change (W.η.arr (A.proj U)).ker = W.η.cut U
    rw [← map_cut_ker W.η, proj_ker hU]

theorem reg_saturated (h : W.Reg A X) : W.Saturated A (W.sat A X) := by
  obtain ⟨U, hU, rfl⟩ := h.lift
  exact (Classical.epsilon_spec (exists_saturated W hU)).1

theorem reg_eta_sat (h : W.Reg A X) : W.η.cut (W.sat A X) = X := by
  obtain ⟨U, hU, rfl⟩ := h.lift
  exact (Classical.epsilon_spec (exists_saturated W hU)).2

theorem reg_sat_le (h : W.Reg A X) : W.sat A X ≤ A.full := (reg_saturated W h).le

theorem reg_of_eq (h : W.Bundle A) (hU : U ≤ A.full) (he : W.η.cut U = X) : W.Reg A X :=
  ⟨⟨h, he ▸ map_cut_le_full W.η hU⟩, U, hU, he⟩

theorem reg_bot (_h : W.Bundle A) : W.Reg A ⊥ := reg_of_eq W _h bot_le (map_cut_bot W.η)

theorem reg_full (h : W.Bundle A) : W.Reg A (W.η.ob A).full :=
  reg_of_eq W h le_rfl (map_cut_full W.η A)

theorem reg_inf (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊓ Y) :=
  reg_of_eq W h.bundle (inf_le_left.trans (reg_sat_le W h))
    (by rw [map_cut_inf W.η (reg_sat_le W h) (reg_sat_le W k), reg_eta_sat W h, reg_eta_sat W k])

theorem reg_sup (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊔ Y) :=
  reg_of_eq W h.bundle (sup_le (reg_sat_le W h) (reg_sat_le W k))
    (by rw [map_cut_sup W.η, reg_eta_sat W h, reg_eta_sat W k])

theorem reg_sat_mono (h : W.Reg A X) (k : W.Reg A Y) (hle : X ≤ Y) :
    W.sat A X ≤ W.sat A Y :=
  (sat_le_iff W (reg_saturated W k) (reg_sat_le W h)).mpr
    (by rwa [reg_eta_sat W h, reg_eta_sat W k])

theorem reg_sat_inf (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A (X ⊓ Y) = W.sat A X ⊓ W.sat A Y :=
  sat_eq_of_saturated W (sat_inf_saturated W (reg_saturated W h) (reg_saturated W k))
    (by rw [map_cut_inf W.η (reg_sat_le W h) (reg_sat_le W k), reg_eta_sat W h, reg_eta_sat W k])

theorem reg_sat_full (h : W.Bundle A) : W.sat A (W.η.ob A).full = A.full :=
  sat_eq_of_saturated W (saturated_full W A) (map_cut_full W.η A)

theorem reg_sat_bot (h : W.Bundle A) : W.sat A ⊥ = ⊥ :=
  sat_eq_of_saturated W (saturated_bot W h) (map_cut_bot W.η)

theorem deg_bot (h : W.Bundle A) : W.deg A ⊥ = 0 := by
  unfold Coh.deg; rw [reg_sat_bot W h, W.charge.zero]

theorem deg_full (h : W.Bundle A) : W.deg A (W.η.ob A).full = W.d A := by
  unfold Coh.deg; rw [reg_sat_full W h]; rfl

theorem supermod (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) := by
  unfold Coh.deg
  have hval := W.charge.val (W.sat A X) (W.sat A Y)
  have hinf := reg_sat_inf W h k
  have hle_sup : W.sat A X ⊔ W.sat A Y ≤ W.sat A (X ⊔ Y) :=
    (sat_le_iff W (reg_saturated W (reg_sup W h k))
      (sup_le (reg_sat_le W h) (reg_sat_le W k))).mpr
      (by rw [map_cut_sup W.η, reg_eta_sat W h, reg_eta_sat W k, reg_eta_sat W (reg_sup W h k)])
  have hcsup : W.charge (W.sat A X ⊔ W.sat A Y) ≤ W.charge (W.sat A (X ⊔ Y)) :=
    charge_le W hle_sup (reg_sat_le W (reg_sup W h k))
      (by rw [map_cut_sup W.η, reg_eta_sat W h, reg_eta_sat W k, reg_eta_sat W (reg_sup W h k)])
  rw [hinf]; linarith

theorem reg_of_bundle_iso (hf : Arr.On f A B) (hi : f.Iso) (he : W.η.arr f = (W.η.ob A).id)
    (hB : W.Bundle B) : W.Bundle A ∧ W.η.ob A = W.η.ob B ∧ ∀ Z, W.Reg A Z ↔ W.Reg B Z := by
  have hA := bundle_of_mono W hB hf hi.1
  have hob : W.η.ob A = W.η.ob B := by
    have := (map_arr_on W.η hf).tgt; rw [he] at this; exact this
  refine ⟨hA, hob, fun Z => ⟨?_, ?_⟩⟩
  · intro hZ; obtain ⟨U, hU, hUeq⟩ := hZ.lift
    refine reg_of_eq W hB (hf.tgt ▸ map_le_full f U) ?_
    rw [map_cut_map W.η f (hf.src.symm ▸ hU), he, hUeq, map_id hZ.le]
  · intro hZ; obtain ⟨V, hV, hVeq⟩ := hZ.lift
    refine reg_of_eq W hA (hf.src ▸ comap_le_full f V) ?_
    rw [map_cut_comap W.η f (hf.tgt.symm ▸ hV), he, hVeq, comap_id (hob.symm ▸ hZ.le)]

theorem reg_sat_mul [W.Strict] (hA : W.Bundle A) (hB : W.Bundle B)
    (hX : W.Reg A X) (hY : W.Reg B Y) :
    W.sat (A * B) (X * Y) = W.sat A X * W.sat B Y := by
  set U := W.sat A X
  set V := W.sat B Y
  have hU : U ≤ A.full := reg_sat_le W hX
  have hV : V ≤ B.full := reg_sat_le W hY
  have hQA : W.Bundle (A.quot U) := (reg_saturated W hX).bundle
  have hQB : W.Bundle (B.quot V) := (reg_saturated W hY).bundle
  have hSU : W.Bundle (A.sub U) := bundle_sub W hA U
  have hUV : U * V ≤ (A * B).full := mul_le_full_cut hU hV
  have hUB : U * B.full ≤ (A * B).full := mul_le_full_cut hU le_rfl
  have hUV_UB : U * V ≤ U * B.full := mul_mono_right hV
  -- First show (A*B)/(U*B.full) is a bundle via A.proj U * B.id
  have hq1_ex : ShortExact (A.incl U * B.id) (A.proj U * B.id) :=
    flat_shortExact hB.flat (shortExact_sub_quot hU)
  have hq1_ker : (A.proj U * B.id).ker = U * B.full := ker_proj_mul_id hB.flat hU
  -- Next show (U*B.full)/(U*V) is a bundle via (A.sub U).id * B.proj V
  have hq2_ex : ShortExact ((A.sub U).id * B.incl V) ((A.sub U).id * B.proj V) :=
    flat_left_shortExact hSU.flat (shortExact_sub_quot hV)
  -- Factor (A*B).proj (U*V) through (A*B).quot (U*B.full)
  let p := (A * B).proj (U * V)
  let p1 := A.proj U * B.id
  have hp_src : p.src = A * B := proj_src (A * B) (U * V)
  have hp1_src : p1.src = A * B := by rw [Tensor.src_mul, proj_src]; rfl
  have hp1_tgt : p1.tgt = A.quot U * B := by rw [Tensor.tgt_mul]; rfl
  have hp_ker : p.ker = U * V := proj_ker hUV
  have hp_le : p.ker ≤ p1.ker := by rw [hp_ker, hq1_ker]; exact hUV_UB
  obtain ⟨r, hr_on, hrf⟩ := factor_of_le_ker (hp1_src.trans hp_src.symm) (proj_epi (A * B) (U * V)) hp_le
  have hr_epi : r.Epi := epi_of_comp_epi (hr_on.src) (by rw [hrf]; exact hq1_ex.epi)
  -- Kernel of r is p.map (U * B.full)
  have hr_ker : r.ker = p.map (U * B.full) := by
    apply Cat.cut_ext; intro y; constructor
    · rintro ⟨hy, hry⟩
      have hy' : y ∈ p.im := by rw [proj_epi, ← hr_on.src]; exact hy
      obtain ⟨x, hx, rfl⟩ := hy'
      have hx' : x ∈ p1.ker := by
        refine ⟨by rw [hp1_src, ← hp_src]; exact hx, ?_⟩
        have hcomp : p1 x = r (p x) := congrArg (fun k : W.C.Arr => k x) hrf.symm
        change p1.run x = 0; rw [hcomp]; exact hry
      rw [hq1_ker] at hx'; exact ⟨x, hx', rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hr_on.src ▸ apply_mem_tgt p x, ?_⟩
      change r (p x) = 0
      have hcomp : r (p x) = p1 x := congrArg (fun k : W.C.Arr => k x) hrf
      rw [hcomp]
      have hx' : x ∈ p1.ker := hq1_ker ▸ hx
      exact hx'.2
  -- Show ((A*B).quot (U*V)).sub r.ker is a bundle via isomorphism with (A.sub U) * (B.quot V)
  let i1 := A.incl U * B.id
  have hi1_src : i1.src = A.sub U * B := by rw [Tensor.src_mul]; rfl
  have hi1_tgt : i1.tgt = A * B := by rw [Tensor.tgt_mul, incl_tgt]; rfl
  let j := Arr.comp p i1
  have hj_ker : j.ker = (A.sub U).full * V := by
    rw [Arr.ker, comap_comp p i1 (hp_src.trans hi1_tgt.symm)]
    change i1.comap p.ker = _
    rw [hp_ker]
    have hfac1 : Arr.comp (A.id * B.proj V) i1 = A.incl U * B.proj V := by
      rw [← comp_mul_comp (incl_tgt A U) (show B.id.tgt = (B.proj V).src from (proj_src B V).symm),
        show A.id = (A.incl U).tgt.id by rw [incl_tgt], id_comp,
        show B.id = (B.proj V).src.id by rw [proj_src], comp_id]
    have hfac2 : Arr.comp (A.incl U * (B.quot V).id) ((A.sub U).id * B.proj V) = A.incl U * B.proj V := by
      rw [← comp_mul_comp rfl rfl,
        show (A.sub U).id = (A.incl U).src.id from rfl, comp_id,
        show (B.quot V).id = (B.proj V).tgt.id from rfl, id_comp]
    have hcom_proj : i1.comap (A.id * B.proj V).ker = (A.sub U).full * V := by
      rw [Arr.ker, ← comap_comp (A.id * B.proj V) i1
        (by rw [Tensor.src_mul, Tensor.tgt_mul, incl_tgt, proj_src]; rfl), hfac1, ← hfac2,
        comap_comp (A.incl U * (B.quot V).id) ((A.sub U).id * B.proj V)
          (by rw [Tensor.src_mul, Tensor.tgt_mul]; rfl)]
      change ((A.sub U).id * B.proj V).comap (A.incl U * (B.quot V).id).ker = _
      rw [flat_mono hQB.flat (incl_mono A U)]
      exact ker_id_mul_proj hSU.flat hV
    refine le_antisymm ?_ ?_
    · refine (comap_mono i1 ?_).trans_eq hcom_proj
      rw [ker_id_mul_proj hA.flat hV]; exact mul_mono_left hU
    · rw [← map_le_iff_le_comap (by rw [hi1_src, Rectangle.full_mul]; exact mul_mono_right hV),
        show i1 = A.incl U * B.id from rfl,
        map_mul_cut (f := A.incl U) (g := B.id) (show (A.sub U).full ≤ (A.incl U).src.full from le_rfl)
          (show V ≤ B.id.src.full from hV), map_incl_full hU, map_id hV]
  have hj_im : j.im = r.ker := by
    rw [hr_ker, Arr.im, map_comp p i1 (hp_src.trans hi1_tgt.symm),
      show j.src = i1.src from rfl, map_full rfl, im_mul_id, incl_im hU]
  have hq2_epi : ((A.sub U).id * B.proj V).Epi := hq2_ex.epi
  have hq2_ker : ((A.sub U).id * B.proj V).ker = (A.sub U).full * V := ker_id_mul_proj hSU.flat hV
  obtain ⟨s, hs_on, hsj⟩ := factor_of_le_ker
    (show j.src = ((A.sub U).id * B.proj V).src by rw [show j.src = i1.src from rfl, hi1_src, Tensor.src_mul, proj_src]; rfl)
    hq2_epi (by rw [hq2_ker, hj_ker])
  have hs_mono : s.Mono := by
    apply le_bot_iff.mp; intro z hz
    have hz' : z ∈ ((A.sub U).id * B.proj V).im := by rw [hq2_epi, ← hs_on.src]; exact hz.1
    obtain ⟨w, hw, rfl⟩ := hz'
    have hw' : w ∈ j.ker := by
      refine ⟨by change w ∈ j.src.full; rw [show j.src = i1.src from rfl, hi1_src]
                 have hw' : w ∈ ((A.sub U).id * B.proj V).src.full := hw
                 rwa [Tensor.src_mul, proj_src] at hw', ?_⟩
      have hcomp : j w = s (((A.sub U).id * B.proj V) w) := congrArg (fun k : W.C.Arr => k w) hsj.symm
      change j.run w = 0; rw [hcomp]; exact hz.2
    rw [hj_ker, ← hq2_ker] at hw'; exact hw'.2
  have hs_im : s.im = r.ker := by
    rw [← hj_im, ← hsj, Arr.im, Arr.im, map_comp s _ hs_on.src,
      show (Arr.comp s ((A.sub U).id * B.proj V)).src = ((A.sub U).id * B.proj V).src from rfl,
      map_full rfl, show ((A.sub U).id * B.proj V).map ((A.sub U).id * B.proj V).src.full =
        ((A.sub U).id * B.proj V).im from rfl, hq2_epi, ← hs_on.src]; rfl
  let Q := (A * B).quot (U * V)
  have hr_ker_le : r.ker ≤ Q.full := by have := ker_le_full r; rwa [hr_on.src] at this
  have hsub_bun : W.Bundle (Q.sub r.ker) := by
    obtain ⟨t, ht_on, hts⟩ := factor_of_im_le (f := Q.incl r.ker) (g := s)
      (by rw [incl_tgt, hs_on.tgt]; rfl) (incl_mono Q r.ker)
      (by rw [incl_im hr_ker_le, hs_im])
    have ht_iso : t.Iso := by
      refine ⟨mono_of_comp_mono ht_on.tgt.symm (by rw [hts]; exact hs_mono), ?_⟩
      rw [Arr.Epi, show t.tgt.full = (Q.incl r.ker).src.full by rw [ht_on.tgt]]
      apply mono_map_inj (incl_mono Q r.ker) (ht_on.tgt ▸ im_le_full t) le_rfl
      rw [show t.im = t.map t.src.full from rfl, ← map_comp (Q.incl r.ker) t ht_on.tgt.symm, hts,
        show (Q.incl r.ker).map (Q.incl r.ker).src.full = (Q.incl r.ker).im from rfl,
        incl_im hr_ker_le, ← hs_im, Arr.im, ← ht_on.src]
    have hdom_eq : ((A.sub U).id * B.proj V).tgt = A.sub U * B.quot V := by rw [Tensor.tgt_mul]; rfl
    exact bundle_of_iso W (hSU.mul hQB) ⟨ht_on.src.trans (hs_on.src.trans hdom_eq), ht_on.tgt⟩ ht_iso
  have hquot_bun : W.Bundle (Q.quot r.ker) := by
    have hr_src : r.src = Q := hr_on.src
    obtain ⟨u, hu_on, hur⟩ := factor_of_le_ker (f := Q.proj r.ker) (g := r)
      (by rw [proj_src, hr_src]) (proj_epi Q r.ker) (by rw [proj_ker hr_ker_le])
    have hu_mono : u.Mono := by
      apply le_bot_iff.mp; intro z hz
      have hz' : z ∈ (Q.proj r.ker).im := by rw [proj_epi, ← hu_on.src]; exact hz.1
      obtain ⟨w, hw, rfl⟩ := hz'
      have hw' : w ∈ r.ker := ⟨by
        have hw1 : w ∈ (Q.full.sg : Set _) := by simpa only [proj_src] using hw
        change w ∈ (r.src.full.sg : Set _); rw [hr_src]; exact hw1, by
        have hcomp : r w = u ((Q.proj r.ker) w) := congrArg (fun k : W.C.Arr => k w) hur.symm
        change r.run w = 0; rw [hcomp]; exact hz.2⟩
      rw [← proj_ker hr_ker_le] at hw'; exact hw'.2
    exact bundle_of_mono W (hQA.mul hB) ⟨hu_on.src, hu_on.tgt.trans (hr_on.tgt.trans hp1_tgt)⟩ hu_mono
  have hAB_sat : W.Saturated (A * B) (U * V) :=
    ⟨hUV, bundle_of_sub_quot W hsub_bun hquot_bun hr_ker_le⟩
  apply sat_eq_of_saturated W hAB_sat
  have hrect : W.η.cut (U * V) = W.η.cut U * W.η.cut V := by
    have hmul_im : U * V = (A.incl U * B.incl V).im := by
      rw [Arr.im, Tensor.src_mul, Rectangle.full_mul,
        map_mul_cut (f := A.incl U) (g := B.incl V) le_rfl le_rfl]
      change U * V = (A.incl U).im * (B.incl V).im
      rw [incl_im hU, incl_im hV]
    rw [hmul_im, map_cut_im W.η, map_arr_mul W.η, Arr.im, Tensor.src_mul,
      Rectangle.full_mul, map_mul_cut le_rfl le_rfl]
    change (W.η.arr (A.incl U)).im * (W.η.arr (B.incl V)).im = _
    rw [← map_cut_im W.η, ← map_cut_im W.η, incl_im hU, incl_im hV]
  rw [hrect, reg_eta_sat W hX, reg_eta_sat W hY]

section SumGapMap

variable {ι : Type*}

theorem sum_gap_map_le (W : Coh) {A : W.C.Ob} {U V : W.C.Cut} (s : Finset ι) (f : ι → W.C.Arr)
    (hf : ∀ i ∈ s, (f i).src = A)
    (crt : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ J, J ≤ A.full →
      (J ⊓ (f i).ker) ⊔ (J ⊓ (f j).ker) = J)
    (hU : U ≤ A.full) (hK : V ≤ U)
    (he : W.η.cut V = W.η.cut U)
    (hmap : ∀ i ∈ s, (f i).map V ≤ (f i).map V) :
    ∑ i ∈ s, W.charge.gap ((f i).map U) ((f i).map V) ≤ W.charge U - W.charge V := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (charge_le W hK hU he)
  | @insert i s hi ih =>
    let U' := U ⊓ (f i).comap ((f i).map V)
    have hi₁ := Finset.mem_insert_self i s
    have hIU : U ≤ (f i).src.full := (hf i hi₁).symm ▸ hU
    have hK' : V ≤ U' := le_inf hK
      ((map_le_iff_le_comap (hK.trans hIU)).mp (hmap i hi₁))
    have hle' : U' ≤ U := inf_le_left
    have he' : W.η.cut V = W.η.cut U' :=
      le_antisymm (map_cut_mono W.η hK') ((map_cut_mono W.η hle').trans he.ge)
    have hsame : ∀ j ∈ s, (f j).map U = (f j).map U' := fun j hj => by
      refine le_antisymm ?_ (map_mono (f j) hle')
      have hj₁ : j ∈ insert i s := Finset.mem_insert_of_mem hj
      have hker : U ⊓ (f i).ker ≤ U' := inf_le_inf_left _ (ker_le_comap (f i) _)
      rw [← crt i hi₁ j hj₁ (by rintro rfl; exact hi hj) U hU, map_sup]
      exact sup_le (map_mono (f j) hker)
        ((map_mono (f j) inf_le_right).trans (by rw [map_ker]; exact bot_le))
    have hsum := ih
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => crt j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      (hle'.trans hU) hK' he' (fun j hj => hmap j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, charge_gap_map W.charge (f i) hIU]
    have hsplit : W.charge U - W.charge U' + (W.charge U' - W.charge V) = W.charge U - W.charge V := by ring
    have heq_sum : ∑ j ∈ s, W.charge.gap ((f j).map U) ((f j).map V) =
        ∑ j ∈ s, W.charge.gap ((f j).map U') ((f j).map V) :=
      Finset.sum_congr rfl fun j hj => by rw [hsame j hj]
    linarith

end SumGapMap

end CohSat

end Conjectures.Bsd.TiltFresh.CohH
