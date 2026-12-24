import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltFreshFixed.CatBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CatTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.CohBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CohSat
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagCut
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagDense
import Conjectures.Bsd.ClosureTiltFreshFixed.PlaceMod
import Conjectures.Bsd.ClosureTiltFreshFixed.PlaceWalk

/-!
Degree formula on rational cuts for `modAt`, excess positivity, Lipschitz
bound, freshness via CRT (`sum_gap_map_le`), and tensor multiplicativity
`modAt_mul` for `Conjectures.Bsd.ClosureTiltFreshFixed`.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.Excess

open Filter Topology
open scoped BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.ShaFiniteness.F (atCut atCut_le)
open Conjectures.Bsd.TiltFresh.Cat Conjectures.Bsd.TiltFresh.CohH
open Conjectures.Bsd.TiltFresh.Geom Conjectures.Bsd.TiltFresh.Mod
open Conjectures.Bsd.TiltFresh.Walk
open scoped Classical

variable {W : Coh} [W.Strict] [W.Metric]

/-- Exact formula for `W.deg (modAt v s hs A g) Y` via `cutSeq ⊓ (L * sat(A, Y))`. -/
theorem deg_cutSeq_eq (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i)))
    (k : Fin (g.n + 1)) {Y : W.G.Cut} (hY : W.Reg A Y) :
    let L := v.line (s * g.val k)
    let U := cutSeq v s hs A g k
    let B := L.full * W.sat A Y
    W.deg ((L * A).sub U) Y = W.charge (U ⊓ B) := by
  intro L U B
  have hU : U ≤ (L * A).full := cutSeq_le_full v s hs A hA g hreg k
  have hB : B ≤ (L * A).full := mul_le_full_cut le_rfl (reg_sat_le W hY)
  have hL : W.Bundle L := bundle_line v _
  have hUB_le : U ⊓ B ≤ U := inf_le_left
  have hsat_B : W.Saturated (L * A) B := by
    have hex := flat_left_shortExact hL.flat (shortExact_sub_quot (reg_sat_le W hY))
    have hker : (L.id * A.proj (W.sat A Y)).ker = B := ker_id_mul_proj hL.flat (reg_sat_le W hY)
    refine ⟨hB, ?_⟩
    have hQA : W.Bundle (A.quot (W.sat A Y)) := (reg_saturated W hY).bundle
    have hbun_t : W.Bundle (L * A.quot (W.sat A Y)) := hL.mul hQA
    obtain ⟨f, hf_on, hf_eq⟩ := factor_of_le_ker
      (f := (L * A).proj B) (g := L.id * A.proj (W.sat A Y))
      (by rw [Tensor.src_mul, proj_src, proj_src]; rfl) (proj_epi (L * A) B)
      (by rw [proj_ker hB, hker])
    have hf_mono : f.Mono := by
      apply le_bot_iff.mp; intro z hz
      have hz' : z ∈ ((L * A).proj B).im := by rw [proj_epi, ← hf_on.src]; exact hz.1
      obtain ⟨w, hw, rfl⟩ := hz'
      have hw' : w ∈ (L.id * A.proj (W.sat A Y)).ker :=
        ⟨by
          rw [Tensor.src_mul, proj_src]
          change w ∈ (L * A).full.sg
          rw [proj_src] at hw; exact hw, by
          have : (Arr.comp f ((L * A).proj B)) w = 0 := hz.2
          rwa [hf_eq] at this⟩
      rw [hker, ← proj_ker hB] at hw'; exact hw'.2
    have hf_on' : Arr.On f ((L * A).quot B) (L * A.quot (W.sat A Y)) :=
      ⟨hf_on.src, hf_on.tgt.trans (by rw [Tensor.tgt_mul]; rfl)⟩
    exact bundle_of_mono W hbun_t hf_on' hf_mono
  have hηB : W.η.cut B = Y := by
    have hm : B = (L.id * A.incl (W.sat A Y)).im := by
      rw [Arr.im, Tensor.src_mul, Rectangle.full_mul,
        map_mul_cut (f := L.id) (g := A.incl (W.sat A Y)) le_rfl le_rfl,
        show L.id.src = L from rfl, show (A.incl (W.sat A Y)).src = A.sub (W.sat A Y) from rfl,
        map_id le_rfl, map_incl_full (reg_sat_le W hY)]
    rw [hm, map_cut_im W.η, map_arr_mul W.η, map_arr_id W.η, eta_line v,
      im_id_mul, Rectangle.full_one, one_mul, ← map_cut_im W.η, incl_im (reg_sat_le W hY),
      reg_eta_sat W hY]
  have hη_UB : W.η.cut (U ⊓ B) = Y := by
    rw [map_cut_inf W.η hU hB, cutSeq_eta_full v s hs A hA g hreg k, hηB,
      inf_eq_right.mpr (by rw [map_ob_mul W.η, eta_line v, one_mul]; exact hY.le)]
  have hη_incl : W.η.arr ((L * A).incl U) = (W.η.ob (L * A)).id :=
    eta_incl_cutSeq v s hs A hA g hreg k
  have hη_incl_iso : (W.η.arr ((L * A).incl U)).Iso := by rw [hη_incl]; exact iso_id _
  have hmap_UB : ((L * A).incl U).map (((L * A).incl U).comap (U ⊓ B)) = U ⊓ B :=
    comap_incl hU |> fun e => by rw [e, inf_eq_right.mpr hUB_le]
  have hcom_eq : ((L * A).incl U).comap (U ⊓ B) = ((L * A).incl U).comap B := by
    have hself : ((L * A).incl U).comap U = ((L * A).incl U).src.full := by
      have hm := mono_comap_map (incl_mono (L * A) U) (le_refl ((L * A).incl U).src.full)
      rw [map_full (f := (L * A).incl U) rfl, incl_im hU] at hm; exact hm
    rw [Cat.comap_inf, hself, inf_eq_right.mpr (comap_le_full _ _)]
  have hη_com : W.η.cut (((L * A).incl U).comap (U ⊓ B)) = Y := by
    rw [hcom_eq, map_cut_comap W.η ((L * A).incl U) (by rw [incl_tgt]; exact hB), hη_incl, hηB,
      comap_id (by rw [map_ob_mul W.η, eta_line v, one_mul]; exact hY.le)]
  have hsat_UB : W.Saturated ((L * A).sub U) (((L * A).incl U).comap (U ⊓ B)) := by
    rw [hcom_eq]
    apply saturated_of_le W (comap_le_full _ _)
    intro Z hZ he
    have hmZ : ((L * A).incl U).map Z ≤ (L * A).full := by
      have := map_le_full ((L * A).incl U) Z; rwa [incl_tgt] at this
    rw [← map_le_iff_le_comap hZ, sat_le_iff W hsat_B hmZ,
      map_cut_map W.η ((L * A).incl U) hZ]
    have he1 := map_cut_comap W.η ((L * A).incl U) (show B ≤ ((L * A).incl U).tgt.full by rw [incl_tgt]; exact hB)
    rw [he1] at he
    have he2 := Cat.map_mono (W.η.arr ((L * A).incl U)) he
    rw [epi_map_comap hη_incl_iso.2 (by rw [hη_incl]; exact map_cut_le_full W.η hB)] at he2
    exact he2
  have hsat_eq := sat_eq_of_saturated W hsat_UB hη_com
  unfold Coh.deg; rw [hsat_eq]
  have hcm := charge_map_mono W.charge (incl_mono (L * A) U) (comap_le_full ((L * A).incl U) (U ⊓ B))
  rw [hmap_UB] at hcm
  exact hcm.symm

/-- Degree difference across step `i` of `cutSeq` on any rational cut `Y`. -/
theorem deg_cutSeq_step (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (h0 : anchor 0 ≤ x) (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i))) (i : Fin g.n)
    {Y : W.G.Cut} (hY : W.Reg A Y) :
    let h := s * (g.val i.succ - g.val i.castSucc)
    let L1 := v.line (s * g.val i.succ)
    let U0 := cutSeq v s hs A g i.castSucc
    let U1 := cutSeq v s hs A g i.succ
    let B0 := (v.line (s * g.val i.castSucc)).full * W.sat A Y
    let B1 := L1.full * W.sat A Y
    let Xk := x.atCut (g.val i.succ)
    let q := L1.id * v.reduce h A
    0 ≤ (W.charge (U1 ⊓ B1) - W.charge (U0 ⊓ B0)) - v.weight * h * len (Xk ⊓ Y) ∧
    (W.charge (U1 ⊓ B1) - W.charge (U0 ⊓ B0)) - v.weight * h * len (Xk ⊓ Y) ≤
      W.charge.gap ((v.reduce h A).map (W.sat A (Xk ⊔ Y)))
        ((v.reduce h A).map (W.sat A Xk ⊔ W.sat A Y)) := by
  intro h L1 U0 U1 B0 B1 Xk q
  have hh : 0 ≤ h := mul_nonneg hs (g.jump_pos i).le
  have hst : s * g.val i.castSucc ≤ s * g.val i.succ :=
    mul_le_mul_of_nonneg_left (g.strictMono i.castSucc_lt_succ).le hs
  have hdiff_s : s * g.val i.succ - s * g.val i.castSucc = h := by unfold h; ring
  let ι := lineIncl v hst
  have hU0 : U0 ≤ (v.line (s * g.val i.castSucc) * A).full := cutSeq_le_full v s hs A hA g hreg i.castSucc
  have hU1 : U1 ≤ (L1 * A).full := cutSeq_le_full v s hs A hA g hreg i.succ
  have hB0 : B0 ≤ (v.line (s * g.val i.castSucc) * A).full := mul_le_full_cut le_rfl (reg_sat_le W hY)
  have hB1 : B1 ≤ (L1 * A).full := mul_le_full_cut le_rfl (reg_sat_le W hY)
  let V := (ι * A.id).map U0
  let S := L1.full * W.sat A Xk
  have hU1_eq : U1 = V ⊔ S := cutSeq_succ v s hs A g i
  have hq_ker : q.ker = (ι * A.id).im := by
    have := line_quot_ker v hst A hA; rw [hdiff_s] at this; exact this.2
  have hq_src : q.src = L1 * A := by
    simp [q, Tensor.src_mul, Coh.Place.reduce, tapeProj_eq_proj, proj_src]; rfl
  -- Compute (U1 ⊓ B1) ⊓ q.ker = (ι * A.id).map (U0 ⊓ B0)
  have hV_le_ker : V ≤ q.ker := by
    rw [hq_ker]; exact map_mono (ι * A.id) (le_rfl) |>.trans (map_le_im _ (by rw [Tensor.src_mul, (lineIncl_on v hst).src]; exact hU0))
  have hS_ker : S ⊓ q.ker = (ι * A.id).map ((v.line (s * g.val i.castSucc)).full * W.sat A Xk) := by
    rw [hq_ker, im_mul_id, inf_comm]
    exact exchange_mono_flat (lineIncl_on v hst) (lineIncl_mono v hst)
      (bundle_line v _).flat (bundle_line v _).flat
      (reg_sat_le W (hreg i.succ)) (reg_saturated W (hreg i.succ)).bundle.flat
  have hsat_le : W.sat A Xk ≤ W.sat A (x.atCut (g.val i.castSucc)) :=
    reg_sat_mono W (hreg i.succ) (hreg i.castSucc) (atCut_antitone x (g.strictMono i.castSucc_lt_succ).le)
  have hS_ker_le_V : S ⊓ q.ker ≤ V := by
    rw [hS_ker]
    exact map_mono (ι * A.id) ((mul_mono_right hsat_le).trans
      (cutSeq_contains_step v s hs A hA h0 g hreg i.castSucc))
  have hU1_ker : U1 ⊓ q.ker = V := by
    rw [hU1_eq]
    refine le_antisymm ?_ (le_inf le_sup_left hV_le_ker)
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hz.1
    have ha_k : a ∈ q.ker := hV_le_ker ha
    have hV_le : V ≤ q.src.full := hV_le_ker.trans (ker_le_full q)
    have hb_k : b ∈ q.ker := by
      have hb_f : b ∈ q.src.full.sg := by
        simpa [add_sub_cancel_left] using q.src.full.sg.sub_mem hz.2.1 (hV_le ha)
      refine ⟨hb_f, ?_⟩
      change q.run b = 0
      have h0a : q.run a = 0 := ha_k.2
      have h0z : q.run (a + b) = 0 := hz.2.2
      have hadd : q.run (a + b) = q.run a + q.run b := map_add q.run a b
      rw [h0z, h0a, zero_add] at hadd; exact hadd.symm
    exact V.sg.add_mem ha (hS_ker_le_V ⟨hb, hb_k⟩)
  have hB1_ker : B1 ⊓ q.ker = (ι * A.id).map B0 := by
    rw [hq_ker, im_mul_id, inf_comm]
    exact exchange_mono_flat (lineIncl_on v hst) (lineIncl_mono v hst)
      (bundle_line v _).flat (bundle_line v _).flat
      (reg_sat_le W hY) (reg_saturated W hY).bundle.flat
  have hinf_ker : (U1 ⊓ B1) ⊓ q.ker = (ι * A.id).map (U0 ⊓ B0) := by
    calc (U1 ⊓ B1) ⊓ q.ker = (U1 ⊓ q.ker) ⊓ (B1 ⊓ q.ker) := by ac_rfl
      _ = (ι * A.id).map U0 ⊓ (ι * A.id).map B0 := by rw [hU1_ker, hB1_ker]
      _ = (ι * A.id).map (U0 ⊓ B0) := (mono_map_inf (flat_mono hA.flat (lineIncl_mono v hst))
          (by rw [Tensor.src_mul, (lineIncl_on v hst).src]; exact hU0)
          (by rw [Tensor.src_mul, (lineIncl_on v hst).src]; exact hB0)).symm
  -- Apply charge_map_add on q
  have hc_add := charge_map_add W.charge q (show U1 ⊓ B1 ≤ q.src.full by rw [hq_src]; exact inf_le_left.trans hU1)
  have hc_ker : W.charge ((U1 ⊓ B1) ⊓ q.ker) = W.charge (U0 ⊓ B0) := by
    rw [hinf_ker]
    exact charge_map_mono W.charge (flat_mono hA.flat (lineIncl_mono v hst))
      (by rw [Tensor.src_mul, (lineIncl_on v hst).src]; exact inf_le_left.trans hU0)
  have hdiff_eq : W.charge (U1 ⊓ B1) - W.charge (U0 ⊓ B0) = W.charge (q.map (U1 ⊓ B1)) := by
    linarith
  rw [hdiff_eq]
  -- Helper: charge (q.map (L1.full * Z)) = v.weight * h * len (W.η.cut Z) for saturated Z
  have hred_tgt : (v.reduce h A).tgt = v.tape h * A := by
    rw [Coh.Place.reduce, tapeProj_eq_proj, Tensor.tgt_mul, tape_eq_quot]; rfl
  have hq_tgt : q.tgt = L1 * (v.tape h * A) := by
    dsimp [q]; rw [Tensor.tgt_mul, hred_tgt]; rfl
  have hq_line : ∀ {Z : W.C.Cut}, W.Saturated A Z →
      q.map (L1.full * Z) = L1.full * (v.reduce h A).map Z ∧
      W.charge (q.map (L1.full * Z)) = v.weight * h * len (W.η.cut Z) := fun {Z} hSZ => by
    have hm : q.map (L1.full * Z) = L1.full * (v.reduce h A).map Z := by
      have hZ_src : Z ≤ (v.reduce h A).src.full := by
        rw [Coh.Place.reduce, tapeProj_eq_proj, Tensor.src_mul, proj_src, one_mul]; exact hSZ.le
      have h1 : (L1.id * v.reduce h A).map (L1.id.src.full * Z) =
          L1.id.map L1.id.src.full * (v.reduce h A).map Z :=
        map_mul_cut (f := L1.id) (g := v.reduce h A) le_rfl hZ_src
      exact h1.trans (by rw [show L1.id.map L1.id.src.full = L1.full from map_id le_rfl])
    refine ⟨hm, ?_⟩
    rw [hm]
    -- Show L1.full * T has same charge as T when T is torsion!
    have htor_red : W.Tor (v.tape h * A) := by
      change W.r (v.tape h * A) = 0; rw [r_mul W, tor_tape v hh, zero_mul]
    have hc_eq : W.charge (L1.full * (v.reduce h A).map Z) = W.charge ((v.reduce h A).map Z) := by
      rw [charge_line_mul v (hred_tgt ▸ map_le_full _ _), tor_cut W htor_red (hred_tgt ▸ map_le_full _ _),
        Cut.len_bot, mul_zero, add_zero]
    rw [hc_eq, charge_reduce_map_sat v hh hSZ hA]
  -- Lower bound: S ⊓ B1 = L1.full * sat(A, Xk ⊓ Y) ≤ U1 ⊓ B1
  have hS_B1 : L1.full * W.sat A (Xk ⊓ Y) ≤ U1 ⊓ B1 := by
    rw [reg_sat_inf W (hreg i.succ) hY]
    refine le_inf ?_ (mul_mono_right inf_le_right)
    exact (mul_mono_right inf_le_left).trans (by rw [hU1_eq]; exact le_sup_right)
  have hq_lo_c := (hq_line (reg_saturated W (reg_inf W (hreg i.succ) hY))).2
  rw [reg_eta_sat W (reg_inf W (hreg i.succ) hY)] at hq_lo_c
  have hT_tor_all : W.Tor (L1 * (v.tape h * A)) := by
    change W.r (L1 * (v.tape h * A)) = 0
    rw [r_mul W, r_mul W, tor_tape v hh, zero_mul, mul_zero]
  have hlo : v.weight * h * len (Xk ⊓ Y) ≤ W.charge (q.map (U1 ⊓ B1)) := by
    rw [← hq_lo_c]
    exact tor_charge_mono W hT_tor_all (map_mono q hS_B1) (hq_tgt ▸ map_le_full q _)
  refine ⟨sub_nonneg.mpr hlo, ?_⟩
  -- Upper bound: q.map (U1 ⊓ B1) ≤ q.map S ⊓ q.map B1
  have hqU1 : q.map U1 = q.map S := by
    have hV_src : V ≤ q.src.full := hV_le_ker.trans (ker_le_full q)
    rw [hU1_eq, Cat.map_sup, (Cat.map_eq_bot_iff hV_src).mpr hV_le_ker, bot_sup_eq]
  have hhi_le : q.map (U1 ⊓ B1) ≤ q.map S ⊓ q.map B1 :=
    (map_inf_le q U1 B1).trans (by rw [hqU1])
  have hc_hi : W.charge (q.map (U1 ⊓ B1)) ≤ W.charge (q.map S ⊓ q.map B1) :=
    tor_charge_mono W hT_tor_all hhi_le (inf_le_left.trans (hq_tgt ▸ map_le_full q _))
  -- Rewrite W.charge (q.map S ⊓ q.map B1) = W.charge (q.map S) + W.charge (q.map B1) - W.charge (q.map S ⊔ q.map B1)
  have hval := W.charge.val (q.map S) (q.map B1)
  have hS_c := (hq_line (reg_saturated W (hreg i.succ))).2
  rw [reg_eta_sat W (hreg i.succ)] at hS_c
  have hB1_c := (hq_line (reg_saturated W hY)).2
  rw [reg_eta_sat W hY] at hB1_c
  have hsup_c := (hq_line (reg_saturated W (reg_sup W (hreg i.succ) hY))).2
  rw [reg_eta_sat W (reg_sup W (hreg i.succ) hY)] at hsup_c
  have hlen_val := len_val Xk Y
  have hmap_sup_eq : q.map S ⊔ q.map B1 = L1.full * (v.reduce h A).map (W.sat A Xk ⊔ W.sat A Y) := by
    rw [(hq_line (reg_saturated W (hreg i.succ))).1, (hq_line (reg_saturated W hY)).1,
      ← Rectangle.mul_sup, ← Cat.map_sup]
  have hsup_sat_eq : q.map (L1.full * W.sat A (Xk ⊔ Y)) = L1.full * (v.reduce h A).map (W.sat A (Xk ⊔ Y)) :=
    (hq_line (reg_saturated W (reg_sup W (hreg i.succ) hY))).1
  have hsat_sub : W.sat A Xk ⊔ W.sat A Y ≤ W.sat A (Xk ⊔ Y) :=
    (sat_le_iff W (reg_saturated W (reg_sup W (hreg i.succ) hY))
      (sup_le (reg_sat_le W (hreg i.succ)) (reg_sat_le W hY))).mpr
      (by rw [map_cut_sup W.η, reg_eta_sat W (hreg i.succ), reg_eta_sat W hY, reg_eta_sat W (reg_sup W (hreg i.succ) hY)])
  have hgap_eq : W.charge (q.map (L1.full * W.sat A (Xk ⊔ Y))) - W.charge (q.map S ⊔ q.map B1) =
      W.charge.gap ((v.reduce h A).map (W.sat A (Xk ⊔ Y))) ((v.reduce h A).map (W.sat A Xk ⊔ W.sat A Y)) := by
    rw [hsup_sat_eq, hmap_sup_eq, charge_line_mul v (hred_tgt ▸ map_le_full _ _), charge_line_mul v (hred_tgt ▸ map_le_full _ _)]
    have htor_red : W.Tor (v.tape h * A) := by
      change W.r (v.tape h * A) = 0; rw [r_mul W, tor_tape v hh, zero_mul]
    rw [tor_cut W htor_red (hred_tgt ▸ map_le_full _ _), tor_cut W htor_red (hred_tgt ▸ map_le_full _ _), Cut.len_bot,
      mul_zero, add_zero, add_zero]
    rw [Charge.gap, inf_eq_right.mpr (map_mono (v.reduce h A) hsat_sub)]
  have hlv := congrArg (v.weight * h * ·) hlen_val
  linarith [hlv]

end Conjectures.Bsd.TiltFresh.Excess
