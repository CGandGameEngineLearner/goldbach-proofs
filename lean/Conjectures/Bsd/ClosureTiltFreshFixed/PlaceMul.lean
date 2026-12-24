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
import Conjectures.Bsd.ClosureTiltFreshFixed.PlaceExcess

/-!
Global excess bounds (positivity, Lipschitz, freshness via CRT) and tensor
multiplicativity `modAt_mul` for `Conjectures.Bsd.ClosureTiltFreshFixed`.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.Mul

open Filter Topology
open scoped BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.ShaFiniteness.F (atCut atCut_le)
open Conjectures.Bsd.TiltFresh.Cat Conjectures.Bsd.TiltFresh.CohH
open Conjectures.Bsd.TiltFresh.Geom Conjectures.Bsd.TiltFresh.Mod
open Conjectures.Bsd.TiltFresh.Walk Conjectures.Bsd.TiltFresh.Excess
open scoped Classical

variable {W : Coh} [W.Strict] [W.Metric]

/-- Excess of `modAt v s hs A g` relative to the linear tilt by `x`. -/
def excessAt (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    {x : (W.η.ob A).Flag} (g : SGrid x) (Y : W.G.Cut) : ℝ :=
  W.deg (modAt v s hs A g) Y - W.deg A Y -
    v.weight * s * pair x (indic ((W.η.ob A).full.bound Y))

theorem excessAt_bounds (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (h0 : anchor 0 ≤ x) (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i)))
    {Y : W.G.Cut} (hY : W.Reg A Y) :
    0 ≤ excessAt v s hs A g Y ∧
    excessAt v s hs A g Y ≤
      ∑ i : Fin g.n,
        W.charge.gap
          ((v.reduce (s * (g.val i.succ - g.val i.castSucc)) A).map (W.sat A (x.atCut (g.val i.succ) ⊔ Y)))
          ((v.reduce (s * (g.val i.succ - g.val i.castSucc)) A).map (W.sat A (x.atCut (g.val i.succ)) ⊔ W.sat A Y)) := by
  have hdeg := deg_cutSeq_eq v s hs A hA g hreg (Fin.last g.n) hY
  have hpair : pair x (indic ((W.η.ob A).full.bound Y)) =
      ∑ i : Fin g.n, (g.val i.succ - g.val i.castSucc) * len (x.atCut (g.val i.succ) ⊓ Y) := by
    have hp := g.pair_ind_eq h0 ((W.η.ob A).full.bound Y)
    refine hp.trans (Finset.sum_congr rfl fun i _ => ?_)
    have hinf : (cut x (g.val i.succ) ⊓ (W.η.ob A).full.bound Y : Set.Iic (W.η.ob A).full).1 =
        x.atCut (g.val i.succ) ⊓ Y := by
      change x.atCut (g.val i.succ) ⊓ (Y ⊓ (W.η.ob A).full) = _; rw [inf_eq_left.mpr hY.le]
    exact congrArg ((g.val i.succ - g.val i.castSucc) * ·) (congrArg len hinf)
  let φ (k : Fin (g.n + 1)) := W.charge (cutSeq v s hs A g k ⊓ (v.line (s * g.val k)).full * W.sat A Y)
  have hφ0 : φ 0 = W.deg A Y := by
    dsimp [φ]
    rw [show s * g.val 0 = 0 by rw [g.zero_eq, mul_zero], v.zero,
      Rectangle.full_one, one_mul, one_mul, inf_eq_right.mpr (reg_sat_le W hY)]; rfl
  have htelescope : ∀ m : ℕ, (hm : m ≤ g.n) →
      φ ⟨m, by omega⟩ - φ 0 -
        v.weight * s * (∑ i : Fin g.n, if i.val < m then
          (g.val i.succ - g.val i.castSucc) * len (x.atCut (g.val i.succ) ⊓ Y) else 0) =
      ∑ i : Fin g.n, if i.val < m then
        (φ i.succ - φ i.castSucc) -
          v.weight * (s * (g.val i.succ - g.val i.castSucc)) * len (x.atCut (g.val i.succ) ⊓ Y)
      else 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      let i : Fin g.n := ⟨m, hm⟩
      have hi := ih (Nat.le_of_succ_le hm)
      have hupd : ∀ (F : Fin g.n → ℝ),
          (∑ j : Fin g.n, if j.val < m + 1 then F j else 0) =
          (∑ j : Fin g.n, if j.val < m then F j else 0) + F i := fun F => by
        have hsingle : F i = ∑ j : Fin g.n, if j = i then F j else 0 := by simp
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : j.val < m
        · have hne : j ≠ i := fun he => by rw [he] at h1; exact lt_irrefl m h1
          simp [h1, Nat.lt_succ_of_lt h1, hne]
        · by_cases h2 : j = i
          · subst h2; simp [i]
          · have h3 : ¬ j.val < m + 1 := fun h => h2 (Fin.ext (by dsimp [i]; omega))
            simp [h1, h2, h3]
      rw [hupd, hupd]
      change φ i.succ - φ 0 - _ = _
      have hi' : φ i.castSucc - φ 0 -
          v.weight * s * (∑ j : Fin g.n, if j.val < m then
            (g.val j.succ - g.val j.castSucc) * len (x.atCut (g.val j.succ) ⊓ Y) else 0) =
        ∑ j : Fin g.n, if j.val < m then
          (φ j.succ - φ j.castSucc) -
            v.weight * (s * (g.val j.succ - g.val j.castSucc)) * len (x.atCut (g.val j.succ) ⊓ Y)
        else 0 := hi
      have hmul_assoc : v.weight * s * ((g.val i.succ - g.val i.castSucc) * len (x.atCut (g.val i.succ) ⊓ Y)) =
          v.weight * (s * (g.val i.succ - g.val i.castSucc)) * len (x.atCut (g.val i.succ) ⊓ Y) := by ring
      linarith [hi', hmul_assoc]
  have heq : excessAt v s hs A g Y =
      ∑ i : Fin g.n, ((φ i.succ - φ i.castSucc) -
        v.weight * (s * (g.val i.succ - g.val i.castSucc)) * len (x.atCut (g.val i.succ) ⊓ Y)) := by
    unfold excessAt modAt
    rw [hdeg, hpair, ← hφ0]
    simpa [Fin.last] using htelescope g.n le_rfl
  rw [heq]
  refine ⟨Finset.sum_nonneg fun i _ => (deg_cutSeq_step v s hs A hA h0 g hreg i hY).1,
          Finset.sum_le_sum fun i _ => (deg_cutSeq_step v s hs A hA h0 g hreg i hY).2⟩

theorem excessAt_nonneg (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (h0 : anchor 0 ≤ x) (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i))) {Y : W.G.Cut} (hY : W.Reg A Y) :
    0 ≤ excessAt v s hs A g Y :=
  (excessAt_bounds v s hs A hA h0 g hreg hY).1

theorem excessAt_inc (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (h0 : anchor 0 ≤ x) (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i)))
    {Y₁ Y₂ : W.G.Cut} (hY₁ : W.Reg A Y₁) (hY₂ : W.Reg A Y₂) (hle : Y₁ ≤ Y₂) :
    |excessAt v s hs A g Y₂ - excessAt v s hs A g Y₁| ≤
      v.weight * s * g.val (Fin.last g.n) * (len Y₂ - len Y₁) := by
  let L := v.line (s * g.val (Fin.last g.n))
  let U := cutSeq v s hs A g (Fin.last g.n)
  let B1 := L.full * W.sat A Y₁
  let B2 := L.full * W.sat A Y₂
  have hB12 : B1 ≤ B2 := mul_mono_right (reg_sat_mono W hY₁ hY₂ hle)
  have hB2 : B2 ≤ (L * A).full := mul_le_full_cut le_rfl (reg_sat_le W hY₂)
  have hU : U ≤ (L * A).full := cutSeq_le_full v s hs A hA g hreg _
  have hd1 := deg_cutSeq_eq v s hs A hA g hreg (Fin.last g.n) hY₁
  have hd2 := deg_cutSeq_eq v s hs A hA g hreg (Fin.last g.n) hY₂
  -- Modularity: charge(U ⊓ B2) - charge(U ⊓ B1) ≤ charge(B2) - charge(B1)
  have hval := W.charge.val (U ⊓ B2) B1
  have hinf_eq : (U ⊓ B2) ⊓ B1 = U ⊓ B1 := by rw [inf_assoc, inf_eq_right.mpr hB12]
  have hsup_le : (U ⊓ B2) ⊔ B1 ≤ B2 := sup_le inf_le_right hB12
  have hη_eq : W.η.cut ((U ⊓ B2) ⊔ B1) = W.η.cut B2 := by
    apply le_antisymm (map_cut_mono W.η hsup_le)
    rw [map_cut_sup W.η, map_cut_inf W.η hU hB2, cutSeq_eta_full v s hs A hA g hreg _,
      inf_eq_right.mpr (map_cut_le_full W.η hB2)]
    exact le_sup_left
  have hsup_c := charge_le W hsup_le hB2 hη_eq
  have hup_deg : W.charge (U ⊓ B2) - W.charge (U ⊓ B1) ≤ W.charge B2 - W.charge B1 := by
    rw [hinf_eq] at hval; linarith
  -- Lower bound: charge(U ⊓ B2) - charge(U ⊓ B1) ≥ charge(sat Y₂) - charge(sat Y₁)
  have hlo_deg : W.deg A Y₂ - W.deg A Y₁ ≤ W.charge (U ⊓ B2) - W.charge (U ⊓ B1) := by
    let ι0 := lineIncl v (mul_nonneg hs (g.nonneg (Fin.last g.n))) * A.id
    have hι0_on : Arr.On ι0 A (L * A) := by
      have := on_mul (lineIncl_on v (mul_nonneg hs (g.nonneg (Fin.last g.n)))) (on_id A)
      rwa [v.zero, one_mul] at this
    have hι0_le : ι0.im ≤ U := cutSeq_contains_base v s hs A hA g hreg _
    have hinf_ι : ∀ (Z : W.G.Cut) (hZ : W.Reg A Z),
        ι0.im ⊓ (L.full * W.sat A Z) = ι0.map (W.sat A Z) := fun Z hZ => by
      have := exchange_mono_flat (lineIncl_on v (mul_nonneg hs (g.nonneg (Fin.last g.n))))
        (lineIncl_mono v _) (bundle_line v _).flat (bundle_line v _).flat
        (reg_sat_le W hZ) (reg_saturated W hZ).bundle.flat
      rwa [v.zero, Rectangle.full_one, one_mul, ← im_mul_id] at this
    have hv := W.charge.val (U ⊓ B2) (ι0.map (W.sat A Y₂))
    have hι1_le : ι0.map (W.sat A Y₁) ≤ U ⊓ B1 := by
      refine le_inf ((map_le_im ι0 (by rw [hι0_on.src]; exact reg_sat_le W hY₁)).trans hι0_le) ?_
      rw [← hinf_ι Y₁ hY₁]; exact inf_le_right
    have hι2_le : ι0.map (W.sat A Y₂) ≤ U ⊓ B2 := by
      refine le_inf ((map_le_im ι0 (by rw [hι0_on.src]; exact reg_sat_le W hY₂)).trans hι0_le) ?_
      rw [← hinf_ι Y₂ hY₂]; exact inf_le_right
    have hval2 := W.charge.val (U ⊓ B1) (ι0.map (W.sat A Y₂))
    have hsup2 : (U ⊓ B1) ⊔ ι0.map (W.sat A Y₂) ≤ U ⊓ B2 := sup_le (inf_le_inf_left U hB12) hι2_le
    have hη2 : W.η.cut ((U ⊓ B1) ⊔ ι0.map (W.sat A Y₂)) = W.η.cut (U ⊓ B2) := by
      apply le_antisymm (map_cut_mono W.η hsup2)
      rw [map_cut_sup W.η, map_cut_inf W.η hU hB2, cutSeq_eta_full v s hs A hA g hreg _,
        inf_eq_right.mpr (map_cut_le_full W.η hB2)]
      refine le_trans ?_ le_sup_right
      have hι_eta : W.η.arr ι0 = (W.η.ob A).id := by
        rw [map_arr_mul W.η, eta_lineIncl, map_arr_id W.η, eta_line v, ← id_mul, one_mul]
      rw [map_cut_map W.η ι0 (by rw [hι0_on.src]; exact reg_sat_le W hY₂), hι_eta,
        reg_eta_sat W hY₂, map_id hY₂.le]
      have hm : B2 = (L.id * A.incl (W.sat A Y₂)).im := by
        rw [Arr.im, Tensor.src_mul, Rectangle.full_mul,
          map_mul_cut (f := L.id) (g := A.incl (W.sat A Y₂)) le_rfl le_rfl,
          show L.id.src = L from rfl, show (A.incl (W.sat A Y₂)).src = A.sub (W.sat A Y₂) from rfl,
          map_id le_rfl, map_incl_full (reg_sat_le W hY₂)]
      rw [hm, map_cut_im W.η, map_arr_mul W.η, map_arr_id W.η, eta_line v,
        im_id_mul, Rectangle.full_one, one_mul, ← map_cut_im W.η, incl_im (reg_sat_le W hY₂),
        reg_eta_sat W hY₂]
    have hinf2 : (U ⊓ B1) ⊓ ι0.map (W.sat A Y₂) = ι0.map (W.sat A Y₁) := by
      have hm_ι : ι0.Mono := flat_mono hA.flat (lineIncl_mono v _)
      calc (U ⊓ B1) ⊓ ι0.map (W.sat A Y₂)
          = B1 ⊓ (U ⊓ ι0.map (W.sat A Y₂)) := by ac_rfl
        _ = B1 ⊓ ι0.map (W.sat A Y₂) := by rw [inf_eq_right.mpr (hι2_le.trans inf_le_left)]
        _ = B1 ⊓ (ι0.im ⊓ B2) := by rw [hinf_ι Y₂ hY₂]
        _ = ι0.im ⊓ B1 := by rw [← inf_assoc, inf_comm B1 ι0.im, inf_assoc, inf_eq_left.mpr hB12]
        _ = ι0.map (W.sat A Y₁) := hinf_ι Y₁ hY₁
    have hc_sup2 := charge_le W hsup2 (inf_le_left.trans hU) hη2
    have hcm : ∀ Z, Z ≤ A.full → W.charge (ι0.map Z) = W.charge Z := fun Z hZ =>
      charge_map_mono W.charge (flat_mono hA.flat (lineIncl_mono v _)) (by rw [hι0_on.src]; exact hZ)
    rw [hinf2, hcm _ (reg_sat_le W hY₁), hcm _ (reg_sat_le W hY₂)] at hval2
    unfold Coh.deg; linarith
  have hB1_c := charge_line_mul v (t := s * g.val (Fin.last g.n)) (reg_sat_le W hY₁)
  have hB2_c := charge_line_mul v (t := s * g.val (Fin.last g.n)) (reg_sat_le W hY₂)
  rw [reg_eta_sat W hY₁] at hB1_c; rw [reg_eta_sat W hY₂] at hB2_c
  -- Pair increment: 0 ≤ pair x (ind Y₂) - pair x (ind Y₁) ≤ g.last * (len Y₂ - len Y₁)
  have hpair_eq : ∀ Z : W.G.Cut, Z ≤ (W.η.ob A).full →
      pair x (indic ((W.η.ob A).full.bound Z)) =
        ∑ i : Fin g.n, (g.val i.succ - g.val i.castSucc) * len (x.atCut (g.val i.succ) ⊓ Z) := fun Z hZ => by
    refine (g.pair_ind_eq h0 ((W.η.ob A).full.bound Z)).trans (Finset.sum_congr rfl fun i _ => ?_)
    have hinf : (cut x (g.val i.succ) ⊓ (W.η.ob A).full.bound Z : Set.Iic (W.η.ob A).full).1 =
        x.atCut (g.val i.succ) ⊓ Z := by
      change x.atCut (g.val i.succ) ⊓ (Z ⊓ (W.η.ob A).full) = _; rw [inf_eq_left.mpr hZ]
    exact congrArg ((g.val i.succ - g.val i.castSucc) * ·) (congrArg len hinf)
  have hpair_lo : 0 ≤ pair x (indic ((W.η.ob A).full.bound Y₂)) - pair x (indic ((W.η.ob A).full.bound Y₁)) := by
    rw [hpair_eq Y₂ hY₂.le, hpair_eq Y₁ hY₁.le, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ => by
      have : len (x.atCut (g.val i.succ) ⊓ Y₁) ≤ len (x.atCut (g.val i.succ) ⊓ Y₂) :=
        len_mono (inf_le_inf_left _ hle)
      nlinarith [g.jump_pos i]
  have hpair_hi : pair x (indic ((W.η.ob A).full.bound Y₂)) - pair x (indic ((W.η.ob A).full.bound Y₁)) ≤
      g.val (Fin.last g.n) * (len Y₂ - len Y₁) := by
    rw [hpair_eq Y₂ hY₂.le, hpair_eq Y₁ hY₁.le, ← Finset.sum_sub_distrib]
    have hsum_j : ∑ i : Fin g.n, (g.val i.succ - g.val i.castSucc) = g.val (Fin.last g.n) := by
      have ht : ∀ r : ℕ, (hr : r ≤ g.n) →
          (∑ i : Fin g.n, if i.val < r then g.val i.succ - g.val i.castSucc else 0) =
            g.val ⟨r, by omega⟩ - g.val 0 := fun r hr => by
        induction r with
        | zero => simp
        | succ r ihr =>
          let idx : Fin g.n := ⟨r, hr⟩
          have hstep : (∑ j : Fin g.n, if j.val < r + 1 then g.val j.succ - g.val j.castSucc else 0) =
              (∑ j : Fin g.n, if j.val < r then g.val j.succ - g.val j.castSucc else 0) +
              (g.val idx.succ - g.val idx.castSucc) := by
            have hsingle : g.val idx.succ - g.val idx.castSucc =
                ∑ j : Fin g.n, if j = idx then g.val j.succ - g.val j.castSucc else 0 := by simp
            rw [hsingle, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h1 : j.val < r
            · have hne : j ≠ idx := fun he => by rw [he] at h1; exact lt_irrefl r h1
              simp [h1, Nat.lt_succ_of_lt h1, hne]
            · by_cases h2 : j = idx
              · subst h2; simp [idx]
              · have h3 : ¬ j.val < r + 1 := fun h => h2 (Fin.ext (by dsimp [idx]; omega))
                simp [h1, h2, h3]
          rw [hstep, ihr (Nat.le_of_succ_le hr)]; dsimp [idx]; ring
      have := ht g.n le_rfl; simpa [g.zero_eq, Fin.last] using this
    calc ∑ i : Fin g.n, ((g.val i.succ - g.val i.castSucc) * len (x.atCut (g.val i.succ) ⊓ Y₂) -
            (g.val i.succ - g.val i.castSucc) * len (x.atCut (g.val i.succ) ⊓ Y₁))
        ≤ ∑ i : Fin g.n, (g.val i.succ - g.val i.castSucc) * (len Y₂ - len Y₁) :=
          Finset.sum_le_sum fun i _ => by
            have hlv := len_val (x.atCut (g.val i.succ) ⊓ Y₂) Y₁
            have hinf' : (x.atCut (g.val i.succ) ⊓ Y₂) ⊓ Y₁ = x.atCut (g.val i.succ) ⊓ Y₁ := by
              rw [inf_assoc, inf_eq_right.mpr hle]
            have hsup' : (x.atCut (g.val i.succ) ⊓ Y₂) ⊔ Y₁ ≤ Y₂ := sup_le inf_le_right hle
            have hdiff : len (x.atCut (g.val i.succ) ⊓ Y₂) - len (x.atCut (g.val i.succ) ⊓ Y₁) ≤ len Y₂ - len Y₁ := by
              rw [hinf'] at hlv; linarith [len_mono hsup']
            nlinarith [g.jump_pos i]
      _ = g.val (Fin.last g.n) * (len Y₂ - len Y₁) := by rw [← Finset.sum_mul, hsum_j]
  have hvs_nn : 0 ≤ v.weight * s := mul_nonneg v.pos.le hs
  have hp1 := mul_le_mul_of_nonneg_left hpair_lo hvs_nn
  have hp2 := mul_le_mul_of_nonneg_left hpair_hi hvs_nn
  have hB_diff : W.charge B2 - W.charge B1 =
      (W.deg A Y₂ - W.deg A Y₁) + v.weight * s * g.val (Fin.last g.n) * (len Y₂ - len Y₁) := by
    unfold Coh.deg; linarith [hB1_c, hB2_c]
  unfold excessAt modAt
  rw [hd1, hd2, abs_le]
  constructor <;> linarith [hup_deg, hlo_deg, hB_diff, hp1, hp2]

theorem excessAt_lip (v : W.Place) (s : ℝ) (hs : 0 ≤ s) (A : W.C.Ob)
    (hA : W.Bundle A) {x : (W.η.ob A).Flag} (h0 : anchor 0 ≤ x) (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i)))
    {Y₁ Y₂ : W.G.Cut} (hY₁ : W.Reg A Y₁) (hY₂ : W.Reg A Y₂) :
    |excessAt v s hs A g Y₁ - excessAt v s hs A g Y₂| ≤
      v.weight * s * g.val (Fin.last g.n) * dist Y₁ Y₂ := by
  have hi := reg_inf W hY₁ hY₂
  have h1 := excessAt_inc v s hs A hA h0 g hreg hi hY₁ inf_le_left
  have h2 := excessAt_inc v s hs A hA h0 g hreg hi hY₂ inf_le_right
  calc |excessAt v s hs A g Y₁ - excessAt v s hs A g Y₂|
      ≤ |excessAt v s hs A g Y₁ - excessAt v s hs A g (Y₁ ⊓ Y₂)| +
        |excessAt v s hs A g (Y₁ ⊓ Y₂) - excessAt v s hs A g Y₂| := abs_sub_le _ _ _
    _ = |excessAt v s hs A g Y₁ - excessAt v s hs A g (Y₁ ⊓ Y₂)| +
        |excessAt v s hs A g Y₂ - excessAt v s hs A g (Y₁ ⊓ Y₂)| := by
          rw [abs_sub_comm (excessAt v s hs A g (Y₁ ⊓ Y₂))]
    _ ≤ v.weight * s * g.val (Fin.last g.n) * (len Y₁ - len (Y₁ ⊓ Y₂)) +
        v.weight * s * g.val (Fin.last g.n) * (len Y₂ - len (Y₁ ⊓ Y₂)) := add_le_add h1 h2
    _ = v.weight * s * g.val (Fin.last g.n) * dist Y₁ Y₂ := by
          rw [Cut.dist_eq, d1_eq, HeckeWeil.AR.gap, HeckeWeil.AR.gap, inf_comm Y₂ Y₁]; ring

theorem tendsto_zero_of_sum_le {a : ℕ → ℝ} (hnn : ∀ i, 0 ≤ a i) {C : ℝ}
    (hb : ∀ s : Finset ℕ, ∑ i ∈ s, a i ≤ C) :
    Tendsto a atTop (𝓝 0) :=
  (summable_of_sum_le hnn hb).tendsto_atTop_zero

theorem excessAt_fresh {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
    (s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i) (A : W.C.Ob) (hA : W.Bundle A)
    {x : (W.η.ob A).Flag} (h0 : anchor 0 ≤ x) (g : SGrid x)
    (hreg : ∀ i, W.Reg A (x.atCut (g.val i)))
    {Y : W.G.Cut} (hY : W.Reg A Y) :
    Tendsto (fun i => excessAt (v i) (s i) (hs i) A g Y) atTop (𝓝 0) := by
  refine squeeze_zero (fun i => excessAt_nonneg (v i) (s i) (hs i) A hA h0 g hreg hY)
    (fun i => (excessAt_bounds (v i) (s i) (hs i) A hA h0 g hreg hY).2) ?_
  rw [show (0 : ℝ) = ∑ _k : Fin g.n, (0 : ℝ) by simp]
  refine tendsto_finsetSum Finset.univ fun (k : Fin g.n) (_ : k ∈ Finset.univ) => by
    let Xk := x.atCut (g.val k.succ)
    let U := W.sat A (Xk ⊔ Y)
    let K := W.sat A Xk ⊔ W.sat A Y
    have hK_le : K ≤ U := (sat_le_iff W (reg_saturated W (reg_sup W (hreg k.succ) hY))
      (sup_le (reg_sat_le W (hreg k.succ)) (reg_sat_le W hY))).mpr
      (by rw [map_cut_sup W.η, reg_eta_sat W (hreg k.succ), reg_eta_sat W hY,
        reg_eta_sat W (reg_sup W (hreg k.succ) hY)])
    have hη_eq : W.η.cut K = W.η.cut U := by
      rw [map_cut_sup W.η, reg_eta_sat W (hreg k.succ), reg_eta_sat W hY,
        reg_eta_sat W (reg_sup W (hreg k.succ) hY)]
    refine tendsto_zero_of_sum_le (C := W.charge U - W.charge K) (fun i => ?_) (fun S => ?_)
    · have htor : W.Tor ((v i).tape (s i * (g.val k.succ - g.val k.castSucc)) * A) := by
        change W.r _ = 0; rw [r_mul W, tor_tape (v i) (mul_nonneg (hs i) (g.jump_pos k).le), zero_mul]
      have hrt : ((v i).reduce (s i * (g.val k.succ - g.val k.castSucc)) A).tgt =
          (v i).tape (s i * (g.val k.succ - g.val k.castSucc)) * A := by
        rw [Coh.Place.reduce, tapeProj_eq_proj, Tensor.tgt_mul, tape_eq_quot]; rfl
      rw [show ∀ a b : W.C.Cut, W.charge.gap a b = W.charge a - W.charge (a ⊓ b) from fun _ _ => rfl, sub_nonneg]
      exact tor_charge_mono W htor inf_le_left (hrt ▸ map_le_full _ _)
    · exact sum_gap_map_le W S
        (fun i => (v i).reduce (s i * (g.val k.succ - g.val k.castSucc)) A)
        (fun i _ => by simp [Coh.Place.reduce, tapeProj_eq_proj, Tensor.src_mul, proj_src]; rfl)
        (fun i _ j _ hne J hJ => coprime_crt (v i) (fresh hne)
          (mul_nonneg (hs i) (g.jump_pos k).le) (mul_nonneg (hs j) (g.jump_pos k).le) hA hJ)
        (reg_sat_le W (reg_sup W (hreg k.succ) hY)) hK_le hη_eq (fun _ _ => le_rfl)

end Conjectures.Bsd.TiltFresh.Mul
