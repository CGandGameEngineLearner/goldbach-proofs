import Conjectures.Bsd.ClosureStFinishService.CohSpec
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-
Local losses, isogenies, reduction defects, CRT/sum bounds, and shortfall.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C03/Loc/Loss/{Defs,Basic,Defect,Equality,Generic,CRT,Sum}, C04/Slot/Shortfall.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.LocalAux

open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ### Core definitions -/

def cohLoss (W : Coh) (f : W.C.Arr) : ℝ :=
  W.deg f.src (W.η.arr f).ker + W.deg f.tgt (W.η.arr f).im - W.d f.src

def cohCutLoss (W : Coh) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  W.deg f.src (X ⊓ (W.η.arr f).comap Y)
    + W.deg f.tgt ((W.η.arr f).map X ⊔ Y)
    - W.deg f.src X - W.deg f.tgt Y

structure CohIsogeny (W : Coh) (A B : W.C.Ob) (f : W.C.Arr) : Prop where
  source : W.Bundle A
  target : W.Bundle B
  on : Arr.On f A B
  generic : (W.η.arr f).Iso

def placeDefect {W : Coh} (v : W.Place) (h : ℝ) (f : W.C.Arr) : ℝ :=
  v.weight * h * len (W.η.arr f) - W.charge (v.redArr h f).im

def placeCutDefect {W : Coh} (v : W.Place) (h : ℝ) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  v.weight * h * gap ((W.η.arr f).map X) Y
    - W.charge.gap ((v.redArr h f).map (v.spec h f.src X)) (v.spec h f.tgt Y)

def placeTotalDefect {W : Coh} (v : W.Place) (f : W.C.Arr) : ℝ :=
  ⨆ h : Set.Ici (0 : ℝ), placeDefect v h f

def placeTotalCutDefect {W : Coh} (v : W.Place) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  ⨆ h : Set.Ici (0 : ℝ), placeCutDefect v h f X Y

def placeShortfall {W : Coh} (v : W.Place) (h : ℝ) (f : W.C.Arr) : ℝ :=
  W.d (v.red h f.tgt) - W.charge (v.redArr h f).im

/-! ### Loss and cutLoss basics -/

section LossBasic
variable (W : Coh) [W.Strict] {A B D : W.C.Ob} {f g : W.C.Arr} {X X' Y Y' Z : W.G.Cut}

theorem cohLoss_eq (hf : Arr.On f A B) :
    cohLoss W f = W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im - W.d A := by
  rw [cohLoss, hf.src, hf.tgt]

theorem cohCutLoss_eq (hf : Arr.On f A B) (X Y : W.G.Cut) :
    cohCutLoss W f X Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.deg B ((W.η.arr f).map X ⊔ Y) -
        W.deg A X - W.deg B Y := by
  rw [cohCutLoss, hf.src, hf.tgt]

theorem cohLoss_nonneg (hf : Arr.On f A B) (hb : W.Bundle B) : 0 ≤ cohLoss W f := by
  rw [cohLoss_eq W hf]
  exact sub_nonneg.mpr (deg_ker_im hf hb)

theorem cohLoss_eq_sub (hf : Arr.On f A B) (hb : W.Bundle B) :
    cohLoss W f = W.deg B (W.η.arr f).im - W.charge f.im := by
  have e : W.charge f.im + W.charge f.ker = W.d A := hf.src ▸ charge_arr_add_ker W.charge f
  rw [cohLoss_eq W hf, Coh.deg, bundle_sat_ker hb hf, ← e]
  linarith

theorem cohLoss_eq_zero (hf : Arr.On f A B) (hb : W.Bundle B) :
    cohLoss W f = 0 ↔ W.Saturated B f.im := by
  rw [cohLoss_eq_sub W hf hb, sub_eq_zero]
  constructor
  · intro e
    exact sat_eq_of_le W (hf.tgt ▸ f.im_le_full) (cut_imT W.η f) e.le ▸
      reg_saturated (bundle_reg_im hb hf.tgt)
  · intro h
    exact saturated_deg_eq h (cut_imT W.η f)

theorem cohLoss_of_epi (hf : Arr.On f A B) (hb : W.Bundle B) (he : f.Epi) :
    cohLoss W f = 0 :=
  (cohLoss_eq_zero W hf hb).mpr (by rw [he, hf.tgt]; exact saturated_full W B)

theorem cohLoss_of_mono (hf : Arr.On f A B) (hb : W.Bundle B) (hm : f.Mono) :
    cohLoss W f = W.deg B (W.η.arr f).im - W.d A := by
  rw [cohLoss_eq_sub W hf hb, d_im W hf.src hm]

theorem cohLoss_of_eta_epi (hf : Arr.On f A B) (he : (W.η.arr f).Epi) :
    cohLoss W f = W.deg A (W.η.arr f).ker + W.d B - W.d A := by
  rw [cohLoss_eq W hf, he, W.η.tgt_arr, hf.tgt, deg_full]

theorem cohCutLoss_nonneg (hf : Arr.On f A B) (hx : W.Reg A X) (hy : W.Reg B Y) :
    0 ≤ cohCutLoss W f X Y := by
  rw [cohCutLoss_eq W hf, sup_comm, sub_sub]
  exact sub_nonneg.mpr (map_supermod hf hx hy)

theorem cohCutLoss_eq_sub (hf : Arr.On f A B) (hx : W.Reg A X) (hy : W.Reg B Y) :
    cohCutLoss W f X Y =
      W.deg B ((W.η.arr f).map X ⊔ Y) - W.charge (f.map (W.sat A X) ⊔ W.sat B Y) := by
  have hb := map_balance hf hx hy
  rw [cohCutLoss_eq W hf, sup_comm (f.map _)]
  linarith

theorem cohCutLoss_full_bot (hf : Arr.On f A B) (hb : W.Bundle B) :
    cohCutLoss W f (W.η.ob A).full ⊥ = cohLoss W f := by
  rw [cohCutLoss_eq W hf, bundle_deg_bot hb, deg_full, sub_zero, Arr.comap_bot,
      Arr.map_full (by rw [W.η.src_arr, hf.src]), sup_bot_eq,
      inf_eq_right.mpr ((cut_kerT W.η f).symm ▸ (cut_mono W.η (hf.src ▸ f.ker_le_full)).trans_eq (cut_fullT W.η A)),
      cohLoss_eq W hf]

theorem cohCutLoss_split (hx : X ≤ (W.η.ob f.src).full) (h : Y ≤ Y')
    (h' : Y' ≤ (W.η.arr f).map X ⊔ Y) :
    cohCutLoss W f X Y =
      cohCutLoss W f (X ⊓ (W.η.arr f).comap Y') Y + cohCutLoss W f X Y' := by
  have hm : (W.η.arr f).map X ⊔ Y' = (W.η.arr f).map X ⊔ Y :=
    le_antisymm (sup_le le_sup_left h') (sup_le_sup_left h _)
  have hmc : (W.η.arr f).map (X ⊓ (W.η.arr f).comap Y') = (W.η.arr f).map X ⊓ Y' :=
    cut_inf_map_comap (W.η.arr f) (W.η.src_arr f ▸ hx) Y'
  unfold cohCutLoss
  rw [inf_assoc, inf_eq_right.mpr ((W.η.arr f).comap_mono h), hm, hmc,
      show ((W.η.arr f).map X ⊓ Y') ⊔ Y = Y' by
        rw [sup_comm, ← sup_inf_assoc_of_le _ h, sup_comm Y, inf_eq_right.mpr h']]
  ring

omit [W.Strict] in
theorem cohIsogeny_mono {W : Coh} {A B : W.C.Ob} {f : W.C.Arr} (h : CohIsogeny W A B f) :
    f.Mono := by
  refine (W.bundle_iff A).mp h.source (h.on.src ▸ f.ker_le_full) ?_
  rw [cut_kerT W.η, h.generic.1]

theorem cohIsogeny_loss {W : Coh} [W.Strict] {A B : W.C.Ob} {f : W.C.Arr} (h : CohIsogeny W A B f) :
    cohLoss W f = W.d B - W.d A := by
  rw [cohLoss_of_mono W h.on h.target (cohIsogeny_mono h), h.generic.2,
      W.η.tgt_arr, h.on.tgt, deg_full]

end LossBasic

/-! ### Place defects and cut defects -/

section Defects
variable {W : Coh} [W.Strict] (v : W.Place) {A B : W.C.Ob} {f : W.C.Arr}
  {X Y : W.G.Cut} {h k : ℝ}

theorem placeCutDefect_eq (h : ℝ) (hf : Arr.On f A B) (X Y : W.G.Cut) :
    placeCutDefect v h f X Y =
      v.weight * h * gap ((W.η.arr f).map X) Y
        - W.charge.gap ((v.redArr h f).map (v.spec h A X)) (v.spec h B Y) := by
  rw [placeCutDefect, hf.src, hf.tgt]

theorem placeCutDefect_eq_sup (hp : 0 ≤ h) (hf : Arr.On f A B) (a : v.Dom A X) (b : v.Dom B Y) :
    placeCutDefect v h f X Y =
      W.charge (v.spec h B ((W.η.arr f).map X ⊔ Y)) -
        W.charge ((v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y) := by
  rw [placeCutDefect_eq v h hf, gap_eq_sup, mul_sub, charge_gap_eq_sup,
      dom_charge_spec b hp, dom_charge_spec (dom_sup (dom_map a b.bundle hf) b) hp]
  ring

theorem placeCutDefect_sup_le (hp : 0 ≤ h) (hf : Arr.On f A B) (a : v.Dom A X) (b : v.Dom B Y) :
    (v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y ≤
      v.spec h B ((W.η.arr f).map X ⊔ Y) :=
  (sup_le_sup (dom_map_spec_le a hp b.bundle hf) le_rfl).trans
    (dom_le_spec_sup (dom_map a b.bundle hf) hp b)

theorem placeCutDefect_eq_inf (hp : 0 ≤ h) (hf : Arr.On f A B) (a : v.Dom A X) (b : v.Dom B Y) :
    placeCutDefect v h f X Y =
      W.charge (v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y)) -
        W.charge (v.spec h A (X ⊓ (W.η.arr f).comap Y)) := by
  have h1 := charge_gap_map W.charge (v.redArr h f)
    ((src_redArr v h f).symm ▸ (hf.src.symm ▸ dom_spec_le a hp)) (v.spec h B Y)
  have h2 : gap ((W.η.arr f).map X) Y = len X - len (X ⊓ (W.η.arr f).comap Y) := by
    let g := W.η.arr f
    have hX : X ≤ g.src.full := by rw [W.η.src_arr, hf.src]; exact a.le
    have hmc : g.map (X ⊓ g.comap Y) = g.map X ⊓ Y := cut_inf_map_comap g hX Y
    have h1g : len (g.map X) = len X - len (X ⊓ g.ker) := by
      have := Arr.len_map hX; rw [gap] at this; exact this
    have h2g : len (g.map (X ⊓ g.comap Y)) = len (X ⊓ g.comap Y) - len ((X ⊓ g.comap Y) ⊓ g.ker) := by
      have := Arr.len_map (f := g) (U := X ⊓ g.comap Y) (inf_le_left.trans hX)
      rw [gap] at this; exact this
    have hke : (X ⊓ g.comap Y) ⊓ g.ker = X ⊓ g.ker := by
      rw [inf_assoc, inf_eq_right.mpr (arr_ker_le_comap g Y)]
    rw [gap, ← hmc, h1g, h2g, hke]; ring
  rw [hf.src] at h1
  rw [placeCutDefect_eq v h hf, h2, h1, Charge.gap,
      dom_charge_spec a hp, dom_charge_spec (dom_inf a (dom_comap b a.bundle hf)) hp, mul_sub]
  ring

theorem placeCutDefect_inf_le (hp : 0 ≤ h) (hf : Arr.On f A B) (a : v.Dom A X) (b : v.Dom B Y) :
    v.spec h A (X ⊓ (W.η.arr f).comap Y) ≤
      v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y) :=
  (dom_spec_inf_le a hp (dom_comap b a.bundle hf)).trans
    (inf_le_inf le_rfl (dom_spec_comap_le b hp a.bundle hf))

theorem placeCutDefect_nonneg (hp : 0 ≤ h) (hf : Arr.On f A B) (a : v.Dom A X) (b : v.Dom B Y) :
    0 ≤ placeCutDefect v h f X Y := by
  rw [placeCutDefect_eq_inf v hp hf a b, sub_nonneg]
  exact charge_strict_mono_le (tor_strict (tor_red v hp A))
    (inf_le_left.trans (dom_spec_le a hp)) (placeCutDefect_inf_le v hp hf a b)

theorem placeCutDefect_zero_sup (hp : 0 ≤ h) (hf : Arr.On f A B) (a : v.Dom A X) (b : v.Dom B Y) :
    placeCutDefect v h f X Y = 0 ↔
      v.spec h B ((W.η.arr f).map X ⊔ Y) =
        (v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y := by
  rw [placeCutDefect_eq_sup v hp hf a b, sub_eq_zero]
  refine ⟨fun e => ?_, congrArg _⟩
  by_contra n
  exact (charge_strict_mono_lt (tor_strict (tor_red v hp B))
    (dom_spec_le (dom_sup (dom_map a b.bundle hf) b) hp)
    ((placeCutDefect_sup_le v hp hf a b).lt_of_ne (Ne.symm n))).ne' e

theorem placeCutDefect_zero_inf (hp : 0 ≤ h) (hf : Arr.On f A B) (a : v.Dom A X) (b : v.Dom B Y) :
    placeCutDefect v h f X Y = 0 ↔
      v.spec h A (X ⊓ (W.η.arr f).comap Y) =
        v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y) := by
  rw [placeCutDefect_eq_inf v hp hf a b, sub_eq_zero, eq_comm]
  refine ⟨fun e => ?_, congrArg _⟩
  by_contra n
  exact (charge_strict_mono_lt (tor_strict (tor_red v hp A))
    (inf_le_left.trans (dom_spec_le a hp))
    ((placeCutDefect_inf_le v hp hf a b).lt_of_ne n)).ne e

private theorem charge_map_bound {A : W.C.Ob} {U V : W.C.Cut} (t : W.Tor A)
    (s : f.src = A) (hu : U ≤ A.full) (hl : V ≤ U) :
    W.charge (f.map U) - W.charge (f.map V) ≤ W.charge U - W.charge V := by
  rw [charge_map_eq_gap W.charge (s.symm ▸ hu), charge_map_eq_gap W.charge (s.symm ▸ (hl.trans hu)),
      Charge.gap, Charge.gap]
  have hle := charge_strict_mono_le (tor_strict t) (inf_le_left.trans hu) (inf_le_inf_right f.ker hl)
  linarith

theorem placeCutDefect_mono (hp : 0 ≤ h) (le : h ≤ k) (hf : Arr.On f A B)
    (a : v.Dom A X) (b : v.Dom B Y) :
    placeCutDefect v h f X Y ≤ placeCutDefect v k f X Y := by
  have q := hp.trans le
  have c := dom_sup (dom_map a b.bundle hf) b
  have hdm : (v.down k h B).map ((v.redArr k f).map (v.spec k A X)) =
      (v.redArr h f).map (v.spec h A X) := by
    have t := redArr_reduce v h (redArr_on v (h := k) hf)
    rw [redArr_redArr_of_le v hp le] at t
    rw [← dom_down_spec a hp le]
    unfold Coh.Place.down
    rw [← Arr.map_comp, ← t, Arr.map_comp]
  rw [placeCutDefect_eq_sup v hp hf a b, placeCutDefect_eq_sup v q hf a b,
      ← dom_down_spec c hp le, ← dom_down_spec b hp le, ← hdm, ← arr_map_sup]
  exact charge_map_bound (tor_red v q B) (down_src v k h B)
    (dom_spec_le c q) (placeCutDefect_sup_le v q hf a b)

theorem place_im_red_le (hp : 0 ≤ h) (ht : f.tgt = B) (hb : W.Bundle B) :
    (v.redArr h f).im ≤ v.spec h B (W.η.arr f).im := by
  have r := bundle_reg_im hb ht
  rw [im_redArr v h ht, reg_spec_eq_reduce r v hp]
  exact (v.reduce h B).map_mono ((reg_le_sat_iff r (ht ▸ f.im_le_full)).mpr (cut_imT W.η f).le)

theorem placeDefect_eq_im (hp : 0 ≤ h) (ht : f.tgt = B) (hb : W.Bundle B) :
    placeDefect v h f = W.charge (v.spec h B (W.η.arr f).im) - W.charge (v.redArr h f).im := by
  have hd : v.Dom B (W.η.arr f).im := ⟨(bundle_reg_im hb ht).toHost, Or.inr (bundle_reg_im hb ht)⟩
  rw [dom_charge_spec hd hp, placeDefect, Arr.len_im]

theorem placeDefect_nonneg (hp : 0 ≤ h) (ht : f.tgt = B) (hb : W.Bundle B) :
    0 ≤ placeDefect v h f := by
  have hd : v.Dom B (W.η.arr f).im := ⟨(bundle_reg_im hb ht).toHost, Or.inr (bundle_reg_im hb ht)⟩
  rw [placeDefect_eq_im v hp ht hb, sub_nonneg]
  exact charge_strict_mono_le (tor_strict (tor_red v hp B))
    (dom_spec_le hd hp) (place_im_red_le v hp ht hb)

theorem placeDefect_mono (hp : 0 ≤ h) (le : h ≤ k) (ht : f.tgt = B) (hb : W.Bundle B) :
    placeDefect v h f ≤ placeDefect v k f := by
  have q := hp.trans le
  have hd : v.Dom B (W.η.arr f).im := ⟨(bundle_reg_im hb ht).toHost, Or.inr (bundle_reg_im hb ht)⟩
  have hdi : (v.down k h B).map (v.redArr k f).im = (v.redArr h f).im := by
    rw [im_redArr v k ht, im_redArr v h ht]
    unfold Coh.Place.down
    rw [← Arr.map_comp, show Arr.comp (v.reduce h (v.red k B)) (v.reduce k B) = v.reduce h B from
      down_reduce v hp le B]
  rw [placeDefect_eq_im v hp ht hb, placeDefect_eq_im v q ht hb,
      ← dom_down_spec hd hp le, ← hdi]
  exact charge_map_bound (tor_red v q B) (down_src v k h B)
    (dom_spec_le hd q) (place_im_red_le v q ht hb)

theorem placeDefect_of_eta_mono (hp : 0 ≤ h) (hf : Arr.On f A B) (ha : W.Bundle A) (hb : W.Bundle B)
    (hm : (W.η.arr f).Mono) : placeDefect v h f = W.charge (v.redArr h f).ker := by
  have he : W.charge (v.redArr h f).im + W.charge (v.redArr h f).ker = W.d (v.red h A) := by
    have := charge_arr_add_ker W.charge (v.redArr h f)
    rwa [src_redArr, hf.src] at this
  have hr : len (W.η.arr f) = W.r A := by
    rw [Arr.Mono.len_eq hm, W.η.src_arr, hf.src, rk_eta]
  rw [placeDefect, hr, ← d_red v hp ha]
  linarith

theorem placeDefect_of_eta_epi (hp : 0 ≤ h) (ht : f.tgt = B) (hb : W.Bundle B)
    (he : (W.η.arr f).Epi) :
    placeDefect v h f = W.d (v.red h B) - W.charge (v.redArr h f).im := by
  rw [placeDefect_eq_im v hp ht hb, he, W.η.tgt_arr, ht, place_spec_full v hp hb]
  rfl

theorem placeShortfall_eq (ht : f.tgt = B) :
    placeShortfall v h f = W.d (v.red h B) - W.charge (v.redArr h f).im := by
  subst B; rfl

theorem placeShortfall_eq_defect (hp : 0 ≤ h) (ht : f.tgt = B) (hb : W.Bundle B)
    (he : (W.η.arr f).Epi) : placeShortfall v h f = placeDefect v h f := by
  rw [placeShortfall_eq v ht, placeDefect_of_eta_epi v hp ht hb he]

theorem placeShortfall_bound (hp : 0 ≤ h) (ht : f.tgt = B) (hb : W.Bundle B) :
    placeShortfall v h f ≤ v.weight * h * W.r B := by
  rw [placeShortfall_eq v ht, d_red v hp hb]
  have h0 : 0 ≤ W.charge (v.redArr h f).im := by
    rw [← W.charge.zero]
    exact charge_strict_mono_le (tor_strict (tor_red v hp B))
      (by have := (v.redArr h f).im_le_full; rw [tgt_redArr, ht] at this; exact this) bot_le
  linarith

theorem placeDefect_eq_loss_of_power (hp : 0 ≤ h) (ht : f.tgt = B) (hb : W.Bundle B)
    (hle : v.power h B ≤ f.im) : placeDefect v h f = cohLoss W f := by
  have r := bundle_reg_im hb ht
  rw [placeDefect_eq_im v hp ht hb, cohLoss_eq_sub W ⟨rfl, ht⟩ hb,
      im_redArr v h ht, reg_spec_eq_reduce r v hp, Coh.deg]
  have h1 := charge_map_eq_gap W.charge (f := v.reduce h B) (U := W.sat B (W.η.arr f).im)
    (by rw [src_reduce]; exact reg_sat_le r)
  have h2 := charge_map_eq_gap W.charge (f := v.reduce h B) (U := f.im)
    (by rw [src_reduce]; exact ht ▸ f.im_le_full)
  rw [(exact_reduce v h B).eq.symm] at h1 h2
  rw [h1, h2, Charge.gap, Charge.gap]
  change W.charge (W.sat B (W.η.arr f).im) - W.charge (W.sat B (W.η.arr f).im ⊓ v.power h B) -
      (W.charge f.im - W.charge (f.im ⊓ v.power h B)) =
    W.charge (W.sat B (W.η.arr f).im) - W.charge f.im
  rw [inf_eq_right.mpr (hle.trans ((reg_le_sat_iff r (ht ▸ f.im_le_full)).mpr (cut_imT W.η f).le)),
      inf_eq_right.mpr hle]
  ring

end Defects

/-! ### CRT and pairwise-coprime defect sum bounds -/

section CRTSum
variable {ι : Type*}

theorem sum_gap_map_le (W : Coh) [W.Strict] {A : W.C.Ob} {X Y K : W.C.Cut}
    (s : Finset ι) (f : ι → W.C.Arr)
    (hf : ∀ i ∈ s, (f i).src = A)
    (crt : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ J, J ≤ A.full →
      (J ⊓ (f i).ker) ⊔ (J ⊓ (f j).ker) = J)
    (hX : X ≤ A.full) (hK : K ≤ X)
    (he : W.η.cut K = W.η.cut X)
    (hmap : ∀ i ∈ s, (f i).map K ≤ (f i).map Y) :
    ∑ i ∈ s, W.charge.gap ((f i).map X) ((f i).map Y) ≤ W.charge X - W.charge K := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (charge_le W hK hX he)
  | @insert i s hi ih =>
    let X' := X ⊓ (f i).comap ((f i).map Y)
    have hi₁ := Finset.mem_insert_self i s
    have hIX : X ≤ (f i).src.full := (hf i hi₁).symm ▸ hX
    have hK' : K ≤ X' := le_inf hK
      ((arr_map_le_iff_le_comap (f i) (hK.trans hIX)).mp (hmap i hi₁))
    have h' : X' ≤ X := inf_le_left
    have he' : W.η.cut K = W.η.cut X' :=
      le_antisymm (cut_mono W.η hK') ((cut_mono W.η h').trans he.ge)
    have hsame (j) (hj : j ∈ s) : (f j).map X = (f j).map X' := by
      refine le_antisymm ?_ ((f j).map_mono h')
      have hj₁ : j ∈ insert i s := Finset.mem_insert_of_mem hj
      have hker : X ⊓ (f i).ker ≤ X' := inf_le_inf_left _ (arr_ker_le_comap (f i) _)
      rw [← crt i hi₁ j hj₁ (by rintro rfl; exact hi hj) X hX, arr_map_sup]
      exact sup_le ((f j).map_mono hker)
        (((f j).map_mono inf_le_right).trans (by rw [arr_map_ker]; exact bot_le))
    have hsum := ih
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => crt j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      (h'.trans hX) hK' he' (fun j hj => hmap j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, charge_gap_map W.charge (f i) hIX]
    change W.charge X - W.charge X' + _ ≤ _
    rw [← sub_add_sub_cancel (W.charge X) (W.charge X') (W.charge K)]
    exact add_le_add le_rfl ((Finset.sum_congr rfl fun j hj => by rw [hsame j hj]).le.trans hsum)

variable {W : Coh} [W.Strict] {A B : W.C.Ob} {f : W.C.Arr} {X Y : W.G.Cut}

theorem sum_reduction_loss (s : Finset ι) (v : ι → W.Place) (H : ι → ℝ)
    (c : (s : Set ι).Pairwise fun i j => (v i).Coprime (v j))
    (p : ∀ i ∈ s, 0 ≤ H i) {I : W.C.Cut} (b : W.Reg B Y)
    (u : I ≤ B.full) (e : W.η.cut I = Y) :
    ∑ i ∈ s, (W.charge ((v i).spec (H i) B Y) - W.charge (((v i).reduce (H i) B).map I)) ≤
      W.deg B Y - W.charge I := by
  have le := (reg_le_sat_iff b u).mpr e.le
  have eq (i) (hi : i ∈ s) :
      W.charge ((v i).spec (H i) B Y) - W.charge (((v i).reduce (H i) B).map I) =
        W.charge.gap (((v i).reduce (H i) B).map (W.sat B Y)) (((v i).reduce (H i) B).map I) := by
    rw [reg_spec_eq_reduce b (v i) (p i hi), Charge.gap, inf_eq_right.mpr (((v i).reduce (H i) B).map_mono le)]
  rw [Finset.sum_congr rfl eq, Coh.deg]
  exact sum_gap_map_le W s (fun i => (v i).reduce (H i) B) (fun i _ => src_reduce (v i) (H i) B)
    (fun i hi j hj n _ => coprime_crt (c hi hj n) (p i hi) (p j hj)) (reg_sat_le b) le
    (e.trans (reg_eta_sat b).symm) (fun _ _ => le_rfl)

theorem sum_defect_le (s : Finset ι) (v : ι → W.Place) (H : ι → ℝ)
    (c : (s : Set ι).Pairwise fun i j => (v i).Coprime (v j))
    (p : ∀ i ∈ s, 0 ≤ H i) (ht : f.tgt = B) (hb : W.Bundle B) :
    ∑ i ∈ s, placeDefect (v i) (H i) f ≤ cohLoss W f := by
  rw [cohLoss_eq_sub W ⟨rfl, ht⟩ hb]
  refine (Finset.sum_congr rfl fun i hi => ?_).le.trans
    (sum_reduction_loss s v H c p (bundle_reg_im hb ht) (ht ▸ f.im_le_full) (cut_imT W.η f))
  rw [placeDefect_eq_im (v i) (p i hi) ht hb, im_redArr (v i) (H i) ht]

theorem sum_cutDefect_le (s : Finset ι) (v : ι → W.Place) (H : ι → ℝ)
    (c : (s : Set ι).Pairwise fun i j => (v i).Coprime (v j))
    (p : ∀ i ∈ s, 0 ≤ H i) (hf : Arr.On f A B) (a : W.Reg A X) (b : W.Reg B Y) :
    ∑ i ∈ s, placeCutDefect (v i) (H i) f X Y ≤ cohCutLoss W f X Y := by
  have e : W.η.cut (f.map (W.sat A X) ⊔ W.sat B Y) = (W.η.arr f).map X ⊔ Y := by
    rw [cut_supT W.η, reg_eta_map_sat a hf.src, reg_eta_sat b]
  rw [cohCutLoss_eq_sub W hf a b]
  refine (Finset.sum_congr rfl fun i hi => ?_).le.trans
    (sum_reduction_loss s v H c p (reg_sup (reg_map a b.bundle hf) b)
      (sup_le (hf.tgt ▸ f.map_le_full _) (reg_sat_le b)) e)
  rw [placeCutDefect_eq_sup (v i) (p i hi) hf ⟨a.toHost, Or.inr a⟩ ⟨b.toHost, Or.inr b⟩,
      reg_spec_eq_reduce a (v i) (p i hi), reg_spec_eq_reduce b (v i) (p i hi),
      map_redArr_reduce (v i) (H i) hf, arr_map_sup]

theorem defect_le_loss (v : W.Place) {h : ℝ} (hp : 0 ≤ h) (ht : f.tgt = B) (hb : W.Bundle B) :
    placeDefect v h f ≤ cohLoss W f := by
  simpa using sum_defect_le {()} (fun _ => v) (fun _ => h) (by simp) (fun _ _ => hp) ht hb

theorem cutDefect_le_loss (v : W.Place) {h : ℝ} (hp : 0 ≤ h) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y) : placeCutDefect v h f X Y ≤ cohCutLoss W f X Y := by
  simpa using sum_cutDefect_le {()} (fun _ => v) (fun _ => h) (by simp) (fun _ _ => hp) hf a b

theorem defect_le_total (v : W.Place) (ht : f.tgt = B) (hb : W.Bundle B) {h : ℝ} (hp : 0 ≤ h) :
    placeDefect v h f ≤ placeTotalDefect v f :=
  le_ciSup (f := fun h : Set.Ici (0 : ℝ) => placeDefect v h f)
    ⟨_, Set.forall_mem_range.mpr fun h => defect_le_loss v h.prop ht hb⟩ ⟨h, hp⟩

theorem totalDefect_nonneg (v : W.Place) (ht : f.tgt = B) (hb : W.Bundle B) :
    0 ≤ placeTotalDefect v f :=
  (placeDefect_nonneg v le_rfl ht hb).trans (defect_le_total v ht hb le_rfl)

theorem tendsto_defect (v : W.Place) (ht : f.tgt = B) (hb : W.Bundle B) :
    Tendsto (fun h : Set.Ici (0 : ℝ) => placeDefect v h f) atTop (𝓝 (placeTotalDefect v f)) :=
  tendsto_atTop_ciSup (fun h _ l => placeDefect_mono v h.prop l ht hb)
    ⟨_, Set.forall_mem_range.mpr fun h => defect_le_loss v h.prop ht hb⟩

theorem sum_totalDefect_le (v : ι → W.Place)
    (c : Pairwise fun i j => (v i).Coprime (v j))
    (ht : f.tgt = B) (hb : W.Bundle B) (s : Finset ι) :
    ∑ i ∈ s, placeTotalDefect (v i) f ≤ cohLoss W f :=
  le_of_tendsto' (tendsto_finsetSum s fun i _ => tendsto_defect (v i) ht hb)
    (fun h => sum_defect_le s v (fun _ => h) (fun _ _ _ _ n => c n) (fun _ _ => h.prop) ht hb)

theorem tsum_totalDefect_le (v : ι → W.Place)
    (c : Pairwise fun i j => (v i).Coprime (v j))
    (ht : f.tgt = B) (hb : W.Bundle B) :
    ∑' i, placeTotalDefect (v i) f ≤ cohLoss W f :=
  (summable_of_sum_le (fun i => totalDefect_nonneg (v i) ht hb)
    (sum_totalDefect_le v c ht hb)).tsum_le_of_sum_le (sum_totalDefect_le v c ht hb)

theorem cutDefect_le_total (v : W.Place) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y) {h : ℝ} (hp : 0 ≤ h) :
    placeCutDefect v h f X Y ≤ placeTotalCutDefect v f X Y :=
  le_ciSup (f := fun h : Set.Ici (0 : ℝ) => placeCutDefect v h f X Y)
    ⟨_, Set.forall_mem_range.mpr fun h => cutDefect_le_loss v h.prop hf a b⟩ ⟨h, hp⟩

theorem totalCutDefect_nonneg (v : W.Place) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y) :
    0 ≤ placeTotalCutDefect v f X Y :=
  (placeCutDefect_nonneg v le_rfl hf ⟨a.toHost, Or.inr a⟩ ⟨b.toHost, Or.inr b⟩).trans
    (cutDefect_le_total v hf a b le_rfl)

theorem tendsto_cutDefect (v : W.Place) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y) :
    Tendsto (fun h : Set.Ici (0 : ℝ) => placeCutDefect v h f X Y) atTop
      (𝓝 (placeTotalCutDefect v f X Y)) :=
  tendsto_atTop_ciSup (fun h _ l => placeCutDefect_mono v h.prop l hf
    ⟨a.toHost, Or.inr a⟩ ⟨b.toHost, Or.inr b⟩)
    ⟨_, Set.forall_mem_range.mpr fun h => cutDefect_le_loss v h.prop hf a b⟩

theorem sum_totalCutDefect_le (v : ι → W.Place)
    (c : Pairwise fun i j => (v i).Coprime (v j))
    (hf : Arr.On f A B) (a : W.Reg A X) (b : W.Reg B Y) (s : Finset ι) :
    ∑ i ∈ s, placeTotalCutDefect (v i) f X Y ≤ cohCutLoss W f X Y :=
  le_of_tendsto' (tendsto_finsetSum s fun i _ => tendsto_cutDefect (v i) hf a b)
    (fun h => sum_cutDefect_le s v (fun _ => h) (fun _ _ _ _ n => c n) (fun _ _ => h.prop) hf a b)

theorem cohCutLoss_le_of_split {W : Coh} [W.Strict] {A B : W.C.Ob} {f : W.C.Arr}
    {X Y Y' : W.G.Cut} (hf : Arr.On f A B) (hx : W.Reg A X) (hy : W.Reg B Y)
    (hy' : W.Reg B Y') (hle : Y ≤ Y') (h' : Y' ≤ (W.η.arr f).map X ⊔ Y) :
    cohCutLoss W f X Y' ≤ cohCutLoss W f X Y := by
  have hx' : X ≤ (W.η.ob f.src).full := hf.src.symm ▸ hx.le
  have hsp := cohCutLoss_split W hx' hle h'
  have hnn : 0 ≤ cohCutLoss W f (X ⊓ (W.η.arr f).comap Y') Y :=
    cohCutLoss_nonneg W hf (reg_inf hx (reg_comap hy' hx.bundle hf)) hy
  linarith

private theorem shrink_iff (v : W.Place) (h : ℝ) {I Z : W.C.Cut} (u : Z ≤ B.full) (l : I ≤ Z)
    (e : W.η.cut I = W.η.cut Z) :
    W.charge ((v.reduce h B).map Z) - W.charge ((v.reduce h B).map I)
        = W.charge Z - W.charge I ↔
      Z ⊓ v.power h B ≤ I := by
  rw [charge_map_eq_gap W.charge (by rw [src_reduce]; exact u),
      charge_map_eq_gap W.charge (by rw [src_reduce]; exact l.trans u),
      Charge.gap, Charge.gap, (exact_reduce v h B).eq.symm,
      sub_sub_sub_comm, sub_eq_self, sub_eq_zero]
  have le : I ⊓ v.power h B ≤ Z ⊓ v.power h B := inf_le_inf l le_rfl
  constructor
  · intro q
    rw [← eq_of_charge_le W le (inf_le_left.trans u)
      (by rw [cut_infT W.η (l.trans u) (power_le_full v h B), cut_infT W.η u (power_le_full v h B), e]) q.le]
    exact inf_le_left
  · intro hk
    exact congrArg _ (le_antisymm (le_inf hk inf_le_right) le)

theorem defect_eq_loss_iff (v : W.Place) {h : ℝ} (hp : 0 ≤ h) (ht : f.tgt = B) (hb : W.Bundle B) :
    placeDefect v h f = cohLoss W f ↔ W.sat B (W.η.arr f).im ⊓ v.power h B ≤ f.im := by
  have r := bundle_reg_im hb ht
  rw [placeDefect_eq_im v hp ht hb, cohLoss_eq_sub W ⟨rfl, ht⟩ hb,
      im_redArr v h ht, reg_spec_eq_reduce r v hp, Coh.deg,
      shrink_iff v h (reg_sat_le r) ((reg_le_sat_iff r (ht ▸ f.im_le_full)).mpr (cut_imT W.η f).le)
        (by rw [cut_imT W.η, reg_eta_sat r])]

theorem defect_eq_loss_iff_of_epi (v : W.Place) {h : ℝ} (hp : 0 ≤ h) (ht : f.tgt = B)
    (hb : W.Bundle B) (he : (W.η.arr f).Epi) :
    placeDefect v h f = cohLoss W f ↔ v.power h B ≤ f.im := by
  rw [defect_eq_loss_iff v hp ht hb, he, W.η.tgt_arr, ht, sat_full W B,
      inf_eq_right.mpr (power_le_full v h B)]

theorem cutDefect_eq_loss_iff (v : W.Place) {h : ℝ} (hp : 0 ≤ h) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y) :
    placeCutDefect v h f X Y = cohCutLoss W f X Y ↔
      W.sat B ((W.η.arr f).map X ⊔ Y) ⊓ v.power h B ≤
        f.map (W.sat A X) ⊔ W.sat B Y := by
  have r := reg_sup (reg_map a b.bundle hf) b
  rw [placeCutDefect_eq_sup v hp hf ⟨a.toHost, Or.inr a⟩ ⟨b.toHost, Or.inr b⟩,
      cohCutLoss_eq_sub W hf a b,
      reg_spec_eq_reduce r v hp, reg_spec_eq_reduce a v hp, reg_spec_eq_reduce b v hp,
      map_redArr_reduce v h hf, ← arr_map_sup, Coh.deg,
      shrink_iff v h (reg_sat_le r)
        ((reg_le_sat_iff r (sup_le (hf.tgt ▸ f.map_le_full _) (reg_sat_le b))).mpr
          (by rw [cut_supT W.η, reg_eta_map_sat a hf.src, reg_eta_sat b]))
        (by rw [cut_supT W.η, reg_eta_map_sat a hf.src, reg_eta_sat b, reg_eta_sat r])]

theorem cutDefect_eq_loss (v : W.Place) {h : ℝ} (hp : 0 ≤ h) (hf : Arr.On f A B)
    (a : W.Reg A X) (b : W.Reg B Y)
    (lo : (W.η.arr f).ker ≤ X) (hi : Y ≤ (W.η.arr f).map X)
    (e : placeDefect v h f = cohLoss W f) :
    placeCutDefect v h f X Y = cohCutLoss W f X Y := by
  rw [defect_eq_loss_iff v hp hf.tgt b.bundle] at e
  rw [cutDefect_eq_loss_iff v hp hf a b, sup_eq_left.mpr hi]
  have r := reg_map a b.bundle hf
  have le : W.sat B ((W.η.arr f).map X) ⊓ v.power h B ≤ f.im := by
    refine le_trans (inf_le_inf ?_ le_rfl) e
    rw [reg_le_sat_iff (bundle_reg_im b.bundle hf.tgt) (reg_sat_le r), reg_eta_sat r]
    exact (W.η.arr f).map_le_im X
  refine le_trans ?_ le_sup_left
  have c := reg_sat_comap r hf
  rw [arr_comap_map_of_le (W.η.arr f) lo (by rw [W.η.src_arr, hf.src]; exact a.le)] at c
  rw [c, Arr.map_comap]
  exact le_inf le inf_le_left

end CRTSum

end Conjectures.Bsd.ClosureStFinishService.LocalAux
