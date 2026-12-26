import Mathlib
import Conjectures.Bsd.WaveeP347DiagonalFirstCoupling.UPCore

noncomputable section

namespace Conjectures.Bsd.DiagFirst

open Filter
open scoped Classical Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.LowerWaveEV1

/-! ## 1. Product ultrafilter `prodUl V U` on `ℕ × ℕ` -/

def prodUl (V U : Ultrafilter ℕ) : Ultrafilter (ℕ × ℕ) :=
  V.bind fun i => U.map fun j => (i, j)

lemma prodUl_eventually {V U : Ultrafilter ℕ} {P : ℕ × ℕ → Prop} :
    (∀ᶠ w in (prodUl V U : Filter (ℕ × ℕ)), P w) ↔
      ∀ᶠ i in (V : Filter ℕ), ∀ᶠ j in (U : Filter ℕ), P (i, j) :=
  Iff.rfl

lemma prodUl_tendsto {V U : Ultrafilter ℕ} {α : Type*} [TopologicalSpace α]
    {f : ℕ × ℕ → α} {g : ℕ → α} {x : α}
    (h : ∀ᶠ i in (V : Filter ℕ), Tendsto (fun j => f (i, j)) U (𝓝 (g i)))
    (hg : Tendsto g V (𝓝 x)) :
    Tendsto f (prodUl V U) (𝓝 x) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [prodUl_eventually]
  filter_upwards [hg.eventually (eventually_eventually_nhds.2 hs), h] with i hi hf
  exact hf.eventually hi

lemma prodUl_free (V U : Ultrafilter ℕ) [hV : FreeUl V] : FreeUl (prodUl V U) := by
  obtain ⟨n, hn⟩ := hV.exists_nat
  refine ⟨fun w => n w.1, ?_⟩
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [prodUl_eventually]
  filter_upwards [hn.eventually hs] with i hi
  exact Eventually.of_forall fun _ => hi

/-! ## 2. Fubini isomorphism `UPP.upSheet (prodUl V U) C ≃ UPP.upSheet V (UPP.upSheet U C)` -/

section Fubini

variable [UPTheory] (V U : Ultrafilter ℕ) (C : Sheet)
  [C.Length] [C.Ranked] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact]

local instance instTenU : (UPP.upSheet U (fun _ => C)).Tensor := UPP.instUPTensor
local instance instTenVU : (UPP.upSheet V (fun _ => UPP.upSheet U (fun _ => C))).Tensor := UPP.instUPTensor
local instance instTenProd : (UPP.upSheet (prodUl V U) (fun _ => C)).Tensor := UPP.instUPTensor

abbrev SheetU (U : Ultrafilter ℕ) (C : Sheet) [C.Length] [UPTheory] : Sheet :=
  UPP.upSheet U (fun _ => C)

abbrev SheetVU (V U : Ultrafilter ℕ) (C : Sheet) [C.Length] [UPTheory] : Sheet :=
  UPP.upSheet V (fun _ => UPP.upSheet U (fun _ => C))

abbrev SheetProd (V U : Ultrafilter ℕ) (C : Sheet) [C.Length] [UPTheory] : Sheet :=
  UPP.upSheet (prodUl V U) (fun _ => C)

private lemma fits_inner {X : ℕ × ℕ → C.Ob} (hx : UP.Fits (C := fun _ => C) (prodUl V U) X) :
    ∀ᶠ i in (V : Filter ℕ), UP.Fits (C := fun _ => C) U (fun j => X (i, j)) := by
  obtain ⟨r, hr⟩ := hx
  exact (prodUl_eventually.mp hr).mono fun _ hi => ⟨r, hi⟩

private lemma fitsArr_inner {f : ℕ × ℕ → C.Arr} (hf : UP.FitsArr (C := fun _ => C) (prodUl V U) f) :
    ∀ᶠ i in (V : Filter ℕ), UP.FitsArr (C := fun _ => C) U (fun j => f (i, j)) :=
  ((fits_inner V U C hf.src).and (fits_inner V U C hf.tgt)).mono fun _ h => ⟨h.1, h.2⟩

private lemma fitsCut_inner {A : ℕ × ℕ → C.Cut} (ha : UP.FitsCut (C := fun _ => C) (prodUl V U) A) :
    ∀ᶠ i in (V : Filter ℕ), UP.FitsCut (C := fun _ => C) U (fun j => A (i, j)) := by
  induction ha with
  | full hx => exact (fits_inner V U C hx).mono fun _ => UP.FitsCut.full
  | sup _ _ h1 h2 => exact (h1.and h2).mono fun _ hk => hk.1.sup hk.2
  | mono _ h k => exact (k.and (prodUl_eventually.mp h)).mono fun _ hk => hk.1.mono hk.2

private lemma fits_outer {X : ℕ × ℕ → C.Ob} (hx : UP.Fits (C := fun _ => C) (prodUl V U) X) :
    UP.Fits (C := fun _ => SheetU U C) V (fun i => uob (C := fun _ => C) U (fun j => X (i, j))) := by
  obtain ⟨r, hr⟩ := hx
  refine ⟨r, (prodUl_eventually.mp hr).mono fun i hi => ?_⟩
  exact le_of_tendsto (uob_rk (U := U) (C := fun _ => C) ⟨r, hi⟩) hi

private lemma fits_fubini {X : ℕ × ℕ → C.Ob}
    (h : ∀ᶠ i in (V : Filter ℕ), UP.Fits (C := fun _ => C) U (fun j => X (i, j)))
    (k : UP.Fits (C := fun _ => SheetU U C) V (fun i => uob (C := fun _ => C) U (fun j => X (i, j)))) :
    UP.Fits (C := fun _ => C) (prodUl V U) X := by
  obtain ⟨r, hk⟩ := k
  obtain ⟨s, hs⟩ := exists_gt r
  exact ⟨s, prodUl_eventually.mpr ((h.and hk).mono fun _ hh =>
    (uob_rk (U := U) (C := fun _ => C) hh.1).eventually (ge_mem_nhds (hh.2.trans_lt hs)))⟩

private lemma fitsArr_outer {f : ℕ × ℕ → C.Arr} (hf : UP.FitsArr (C := fun _ => C) (prodUl V U) f) :
    UP.FitsArr (C := fun _ => SheetU U C) V (fun i => uarr (C := fun _ => C) U (fun j => f (i, j))) :=
  fitsArr_of_on (fits_outer V U C hf.src) (fits_outer V U C hf.tgt)
    (Eventually.of_forall fun _ => ⟨uarr_src_eq _, uarr_tgt_eq _⟩)

private lemma fitsCut_outer {A : ℕ × ℕ → C.Cut} (ha : UP.FitsCut (C := fun _ => C) (prodUl V U) A) :
    UP.FitsCut (C := fun _ => SheetU U C) V (fun i => ucut (C := fun _ => C) U (fun j => A (i, j))) := by
  induction ha with
  | full hx =>
    exact fitsCut_congr (fitsCut_full (fits_outer V U C hx))
      ((fits_inner V U C hx).mono fun _ h => (ucut_full h).symm)
  | sup a b h1 h2 =>
    exact fitsCut_congr (h1.sup h2)
      (((fitsCut_inner V U C a).and (fitsCut_inner V U C b)).mono fun _ e => (ucut_sup e.1 e.2).symm)
  | mono a h k =>
    exact k.mono (((fitsCut_inner V U C a).and (prodUl_eventually.mp h)).mono fun _ e => ucut_mono e.1 e.2)

private lemma fubini_exists :
    ∃ G : (SheetProd V U C).Map (SheetVU V U C), G.Total ∧
      (∀ X, UP.Fits (C := fun _ => C) (prodUl V U) X →
        G.ob (uob (prodUl V U) X) = uob V (fun i => uob U (fun j => X (i, j)))) ∧
      (∀ f, UP.FitsArr (C := fun _ => C) (prodUl V U) f →
        G.arr (uarr (prodUl V U) f) = uarr V (fun i => uarr U (fun j => f (i, j)))) := by
  refine desc_map (U := prodUl V U) (C := fun _ => C) (D := SheetVU V U C)
    (fun X => uob V (fun i => uob U (fun j => X (i, j))))
    (fun f => uarr V (fun i => uarr U (fun j => f (i, j))))
    (fun _ h => uob_congr ((prodUl_eventually.mp h).mono fun _ => uob_congr))
    (fun _ h => uarr_congr ((prodUl_eventually.mp h).mono fun _ => uarr_congr))
    (fun _ => uarr_on (Eventually.of_forall fun _ => ⟨uarr_src_eq _, uarr_tgt_eq _⟩))
    (fun hx => by
      rw [← uarr_id (fits_outer V U C hx)]
      exact uarr_congr ((fits_inner V U C hx).mono fun _ => uarr_id))
    (fun hf hg _ => by
      rw [← uarr_add (fitsArr_outer V U C hf) (fitsArr_outer V U C hg)]
      exact uarr_congr (((fitsArr_inner V U C hf).and (fitsArr_inner V U C hg)).mono fun _ h =>
        uarr_add h.1 h.2))
    (fun hg hf _ => by
      rw [← uarr_comp (fitsArr_outer V U C hg) (fitsArr_outer V U C hf)]
      exact uarr_congr (((fitsArr_inner V U C hg).and (fitsArr_inner V U C hf)).mono fun _ h =>
        uarr_comp h.1 h.2))
    (fun {f} hf => by
      have hfo := fitsArr_outer V U C hf.1
      have hfi := fitsArr_inner V U C hf.1
      have hker : Tendsto (fun i => len (uarr (C := fun _ => C) U (fun j => f (i, j))).ker)
          V (𝓝 (len (uarr V (fun i => uarr (C := fun _ => C) U (fun j => f (i, j)))).ker)) := by
        rw [← ucut_ker hfo]; exact ucut_len (fitsCut_ker hfo)
      have hker0 : Tendsto (fun w => len (f w).ker) (prodUl V U)
          (𝓝 (len (uarr V (fun i => uarr (C := fun _ => C) U (fun j => f (i, j)))).ker)) :=
        prodUl_tendsto (hfi.mono fun i hi => by rw [← ucut_ker hi]; exact ucut_len (fitsCut_ker hi)) hker
      have hm : (uarr V (fun i => uarr (C := fun _ => C) U (fun j => f (i, j)))).Mono :=
        Cut.len_eq_zero.mp (tendsto_nhds_unique hker0 hf.2.1)
      have hcok : Tendsto (fun i => (uarr (C := fun _ => C) U (fun j => f (i, j))).tgt.rk -
            len (uarr (C := fun _ => C) U (fun j => f (i, j))).im)
          V (𝓝 ((uarr V (fun i => uarr (C := fun _ => C) U (fun j => f (i, j)))).tgt.rk -
            len (uarr V (fun i => uarr (C := fun _ => C) U (fun j => f (i, j)))).im)) := by
        rw [uarr_tgt_eq]
        exact (uob_rk hfo.tgt).sub (uarr_len hfo)
      have hcok0 : Tendsto (fun w => (f w).tgt.rk - len (f w).im) (prodUl V U)
          (𝓝 ((uarr V (fun i => uarr (C := fun _ => C) U (fun j => f (i, j)))).tgt.rk -
            len (uarr V (fun i => uarr (C := fun _ => C) U (fun j => f (i, j)))).im)) :=
        prodUl_tendsto (hfi.mono fun i hi => by
          rw [uarr_tgt_eq]; exact (uob_rk hi.tgt).sub (uarr_len hi)) hcok
      have he : (uarr V (fun i => uarr (C := fun _ => C) U (fun j => f (i, j)))).Epi :=
        epi_of_rk_le (by
          have := tendsto_nhds_unique hcok0 hf.2.2
          change (uarr V _).tgt.rk ≤ len (uarr V _).im
          linarith)
      exact ⟨hm, he⟩)

def fubiniMap : (SheetProd V U C).Map (SheetVU V U C) :=
  (fubini_exists V U C).choose

instance instTotalFubini : (fubiniMap V U C).Total :=
  (fubini_exists V U C).choose_spec.1

lemma fubiniMap_ob {X : ℕ × ℕ → C.Ob} (hx : UP.Fits (C := fun _ => C) (prodUl V U) X) :
    (fubiniMap V U C).ob (uob (prodUl V U) X) = uob V (fun i => uob U (fun j => X (i, j))) :=
  (fubini_exists V U C).choose_spec.2.1 X hx

lemma fubiniMap_arr {f : ℕ × ℕ → C.Arr} (hf : UP.FitsArr (C := fun _ => C) (prodUl V U) f) :
    (fubiniMap V U C).arr (uarr (prodUl V U) f) = uarr V (fun i => uarr U (fun j => f (i, j))) :=
  (fubini_exists V U C).choose_spec.2.2 f hf

private def fubCut (a : (SheetProd V U C).Cut) : (SheetVU V U C).Cut :=
  let A := (ucut_lift (U := prodUl V U) (C := fun _ => C) a).choose
  ucut V (fun i => ucut U (fun j => A (i, j)))

private lemma fubCut_len_eq {A : ℕ × ℕ → C.Cut}
    (ha : UP.FitsCut (C := fun _ => C) (prodUl V U) A) :
    len (ucut V (fun i => ucut (C := fun _ => C) U (fun j => A (i, j)))) =
      len (ucut (C := fun _ => C) (prodUl V U) A) := by
  have h1 : Tendsto (fun w => len (A w)) (prodUl V U)
      (𝓝 (len (ucut V (fun i => ucut (C := fun _ => C) U (fun j => A (i, j)))))) :=
    prodUl_tendsto ((fitsCut_inner V U C ha).mono fun _ h => ucut_len h)
      (ucut_len (fitsCut_outer V U C ha))
  exact tendsto_nhds_unique h1 (ucut_len ha)

private lemma fubCut_eq {A : ℕ × ℕ → C.Cut}
    (ha : UP.FitsCut (C := fun _ => C) (prodUl V U) A) :
    fubCut V U C (ucut (prodUl V U) A) = ucut V (fun i => ucut U (fun j => A (i, j))) := by
  unfold fubCut
  let h := ucut_lift (U := prodUl V U) (C := fun _ => C) (ucut (prodUl V U) A)
  let A' := h.choose
  have ha' : UP.FitsCut (C := fun _ => C) (prodUl V U) A' := h.choose_spec.1
  have heq : ucut (prodUl V U) A' = ucut (prodUl V U) A := h.choose_spec.2
  have hsup : ucut V (fun i => ucut (C := fun _ => C) U (fun j => A' (i, j) ⊔ A (i, j))) =
      ucut V (fun i => ucut U (fun j => A' (i, j))) ⊔ ucut V (fun i => ucut U (fun j => A (i, j))) := by
    rw [← ucut_sup (fitsCut_outer V U C ha') (fitsCut_outer V U C ha)]
    exact ucut_congr (((fitsCut_inner V U C ha').and (fitsCut_inner V U C ha)).mono fun _ p =>
      ucut_sup p.1 p.2)
  have hinf : ucut V (fun i => ucut (C := fun _ => C) U (fun j => A' (i, j) ⊓ A (i, j))) =
      ucut V (fun i => ucut U (fun j => A' (i, j))) ⊓ ucut V (fun i => ucut U (fun j => A (i, j))) := by
    rw [← ucut_inf (fitsCut_outer V U C ha') (fitsCut_outer V U C ha)]
    exact ucut_congr (((fitsCut_inner V U C ha').and (fitsCut_inner V U C ha)).mono fun _ p =>
      ucut_inf p.1 p.2)
  have hlen_eq : len (ucut V (fun i => ucut U (fun j => A' (i, j))) ⊔ ucut V (fun i => ucut U (fun j => A (i, j)))) =
      len (ucut V (fun i => ucut U (fun j => A' (i, j))) ⊓ ucut V (fun i => ucut U (fun j => A (i, j)))) := by
    rw [← hsup, ← hinf, fubCut_len_eq V U C (ha'.sup ha), fubCut_len_eq V U C (fitsCut_inf_left ha),
      ucut_sup ha' ha, ucut_inf ha' ha, heq, sup_idem, inf_idem]
  have hsi : ucut V (fun i => ucut U (fun j => A' (i, j))) ⊓ ucut V (fun i => ucut U (fun j => A (i, j))) =
      ucut V (fun i => ucut U (fun j => A' (i, j))) ⊔ ucut V (fun i => ucut U (fun j => A (i, j))) :=
    ranked_eq_of_le (inf_le_left.trans le_sup_left) hlen_eq.le
  exact le_antisymm (le_sup_left.trans (hsi.symm.le.trans inf_le_right))
    (le_sup_right.trans (hsi.symm.le.trans inf_le_left))

lemma fubCut_len (a : (SheetProd V U C).Cut) : len (fubCut V U C a) = len a := by
  obtain ⟨A, hA, rfl⟩ := ucut_lift a
  rw [fubCut_eq V U C hA, fubCut_len_eq V U C hA]

private lemma fubCut_map_uarr {f : ℕ × ℕ → C.Arr} (hf : UP.FitsArr (C := fun _ => C) (prodUl V U) f)
    (a : (SheetProd V U C).Cut) :
    fubCut V U C ((uarr (prodUl V U) f).map a) = ((fubiniMap V U C).arr (uarr (prodUl V U) f)).map (fubCut V U C a) := by
  obtain ⟨A, hA, rfl⟩ := ucut_lift a
  rw [← ucut_map hf hA, fubCut_eq V U C (fitsCut_map hf), fubCut_eq V U C hA,
    fubiniMap_arr V U C hf, ← ucut_map (fitsArr_outer V U C hf) (fitsCut_outer V U C hA)]
  exact ucut_congr (((fitsArr_inner V U C hf).and (fitsCut_inner V U C hA)).mono fun _ p => ucut_map p.1 p.2)

private lemma fubCut_comap_uarr {f : ℕ × ℕ → C.Arr} (hf : UP.FitsArr (C := fun _ => C) (prodUl V U) f)
    (a : (SheetProd V U C).Cut) :
    fubCut V U C ((uarr (prodUl V U) f).comap a) = ((fubiniMap V U C).arr (uarr (prodUl V U) f)).comap (fubCut V U C a) := by
  obtain ⟨A, hA, rfl⟩ := ucut_lift a
  rw [← ucut_comap hf hA, fubCut_eq V U C (fitsCut_comap hf), fubCut_eq V U C hA,
    fubiniMap_arr V U C hf, ← ucut_comap (fitsArr_outer V U C hf) (fitsCut_outer V U C hA)]
  exact ucut_congr (((fitsArr_inner V U C hf).and (fitsCut_inner V U C hA)).mono fun _ p => ucut_comap p.1 p.2)

instance instPPFubini : (fubiniMap V U C).PP where
  cut := fubCut V U C
  bot := by
    rw [← ucut_bot (U := prodUl V U) (C := fun _ => C), fubCut_eq V U C fitsCut_bot]
    exact (ucut_congr (Eventually.of_forall fun _ => ucut_bot)).trans ucut_bot
  inf a b _ _ _ _ := by
    obtain ⟨A, hA, rfl⟩ := ucut_lift a
    obtain ⟨B, hB, rfl⟩ := ucut_lift b
    rw [← ucut_inf hA hB, fubCut_eq V U C (fitsCut_inf_left hB), fubCut_eq V U C hA, fubCut_eq V U C hB,
      ← ucut_inf (fitsCut_outer V U C hA) (fitsCut_outer V U C hB)]
    exact ucut_congr (((fitsCut_inner V U C hA).and (fitsCut_inner V U C hB)).mono fun _ p => ucut_inf p.1 p.2)
  sup a b := by
    obtain ⟨A, hA, rfl⟩ := ucut_lift a
    obtain ⟨B, hB, rfl⟩ := ucut_lift b
    rw [← ucut_sup hA hB, fubCut_eq V U C (hA.sup hB), fubCut_eq V U C hA, fubCut_eq V U C hB,
      ← ucut_sup (fitsCut_outer V U C hA) (fitsCut_outer V U C hB)]
    exact ucut_congr (((fitsCut_inner V U C hA).and (fitsCut_inner V U C hB)).mono fun _ p => ucut_sup p.1 p.2)
  full x _ := by
    obtain ⟨X, hX, rfl⟩ := uob_lift x
    rw [← ucut_full hX, fubCut_eq V U C (fitsCut_full hX), fubiniMap_ob V U C hX,
      ← ucut_full (fits_outer V U C hX)]
    exact ucut_congr ((fits_inner V U C hX).mono fun _ h => ucut_full h)
  map a u _ _ hu := by
    obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
    have his : (uarr (prodUl V U) s).Iso := (uarr_iso_iff_denom hs.1).mpr hs
    have hGs : ((fubiniMap V U C).arr (uarr (prodUl V U) s)).Iso := map_iso_arrT (fubiniMap V U C) his
    have h1 : a.map u = (uarr (prodUl V U) f).map ((uarr (prodUl V U) s).comap u) := by
      rw [← es, Arr.map_comp, Arr.map_comap, his.2.im, ms, inf_eq_right.mpr hu]
    have h2 : ((fubiniMap V U C).arr a).map (fubCut V U C u) =
        ((fubiniMap V U C).arr (uarr (prodUl V U) f)).map
          (((fubiniMap V U C).arr (uarr (prodUl V U) s)).comap (fubCut V U C u)) := by
      rw [← es, map_arr_compT (fubiniMap V U C) ms, Arr.map_comp, Arr.map_comap, hGs.2.im,
        (fubiniMap V U C).tgt_arr, ms]
      have hle : fubCut V U C u ≤ ((fubiniMap V U C).ob a.src).full := by
        obtain ⟨X, hX, hx⟩ := uob_lift a.src
        obtain ⟨A, hA, rfl⟩ := ucut_lift_on hX (hx ▸ hu)
        rw [fubCut_eq V U C (fitsCut_cut hX (Eventually.of_forall hA)), ← hx, fubiniMap_ob V U C hX,
          ← ucut_full (fits_outer V U C hX)]
        exact ucut_mono (fitsCut_full (fits_outer V U C hX))
          ((fits_inner V U C hX).mono fun _ hi => ucut_le hi (Eventually.of_forall fun _ => hA _))
      rw [inf_eq_right.mpr hle]
    rw [h1, fubCut_map_uarr V U C hf, fubCut_comap_uarr V U C hs.1, ← h2]
  comap a v _ _ hv := by
    obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
    have his : (uarr (prodUl V U) s).Iso := (uarr_iso_iff_denom hs.1).mpr hs
    have hGs : ((fubiniMap V U C).arr (uarr (prodUl V U) s)).Iso := map_iso_arrT (fubiniMap V U C) his
    have h1 : a.comap v = (uarr (prodUl V U) s).map ((uarr (prodUl V U) f).comap v) := by
      rw [← es, Arr.comap_comp ms, Arr.map_comap, his.2.im, ms,
        inf_eq_right.mpr (a.comap_le_full v)]
    have h2 : ((fubiniMap V U C).arr a).comap (fubCut V U C v) =
        ((fubiniMap V U C).arr (uarr (prodUl V U) s)).map
          (((fubiniMap V U C).arr (uarr (prodUl V U) f)).comap (fubCut V U C v)) := by
      have hmsG : ((fubiniMap V U C).arr (uarr (prodUl V U) s)).tgt = ((fubiniMap V U C).arr a).src := by
        rw [(fubiniMap V U C).tgt_arr, (fubiniMap V U C).src_arr, ms]
      rw [← es, map_arr_compT (fubiniMap V U C) ms, Arr.comap_comp hmsG, Arr.map_comap,
        hGs.2.im, hmsG, inf_eq_right.mpr (((fubiniMap V U C).arr a).comap_le_full _)]
    rw [h1, fubCut_map_uarr V U C hs.1, fubCut_comap_uarr V U C hf, ← h2]

lemma fubiniMap_rk (x : (SheetProd V U C).Ob) : ((fubiniMap V U C).ob x).rk = x.rk := by
  change len ((fubiniMap V U C).ob x).full = len x.full
  rw [← Map.PP.full (F := fubiniMap V U C) x (Map.Total.all _)]
  exact fubCut_len V U C x.full

lemma fubCut_le_iff {a b : (SheetProd V U C).Cut} :
    fubCut V U C a ≤ fubCut V U C b ↔ a ≤ b := by
  constructor
  · intro h
    obtain ⟨A, hA, rfl⟩ := ucut_lift a
    obtain ⟨B, hB, rfl⟩ := ucut_lift b
    have hinf : fubCut V U C (ucut (prodUl V U) A ⊓ ucut (prodUl V U) B) =
        fubCut V U C (ucut (prodUl V U) A) ⊓ fubCut V U C (ucut (prodUl V U) B) := by
      rw [← ucut_inf hA hB, fubCut_eq V U C (fitsCut_inf_left hB), fubCut_eq V U C hA, fubCut_eq V U C hB,
        ← ucut_inf (fitsCut_outer V U C hA) (fitsCut_outer V U C hB)]
      exact ucut_congr (((fitsCut_inner V U C hA).and (fitsCut_inner V U C hB)).mono fun _ p => ucut_inf p.1 p.2)
    have hlen : len (ucut (prodUl V U) A ⊓ ucut (prodUl V U) B) = len (ucut (prodUl V U) A) := by
      rw [← fubCut_len V U C, hinf, inf_eq_left.mpr h, fubCut_len V U C]
    have heq : ucut (prodUl V U) A ⊓ ucut (prodUl V U) B = ucut (prodUl V U) A :=
      ranked_eq_of_le inf_le_left hlen.ge
    exact heq.symm.le.trans inf_le_right
  · intro h
    have := Map.PP.sup (F := fubiniMap V U C) a b
    rw [sup_eq_right.mpr h] at this
    exact le_sup_left.trans (this.symm.le)

lemma fubCut_inj : Function.Injective (fubCut V U C) := fun _ _ h =>
  le_antisymm ((fubCut_le_iff V U C).mp h.le) ((fubCut_le_iff V U C).mp h.ge)

lemma fubiniMap_ob_bijective : Function.Bijective (fubiniMap V U C).ob := by
  constructor
  · intro x y h
    obtain ⟨X, hx, rfl⟩ := uob_lift x
    obtain ⟨Y, hy, rfl⟩ := uob_lift y
    rw [fubiniMap_ob V U C hx, fubiniMap_ob V U C hy] at h
    apply uob_congr
    rw [prodUl_eventually]
    filter_upwards [fits_inner V U C hx, fits_inner V U C hy,
      uob_reflect (fits_outer V U C hx) (fits_outer V U C hy) h] with i hi1 hi2 heq
    exact uob_reflect hi1 hi2 heq
  · intro y
    obtain ⟨Y, hy, rfl⟩ := uob_lift y
    choose X hX eX using fun i => uob_lift (Y i)
    let X' : ℕ × ℕ → C.Ob := fun w => X w.1 w.2
    have hX' : UP.Fits (C := fun _ => C) (prodUl V U) X' :=
      fits_fubini V U C (Eventually.of_forall hX) (by simpa only [X', eX] using hy)
    exact ⟨uob (prodUl V U) X', by rw [fubiniMap_ob V U C hX']; simp only [X', eX]⟩

lemma fubCut_surj (x : (SheetProd V U C).Ob) {w : (SheetVU V U C).Cut}
    (hw : w ≤ ((fubiniMap V U C).ob x).full) :
    ∃ u : (SheetProd V U C).Cut, u ≤ x.full ∧ fubCut V U C u = w := by
  obtain ⟨X, hx, rfl⟩ := uob_lift x
  rw [fubiniMap_ob V U C hx] at hw
  obtain ⟨A, hA, rfl⟩ := ucut_lift_on (fits_outer V U C hx) hw
  choose! B hB eB using fun i (hi : UP.Fits (C := fun _ => C) U (fun j => X (i, j))) =>
    ucut_lift_on hi (hA i)
  let B' : ℕ × ℕ → C.Cut := fun p => B p.1 p.2
  have hle : ∀ᶠ p in (prodUl V U : Filter (ℕ × ℕ)), B' p ≤ (X p).full := by
    rw [prodUl_eventually]
    exact (fits_inner V U C hx).mono fun i hi => Eventually.of_forall (hB i hi)
  refine ⟨ucut (prodUl V U) B', ucut_le hx hle, ?_⟩
  rw [fubCut_eq V U C (fitsCut_cut hx hle)]
  exact ucut_congr ((fits_inner V U C hx).mono fun i hi => eB i hi)

lemma fubiniMap_ob_plus (x y : (SheetProd V U C).Ob) :
    (fubiniMap V U C).ob (x.plus y) = ((fubiniMap V U C).ob x).plus ((fubiniMap V U C).ob y) := by
  obtain ⟨X, hx, rfl⟩ := uob_lift x
  obtain ⟨Y, hy, rfl⟩ := uob_lift y
  rw [← uob_plus hx hy, fubiniMap_ob V U C (fits_plus hx hy), fubiniMap_ob V U C hx,
    fubiniMap_ob V U C hy, ← uob_plus (fits_outer V U C hx) (fits_outer V U C hy)]
  exact uob_congr (((fits_inner V U C hx).and (fits_inner V U C hy)).mono fun _ p => uob_plus p.1 p.2)

lemma fubiniMap_arr_fst (x y : (SheetProd V U C).Ob) :
    (fubiniMap V U C).arr (x.fst y) = ((fubiniMap V U C).ob x).fst ((fubiniMap V U C).ob y) := by
  obtain ⟨X, hx, rfl⟩ := uob_lift x
  obtain ⟨Y, hy, rfl⟩ := uob_lift y
  rw [← uarr_fst hx hy, fubiniMap_arr V U C ⟨fits_plus hx hy, hx⟩,
    fubiniMap_ob V U C hx, fubiniMap_ob V U C hy, ← uarr_fst (fits_outer V U C hx) (fits_outer V U C hy)]
  exact uarr_congr (((fits_inner V U C hx).and (fits_inner V U C hy)).mono fun _ p => uarr_fst p.1 p.2)

lemma fubiniMap_arr_snd (x y : (SheetProd V U C).Ob) :
    (fubiniMap V U C).arr (x.snd y) = ((fubiniMap V U C).ob x).snd ((fubiniMap V U C).ob y) := by
  obtain ⟨X, hx, rfl⟩ := uob_lift x
  obtain ⟨Y, hy, rfl⟩ := uob_lift y
  rw [← uarr_snd hx hy, fubiniMap_arr V U C ⟨fits_plus hx hy, hy⟩,
    fubiniMap_ob V U C hx, fubiniMap_ob V U C hy, ← uarr_snd (fits_outer V U C hx) (fits_outer V U C hy)]
  exact uarr_congr (((fits_inner V U C hx).and (fits_inner V U C hy)).mono fun _ p => uarr_snd p.1 p.2)

lemma fubiniMap_arr_inl (x y : (SheetProd V U C).Ob) :
    (fubiniMap V U C).arr (x.inl y) = ((fubiniMap V U C).ob x).inl ((fubiniMap V U C).ob y) := by
  obtain ⟨X, hx, rfl⟩ := uob_lift x
  obtain ⟨Y, hy, rfl⟩ := uob_lift y
  rw [← uarr_inl hx hy, fubiniMap_arr V U C ⟨hx, fits_plus hx hy⟩,
    fubiniMap_ob V U C hx, fubiniMap_ob V U C hy, ← uarr_inl (fits_outer V U C hx) (fits_outer V U C hy)]
  exact uarr_congr (((fits_inner V U C hx).and (fits_inner V U C hy)).mono fun _ p => uarr_inl p.1 p.2)

lemma fubiniMap_arr_inr (x y : (SheetProd V U C).Ob) :
    (fubiniMap V U C).arr (x.inr y) = ((fubiniMap V U C).ob x).inr ((fubiniMap V U C).ob y) := by
  obtain ⟨X, hx, rfl⟩ := uob_lift x
  obtain ⟨Y, hy, rfl⟩ := uob_lift y
  rw [← uarr_inr hx hy, fubiniMap_arr V U C ⟨hy, fits_plus hx hy⟩,
    fubiniMap_ob V U C hx, fubiniMap_ob V U C hy, ← uarr_inr (fits_outer V U C hx) (fits_outer V U C hy)]
  exact uarr_congr (((fits_inner V U C hx).and (fits_inner V U C hy)).mono fun _ p => uarr_inr p.1 p.2)

private lemma graph_eq_imp_arr_eq {D : Sheet} {f g : D.Arr} (hp : f.Par g) (hg : f.graph = g.graph) :
    f = g := by
  refine arr_ext hp.src hp.tgt fun x hx => ?_
  have h1 : (f.src.id.pair f) x ∈ g.graph := hg ▸ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := h1
  rw [arr_pair_apply (f := f.src.id) (g := f) rfl, arr_pair_apply (f := g.src.id) (g := g) rfl,
    Ob.tgt_id, Ob.tgt_id, ← hp.src, ← hp.tgt] at hyx
  have hfst := congrArg (D.fst f.src f.tgt) hyx
  have hsnd := congrArg (D.snd f.src f.tgt) hyx
  rw [D.fst_pair, D.fst_pair] at hfst
  rw [D.snd_pair, D.snd_pair, D.pr_self f.tgt (hp.tgt ▸ D.tgt_rule g.good y),
    D.pr_self f.tgt (D.tgt_rule f.good x)] at hsnd
  change D.pr f.src (D.pr f.src y) = D.pr f.src (D.pr f.src x) at hfst
  rw [D.pr_self f.src (D.pr_mem f.src y), D.pr_self f.src (hp.src ▸ hy),
    D.pr_self f.src (D.pr_mem f.src x), D.pr_self f.src hx] at hfst
  rw [hfst] at hsnd
  exact hsnd.symm

private lemma arr_of_graph_cut {D : Sheet} (X Y : D.Ob) (R : D.Cut)
    (hR : R ≤ (X.plus Y).full) (htot : (X.fst Y).map R = X.full) (hsing : (X.inr Y).comap R = ⊥) :
    ∃ f : D.Arr, f.On X Y ∧ f.graph = R := by
  have hex : ∀ x ∈ X.full, ∃! y, y ∈ Y.full ∧ D.inl X Y x + D.inr X Y y ∈ R := by
    intro x hx
    have hmem : x ∈ (X.fst Y).map R := htot.symm ▸ hx
    obtain ⟨z, hz, hfz⟩ := hmem
    have hz_full := hR hz
    have hp := (D.pair_fst_snd X Y z).trans (D.pr_self (X.plus Y) hz_full)
    change D.inl X Y ((X.fst Y) z) + D.inr X Y ((X.snd Y) z) = z at hp
    rw [hfz] at hp
    refine ⟨(X.snd Y) z, ⟨D.tgt_rule (D.snd_rule X Y) z, hp.symm ▸ hz⟩, ?_⟩
    rintro y ⟨hy, hxy⟩
    have hdiff : D.inr X Y (y - (X.snd Y) z) ∈ R := by
      have hsub := R.sg.sub_mem hxy (hp.symm ▸ hz)
      have heq : D.inl X Y x + D.inr X Y y - (D.inl X Y x + D.inr X Y ((X.snd Y) z)) =
          D.inr X Y (y - (X.snd Y) z) := by rw [map_sub]; abel
      rwa [← heq]
    have hker : y - (X.snd Y) z ∈ (X.inr Y).comap R := by
      rw [Arr.mem_comap]
      exact ⟨Y.full.sg.sub_mem hy (D.tgt_rule (D.snd_rule X Y) z), hdiff⟩
    rw [hsing] at hker
    exact sub_eq_zero.mp (Cut.mem_bot.mp hker)
  let fn : D.El → D.El := fun x => (hex (D.pr X x) (D.pr_mem X x)).choose
  have hmem (x) : fn x ∈ Y.full := (hex (D.pr X x) (D.pr_mem X x)).choose_spec.1.1
  have hpair (x) : D.inl X Y (D.pr X x) + D.inr X Y (fn x) ∈ R :=
    (hex (D.pr X x) (D.pr_mem X x)).choose_spec.1.2
  have huniq (x) (hx : x ∈ X.full) (y) (hy : y ∈ Y.full) (hr : D.inl X Y x + D.inr X Y y ∈ R) :
      y = fn x := by
    have h1 := (hex (D.pr X x) (D.pr_mem X x)).choose_spec.2 y ⟨hy, by rwa [D.pr_self X hx]⟩
    exact h1
  let fHom : D.El →+ D.El :=
    { toFun := fn
      map_zero' := (huniq 0 X.full.sg.zero_mem 0 Y.full.sg.zero_mem (by
        rw [map_zero, map_zero, add_zero]; exact R.sg.zero_mem)).symm
      map_add' := fun x₁ x₂ => by
        have hadd := R.sg.add_mem (hpair x₁) (hpair x₂)
        have heq : (D.inl X Y (D.pr X x₁) + D.inr X Y (fn x₁)) +
            (D.inl X Y (D.pr X x₂) + D.inr X Y (fn x₂)) =
            D.inl X Y (D.pr X (x₁ + x₂)) + D.inr X Y (fn x₁ + fn x₂) := by
          rw [map_add, map_add, map_add]; abel
        rw [heq] at hadd
        have hu := (hex (D.pr X (x₁ + x₂)) (D.pr_mem X (x₁ + x₂))).choose_spec.2
          (fn x₁ + fn x₂) ⟨Y.full.sg.add_mem (hmem x₁) (hmem x₂), hadd⟩
        exact hu.symm }
  have hsrc : ∀ x, fHom (D.pr X x) = fHom x := fun x => by
    change fn (D.pr X x) = fn x
    exact (huniq (D.pr X x) (D.pr_mem X x) (fn x) (hmem x) (hpair x)).symm
  have hgood : fHom ∈ D.arrows X Y := by
    apply D.graph_rule X Y fHom hsrc hmem
    have hgr_eq : (D.fiber X).map (D.inl X Y + (D.inr X Y).comp fHom) = R.sg := by
      ext z
      simp only [AddSubgroup.mem_map, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have := hpair x
        rwa [D.pr_self X hx] at this
      · intro hz
        have hzf := hR hz
        refine ⟨(X.fst Y) z, D.tgt_rule (D.fst_rule X Y) z, ?_⟩
        have hp := (D.pair_fst_snd X Y z).trans (D.pr_self (X.plus Y) hzf)
        change D.inl X Y ((X.fst Y) z) + D.inr X Y ((X.snd Y) z) = z at hp
        have hy := huniq ((X.fst Y) z) (D.tgt_rule (D.fst_rule X Y) z)
          ((X.snd Y) z) (D.tgt_rule (D.snd_rule X Y) z) (hp.symm ▸ hz)
        change D.inl X Y ((X.fst Y) z) + D.inr X Y (fn ((X.fst Y) z)) = z
        rw [← hy, hp]
    rw [hgr_eq]; exact R.adm
  let f : D.Arr := { src := X, tgt := Y, run := fHom, good := hgood }
  refine ⟨f, ⟨rfl, rfl⟩, Cut.sg_injective ?_⟩
  ext z
  change z ∈ (f.src.id.pair f).im ↔ z ∈ R
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [arr_pair_apply (f := f.src.id) (g := f) rfl, Ob.tgt_id]
    exact hpair x
  · intro hz
    have hzf := hR hz
    refine ⟨(X.fst Y) z, D.tgt_rule (D.fst_rule X Y) z, ?_⟩
    rw [arr_pair_apply (f := f.src.id) (g := f) rfl, Ob.tgt_id]
    have hp := (D.pair_fst_snd X Y z).trans (D.pr_self (X.plus Y) hzf)
    change D.inl X Y ((X.fst Y) z) + D.inr X Y ((X.snd Y) z) = z at hp
    have hy := huniq ((X.fst Y) z) (D.tgt_rule (D.fst_rule X Y) z)
      ((X.snd Y) z) (D.tgt_rule (D.snd_rule X Y) z) (hp.symm ▸ hz)
    change D.inl X Y (D.pr X (D.fst X Y z)) + D.inr X Y (fn ((X.fst Y) z)) = z
    rw [D.pr_self X (D.tgt_rule (D.fst_rule X Y) z)]
    change D.inl X Y ((X.fst Y) z) + D.inr X Y (fn ((X.fst Y) z)) = z
    rw [← hy, hp]

lemma fubiniMap_cut_graph (a : (SheetProd V U C).Arr) :
    fubCut V U C a.graph = ((fubiniMap V U C).arr a).graph := by
  have hpair : (fubiniMap V U C).arr (a.src.id.pair a) =
      (((fubiniMap V U C).arr a).src.id).pair ((fubiniMap V U C).arr a) := by
    unfold Arr.pair
    rw [map_arr_addT (fubiniMap V U C) (f := (a.src.id.tgt.inl a.tgt).comp a.src.id)
        (g := (a.src.id.tgt.inr a.tgt).comp a) ⟨rfl, rfl⟩,
      map_arr_compT (fubiniMap V U C) rfl, map_arr_compT (fubiniMap V U C) rfl,
      map_arr_idT (fubiniMap V U C), fubiniMap_arr_inl V U C, fubiniMap_arr_inr V U C]
    rw [(fubiniMap V U C).src_arr, (fubiniMap V U C).tgt_arr]
    simp only [Ob.tgt_id]
  have him : fubCut V U C (a.src.id.pair a).im = ((fubiniMap V U C).arr (a.src.id.pair a)).im := by
    change Map.PP.cut (F := fubiniMap V U C) ((a.src.id.pair a).map (a.src.id.pair a).src.full) =
      ((fubiniMap V U C).arr (a.src.id.pair a)).map ((fubiniMap V U C).arr (a.src.id.pair a)).src.full
    rw [Map.PP.map (F := fubiniMap V U C) _ _ (Map.Total.all _) (Map.Total.all _) le_rfl,
      Map.PP.full (F := fubiniMap V U C) _ (Map.Total.all _), (fubiniMap V U C).src_arr]
  exact him.trans (congrArg Arr.im hpair)

lemma fubiniMap_arr_bijective : Function.Bijective (fubiniMap V U C).arr := by
  constructor
  · intro f g h
    have hs : f.src = g.src := (fubiniMap_ob_bijective V U C).1 (by
      rw [← (fubiniMap V U C).src_arr, ← (fubiniMap V U C).src_arr, h])
    have ht : f.tgt = g.tgt := (fubiniMap_ob_bijective V U C).1 (by
      rw [← (fubiniMap V U C).tgt_arr, ← (fubiniMap V U C).tgt_arr, h])
    apply graph_eq_imp_arr_eq ⟨hs, ht⟩
    apply fubCut_inj V U C
    rw [fubiniMap_cut_graph V U C f, fubiniMap_cut_graph V U C g, h]
  · intro b
    obtain ⟨x, hx⟩ := (fubiniMap_ob_bijective V U C).2 b.src
    obtain ⟨y, hy⟩ := (fubiniMap_ob_bijective V U C).2 b.tgt
    have hgle : b.graph ≤ ((fubiniMap V U C).ob (x.plus y)).full := by
      rw [fubiniMap_ob_plus V U C, hx, hy]
      exact (b.src.id.pair b).im_le_full
    obtain ⟨R, hR, eR⟩ := fubCut_surj V U C (x.plus y) hgle
    have htot : (x.fst y).map R = x.full := by
      apply fubCut_inj V U C
      have h1 : fubCut V U C ((x.fst y).map R) = (((fubiniMap V U C).ob x).fst ((fubiniMap V U C).ob y)).map b.graph := by
        rw [← eR, ← fubiniMap_arr_fst V U C]
        exact Map.PP.map (F := fubiniMap V U C) (x.fst y) R (Map.Total.all _) (Map.Total.all _) hR
      have hfull : fubCut V U C x.full = ((fubiniMap V U C).ob x).full :=
        Map.PP.full (F := fubiniMap V U C) x (Map.Total.all _)
      rw [h1, hfull, hx, hy]
      apply le_antisymm ((b.src.fst b.tgt).map_le_im _ |>.trans (b.src.fst b.tgt).im_le_full)
      intro v hv
      refine ⟨(b.src.id.pair b) v, ⟨v, hv, rfl⟩, ?_⟩
      rw [arr_pair_apply (f := b.src.id) (g := b) rfl, Ob.tgt_id]
      change (SheetVU V U C).fst b.src b.tgt ((SheetVU V U C).inl b.src b.tgt ((SheetVU V U C).pr b.src v) +
        (SheetVU V U C).inr b.src b.tgt (b v)) = v
      rw [(SheetVU V U C).fst_pair, (SheetVU V U C).pr_self b.src ((SheetVU V U C).pr_mem b.src v),
        (SheetVU V U C).pr_self b.src hv]
    have hsing : (x.inr y).comap R = ⊥ := by
      apply fubCut_inj V U C
      have h1 : fubCut V U C ((x.inr y).comap R) = (((fubiniMap V U C).ob x).inr ((fubiniMap V U C).ob y)).comap b.graph := by
        rw [← eR, ← fubiniMap_arr_inr V U C]
        exact Map.PP.comap (F := fubiniMap V U C) (x.inr y) R (Map.Total.all _) (Map.Total.all _) hR
      have hbot : fubCut V U C ⊥ = ⊥ := Map.PP.bot (F := fubiniMap V U C)
      rw [h1, hbot, hx, hy]
      apply le_bot_iff.mp
      intro v hv
      rw [Arr.mem_comap] at hv
      obtain ⟨hvy, z, hz, hzv⟩ := hv
      rw [arr_pair_apply (f := b.src.id) (g := b) rfl, Ob.tgt_id] at hzv
      have hf0 := congrArg ((SheetVU V U C).fst b.src b.tgt) hzv
      have hs0 := congrArg ((SheetVU V U C).snd b.src b.tgt) hzv
      have hinr0 : (SheetVU V U C).fst b.src b.tgt ((SheetVU V U C).inr b.src b.tgt v) = 0 := by
        have := (SheetVU V U C).fst_pair b.src b.tgt 0 v
        simpa only [map_zero, zero_add] using this
      have hinr1 : (SheetVU V U C).snd b.src b.tgt ((SheetVU V U C).inr b.src b.tgt v) = v := by
        have := (SheetVU V U C).snd_pair b.src b.tgt 0 v
        simpa only [map_zero, zero_add, (SheetVU V U C).pr_self b.tgt hvy] using this
      change (SheetVU V U C).fst b.src b.tgt ((SheetVU V U C).inl b.src b.tgt ((SheetVU V U C).pr b.src z) +
        (SheetVU V U C).inr b.src b.tgt (b z)) =
        (SheetVU V U C).fst b.src b.tgt ((SheetVU V U C).inr b.src b.tgt v) at hf0
      change (SheetVU V U C).snd b.src b.tgt ((SheetVU V U C).inl b.src b.tgt ((SheetVU V U C).pr b.src z) +
        (SheetVU V U C).inr b.src b.tgt (b z)) =
        (SheetVU V U C).snd b.src b.tgt ((SheetVU V U C).inr b.src b.tgt v) at hs0
      rw [(SheetVU V U C).fst_pair, (SheetVU V U C).pr_self b.src ((SheetVU V U C).pr_mem b.src z),
        (SheetVU V U C).pr_self b.src hz, hinr0] at hf0
      rw [(SheetVU V U C).snd_pair, (SheetVU V U C).pr_self b.tgt ((SheetVU V U C).tgt_rule b.good z),
        hinr1, hf0, map_zero] at hs0
      exact Cut.mem_bot.mpr hs0.symm
    obtain ⟨a, ha, ha_gr⟩ := arr_of_graph_cut x y R hR htot hsing
    refine ⟨a, graph_eq_imp_arr_eq ⟨by rw [(fubiniMap V U C).src_arr, ha.src, hx],
      by rw [(fubiniMap V U C).tgt_arr, ha.tgt, hy]⟩ ?_⟩
    rw [← fubiniMap_cut_graph V U C a, ha_gr, eR]

lemma fubiniMap_ob_mul (x y : (SheetProd V U C).Ob) :
    (fubiniMap V U C).ob (x * y) = (fubiniMap V U C).ob x * (fubiniMap V U C).ob y := by
  obtain ⟨X, hx, rfl⟩ := uob_lift x
  obtain ⟨Y, hy, rfl⟩ := uob_lift y
  rw [← uob_mul hx hy, fubiniMap_ob V U C (fits_mul hx hy), fubiniMap_ob V U C hx,
    fubiniMap_ob V U C hy, ← uob_mul (fits_outer V U C hx) (fits_outer V U C hy)]
  exact uob_congr (((fits_inner V U C hx).and (fits_inner V U C hy)).mono fun _ p => uob_mul p.1 p.2)

lemma fubiniMap_arr_mul (a b : (SheetProd V U C).Arr) :
    (fubiniMap V U C).arr (a * b) = (fubiniMap V U C).arr a * (fubiniMap V U C).arr b := by
  have base : ∀ {f g : ℕ × ℕ → C.Arr}, UP.FitsArr (C := fun _ => C) (prodUl V U) f →
      UP.FitsArr (C := fun _ => C) (prodUl V U) g →
      (fubiniMap V U C).arr (uarr (prodUl V U) f * uarr (prodUl V U) g) =
        (fubiniMap V U C).arr (uarr (prodUl V U) f) * (fubiniMap V U C).arr (uarr (prodUl V U) g) := by
    intro f g hf hg
    rw [← uarr_mul hf hg, fubiniMap_arr V U C (fitsArr_mul hf hg),
      fubiniMap_arr V U C hf, fubiniMap_arr V U C hg,
      ← uarr_mul (fitsArr_outer V U C hf) (fitsArr_outer V U C hg)]
    exact uarr_congr (((fitsArr_inner V U C hf).and (fitsArr_inner V U C hg)).mono fun _ p => uarr_mul p.1 p.2)
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  obtain ⟨t, g, ht, hg, mt, et⟩ := exists_fraction b
  have his := (uarr_iso_iff_denom hs.1).mpr hs
  have hit := (uarr_iso_iff_denom ht.1).mpr ht
  have hst_iso : ((fubiniMap V U C).arr (uarr (prodUl V U) s * uarr (prodUl V U) t)).Iso :=
    map_iso_arrT (fubiniMap V U C) (by rw [← uarr_mul hs.1 ht.1]; exact ⟨
      (by rw [uarr_mul hs.1 ht.1]; exact (map_iso_arrT (idMap _) (by
        have h1 : len (uarr (prodUl V U) s * uarr (prodUl V U) t) =
            (uarr (prodUl V U) s * uarr (prodUl V U) t).src.rk := by
          rw [up_tensor_len, Tensor.src_mul, uob_mul_rk, his.1.len_eq, hit.1.len_eq]
        have h2 : len (uarr (prodUl V U) s * uarr (prodUl V U) t) =
            (uarr (prodUl V U) s * uarr (prodUl V U) t).tgt.rk := by
          rw [up_tensor_len, Tensor.tgt_mul, uob_mul_rk, his.2.len_eq, hit.2.len_eq]
        exact ⟨Cut.len_eq_zero.mp (by have := Arr.len_add_ker (uarr (prodUl V U) s * uarr (prodUl V U) t); linarith),
               epi_of_rk_le h2.ge⟩)).1),
      (by rw [uarr_mul hs.1 ht.1]; exact epi_of_rk_le (by
        rw [up_tensor_len, Tensor.tgt_mul, uob_mul_rk, his.2.len_eq, hit.2.len_eq]))⟩)
  apply hst_iso.2.cancel
    (by rw [(fubiniMap V U C).tgt_arr, (fubiniMap V U C).src_arr, Tensor.tgt_mul, Tensor.src_mul, ms, mt])
    (by rw [base hs.1 ht.1, Tensor.tgt_mul, Tensor.src_mul, (fubiniMap V U C).tgt_arr,
        (fubiniMap V U C).tgt_arr, (fubiniMap V U C).src_arr, (fubiniMap V U C).src_arr, ms, mt])
  rw [← map_arr_compT (fubiniMap V U C) (by rw [Tensor.tgt_mul, Tensor.src_mul, ms, mt]),
    ← Tensor.comp_mul_comp ms mt, es, et, base hf hg, base hs.1 ht.1,
    ← Tensor.comp_mul_comp (by rw [(fubiniMap V U C).tgt_arr, (fubiniMap V U C).src_arr, ms])
      (by rw [(fubiniMap V U C).tgt_arr, (fubiniMap V U C).src_arr, mt]),
    ← map_arr_compT (fubiniMap V U C) ms, ← map_arr_compT (fubiniMap V U C) mt, es, et]

/-! ## 3. Literal inverse `unfubiniMap` and transport of `Linear KB` -/

def unfubiniOb : (SheetVU V U C).Ob → (SheetProd V U C).Ob :=
  Function.surjInv (fubiniMap_ob_bijective V U C).2

def unfubiniArr : (SheetVU V U C).Arr → (SheetProd V U C).Arr :=
  Function.surjInv (fubiniMap_arr_bijective V U C).2

lemma fubini_unfubiniOb (y : (SheetVU V U C).Ob) :
    (fubiniMap V U C).ob (unfubiniOb V U C y) = y :=
  Function.rightInverse_surjInv (fubiniMap_ob_bijective V U C).2 y

lemma unfubini_fubiniOb (x : (SheetProd V U C).Ob) :
    unfubiniOb V U C ((fubiniMap V U C).ob x) = x :=
  (fubiniMap_ob_bijective V U C).1 (fubini_unfubiniOb V U C _)

lemma fubini_unfubiniArr (b : (SheetVU V U C).Arr) :
    (fubiniMap V U C).arr (unfubiniArr V U C b) = b :=
  Function.rightInverse_surjInv (fubiniMap_arr_bijective V U C).2 b

lemma unfubini_fubiniArr (a : (SheetProd V U C).Arr) :
    unfubiniArr V U C ((fubiniMap V U C).arr a) = a :=
  (fubiniMap_arr_bijective V U C).1 (fubini_unfubiniArr V U C _)

def unfubiniMap : (SheetVU V U C).Map (SheetProd V U C) where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := unfubiniOb V U C
  arr := unfubiniArr V U C
  src_arr b := (fubiniMap_ob_bijective V U C).1 (by
    rw [← (fubiniMap V U C).src_arr, fubini_unfubiniArr V U C, fubini_unfubiniOb V U C])
  tgt_arr b := (fubiniMap_ob_bijective V U C).1 (by
    rw [← (fubiniMap V U C).tgt_arr, fubini_unfubiniArr V U C, fubini_unfubiniOb V U C])
  arr_id' y _ := (fubiniMap_arr_bijective V U C).1 (by
    rw [fubini_unfubiniArr V U C, map_arr_idT (fubiniMap V U C), fubini_unfubiniOb V U C])
  arr_add' f g hp _ _ := (fubiniMap_arr_bijective V U C).1 (by
    have hpu : (unfubiniArr V U C f).Par (unfubiniArr V U C g) :=
      ⟨(fubiniMap_ob_bijective V U C).1 (by
          rw [← (fubiniMap V U C).src_arr, ← (fubiniMap V U C).src_arr,
            fubini_unfubiniArr, fubini_unfubiniArr, hp.src]),
       (fubiniMap_ob_bijective V U C).1 (by
          rw [← (fubiniMap V U C).tgt_arr, ← (fubiniMap V U C).tgt_arr,
            fubini_unfubiniArr, fubini_unfubiniArr, hp.tgt])⟩
    rw [fubini_unfubiniArr V U C, map_arr_addT (fubiniMap V U C) hpu,
      fubini_unfubiniArr, fubini_unfubiniArr])
  arr_comp' g f hm _ _ _ := (fubiniMap_arr_bijective V U C).1 (by
    have hmu : (unfubiniArr V U C f).tgt = (unfubiniArr V U C g).src :=
      (fubiniMap_ob_bijective V U C).1 (by
        rw [← (fubiniMap V U C).tgt_arr, ← (fubiniMap V U C).src_arr,
          fubini_unfubiniArr, fubini_unfubiniArr, hm])
    rw [fubini_unfubiniArr V U C, map_arr_compT (fubiniMap V U C) hmu,
      fubini_unfubiniArr, fubini_unfubiniArr])

instance instTotalUnfubini : (unfubiniMap V U C).Total := ⟨fun _ => trivial⟩

private lemma fubCut_bijective : Function.Bijective (fubCut V U C) := by
  refine ⟨fubCut_inj V U C, fun w => ?_⟩
  induction w using Cut.induction_sup with
  | single y w hw =>
    obtain ⟨x, rfl⟩ := (fubiniMap_ob_bijective V U C).2 y
    obtain ⟨u, _, hu⟩ := fubCut_surj V U C x hw
    exact ⟨u, hu⟩
  | sup w₁ w₂ h1 h2 =>
    obtain ⟨u₁, rfl⟩ := h1
    obtain ⟨u₂, rfl⟩ := h2
    exact ⟨u₁ ⊔ u₂, Map.PP.sup (F := fubiniMap V U C) u₁ u₂⟩

private def unfubCut : (SheetVU V U C).Cut → (SheetProd V U C).Cut :=
  Function.surjInv (fubCut_bijective V U C).2

private lemma fub_unfubCut (w : (SheetVU V U C).Cut) : fubCut V U C (unfubCut V U C w) = w :=
  Function.rightInverse_surjInv (fubCut_bijective V U C).2 w

private lemma unfub_fubCut (u : (SheetProd V U C).Cut) : unfubCut V U C (fubCut V U C u) = u :=
  (fubCut_bijective V U C).1 (fub_unfubCut V U C _)

instance instPPUnfubini : (unfubiniMap V U C).PP where
  cut := unfubCut V U C
  bot := (fubCut_bijective V U C).1 (by
    rw [fub_unfubCut V U C]
    exact (Map.PP.bot (F := fubiniMap V U C)).symm)
  inf a b {y} _ ha hb := (fubCut_bijective V U C).1 (by
    obtain ⟨x, hx⟩ := (fubiniMap_ob_bijective V U C).2 y
    rw [fub_unfubCut V U C]
    have hfull : fubCut V U C x.full = y.full := by
      rw [← hx]
      exact Map.PP.full (F := fubiniMap V U C) x (Map.Total.all _)
    have ha_le : unfubCut V U C a ≤ x.full := (fubCut_le_iff V U C).mp (by
      rw [fub_unfubCut, hfull]; exact ha)
    have hb_le : unfubCut V U C b ≤ x.full := (fubCut_le_iff V U C).mp (by
      rw [fub_unfubCut, hfull]; exact hb)
    have h1 : fubCut V U C (unfubCut V U C a ⊓ unfubCut V U C b) =
        fubCut V U C (unfubCut V U C a) ⊓ fubCut V U C (unfubCut V U C b) :=
      Map.PP.inf (F := fubiniMap V U C) (unfubCut V U C a) (unfubCut V U C b) (X := x)
        (Map.Total.all x) ha_le hb_le
    rw [h1, fub_unfubCut, fub_unfubCut])
  sup a b := (fubCut_bijective V U C).1 (by
    rw [fub_unfubCut V U C]
    have h1 : fubCut V U C (unfubCut V U C a ⊔ unfubCut V U C b) =
        fubCut V U C (unfubCut V U C a) ⊔ fubCut V U C (unfubCut V U C b) :=
      Map.PP.sup (F := fubiniMap V U C) (unfubCut V U C a) (unfubCut V U C b)
    rw [h1, fub_unfubCut, fub_unfubCut])
  full y _ := (fubCut_bijective V U C).1 (by
    rw [fub_unfubCut V U C]
    have h1 : fubCut V U C ((unfubiniMap V U C).ob y).full =
        ((fubiniMap V U C).ob ((unfubiniMap V U C).ob y)).full :=
      Map.PP.full (F := fubiniMap V U C) _ (Map.Total.all _)
    rw [h1, show (fubiniMap V U C).ob ((unfubiniMap V U C).ob y) = y from fubini_unfubiniOb V U C y])
  map b w _ _ hw := (fubCut_bijective V U C).1 (by
    have hfull : fubCut V U C (unfubiniArr V U C b).src.full = b.src.full := by
      have h1 : fubCut V U C (unfubiniArr V U C b).src.full =
          ((fubiniMap V U C).ob (unfubiniArr V U C b).src).full :=
        Map.PP.full (F := fubiniMap V U C) _ (Map.Total.all _)
      rw [h1, ← (fubiniMap V U C).src_arr, fubini_unfubiniArr V U C]
    have hle : unfubCut V U C w ≤ (unfubiniArr V U C b).src.full := (fubCut_le_iff V U C).mp (by
      rw [fub_unfubCut V U C, hfull]; exact hw)
    rw [fub_unfubCut V U C]
    have h1 : fubCut V U C ((unfubiniArr V U C b).map (unfubCut V U C w)) =
        ((fubiniMap V U C).arr (unfubiniArr V U C b)).map (fubCut V U C (unfubCut V U C w)) :=
      Map.PP.map (F := fubiniMap V U C) (unfubiniArr V U C b) (unfubCut V U C w)
        (Map.Total.all _) (Map.Total.all _) hle
    change b.map w = fubCut V U C ((unfubiniArr V U C b).map (unfubCut V U C w))
    rw [h1, fubini_unfubiniArr V U C, fub_unfubCut V U C])
  comap b w _ _ hw := (fubCut_bijective V U C).1 (by
    have hfull : fubCut V U C (unfubiniArr V U C b).tgt.full = b.tgt.full := by
      have h1 : fubCut V U C (unfubiniArr V U C b).tgt.full =
          ((fubiniMap V U C).ob (unfubiniArr V U C b).tgt).full :=
        Map.PP.full (F := fubiniMap V U C) _ (Map.Total.all _)
      rw [h1, ← (fubiniMap V U C).tgt_arr, fubini_unfubiniArr V U C]
    have hle : unfubCut V U C w ≤ (unfubiniArr V U C b).tgt.full := (fubCut_le_iff V U C).mp (by
      rw [fub_unfubCut V U C, hfull]; exact hw)
    rw [fub_unfubCut V U C]
    have h1 : fubCut V U C ((unfubiniArr V U C b).comap (unfubCut V U C w)) =
        ((fubiniMap V U C).arr (unfubiniArr V U C b)).comap (fubCut V U C (unfubCut V U C w)) :=
      Map.PP.comap (F := fubiniMap V U C) (unfubiniArr V U C b) (unfubCut V U C w)
        (Map.Total.all _) (Map.Total.all _) hle
    change b.comap w = fubCut V U C ((unfubiniArr V U C b).comap (unfubCut V U C w))
    rw [h1, fubini_unfubiniArr V U C, fub_unfubCut V U C])

lemma unfubiniMap_rk (y : (SheetVU V U C).Ob) : ((unfubiniMap V U C).ob y).rk = y.rk := by
  rw [← fubiniMap_rk V U C, show (fubiniMap V U C).ob ((unfubiniMap V U C).ob y) = y from
    fubini_unfubiniOb V U C y]

lemma unfubiniMap_ob_mul (x y : (SheetVU V U C).Ob) :
    (unfubiniMap V U C).ob (x * y) = (unfubiniMap V U C).ob x * (unfubiniMap V U C).ob y :=
  (fubiniMap_ob_bijective V U C).1 (by
    rw [fubiniMap_ob_mul V U C,
      show (fubiniMap V U C).ob ((unfubiniMap V U C).ob _) = _ from fubini_unfubiniOb V U C _,
      show (fubiniMap V U C).ob ((unfubiniMap V U C).ob _) = _ from fubini_unfubiniOb V U C _,
      show (fubiniMap V U C).ob ((unfubiniMap V U C).ob _) = _ from fubini_unfubiniOb V U C _])

lemma unfubiniMap_arr_mul (a b : (SheetVU V U C).Arr) :
    (unfubiniMap V U C).arr (a * b) = (unfubiniMap V U C).arr a * (unfubiniMap V U C).arr b :=
  (fubiniMap_arr_bijective V U C).1 (by
    rw [fubiniMap_arr_mul V U C,
      show (fubiniMap V U C).arr ((unfubiniMap V U C).arr _) = _ from fubini_unfubiniArr V U C _,
      show (fubiniMap V U C).arr ((unfubiniMap V U C).arr _) = _ from fubini_unfubiniArr V U C _,
      show (fubiniMap V U C).arr ((unfubiniMap V U C).arr _) = _ from fubini_unfubiniArr V U C _])

lemma unfubiniMap_const_ob (X : C.Ob) :
    (unfubiniMap V U C).ob ((upConstMap V (SheetU U C)).ob ((upConstMap U C).ob X)) =
      (upConstMap (prodUl V U) C).ob X := by
  change unfubiniOb V U C (uob V (fun _ => uob U (fun _ => X))) = uob (prodUl V U) (fun _ => X)
  rw [← fubiniMap_ob V U C (fits_const X), unfubini_fubiniOb V U C]

lemma unfubiniMap_const_arr (f : C.Arr) :
    (unfubiniMap V U C).arr ((upConstMap V (SheetU U C)).arr ((upConstMap U C).arr f)) =
      (upConstMap (prodUl V U) C).arr f := by
  change unfubiniArr V U C (uarr V (fun _ => uarr U (fun _ => f))) = uarr (prodUl V U) (fun _ => f)
  rw [← fubiniMap_arr V U C (fitsArr_const f), unfubini_fubiniArr V U C]

/-- Transport any `Linear KB` structure on `SheetVU V U C` across `unfubiniMap` to `SheetProd V U C`. -/
def unfubiniLinear [lin2 : (SheetVU V U C).Linear KB] : (SheetProd V U C).Linear KB where
  scalar a :=
    { app := fun x => (unfubiniMap V U C).arr ((Linear.scalar a).app ((fubiniMap V U C).ob x))
      on := fun x => by
        have hon := map_arr_on (unfubiniMap V U C) ((Linear.scalar a).on ((fubiniMap V U C).ob x))
        rwa [show (unfubiniMap V U C).ob ((fubiniMap V U C).ob x) = x from
          unfubini_fubiniOb V U C x] at hon
      natural := fun f => by
        have hnat := (Linear.scalar a).natural ((fubiniMap V U C).arr f)
        have h1 := congrArg (unfubiniMap V U C).arr hnat
        rw [map_arr_compT (unfubiniMap V U C) (((Linear.scalar a).on _).tgt),
          map_arr_compT (unfubiniMap V U C) (((Linear.scalar a).on _).src.symm),
          show (unfubiniMap V U C).arr ((fubiniMap V U C).arr f) = f from unfubini_fubiniArr V U C f,
          (fubiniMap V U C).src_arr, (fubiniMap V U C).tgt_arr] at h1
        exact h1
      stable := fun x u hu => by
        have hfu : fubCut V U C u ≤ ((fubiniMap V U C).ob x).full :=
          (Map.PP.full (F := fubiniMap V U C) x (Map.Total.all _)) ▸ (fubCut_le_iff V U C).mpr hu
        have hst := (Linear.scalar a).stable ((fubiniMap V U C).ob x) (fubCut V U C u) hfu
        have h2 := Map.PP.map (F := unfubiniMap V U C) ((Linear.scalar a).app ((fubiniMap V U C).ob x))
          (fubCut V U C u) (Map.Total.all _) (Map.Total.all _)
          (by rw [((Linear.scalar a).on _).src]; exact hfu)
        change unfubCut V U C (((Linear.scalar a).app ((fubiniMap V U C).ob x)).map (fubCut V U C u)) =
          ((unfubiniMap V U C).arr ((Linear.scalar a).app ((fubiniMap V U C).ob x))).map
            (unfubCut V U C (fubCut V U C u)) at h2
        rw [unfub_fubCut V U C] at h2
        rw [← h2]
        exact (fubCut_le_iff V U C).mp (by rw [fub_unfubCut V U C]; exact hst) }
  add x a b := by
    change (unfubiniMap V U C).arr ((Linear.scalar (a + b)).app ((fubiniMap V U C).ob x)) =
      (unfubiniMap V U C).arr ((Linear.scalar a).app ((fubiniMap V U C).ob x)) +
      (unfubiniMap V U C).arr ((Linear.scalar b).app ((fubiniMap V U C).ob x))
    rw [Linear.add, map_arr_addT (unfubiniMap V U C) ⟨((Linear.scalar a).on _).src.trans ((Linear.scalar b).on _).src.symm,
      ((Linear.scalar a).on _).tgt.trans ((Linear.scalar b).on _).tgt.symm⟩]
  mul x a b := by
    change (unfubiniMap V U C).arr ((Linear.scalar (a * b)).app ((fubiniMap V U C).ob x)) =
      ((unfubiniMap V U C).arr ((Linear.scalar a).app ((fubiniMap V U C).ob x))).comp
        ((unfubiniMap V U C).arr ((Linear.scalar b).app ((fubiniMap V U C).ob x)))
    rw [Linear.mul, map_arr_compT (unfubiniMap V U C)
      (((Linear.scalar b).on _).tgt.trans ((Linear.scalar a).on _).src.symm)]
  one x := by
    change (unfubiniMap V U C).arr ((Linear.scalar 1).app ((fubiniMap V U C).ob x)) = x.id
    rw [Linear.one, map_arr_idT (unfubiniMap V U C),
      show (unfubiniMap V U C).ob ((fubiniMap V U C).ob x) = x from unfubini_fubiniOb V U C x]

lemma unfubiniMap_sca [lin2 : (SheetVU V U C).Linear KB] (y : (SheetVU V U C).Ob) (a : KB) :
    letI : (SheetProd V U C).Linear KB := unfubiniLinear V U C
    (unfubiniMap V U C).arr (y.sca a) = ((unfubiniMap V U C).ob y).sca a := by
  change (unfubiniMap V U C).arr (y.sca a) =
    (unfubiniMap V U C).arr (((fubiniMap V U C).ob ((unfubiniMap V U C).ob y)).sca a)
  rw [show (fubiniMap V U C).ob ((unfubiniMap V U C).ob y) = y from fubini_unfubiniOb V U C y]

end Fubini

end Conjectures.Bsd.DiagFirst
