import Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHn

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `Perturb.lean` port (`close_history`!) and `HNOk` assembly helper for
`L-bsd-sha-av-tape-p457-sol-prof-hn` (`Prof` + `HN` half, PC #1).

Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ShaFiniteness/Tape/Perturb.lean
- OAI/NumberTheory/ShaFiniteness/Tape/LossCompare.lean (`idx_move`)
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod

open Filter Topology Function
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvTapeV1

section PerturbLayer

variable {D : Script} {S : Square D} (t : Tape S)

theorem tape_subPart_le {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (L : T.Lat) {d : ℝ} (hd : 0 ≤ d) :
    Tape.subPart U L (L.down d) ≤ L := fun _ hx => by
  obtain ⟨_, ha, _, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
  exact add_mem ha.1 (L.down_le hd hb)

theorem tape_down_le_subPart {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (L : T.Lat) (d : ℝ) :
    L.down d ≤ Tape.subPart U L (L.down d) := fun _ hx =>
  AddSubgroup.mem_sup.mpr ⟨0, zero_mem _, _, hx, zero_add _⟩

theorem tape_subPart_mono {H : Stage} {M : H.Motion} {T : Tower M}
    {U V : T.Sub} (hUV : U ≤ V) {L K : T.Lat} (hLK : L ≤ K) (d : ℝ) :
    Tape.subPart U L (L.down d) ≤ Tape.subPart V K (K.down d) := fun _ hx => by
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
  exact AddSubgroup.mem_sup.mpr ⟨a, ⟨hLK ha.1, hUV ha.2⟩, b, Tower.Lat.down_mono d hLK hb, rfl⟩

/-- `V.idx L (subPart U L (L.down d)) = d * (V.rank - U.rank)` when `U ≤ V` and `0 ≤ d`. -/
theorem tape_idx_subPart {H : Stage} {M : H.Motion} {T : Tower M}
    {U V : T.Sub} (hUV : U ≤ V) (L : T.Lat) {d : ℝ} (hd : 0 ≤ d) :
    V.idx L (Tape.subPart U L (L.down d)) = d * (V.rank - U.rank) := by
  let K : T.Lat := Tape.subPart U L (L.down d)
  have hKL : K ≤ L := tape_subPart_le U L hd
  have hDK : L.down d ≤ K := tape_down_le_subPart U L d
  have hadd : V.idx L K + V.idx K (L.down d) = V.idx L (L.down d) :=
    V.idx_add L K (L.down d)
  have hsubU : U.subLat K = U.subLat L :=
    le_antisymm (U.subLat_mono hKL) fun x hx =>
      AddSubgroup.mem_sup.mpr ⟨U.incl x, ⟨hx, x.property⟩, 0, zero_mem _, add_zero _⟩
  have hU_zero : U.idx L K = 0 := by
    rw [← U.idx_subLat, hsubU, Tower.Lat.idx_self]
  have htop : ∀ {W : T.Sub}, U ≤ W → W.cut K (L.down d) = ⊤ := fun {W} hUW =>
    top_unique fun z _ => by
      obtain ⟨⟨x, hx⟩, rfl⟩ := K.cls_surj (L.down d) z
      obtain ⟨y, hy, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
      refine Tower.Sub.mem_cut.mpr ⟨⟨y, AddSubgroup.mem_sup.mpr ⟨y, hy, 0, zero_mem _, add_zero _⟩⟩,
        hUW hy.2, ?_⟩
      rw [eq_comm, Tower.Lat.cls_eq_cls]
      simpa using (show b ∈ L.down d from hb)
  have hKD : V.idx K (L.down d) = U.idx L (L.down d) := by
    rw [← U.idx_add L K (L.down d), hU_zero, zero_add,
      V.idx_of_le hDK, U.idx_of_le hDK, htop hUV, htop le_rfl]
  rw [V.idx_down L d] at hadd
  rw [U.idx_down L d] at hKD
  linarith

def TapeNear (A B : t.Hist) (r : ℝ) : Prop :=
  ∃ C : t.Hist, (∀ v, t.lat C v ≤ t.lat A v) ∧ (∀ v, t.lat C v ≤ t.lat B v) ∧
    (t.deg A ⊤ - t.deg C ⊤) + (t.deg B ⊤ - t.deg C ⊤) ≤ r

theorem tape_near_self (A : t.Hist) : TapeNear t A A 0 :=
  ⟨A, fun _ => le_rfl, fun _ => le_rfl, by simp⟩

theorem tape_near_mono {A B : t.Hist} {r s : ℝ} (h : TapeNear t A B r) (hle : r ≤ s) :
    TapeNear t A B s := by
  obtain ⟨C, a, b, k⟩ := h
  exact ⟨C, a, b, k.trans hle⟩

theorem tape_red_top {v : AllVPlace D.K} (hreg : RegisterOk t) (hsq : SqFacts S)
    (hsat : SaturationOk t) (hvert : VerticalOk t) [S.W.C.Strict] :
    t.red v ⊤ = ⊤ := by
  have hadm : t.Adm ⊤ := subset_closure (defect_cheap_top t hsq hreg hsat).1
  exact Tower.Sub.eq_of_rank le_top (by
    rw [hvert.rank_red v hadm, len_top, hreg.total_cut, Tower.Sub.rank_top, hvert.vert_rank])

theorem tape_red_le_top (hreg : RegisterOk t) (hsq : SqFacts S) (hsat : SaturationOk t)
    (hvert : VerticalOk t) (X : t.Cut) (v : AllVPlace D.K) :
    t.red v X ≤ t.red v ⊤ := by
  have hadm : t.Adm ⊤ := subset_closure (defect_cheap_top t hsq hreg hsat).1
  by_cases h : t.Adm X
  · exact hvert.red_mono v h hadm le_top
  · simp [Tape.red, h]

theorem tape_deg_cons_top (hreg : RegisterOk t) (hsq : SqFacts S) (hsat : SaturationOk t)
    (hvert : VerticalOk t) {m : Move D.K t.Cut} (h : t.Adm m.X) (B : t.Hist) :
    t.deg (m :: B) ⊤ = t.deg B ⊤ - (VPlaceWeight m.v.2 * m.d) * (1 - len m.X) := by
  have hle : t.red m.v m.X ≤ t.red m.v ⊤ :=
    tape_red_le_top t hreg hsq hsat hvert m.X m.v
  rw [tape_deg_cons, tape_idx_subPart hle _ m.nonneg,
    hvert.rank_red m.v (subset_closure (defect_cheap_top t hsq hreg hsat).1),
    hvert.rank_red m.v h, len_top, hreg.total_cut]
  ring

theorem tape_lat_cons_mono (hvert : VerticalOk t) {A B : t.Hist}
    (h : ∀ v, t.lat A v ≤ t.lat B v) (m : Move D.K t.Cut)
    {X Y : t.Cut} (hX : t.Adm X) (hY : t.Adm Y) (hle : X ≤ Y) (v : AllVPlace D.K) :
    t.lat ({m with X := X} :: A) v ≤ t.lat ({m with X := Y} :: B) v := by
  classical
  simp only [tape_lat_cons]
  split
  · exact tape_subPart_mono (hvert.red_mono v hX hY hle) (h v) m.d
  · exact h v

theorem tape_dist_sol_of_le (hreg : RegisterOk t) (hsq : SqFacts S) (hsat : SaturationOk t)
    (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (sol_le_of_lat_le : ∀ {A B : t.Hist}, (∀ v, t.lat A v ≤ t.lat B v) → t.sol A ≤ t.sol B)
    {A B : t.Hist} (h : ∀ v, t.lat A v ≤ t.lat B v) (w : ℝ) :
    dist (t.sol A w) (t.sol B w) ≤ t.deg B ⊤ - t.deg A ⊤ := by
  have htop : t.Small ⊤ := (defect_cheap_top t hsq hreg hsat).1
  have hgr (H : t.Hist) : Tendsto (fun u => len (t.sol H u) - u) atTop (𝓝 (t.deg H ⊤)) := by
    have := sec_growth' H htop
    simpa only [Tape.sec, sat_top_of_reg t, Pi.top_apply, inf_top_eq, len_top,
      hreg.total_cut, mul_one] using this
  apply ge_of_tendsto ((hgr B).sub (hgr A))
  filter_upwards [eventually_ge_atTop w] with s hs
  rw [← hsol.prefixClosed_sol A hs, ← hsol.prefixClosed_sol B hs,
    sub_sub_sub_cancel_right, ← dist_rank_of_le (sol_le_of_lat_le h s)]
  exact Stage.Obj.Hom.dist_comap_le ..

theorem tape_near_sol (hreg : RegisterOk t) (hsq : SqFacts S) (hsat : SaturationOk t)
    (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (sol_le_of_lat_le : ∀ {A B : t.Hist}, (∀ v, t.lat A v ≤ t.lat B v) → t.sol A ≤ t.sol B)
    {A B : t.Hist} {r : ℝ} (h : TapeNear t A B r) (w : ℝ) :
    dist (t.sol A w) (t.sol B w) ≤ r := by
  obtain ⟨C, a, b, k⟩ := h
  exact (dist_triangle_left _ _ (t.sol C w)).trans
    ((add_le_add (tape_dist_sol_of_le t hreg hsq hsat hsol sec_growth' sol_le_of_lat_le a w)
      (tape_dist_sol_of_le t hreg hsq hsat hsol sec_growth' sol_le_of_lat_le b w)).trans k)

theorem tape_near_deg (hreg : RegisterOk t) (hsq : SqFacts S) (hsat : SaturationOk t)
    (hvert : VerticalOk t)
    {A B : t.Hist} {r : ℝ} (h : TapeNear t A B r) (X : t.Cut) :
    |t.deg A X - t.deg B X| ≤ r := by
  obtain ⟨C, a, b, k⟩ := h
  have d := add_le_add
    (tape_deg_diff_mono t a (tape_red_le_top t hreg hsq hsat hvert X))
    (tape_deg_diff_mono t b (tape_red_le_top t hreg hsq hsat hvert X))
  exact abs_le.mpr (by constructor <;> linarith [tape_deg_mono t a X, tape_deg_mono t b X])

theorem tape_near_cons (hop : OpFacts D) (hreg : RegisterOk t) (hsq : SqFacts S)
    (hsat : SaturationOk t) (hvert : VerticalOk t)
    {A B : t.Hist} {r : ℝ} (h : TapeNear t A B r)
    (m : Move D.K t.Cut) {X Y : t.Cut} (hX : t.Adm X) (hY : t.Adm Y) :
    TapeNear t ({m with X := X} :: A) ({m with X := Y} :: B)
      ((VPlaceWeight m.v.2 * m.d) * dist X Y + r) := by
  obtain ⟨C, a, b, k⟩ := h
  obtain ⟨x, hx, lx⟩ := mem_closure_iff_seq_limit.mp hX
  obtain ⟨y, hy, ly⟩ := mem_closure_iff_seq_limit.mp hY
  have had : t.Adm (X ⊓ Y) :=
    isClosed_closure.mem_of_tendsto ((continuous_inf.tendsto (X, Y)).comp (lx.prodMk_nhds ly))
      (Eventually.of_forall fun n => subset_closure (defect_small_inf t hop hsq hreg hsat (hx n) (hy n)))
  refine ⟨{m with X := X ⊓ Y} :: C,
    tape_lat_cons_mono t hvert a m had hX inf_le_left,
    tape_lat_cons_mono t hvert b m had hY inf_le_right, ?_⟩
  rw [tape_deg_cons_top t hreg hsq hsat hvert hX,
    tape_deg_cons_top t hreg hsq hsat hvert had,
    tape_deg_cons_top t hreg hsq hsat hvert hY,
    dist_eq_d1, d1, gap_eq, gap_eq, inf_comm Y X]
  dsimp only
  linarith

def histCost (B : t.Hist) : ℝ := (B.map fun m => VPlaceWeight m.v.2 * m.d).sum

theorem histCost_nonneg (B : t.Hist) : 0 ≤ histCost t B := by
  induction B with
  | nil => simp [histCost]
  | cons m B ih =>
    exact add_nonneg (mul_nonneg (VPlaceWeight_pos m.v.2).le m.nonneg) ih

theorem tape_near_instCut (hop : OpFacts D) (hreg : RegisterOk t) (hsq : SqFacts S)
    (hsat : SaturationOk t) (hvert : VerticalOk t)
    {B : t.Hist} (hB : B.On t.Adm) {δ : ℝ} {f : t.Cut → t.Cut}
    (h : B.On fun X => t.Adm (f X) ∧ dist (f X) X < δ) :
    TapeNear t (B.instCut f) B (histCost t B * δ) := by
  induction B with
  | nil => simpa [histCost, History.instCut] using tape_near_self t []
  | cons m B ih =>
    have hcost : histCost t (m :: B) = VPlaceWeight m.v.2 * m.d + histCost t B := rfl
    rw [hcost, add_mul]
    have hhead := h m (List.mem_cons_self ..)
    have htail : History.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ) B :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hBhead := hB m (List.mem_cons_self ..)
    have hBtail : History.On t.Adm B := fun x hx => hB x (List.mem_cons_of_mem _ hx)
    exact tape_near_mono t
      (tape_near_cons t hop hreg hsq hsat hvert (ih hBtail htail) m hhead.1 hBhead)
      (add_le_add (mul_le_mul_of_nonneg_left hhead.2.le
        (mul_nonneg (VPlaceWeight_pos m.v.2).le m.nonneg)) le_rfl)

/-- Complete `Perturb.lean` proof of `HNOk.close_history`! -/
theorem tape_close_history (hop : OpFacts D) (hreg : RegisterOk t) (hsq : SqFacts S)
    (hsat : SaturationOk t) (hvert : VerticalOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (sol_le_of_lat_le : ∀ {A B : t.Hist}, (∀ v, t.lat A v ≤ t.lat B v) → t.sol A ≤ t.sol B)
    {B : t.Hist} (hB : B.On t.Adm) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : t.Cut → t.Cut,
      B.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ) →
        (∀ w, dist (t.sol (B.instCut f) w) (t.sol B w) < ε) ∧
        (∀ X, |t.deg (B.instCut f) X - t.deg B X| < ε) := by
  have hpos : 0 < histCost t B + 1 := add_pos_of_nonneg_of_pos (histCost_nonneg t B) zero_lt_one
  refine ⟨ε / (histCost t B + 1), div_pos hε hpos, fun f hf => ?_⟩
  have hk : histCost t B * (ε / (histCost t B + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ hpos]; linarith
  have hn := tape_near_instCut t hop hreg hsq hsat hvert hB hf
  exact ⟨fun w => (tape_near_sol t hreg hsq hsat hsol sec_growth' sol_le_of_lat_le hn w).trans_lt hk,
         fun X => (tape_near_deg t hreg hsq hsat hvert hn X).trans_lt hk⟩

/-- Single combined entry point producing `ProfilesOk t ∧ HNOk t` directly! -/
theorem profiles_and_hn (hop : OpFacts D) (hsq : SqFacts S)
    (hreg : RegisterOk t) (hsat : SaturationOk t) (hgen : GenerationOk t)
    (hvert : VerticalOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (sol_le_of_lat_le : ∀ {A B : t.Hist}, (∀ v, t.lat A v ≤ t.lat B v) → t.sol A ≤ t.sol B) :
    ProfilesOk t ∧ HNOk t :=
  ⟨profiles_of_trend t hop hsq hreg hsat hgen hsol sec_growth',
   hn_of_trend t hop hsq hreg hsat hgen hsol sec_growth'
     (fun {_} hB {_} hε => tape_close_history t hop hreg hsq hsat hvert hsol sec_growth' sol_le_of_lat_le hB hε)⟩

end PerturbLayer

end Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod
