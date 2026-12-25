import Conjectures.Bsd.ClosureShaAvTapeV1

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure `RankLat` / `Delay` / `Loss` / `Observe` / `Upper` layer for
`L-bsd-sha-av-tape-p457-sol-prof-hn` (`Prof` + `HN` half, PC #1).

Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ShaFiniteness/Tape/{Delay,Loss,LossCompare,Observe}.lean
- OAI/NumberTheory/ShaFiniteness/FoldedSq/Upper.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod

open Filter Topology Function
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvTapeV1

/-! ## Part 1: `Delay.Good` calculus (`Tape/Delay.lean`) -/

section DelayCalc

variable {L : Type*} [RankLat L] {D : Delay L} (h : D.Good) {X Y : L} {s t : ℝ}

theorem delay_le_leader (hX : D.Opt s X) : X ≤ D.leader s :=
  le_sSup (s := {Z | D.Opt s Z}) hX

include h in
theorem delay_gap_le (hX : D.Small X) (hY : D.Small Y) (s t : ℝ) :
    (t - s) * gap X Y ≤
      D.value s - (D.deg X + s * len X) + (D.value t - (D.deg Y + t * len Y)) := by
  rw [gap]
  linear_combination h.super hX hY + h.bound (h.inf hX hY) s + h.bound (h.sup hX hY) t
    - t * len_val X Y

include h in
theorem delay_opt_mono (hX : D.Opt s X) (hY : D.Opt t Y) (hlt : s < t) : X ≤ Y := by
  have q := delay_gap_le h hX.1 hY.1 s t
  rw [hX.2, hY.2, sub_self, sub_self, add_zero] at q
  exact le_of_gap (nonpos_of_mul_nonpos_right q (sub_pos.mpr hlt))

include h in
theorem delay_right_limit {f : ℝ → L} (hf : ∀ u, s < u → D.Opt u (f u)) :
    D.Opt s (D.leader s) ∧ Tendsto f (𝓝[>] s) (𝓝 (D.leader s)) := by
  let Z := ⨅ u : Set.Ioi s, f u
  have hm : Monotone fun u : Set.Ioi s => f u := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hl
    · exact le_refl _
    exact delay_opt_mono h (hf a a.property) (hf b b.property) hl
  have hlim : Tendsto f (𝓝[>] s) (𝓝 Z) := by
    rw [← map_coe_Ioi_atBot, tendsto_map'_iff]
    exact tendsto_atBot_iInf hm
  have hZ : D.Opt s Z := by
    obtain ⟨W, hW⟩ := h.attain s
    have hr : Tendsto (fun u : ℝ => u) (𝓝[>] s) (𝓝 s) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hlim_len : Tendsto (fun u => len (f u)) (𝓝[>] s) (𝓝 (len Z)) :=
      continuous_len.continuousAt.tendsto.comp hlim
    have hbound := h.closed.mem_of_tendsto
      (hlim.prodMk_nhds
        (((tendsto_const_nhds (x := D.deg W)).add (hr.mul_const (len W))).sub
          (hr.mul hlim_len))) (by
            filter_upwards [self_mem_nhdsWithin] with u hu
            exact ⟨(hf _ hu).1,
              sub_le_iff_le_add.mpr ((h.bound hW.1 u).trans_eq (hf _ hu).2.symm)⟩)
    exact ⟨hbound.1, le_antisymm (h.bound hbound.1 s)
      (hW.2 ▸ sub_le_iff_le_add.mp hbound.2)⟩
  have he : D.leader s = Z :=
    le_antisymm
      (sSup_le fun _ hW => le_iInf fun u => delay_opt_mono h hW (hf _ u.property) u.property)
      (delay_le_leader hZ)
  rw [he]
  exact ⟨hZ, hlim⟩

include h in
theorem delay_opt_leader (s : ℝ) : D.Opt s (D.leader s) := by
  choose f hf using h.attain
  exact (delay_right_limit h (s := s) fun u _ => hf u).1

include h in
theorem delay_mono : Monotone D.leader := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | hl
  · exact le_refl _
  exact delay_opt_mono h (delay_opt_leader h _) (delay_opt_leader h _) hl

include h in
theorem delay_right (s : ℝ) : Tendsto D.leader (𝓝[>] s) (𝓝 (D.leader s)) :=
  (delay_right_limit h fun u _ => delay_opt_leader h u).2

end DelayCalc

/-! ## Part 2: Upper semicontinuity (`FoldedSq/Upper.lean` + `Tape/Upper.lean`) -/

section UpperSemicont

theorem gap_sup_le_add {L : Type*} [RankLat L] (A B X : L) :
    gap (A ⊔ B) X ≤ gap A X + gap B X := by
  have h1 : A ⊔ B ≤ (A ⊔ X) ⊔ (B ⊔ X) := sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right)
  have h2 := len_val (A ⊔ X) (B ⊔ X)
  have h3 : X ≤ (A ⊔ X) ⊓ (B ⊔ X) := le_inf le_sup_right le_sup_right
  have h4 : (A ⊔ X) ⊔ (B ⊔ X) = A ⊔ B ⊔ X := by ac_rfl
  rw [gap_eq_sup, gap_eq_sup, gap_eq_sup]
  linarith [len_mono (sup_le_sup_right (le_refl (A ⊔ B)) X), len_mono h3,
    show len (A ⊔ B ⊔ X) ≤ len ((A ⊔ X) ⊔ (B ⊔ X)) from len_mono (by rw [h4])]

theorem tendsto_gap_len {L : Type*} [RankLat L] {ι : Type*} {l : Filter ι}
    {A B : ι → L} {a b : L} (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b)) :
    Tendsto (fun i => gap (A i) (B i)) l (𝓝 (gap a b)) := by
  have hs : Tendsto (fun i => len (A i ⊔ B i) - len (B i)) l (𝓝 (len (a ⊔ b) - len b)) :=
    (continuous_len.continuousAt.tendsto.comp ((continuous_sup.tendsto (a, b)).comp (hA.prodMk_nhds hB))).sub
      (continuous_len.continuousAt.tendsto.comp hB)
  rw [gap_eq_sup]
  exact hs.congr fun i => (gap_eq_sup (A i) (B i)).symm

theorem gap_finset_sup_le {L : Type*} [RankLat L] {ι : Type*} (s : Finset ι)
    (f : ι → L) (X : L) : gap (s.sup f) X ≤ ∑ i ∈ s, gap (f i) X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gap_eq_sup]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (gap_sup_le_add _ _ _).trans (add_le_add le_rfl ih)

theorem gap_iSup_le_of_hasSum {L : Type*} [RankLat L] (f : ℕ → L) (X : L)
    {g : ℕ → ℝ} {r : ℝ} (hs : HasSum g r) (hle : ∀ j, gap (f j) X ≤ g j) :
    gap (⨆ j, f j) X ≤ r := by
  have hm : Monotone fun n : ℕ => (Finset.range n).sup f :=
    fun _ _ h => Finset.sup_mono (Finset.range_mono h)
  have hsup : ⨆ n : ℕ, (Finset.range n).sup f = ⨆ j : ℕ, f j :=
    le_antisymm (iSup_le fun n => Finset.sup_le fun j _ => le_iSup f j)
      (iSup_le fun j => (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
        (le_iSup (fun n => (Finset.range n).sup f) (j + 1)))
  have hlim : Tendsto (fun n : ℕ => gap ((Finset.range n).sup f) X) atTop (𝓝 (gap (⨆ j, f j) X)) := by
    rw [← hsup]
    exact tendsto_gap_len (tendsto_atTop_iSup hm) tendsto_const_nhds
  exact le_of_tendsto_of_tendsto' hlim hs.tendsto_sum_nat fun n =>
    (gap_finset_sup_le _ f X).trans (Finset.sum_le_sum fun j _ => hle j)

theorem upper_gap {L R : Type*} [RankLat L] [RankLat R] {f : L → R} (hm : Monotone f)
    (h : ∀ Z : ℕ → L, Antitone Z → f (⨅ i, Z i) = ⨅ i, f (Z i))
    (X : L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ Y, gap Y X < δ → gap (f Y) (f X) < ε := by
  by_contra! k
  choose Y hy hk using fun i : ℕ => k ((1 : ℝ) / 2 / 2 ^ i) (by positivity)
  let Z i := ⨆ j, Y (i + j)
  have hz : Antitone Z := by
    intro i j hij
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact iSup_le fun r => le_iSup_of_le (m + r) (by rw [add_assoc])
  have le (i : ℕ) : gap (Z i) X ≤ 1 / 2 ^ i := by
    refine gap_iSup_le_of_hasSum _ _ (hasSum_geometric_two' _) fun j => (hy (i + j)).le.trans_eq ?_
    rw [pow_add]; ring
  have hx : (⨅ i, Z i) ≤ X :=
    le_of_gap (le_of_tendsto_of_tendsto' (tendsto_gap_len (tendsto_atTop_iInf hz) tendsto_const_nhds)
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) le)
  have he : ε ≤ gap (⨅ i, f (Z i)) (f X) :=
    ge_of_tendsto' (tendsto_gap_len (tendsto_atTop_iInf (hm.comp_antitone hz)) tendsto_const_nhds)
      (fun i => (hk i).trans (gap_mono_left (hm (le_iSup (fun j => Y (i + j)) 0)) _))
  rw [← h Z hz, gap_eq_zero.mpr (hm hx)] at he
  exact hε.not_ge he

theorem tendsto_gap_upper {L R : Type*} [RankLat L] [RankLat R] {f : L → R} (hm : Monotone f)
    (h : ∀ Z : ℕ → L, Antitone Z → f (⨅ i, Z i) = ⨅ i, f (Z i))
    {ι : Type*} {l : Filter ι} {Y : ι → L} {X : L} (hY : Tendsto Y l (𝓝 X)) :
    Tendsto (fun i => gap (f (Y i)) (f X)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, k⟩ := upper_gap hm h X hε
  filter_upwards [Metric.tendsto_nhds.mp hY δ hδ] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gap_nonneg ..)]
  exact k _ (by
    rw [dist_eq_d1] at hi
    exact (le_add_of_nonneg_right (gap_nonneg ..)).trans_lt hi)

theorem wc_ss_grade {D : Script} {W : WC (scriptWt D)} [W.Sound]
    {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (ha : A.Semistable) (hb : B.Semistable) (hf : A.Integral B f)
    {X : A.obj.Cut} {Y : B.obj.Cut} (hx : A.Neutral X) (hy : B.Neutral Y) :
    A.Neutral (X ⊓ f.comap Y) ∧ B.Neutral (f.map X ⊔ Y) := by
  have t := WC.Sound.rebate hf X Y ∅ (fun _ => 0) (by simp)
  simp only [Finset.sum_empty, WithBot.coe_zero, add_zero] at t
  rw [hx, hy, add_zero] at t
  have h1 : A.deg (X ⊓ f.comap Y) ≤ 0 := ha.le _
  have h2 : B.deg (f.map X ⊔ Y) ≤ 0 := hb.le _
  exact ⟨le_antisymm h1 (t.trans (by simpa using add_le_add_right h2 _)),
         le_antisymm h2 (t.trans (by simpa using add_le_add_left h1 _))⟩

theorem wc_ss_inf {D : Script} {W : WC (scriptWt D)} [W.Sound]
    {A : W.Bundle} (ha : A.Semistable) {X Y : A.obj.Cut}
    (hx : A.Neutral X) (hy : A.Neutral Y) : A.Neutral (X ⊓ Y) := by
  simpa [Stage.Obj.Hom.id_comap] using
    (wc_ss_grade ha ha (WC.Sound.integral_id A) hx hy).1

theorem wc_ss_sup {D : Script} {W : WC (scriptWt D)} [W.Sound]
    {A : W.Bundle} (ha : A.Semistable) {X Y : A.obj.Cut}
    (hx : A.Neutral X) (hy : A.Neutral Y) : A.Neutral (X ⊔ Y) := by
  simpa [Stage.Obj.Hom.id_map] using
    (wc_ss_grade ha ha (WC.Sound.integral_id A) hx hy).2

theorem wc_ss_map {D : Script} {W : WC (scriptWt D)} [W.Sound]
    {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (ha : A.Semistable) (hb : B.Semistable) (hf : A.Integral B f)
    {X : A.obj.Cut} (hx : A.Neutral X) : B.Neutral (f.map X) := by
  simpa using (wc_ss_grade ha hb hf hx (WC.Sound.deg_bot B)).2

theorem tape_tendsto_sec_gap {D : Script} {S : Square D} (t : Tape S)
    (hreg : RegisterOk t) (hsat : SaturationOk t)
    (B : t.Hist) (w : ℝ)
    {ι : Type*} {l : Filter ι} {Z : ι → t.Cut} {X : t.Cut} (hZ : Tendsto Z l (𝓝 X)) :
    Tendsto (fun i => gap (t.sec B (Z i) w) (t.sec B X w)) l (𝓝 0) := by
  have hgen_mono : Monotone t.generic := fun _ _ hle => by
    have htake_mono : Monotone t.take :=
      fun _ _ h' => inf_eq_left.mp (by rw [← hreg.take_inf, inf_eq_left.mpr h'])
    exact htake_mono fun _ => Stage.Obj.Hom.map_mono _ (hle _)
  have hsat_mono : Monotone t.sat := fun _ _ hle u =>
    iSup_le fun T => iSup_le fun hT => iSup_le fun hn => iSup_le fun hk =>
      le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le hn (le_iSup_of_le (hk.trans hle) le_rfl)))
  have hneut_iInf : ∀ (A : ℕ → t.Cut) (u : ℝ),
      (S.V u).deg (⨅ i, t.sat (A i) u) = 0 := by
    intro A u
    let V := S.V u
    have hss := S.neutral u
    have hclosed : IsClosed {Y : V.obj.Cut | V.deg Y = 0} := by
      have heq : {Y : V.obj.Cut | V.deg Y = 0} = {Y | (0 : WithBot ℝ) ≤ V.deg Y} :=
        Set.ext fun Y => ⟨fun h => h.ge, fun h => le_antisymm (hss.le Y) h⟩
      rw [heq]; exact WC.Sound.usc V 0
    have hfin : ∀ (s : Finset ℕ), V.deg (s.inf fun i => t.sat (A i) u) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.inf_empty]; exact hss.top
      | insert i s _ ih =>
        rw [Finset.inf_insert]
        exact wc_ss_inf hss (hsat.deg_sat (A i) u) ih
    have hinf_eq : (⨅ i : ℕ, t.sat (A i) u) = ⨅ s : Finset ℕ, s.inf fun i => t.sat (A i) u :=
      le_antisymm (le_iInf fun s => Finset.le_inf fun i _ => iInf_le _ i)
        (le_iInf fun i => (iInf_le _ {i}).trans (by simp))
    have hmono : Antitone fun s : Finset ℕ => s.inf fun i => t.sat (A i) u :=
      fun _ _ hle => Finset.inf_mono hle
    rw [hinf_eq]
    exact hclosed.mem_of_tendsto (tendsto_atTop_iInf hmono) (Eventually.of_forall hfin)
  have hsat_iInf : ∀ (Y : ℕ → t.Cut), t.sat (⨅ i, Y i) = ⨅ i, t.sat (Y i) := fun Y => by
    refine le_antisymm (le_iInf fun i => hsat_mono (iInf_le _ i)) ?_
    have hmod : S.Module (⨅ i, t.sat (Y i)) := fun f hf hsc v u hu => by
      rw [iInf_apply, iInf_apply]
      exact le_iInf fun i => ((S.send f v u).map_mono (iInf_le _ i)).trans
        (hsat.module_sat (Y i) hf hsc hu)
    exact hsat.le_sat hmod (fun u => by rw [iInf_apply]; exact hneut_iInf Y u)
      (le_iInf fun i => (hgen_mono (iInf_le _ i)).trans (hsat.generic_sat_le (Y i)))
  refine tendsto_gap_upper (f := fun Y => t.sec B Y w)
    (fun _ _ hle => inf_le_inf le_rfl (hsat_mono hle w))
    (fun Y _ => by simp only [Tape.sec, hsat_iInf Y, iInf_apply]; exact inf_iInf) hZ

end UpperSemicont

/-! ## Part 3: Local lattice & index loss identities (`Tape/Loss.lean`, `Tape/LossCompare.lean`) -/

section LossCalc

variable {D : Script} {S : Square D} (t : Tape S)

theorem tape_step_eq_subPart (v : AllVPlace D.K) (X : t.Cut) (d : ℝ) (L : (t.vert v).Lat) :
    t.step v X d L = Tape.subPart (t.red v X) L (L.down d) := rfl

theorem tape_lat_cons (m : Move D.K t.Cut) (B : t.Hist) (v : AllVPlace D.K) [Decidable (m.v = v)] :
    t.lat (m :: B) v =
      if m.v = v then Tape.subPart (t.red v m.X) (t.lat B v) ((t.lat B v).down m.d) else t.lat B v := by
  by_cases h : m.v = v <;> simp [Tape.lat, h, tape_step_eq_subPart]

theorem tape_lat_cons_self (m : Move D.K t.Cut) (B : t.Hist) :
    t.lat (m :: B) m.v = Tape.subPart (t.red m.v m.X) (t.lat B m.v) ((t.lat B m.v).down m.d) := by
  classical
  rw [tape_lat_cons, ite_eq_left rfl]

theorem tape_lat_cons_of_ne {m : Move D.K t.Cut} {v : AllVPlace D.K} (h : m.v ≠ v) (B : t.Hist) :
    t.lat (m :: B) v = t.lat B v := by
  classical
  rw [tape_lat_cons, ite_eq_right h]

theorem tape_lat_cons_le (m : Move D.K t.Cut) (B : t.Hist) (v : AllVPlace D.K) :
    t.lat (m :: B) v ≤ t.lat B v := by
  classical
  rw [tape_lat_cons]
  split
  · exact fun x hx => by
      obtain ⟨_, ha, _, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
      exact add_mem ha.1 ((t.lat B v).down_le m.nonneg hb)
  · exact le_rfl

theorem tape_lat_append_le (A B : t.Hist) (v : AllVPlace D.K) :
    t.lat (A ++ B) v ≤ t.lat B v := by
  induction A with
  | nil => exact le_rfl
  | cons m A ih => exact (tape_lat_cons_le t m _ _).trans ih

theorem tape_lat_nonpos (B : t.Hist) (v : AllVPlace D.K) : t.lat B v ≤ 0 := by
  rw [← List.append_nil B]
  exact tape_lat_append_le t B [] v

theorem tape_lat_eventually (B : t.Hist) : ∀ᶠ v in cofinite, t.lat B v = 0 := by
  induction B with
  | nil => exact .of_forall fun _ => rfl
  | cons m B ih =>
    filter_upwards [ih, eventually_cofinite_ne m.v] with v hv hne
    rw [tape_lat_cons_of_ne t hne.symm, hv]

theorem tape_wloss_support_finite (B : t.Hist) (X : t.Cut) :
    HasFiniteSupport (fun v : AllVPlace D.K => VPlaceWeight v.2 * t.loss B v X) :=
  (eventually_cofinite (p := fun v : AllVPlace D.K => VPlaceWeight v.2 * t.loss B v X = 0)).mp (by
    filter_upwards [tape_lat_eventually t B] with v hv
    rw [Tape.loss, hv, Tower.Sub.idx_self, mul_zero])

theorem tape_idx_support_finite (A B : t.Hist) (X : t.Cut) :
    HasFiniteSupport (fun v : AllVPlace D.K =>
      VPlaceWeight v.2 * (t.red v X).idx (t.lat A v) (t.lat B v)) := by
  apply (eventually_cofinite (p := fun v : AllVPlace D.K =>
    VPlaceWeight v.2 * (t.red v X).idx (t.lat A v) (t.lat B v) = 0)).mp
  filter_upwards [tape_lat_eventually t A, tape_lat_eventually t B] with v h k
  rw [h, k, Tower.Sub.idx_self, mul_zero]

theorem tape_deg_sub (A B : t.Hist) (X : t.Cut) :
    t.deg A X - t.deg B X =
      ∑ᶠ v : AllVPlace D.K, VPlaceWeight v.2 * (t.red v X).idx (t.lat A v) (t.lat B v) := by
  rw [Tape.deg, Tape.deg, sub_sub_sub_cancel_left,
    ← finsum_sub_distrib (tape_wloss_support_finite t ..) (tape_wloss_support_finite t ..)]
  refine finsum_congr fun v => ?_
  rw [← mul_sub, Tape.loss, Tape.loss, ← (t.red v X).idx_add _ (t.lat A v) (t.lat B v)]
  ring

theorem tape_deg_mono {A B : t.Hist} (h : ∀ v, t.lat A v ≤ t.lat B v) (X : t.Cut) :
    t.deg A X ≤ t.deg B X := by
  rw [← sub_nonneg, tape_deg_sub]
  exact finsum_nonneg fun v => mul_nonneg (VPlaceWeight_pos v.2).le (Tower.Sub.idx_nonneg _ (h v))

theorem tape_deg_cons (m : Move D.K t.Cut) (B : t.Hist) (X : t.Cut) :
    t.deg (m :: B) X = t.deg B X -
      VPlaceWeight m.v.2 * (t.red m.v X).idx (t.lat B m.v)
        (Tape.subPart (t.red m.v m.X) (t.lat B m.v) ((t.lat B m.v).down m.d)) := by
  rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, tape_deg_sub, finsum_eq_single _ m.v,
    tape_lat_cons_self]
  intro v hv
  rw [tape_lat_cons_of_ne t hv.symm, Tower.Sub.idx_self, mul_zero]

theorem tape_deg_diff_mono {A B : t.Hist} {X Y : t.Cut}
    (h : ∀ v, t.lat A v ≤ t.lat B v) (k : ∀ v, t.red v X ≤ t.red v Y) :
    t.deg B X - t.deg A X ≤ t.deg B Y - t.deg A Y := by
  rw [tape_deg_sub, tape_deg_sub, ← sub_nonneg, ← finsum_sub_distrib
    (tape_idx_support_finite t ..) (tape_idx_support_finite t ..)]
  exact finsum_nonneg fun v => sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (Tower.Sub.idx_mono (k v) (h v)) (VPlaceWeight_pos v.2).le)

theorem tape_deg_nil (X : t.Cut) : t.deg [] X = -t.ht X := by
  simp [Tape.deg, Tape.loss, Tape.lat, Tower.Sub.idx_self]

theorem tape_deg_le_neg_ht (B : t.Hist) (X : t.Cut) : t.deg B X ≤ -t.ht X := by
  have h := tape_deg_mono t (A := B) (B := []) (tape_lat_nonpos t B) X
  simpa [tape_deg_nil] using h

end LossCalc

/-! ## Part 4: `Square.Observe` exhaustion (`Tape/Observe.lean`) -/

section ObserveCalc

variable {D : Script} {S : Square D}

structure SqObserve (S : Square D) where
  obj : S.W.C.Obj
  e (w : ℝ) : Stage.Obj.Hom (S.V w).obj obj
  pre {v w : ℝ} (h : v ≤ w) : (e w).comp (S.send 1 v w) = e v
  mod : S.Module (fun w => (e w).ker)

namespace SqObserve

def image (A : SqObserve S) (T : S.Sections) : A.obj.Cut := ⨆ w, (A.e w).map (T w)
def test (A : SqObserve S) (X : A.obj.Cut) : S.Sections := fun w => (A.e w).comap X

theorem image_mono (A : SqObserve S) : Monotone A.image :=
  fun _ _ h => iSup_mono fun w => Stage.Obj.Hom.map_mono _ (h w)

theorem le_image (A : SqObserve S) (T : S.Sections) (w : ℝ) :
    (A.e w).map (T w) ≤ A.image T :=
  le_iSup (fun w => (A.e w).map (T w)) w

theorem test_mono (A : SqObserve S) : Monotone A.test :=
  fun _ _ h _ => Stage.Obj.Hom.comap_mono _ h

def Separates (A B : SqObserve S) : Prop :=
  ∀ T, S.Module T → A.image (T ⊓ B.test ⊥) = A.image T

theorem separates_scalar (A B : SqObserve S) {f : D.R}
    (hf : Op.Good D.n f) (hsc : OpScalar f)
    (ha : ∀ v w, v + Op.cost D.n f ≤ w → (A.e w).comp (S.send f v w) = A.e v)
    (hb : ∀ v w, v + Op.cost D.n f ≤ w → (B.e w).comp (S.send f v w) = 0) :
    A.Separates B := by
  intro T hT
  refine le_antisymm (A.image_mono inf_le_left) (iSup_le fun v => ?_)
  rw [← ha v _ le_rfl, Stage.Obj.Hom.comp_map]
  refine (Stage.Obj.Hom.map_mono _ ?_).trans (A.le_image _ _)
  refine le_inf (hT hf hsc le_rfl) ((Stage.Obj.Hom.gc ..).mp ?_)
  rw [← Stage.Obj.Hom.comp_map, hb _ _ le_rfl]
  simp [Stage.Obj.Hom.zero_map]

variable {ι : Type*} (P : ι → SqObserve S)

def tests (X : ∀ i, (P i).obj.Cut) (s : Finset ι) : S.Sections :=
  ⨅ i ∈ s, (P i).test (X i)

theorem module_tests_bot (s : Finset ι) : S.Module (tests P ⊥ s) := by
  intro f hf hsc v w hw
  simp only [tests, iInf_apply]
  refine le_iInf fun i => le_iInf fun hi => ?_
  exact ((S.send f v w).map_mono (iInf_le_of_le i (iInf_le _ hi))).trans ((P i).mod hf hsc hw)

theorem tests_mono (s : Finset ι) {X Y : ∀ i, (P i).obj.Cut} (h : X ≤ Y) :
    tests P X s ≤ tests P Y s :=
  iInf_mono fun i => iInf_mono fun _ => (P i).test_mono (h i)

theorem tests_empty (X : ∀ i, (P i).obj.Cut) : tests P X ∅ = ⊤ := by simp [tests]

theorem tests_insert [DecidableEq ι] (X : ∀ i, (P i).obj.Cut) (i : ι) (s : Finset ι) :
    tests P X (insert i s) = (P i).test (X i) ⊓ tests P X s := by
  apply eq_of_forall_le_iff
  intro Y
  simp [tests, or_imp, forall_and]

theorem tendsto_image (A : SqObserve S) {T : S.Sections} (_h : S.Module T)
    (h1 : ∀ {v w : ℝ}, v ≤ w → (S.send 1 v w).map (T v) ≤ T w) :
    Tendsto (fun w => (A.e w).map (T w)) atTop (𝓝 (A.image T)) := by
  refine tendsto_atTop_iSup ?_
  intro v w hw
  dsimp only
  rw [← A.pre hw, Stage.Obj.Hom.comp_map]
  exact Stage.Obj.Hom.map_mono _ (h1 hw)

theorem image_tests_bot {T : S.Sections} (h : S.Module T) (s : Finset ι)
    (A : SqObserve S) (ha : ∀ i ∈ s, A.Separates (P i)) :
    A.image (T ⊓ tests P ⊥ s) = A.image T := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [tests_empty, inf_top_eq]
  | insert i s _ ih =>
    have hinf : S.Module (T ⊓ tests P ⊥ s) := fun f hf hsc v w hw => by
      rw [Pi.inf_apply, Pi.inf_apply]
      exact le_inf ((Stage.Obj.Hom.map_mono _ inf_le_left).trans (h hf hsc hw))
        ((Stage.Obj.Hom.map_mono _ inf_le_right).trans (module_tests_bot P s hf hsc hw))
    rw [tests_insert, Pi.bot_apply, inf_comm ((P i).test _), ← inf_assoc,
      (ha i (by simp)) _ hinf]
    exact ih (fun j hj => ha _ (Finset.mem_insert_of_mem hj))

theorem tendsto_step (A : SqObserve S) {T : S.Sections} (h : S.Module T)
    (h1 : ∀ {U : S.Sections}, S.Module U → ∀ {v w : ℝ}, v ≤ w → (S.send 1 v w).map (U v) ≤ U w)
    (s : Finset ι) (ha : ∀ i ∈ s, A.Separates (P i))
    (X : ∀ i, (P i).obj.Cut) (Y : A.obj.Cut) :
    Tendsto (fun w => gap ((A.e w).map (T w ⊓ tests P X s w)) Y)
      atTop (𝓝 (gap (A.image T) Y)) := by
  have hm : S.Module (T ⊓ tests P ⊥ s) := fun f hf hsc v w hw => by
    rw [Pi.inf_apply, Pi.inf_apply]
    exact le_inf ((Stage.Obj.Hom.map_mono _ inf_le_left).trans (h hf hsc hw))
      ((Stage.Obj.Hom.map_mono _ inf_le_right).trans (module_tests_bot P s hf hsc hw))
  have l := A.tendsto_image hm (h1 hm)
  rw [image_tests_bot P h s A ha] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_gap_len l tendsto_const_nhds)
    (tendsto_gap_len (A.tendsto_image h (h1 h)) tendsto_const_nhds)
    (fun w => gap_mono_left (Stage.Obj.Hom.map_mono _
      (inf_le_inf le_rfl (tests_mono P s bot_le w))) Y)
    (fun w => gap_mono_left (Stage.Obj.Hom.map_mono _ inf_le_left) Y)

theorem tendsto_tests {T : S.Sections} (h : S.Module T)
    (h1 : ∀ {U : S.Sections}, S.Module U → ∀ {v w : ℝ}, v ≤ w → (S.send 1 v w).map (U v) ≤ U w)
    (s : Finset ι)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (P i).Separates (P j))
    (X : ∀ i, (P i).obj.Cut) :
    Tendsto (fun w => gap (T w) (tests P X s w)) atTop
      (𝓝 (∑ i ∈ s, gap ((P i).image T) (X i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tests_empty, gap_eq]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, tests_insert]
    have e := ih fun _ h₁ _ h₂ =>
      hp _ (Finset.mem_insert_of_mem h₁) _ (Finset.mem_insert_of_mem h₂)
    have l := (P i).tendsto_step P h h1 s (fun j hj =>
      hp _ (by simp) _ (Finset.mem_insert_of_mem hj) (by rintro rfl; exact hi hj)) X (X i)
    refine (l.add e).congr fun w => ?_
    rw [Stage.Obj.Hom.gap_map, Pi.inf_apply, test, gap_eq, gap_eq, gap_eq, inf_assoc,
      inf_comm (tests P X s w)]
    ring

end SqObserve

end ObserveCalc

end Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod
