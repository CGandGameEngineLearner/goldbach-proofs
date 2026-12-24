import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltFreshFixed.CatBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CatTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.CohBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CohSat
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagCut

/-!
RFlag and dense_rFlag for Conjectures.Bsd.ClosureTiltFreshFixed.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.Geom

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.ShaFiniteness.F (atCut atCut_le)
open Conjectures.Bsd.TiltFresh.Cat Conjectures.Bsd.TiltFresh.CohH

section DenseRFlag

variable {W : Coh} [W.Metric]

/-- A simple flag on `A` whose cuts are all rational. -/
structure RFlag (W : Coh) [W.Metric] {A : W.C.Ob} (x : (W.η.ob A).Flag) : Prop where
  bundle : W.Bundle A
  simple : Simple x
  reg (t : ℝ) : W.Reg A (x.atCut t)

private lemma dense_simple_local {X : Type*} [Flags X] [CutTheory X] :
    Dense {x : X | Simple x} := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨z, hz_ball, hz_cap⟩ := Metric.dense_iff.mp ((BT.areaMetric X).dense) x (ε / 2) (by linarith)
  obtain ⟨a, b, ha, hb⟩ := hz_cap
  let b' := max a b
  have hab : a ≤ b' := le_max_left a b
  have hz_inCap : InCap a b' z := ⟨ha, hb.trans (anchor_mono (le_max_right a b))⟩
  let h := ε / (4 * (Real.sqrt (rate X) + 1))
  have hh : 0 < h := div_pos hε (by positivity)
  let g : ℝ → Obj X := fun t =>
    if t ≤ a then ⊤
    else if b' < t then ⊥
    else cut z (min b' (a + (Nat.ceil ((t - a) / h) : ℝ) * h))
  have hg_anti : Antitone g := by
    intro s t hst; unfold g
    by_cases hsa : s ≤ a
    · rw [if_pos hsa]; exact le_top
    · rw [if_neg hsa]
      have hta : ¬ t ≤ a := fun h1 => hsa (hst.trans h1)
      rw [if_neg hta]
      by_cases htb : b' < t
      · rw [if_pos htb]; exact bot_le
      · rw [if_neg htb]
        have hsb : ¬ b' < s := fun h1 => htb (h1.trans_le hst)
        rw [if_neg hsb]
        apply antitone_cut z; apply min_le_min le_rfl
        have hceilR : (Nat.ceil ((s - a) / h) : ℝ) ≤ (Nat.ceil ((t - a) / h) : ℝ) := by
          exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_right (sub_le_sub_right hst a) hh.le)
        nlinarith
  have hg_left : ∀ t, ContinuousWithinAt g (Iic t) t := by
    intro t; refine tendsto_const_nhds.congr' ?_
    by_cases hta : t ≤ a
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      simp only [g, if_pos hta, if_pos (hs.trans hta)]
    · by_cases htb : b' < t
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htb)] with s _ (hs : b' < s)
        have hsa : ¬ s ≤ a := fun h1 => (hab.trans_lt hs).not_ge h1
        simp only [g, if_neg hta, if_pos htb, if_neg hsa, if_pos hs]
      · have hpos : 0 < (t - a) / h := div_pos (sub_pos.mpr (lt_of_not_ge hta)) hh
        set k := Nat.ceil ((t - a) / h)
        have hk_pos : 0 < k := Nat.ceil_pos.mpr hpos
        have hk_gt : (k - 1 : ℝ) < (t - a) / h := by
          have h1 : ¬ (t - a) / h ≤ ((k - 1 : ℕ) : ℝ) := by
            intro hle; have := Nat.ceil_le.mpr hle; omega
          push_neg at h1; rwa [Nat.cast_sub hk_pos, Nat.cast_one] at h1
        have hlow : a + (k - 1 : ℝ) * h < t := by have := (lt_div_iff₀ hh).mp hk_gt; linarith
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (max_lt (lt_of_not_ge hta) hlow))] with s (hst : s ≤ t) hs_lo
        have hsa : ¬ s ≤ a := not_le.mpr ((le_max_left _ _).trans_lt hs_lo)
        have hsb : ¬ b' < s := fun h1 => htb (h1.trans_le hst)
        have hs_ceil : Nat.ceil ((s - a) / h) = k := by
          apply le_antisymm (Nat.ceil_mono (div_le_div_of_nonneg_right (sub_le_sub_right hst a) hh.le))
          have hgt : ((k - 1 : ℕ) : ℝ) < (s - a) / h := by
            rw [Nat.cast_sub hk_pos, Nat.cast_one, lt_div_iff₀ hh]
            have h2 := (le_max_right a (a + ((k : ℝ) - 1) * h)).trans_lt hs_lo; linarith
          have hnotle : ¬ Nat.ceil ((s - a) / h) ≤ k - 1 := fun hle =>
            hgt.not_ge ((Nat.le_ceil _).trans (by exact_mod_cast hle))
          omega
        simp only [g, ite_eq_right hta, ite_eq_right htb, ite_eq_right hsa, ite_eq_right hsb, hs_ceil]; rfl
  have hg_fil : IsFil g := isFil_bounded g hg_anti hg_left a b'
    (fun t ht => by unfold g; rw [if_pos ht])
    (fun t ht => by unfold g; rw [if_neg (fun h1 => (hab.trans_lt ht).not_ge h1), if_pos ht])
  let y := assemble X g
  have hy_cut : cut y = g := cut_assemble hg_fil
  have hy_simple : Simple y := by
    unfold Simple; rw [hy_cut]
    let N := Nat.ceil ((b' - a) / h) + 1
    let S : Set (Obj X) := {⊥, ⊤} ∪ (fun k : Fin N => cut z (min b' (a + (k : ℝ) * h))) '' univ
    refine (((Set.finite_singleton ⊤).insert ⊥).union
      ((Set.finite_univ (α := Fin N)).image (fun k : Fin N => cut z (min b' (a + (k : ℝ) * h))))).subset ?_
    rintro _ ⟨t, rfl⟩; unfold g
    by_cases hta : t ≤ a
    · rw [if_pos hta]; left; simp
    · rw [if_neg hta]
      by_cases htb : b' < t
      · rw [if_pos htb]; left; simp
      · rw [if_neg htb]; right
        have hle_N : Nat.ceil ((t - a) / h) < N := by
          have := Nat.ceil_mono (div_le_div_of_nonneg_right (sub_le_sub_right (not_lt.mp htb) a) hh.le)
          omega
        exact ⟨⟨Nat.ceil ((t - a) / h), hle_N⟩, trivial, rfl⟩
  have hy_le_z : y ≤ z := by
    rw [le_iff_cut]; intro t; rw [hy_cut]; unfold g
    by_cases hta : t ≤ a
    · rw [if_pos hta, hz_inCap.cut_top hta]
    · rw [if_neg hta]
      by_cases htb : b' < t
      · rw [if_pos htb]; exact bot_le
      · rw [if_neg htb]; apply antitone_cut z; refine le_min (not_lt.mp htb) ?_
        have := (div_le_iff₀ hh).mp (Nat.le_ceil ((t - a) / h)); linarith
  have hshift_le_y : shift z (-h) ≤ y := by
    rw [le_iff_cut]; intro t; rw [hy_cut, cut_shift, sub_neg_eq_add]; unfold g
    by_cases hta : t ≤ a
    · rw [if_pos hta]; exact le_top
    · rw [if_neg hta]
      by_cases htb : b' < t
      · rw [if_pos htb, hz_inCap.cut_bot (by linarith)]
      · rw [if_neg htb]; apply antitone_cut z; refine (min_le_right _ _).trans ?_
        have h1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr (le_of_not_ge hta)) hh.le)
        have h2 := mul_lt_mul_of_pos_right h1 hh
        rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h2; linarith
  have hdist_yz : dist y z < ε / 2 := by
    have hchain := dist_sq_chain hshift_le_y hy_le_z
    have hle : dist y z ≤ dist (shift z (-h)) z :=
      le_of_sq_le_sq (by nlinarith [sq_nonneg (dist (shift z (-h)) y)]) dist_nonneg
    rw [dist_to_shift, abs_neg, abs_of_pos hh] at hle
    exact hle.trans_lt (calc Real.sqrt (rate X) * h
        < (Real.sqrt (rate X) + 1) * h := mul_lt_mul_of_pos_right (by linarith) hh
      _ = ε / 4 := by unfold h; field_simp
      _ < ε / 2 := by linarith)
  refine ⟨y, ?_, hy_simple⟩
  rw [Metric.mem_ball]
  exact (dist_triangle y z x).trans_lt (by linarith [Metric.mem_ball.mp hz_ball])

theorem dense_rFlag [W.Dense] {A : W.C.Ob} (hA : W.Bundle A) :
    Dense {x : (W.η.ob A).Flag | RFlag W x} := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨y, hy_ball, hy_simple⟩ := Metric.dense_iff.mp dense_simple_local x (ε / 2) (by linarith)
  obtain ⟨a, b, ha, hb⟩ := hy_simple.capped
  -- Shift y so anchor 0 ≤ y, build SGrid, approximate each cut, shift back
  let y0 := shift y (-a)
  have hy0_s : Simple y0 := hy_simple.shift (-a)
  have hy0_0 : anchor 0 ≤ y0 := by
    have := InCap.shift ⟨ha, hb⟩ (-a)
    simpa [y0] using this.1
  obtain ⟨g, _⟩ := SGrid.exists_of_simple_nonneg hy0_s hy0_0
  let L := g.val (Fin.last g.n)
  have hL_nn : 0 ≤ L := g.nonneg (Fin.last g.n)
  let δ := ε ^ 2 / (16 * (L + 1) ^ 2 * (g.n + 1 : ℝ) + 1)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hε) (by positivity)
  have hex_reg : ∀ i : Fin g.n, ∃ V : W.G.Cut, W.Reg A V ∧ dist V (y0.atCut (g.val i.succ)) < δ := by
    intro i
    have hhost : W.Host A (y0.atCut (g.val i.succ)) := ⟨hA, atCut_le y0 _⟩
    have hmem := (Coh.Dense.visible hhost).mem_closure
    obtain ⟨V, hVreg, hVdist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
    exact ⟨V, hVreg, by rwa [dist_comm]⟩
  choose V hVreg hVdist using hex_reg
  -- Take suffix suprema W_i = ⊔_{j ≥ i} V_j to make them antitone and rational
  let Wcut : Fin g.n → W.G.Cut := fun i =>
    Finset.sup' (Finset.univ.filter (fun j : Fin g.n => i ≤ j))
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ V
  have hW_reg : ∀ i : Fin g.n, W.Reg A (Wcut i) := fun i => by
    have hne : (Finset.univ.filter (fun j : Fin g.n => i ≤ j)).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    exact Finset.sup'_induction hne V (fun _ h1 _ h2 => reg_sup W h1 h2) (fun j _ => hVreg j)
  have hW_anti : ∀ {i j : Fin g.n}, i ≤ j → Wcut j ≤ Wcut i := fun {i j} hij =>
    Finset.sup'_le _ _ fun k hk =>
      Finset.le_sup' V (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.trans (Finset.mem_filter.mp hk).2⟩)
  have hW_dist : ∀ i : Fin g.n, dist (Wcut i) (y0.atCut (g.val i.succ)) ≤ (g.n : ℝ) * δ := fun i => by
    set U := y0.atCut (g.val i.succ)
    have hne : (Finset.univ.filter (fun j : Fin g.n => i ≤ j)).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    have hU_eq : Finset.sup' _ hne (fun j => y0.atCut (g.val j.succ)) = U := by
      refine le_antisymm (Finset.sup'_le _ _ fun j hj =>
        atCut_antitone y0 (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr (Finset.mem_filter.mp hj).2))) ?_
      exact Finset.le_sup' (fun j : Fin g.n => y0.atCut (g.val j.succ)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    rw [Cut.dist_eq, ← hU_eq]
    have hsup_le : ∀ (s : Finset (Fin g.n)) (hs : s.Nonempty),
        d1 (s.sup' hs V) (s.sup' hs (fun j => y0.atCut (g.val j.succ))) ≤
          ∑ j ∈ s, d1 (V j) (y0.atCut (g.val j.succ)) := fun s hs => by
      induction s using Finset.cons_induction with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | cons k t hk ih =>
        by_cases ht : t.Nonempty
        · rw [Finset.sup'_cons ht, Finset.sup'_cons ht, Finset.sum_cons]
          exact (d1_sup_le _ _ _ _).trans (add_le_add le_rfl (ih ht))
        · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
          subst hte; simp
    calc d1 (Finset.sup' _ hne V) (Finset.sup' _ hne (fun j => y0.atCut (g.val j.succ)))
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin g.n => i ≤ j), d1 (V j) (y0.atCut (g.val j.succ)) :=
          hsup_le _ hne
      _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin g.n => i ≤ j), δ :=
          Finset.sum_le_sum fun j _ => (show dist (V j) _ = d1 (V j) _ from rfl) ▸ (hVdist j).le
      _ ≤ ∑ _j : Fin g.n, δ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hδ.le
      _ = (g.n : ℝ) * δ := by simp
  -- Assemble step function f : ℝ → Set.Iic (W.η.ob A).full
  let f : ℝ → Set.Iic (W.η.ob A).full := fun t =>
    if ht0 : t ≤ 0 then ⊤
    else if htL : L < t then ⊥
    else
      have hex : ∃ i : Fin g.n, g.val i.castSucc < t ∧ t ≤ g.val i.succ := by
        have ht0' : 0 < t := lt_of_not_ge ht0
        have htL' : t ≤ L := not_lt.mp htL
        let P : Fin (g.n + 1) → Prop := fun k => t ≤ g.val k
        have hne : (Finset.univ.filter P).Nonempty := ⟨Fin.last g.n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htL'⟩⟩
        let m := (Finset.univ.filter P).min' hne
        have hm_le : t ≤ g.val m := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hm_ne : m ≠ 0 := by intro he; rw [he, g.zero_eq] at hm_le; linarith
        let k : Fin g.n := ⟨m.val - 1, by omega⟩
        have hk_s : k.succ = m := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => hm_ne (Fin.ext h))))
        refine ⟨k, ?_, hk_s ▸ hm_le⟩
        by_contra hc; push Not at hc
        exact (hk_s ▸ k.castSucc_lt_succ).not_ge
          (Finset.min'_le _ k.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ k.castSucc, show P k.castSucc from hc⟩))
      ⟨Wcut hex.choose, (hW_reg hex.choose).le⟩
  have hf_on_interval : ∀ (i : Fin g.n) {t : ℝ}, g.val i.castSucc < t → t ≤ g.val i.succ →
      (f t : W.G.Cut) = Wcut i := by
    intro i t hlo hhi
    have ht0 : ¬ t ≤ 0 := not_le.mpr ((g.nonneg i.castSucc).trans_lt hlo)
    have htL : ¬ L < t := not_lt.mpr (hhi.trans (g.strictMono.monotone (Fin.le_last i.succ)))
    simp only [f, dite_eq_right ht0, dite_eq_right htL]
    let hex : ∃ j : Fin g.n, g.val j.castSucc < t ∧ t ≤ g.val j.succ := ⟨i, hlo, hhi⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = i := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (Classical.choose hex).succ ≤ i.castSucc := hlt
        have := g.strictMono.monotone hle; linarith [hspec.2]
      · have hle : i.succ ≤ (Classical.choose hex).castSucc := hgt
        have := g.strictMono.monotone hle; linarith [hspec.1]
    exact congrArg Wcut heq
  have hf_anti : Antitone f := by
    intro s t hst
    by_cases hs0 : s ≤ 0
    · change f t ≤ f s; simp only [f, dif_pos hs0]; exact le_top
    · have ht0 : ¬ t ≤ 0 := fun h => hs0 (hst.trans h)
      by_cases htL : L < t
      · change f t ≤ f s; simp only [f, dif_neg ht0, dif_pos htL]; exact bot_le
      · have hsL : ¬ L < s := fun h => htL (h.trans_le hst)
        have get_i : ∀ u, ¬ u ≤ 0 → ¬ L < u → ∃ i : Fin g.n, g.val i.castSucc < u ∧ u ≤ g.val i.succ := by
          intro u hu0 huL
          let P : Fin (g.n + 1) → Prop := fun k => u ≤ g.val k
          have hne : (Finset.univ.filter P).Nonempty := ⟨Fin.last g.n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp huL⟩⟩
          let m := (Finset.univ.filter P).min' hne
          have hm_le : u ≤ g.val m := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          have hm_ne : m ≠ 0 := by intro he; rw [he, g.zero_eq] at hm_le; exact hu0 (by linarith)
          let k : Fin g.n := ⟨m.val - 1, by omega⟩
          have hk_s : k.succ = m := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => hm_ne (Fin.ext h))))
          refine ⟨k, ?_, hk_s ▸ hm_le⟩
          by_contra hc; push_neg at hc
          exact (hk_s ▸ k.castSucc_lt_succ).not_ge (Finset.min'_le _ k.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
        obtain ⟨i, hil, hir⟩ := get_i s hs0 hsL
        obtain ⟨j, hjl, hjr⟩ := get_i t ht0 htL
        have hij : i ≤ j := by
          by_contra hlt; push_neg at hlt
          have := g.strictMono.monotone (show j.succ ≤ i.castSucc from hlt); linarith
        change (f t : W.G.Cut) ≤ (f s : W.G.Cut)
        rw [hf_on_interval i hil hir, hf_on_interval j hjl hjr]
        exact hW_anti hij
  have hf_left : ∀ t, ContinuousWithinAt f (Iic t) t := by
    intro t; refine tendsto_const_nhds.congr' ?_
    by_cases ht0 : t ≤ 0
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      simp only [f, dif_pos ht0, dif_pos (hs.trans ht0)]
    · by_cases htL : L < t
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htL)] with s _ (hs : L < s)
        have hs0 : ¬ s ≤ 0 := fun h => by linarith [hL_nn]
        simp only [f, dif_neg ht0, dif_pos htL, dif_neg hs0, dif_pos hs]
      · let P : Fin (g.n + 1) → Prop := fun k => t ≤ g.val k
        have hne : (Finset.univ.filter P).Nonempty := ⟨Fin.last g.n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp htL⟩⟩
        let m := (Finset.univ.filter P).min' hne
        have hm_le : t ≤ g.val m := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hm_ne : m ≠ 0 := by intro he; rw [he, g.zero_eq] at hm_le; exact ht0 (by linarith)
        let i : Fin g.n := ⟨m.val - 1, by omega⟩
        have hi_s : i.succ = m := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => hm_ne (Fin.ext h))))
        have hil : g.val i.castSucc < t := by
          by_contra hc; push_neg at hc
          exact (hi_s ▸ i.castSucc_lt_succ).not_ge (Finset.min'_le _ i.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
        have hir : t ≤ g.val i.succ := hi_s ▸ hm_le
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hil)] with s (hs : s ≤ t) hs_lo
        exact Subtype.ext ((hf_on_interval i hil hir).trans (hf_on_interval i hs_lo (hs.trans hir)).symm)
  have hf_fil : IsFil f := isFil_bounded (X := (W.η.ob A).Flag) f hf_anti hf_left 0 L
    (fun t ht => by dsimp only [f]; rw [dite_eq_left ht])
    (fun t ht => by dsimp only [f]; rw [dite_eq_right (not_le.mpr (hL_nn.trans_lt ht)), dite_eq_left ht])
  let z0 : (W.η.ob A).Flag := assemble _ f
  have hz0_cut : cut z0 = f := cut_assemble hf_fil
  let z : (W.η.ob A).Flag := shift z0 a
  have hz0_rflag : RFlag W z0 := by
    refine ⟨hA, ?_, ?_⟩
    · refine ((finite_singleton (⊤ : Set.Iic (W.η.ob A).full)).insert ⊥ |>.union
        (finite_univ.image fun i : Fin g.n => (⟨Wcut i, (hW_reg i).le⟩ : Set.Iic (W.η.ob A).full))).subset ?_
      rintro _ ⟨t, rfl⟩; rw [hz0_cut]
      by_cases ht0 : t ≤ 0
      · left; right; dsimp only [f]; rw [dite_eq_left ht0]; exact Set.mem_singleton ⊤
      · by_cases htL : L < t
        · left; left; simp only [f, dif_neg ht0, dif_pos htL]
        · right
          let P : Fin (g.n + 1) → Prop := fun k => t ≤ g.val k
          have hne : (Finset.univ.filter P).Nonempty := ⟨Fin.last g.n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp htL⟩⟩
          let m := (Finset.univ.filter P).min' hne
          have hm_le : t ≤ g.val m := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          have hm_ne : m ≠ 0 := by intro he; rw [he, g.zero_eq] at hm_le; exact ht0 (by linarith)
          let i : Fin g.n := ⟨m.val - 1, by omega⟩
          have hi_s : i.succ = m := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => hm_ne (Fin.ext h))))
          have hil : g.val i.castSucc < t := by
            by_contra hc; push_neg at hc
            exact (hi_s ▸ i.castSucc_lt_succ).not_ge (Finset.min'_le _ i.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
          exact ⟨i, trivial, Subtype.ext (hf_on_interval i hil (hi_s ▸ hm_le)).symm⟩
    · intro t; change W.Reg A (cut z0 t).1; rw [hz0_cut]
      by_cases ht0 : t ≤ 0
      · simp only [f, dif_pos ht0]; exact reg_full W hA
      · by_cases htL : L < t
        · simp only [f, dif_neg ht0, dif_pos htL]; exact reg_bot W hA
        · let P : Fin (g.n + 1) → Prop := fun k => t ≤ g.val k
          have hne : (Finset.univ.filter P).Nonempty := ⟨Fin.last g.n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp htL⟩⟩
          let m := (Finset.univ.filter P).min' hne
          have hm_le : t ≤ g.val m := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          have hm_ne : m ≠ 0 := by intro he; rw [he, g.zero_eq] at hm_le; exact ht0 (by linarith)
          let i : Fin g.n := ⟨m.val - 1, by omega⟩
          have hi_s : i.succ = m := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => hm_ne (Fin.ext h))))
          have hil : g.val i.castSucc < t := by
            by_contra hc; push_neg at hc
            exact (hi_s ▸ i.castSucc_lt_succ).not_ge (Finset.min'_le _ i.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
          rw [hf_on_interval i hil (hi_s ▸ hm_le)]; exact hW_reg i
  have hz_rflag : RFlag W z :=
    ⟨hA, hz0_rflag.simple.shift a, fun t => by
      have : z.atCut t = z0.atCut (t - a) := congrArg Subtype.val (cut_shift z0 a t)
      rw [this]; exact hz0_rflag.reg (t - a)⟩
  -- Bound dist z y = dist z0 y0 < ε / 2
  have hdist_zy : dist z y < ε / 2 := by
    have heq : dist z y = dist z0 y0 := by
      have hy_eq : y = shift y0 a := by simp [y0]
      rw [hy_eq]; exact dist_shift z0 y0 a
    rw [heq]
    have hsq : dist z0 y0 ^ 2 ≤ L * (2 * (L * ((g.n : ℝ) * δ))) := by
      have hz0_cap : InCap 0 L z0 :=
        ⟨anchor_le_iff.mpr (by rw [hz0_cut]; simp only [f, dif_pos le_rfl]),
         le_anchor_iff.mpr fun t ht => by
           rw [hz0_cut]; simp only [f, dif_neg (not_le.mpr (hL_nn.trans_lt ht)), dif_pos ht]⟩
      have hy0_cap : InCap 0 L y0 :=
        ⟨hy0_0, le_anchor_iff.mpr fun t ht => g.hi_bot t ht⟩
      have hcut_dist : ∀ t ∈ Ioc 0 L, dist (z0.atCut t) (y0.atCut t) ≤ (g.n : ℝ) * δ := by
        intro t ht
        let P : Fin (g.n + 1) → Prop := fun k => t ≤ g.val k
        have hne : (Finset.univ.filter P).Nonempty := ⟨Fin.last g.n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩⟩
        let m := (Finset.univ.filter P).min' hne
        have hm_le : t ≤ g.val m := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hm_ne : m ≠ 0 := by intro he; rw [he, g.zero_eq] at hm_le; exact ht.1.not_ge hm_le
        let i : Fin g.n := ⟨m.val - 1, by omega⟩
        have hi_s : i.succ = m := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun h => hm_ne (Fin.ext h))))
        have hil : g.val i.castSucc < t := by
          by_contra hc; push Not at hc
          exact (hi_s ▸ i.castSucc_lt_succ).not_ge
            (Finset.min'_le _ i.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ i.castSucc, show P i.castSucc from hc⟩))
        have hz_t : z0.atCut t = Wcut i := by
          change (cut z0 t).1 = Wcut i; rw [hz0_cut]; exact hf_on_interval i hil (hi_s ▸ hm_le)
        have hy_t : y0.atCut t = y0.atCut (g.val i.succ) :=
          congrArg Subtype.val (g.const i hil (hi_s ▸ hm_le))
        rw [hz_t, hy_t]; exact hW_dist i
      have hg_le : ∀ (u w : (W.η.ob A).Flag), InCap 0 L u → InCap 0 L w →
          (∀ i : Fin g.n, ∀ t ∈ Ioc (g.val i.castSucc) (g.val i.succ),
            HeckeWeil.AR.gap (u.atCut t) (w.atCut t) = HeckeWeil.AR.gap (u.atCut (g.val i.succ)) (w.atCut (g.val i.succ))) →
          (∀ t ∈ Ioc 0 L, HeckeWeil.AR.gap (u.atCut t) (w.atCut t) ≤ (g.n : ℝ) * δ) →
          HeckeWeil.AR.gap u w ≤ L * ((g.n : ℝ) * δ) := fun u w hu hw hconst hb => by
        have hg0 : HeckeWeil.AR.gap u w = ∫ t, HeckeWeil.AR.gap (cut u t) (cut w t) :=
          (integral_gap_cut u w).symm
        rw [hg0]
        have hzero : ∀ t, t ∉ Ioc 0 L → HeckeWeil.AR.gap (cut u t) (cut w t) = 0 := by
          intro t ht
          by_cases ht0 : t ≤ 0
          · rw [hu.cut_top ht0, hw.cut_top ht0, gap_self]
          · have hgt : L < t := by by_contra hle; exact ht ⟨lt_of_not_ge ht0, not_lt.mp hle⟩
            rw [hu.cut_bot hgt, hw.cut_bot hgt, gap_self]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
          ← intervalIntegral.integral_of_le hL_nn]
        have hsplit : ∀ k : ℕ, (hk : k ≤ g.n) →
            IntervalIntegrable (fun t => HeckeWeil.AR.gap (cut u t) (cut w t)) volume 0 (g.val ⟨k, by omega⟩) ∧
            (∫ t in (0 : ℝ)..g.val ⟨k, by omega⟩, HeckeWeil.AR.gap (cut u t) (cut w t)) ≤
              g.val ⟨k, by omega⟩ * ((g.n : ℝ) * δ) := fun k hk => by
          induction k with
          | zero =>
            rw [show g.val ⟨0, by omega⟩ = 0 from g.zero_eq]
            exact ⟨IntervalIntegrable.refl, by simp⟩
          | succ k ih =>
            obtain ⟨hi1, hb1⟩ := ih (Nat.le_of_succ_le hk)
            let i : Fin g.n := ⟨k, hk⟩
            have hle : g.val i.castSucc ≤ g.val i.succ := (g.strictMono i.castSucc_lt_succ).le
            have hpiece : ∀ t ∈ Ioc (g.val i.castSucc) (g.val i.succ),
                HeckeWeil.AR.gap (cut u t) (cut w t) =
                  HeckeWeil.AR.gap (u.atCut (g.val i.succ)) (w.atCut (g.val i.succ)) := fun t ht =>
              hconst i t ht
            have hi2 : IntervalIntegrable (fun t => HeckeWeil.AR.gap (cut u t) (cut w t))
                volume (g.val i.castSucc) (g.val i.succ) :=
              (intervalIntegrable_const (c := HeckeWeil.AR.gap (u.atCut (g.val i.succ)) (w.atCut (g.val i.succ)))).congr
                fun t ht => by rw [Set.uIoc_of_le hle] at ht; exact (hpiece t ht).symm
            have hval2 : (∫ t in g.val i.castSucc..g.val i.succ, HeckeWeil.AR.gap (cut u t) (cut w t)) =
                (g.val i.succ - g.val i.castSucc) * HeckeWeil.AR.gap (u.atCut (g.val i.succ)) (w.atCut (g.val i.succ)) := by
              rw [intervalIntegral.integral_of_le hle, setIntegral_congr_fun measurableSet_Ioc hpiece,
                setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle]
            have hbd2 : HeckeWeil.AR.gap (u.atCut (g.val i.succ)) (w.atCut (g.val i.succ)) ≤ (g.n : ℝ) * δ :=
              hb (g.val i.succ) ⟨(g.nonneg i.castSucc).trans_lt (g.strictMono i.castSucc_lt_succ),
                g.strictMono.monotone (Fin.le_last i.succ)⟩
            refine ⟨hi1.trans hi2, ?_⟩
            have hb1' : (∫ t in (0 : ℝ)..g.val i.castSucc, HeckeWeil.AR.gap (cut u t) (cut w t)) ≤
                g.val i.castSucc * ((g.n : ℝ) * δ) := hb1
            rw [show (⟨k + 1, by omega⟩ : Fin (g.n + 1)) = i.succ from rfl,
              ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
              show (⟨k, by omega⟩ : Fin (g.n + 1)) = i.castSucc from rfl, hval2]
            have hm2 := mul_le_mul_of_nonneg_left hbd2 (sub_nonneg.mpr hle)
            linarith [show g.val i.castSucc * ((g.n : ℝ) * δ) + (g.val i.succ - g.val i.castSucc) * ((g.n : ℝ) * δ) =
              g.val i.succ * ((g.n : ℝ) * δ) by ring]
        exact (hsplit g.n le_rfl).2
      have hconst_zw : ∀ i : Fin g.n, ∀ t ∈ Ioc (g.val i.castSucc) (g.val i.succ),
          HeckeWeil.AR.gap (z0.atCut t) (y0.atCut t) =
            HeckeWeil.AR.gap (z0.atCut (g.val i.succ)) (y0.atCut (g.val i.succ)) := fun i t ht => by
        have hz1 : z0.atCut t = Wcut i := by change (cut z0 t).1 = Wcut i; rw [hz0_cut]; exact hf_on_interval i ht.1 ht.2
        have hz2 : z0.atCut (g.val i.succ) = Wcut i := by
          change (cut z0 _).1 = Wcut i; rw [hz0_cut]
          exact hf_on_interval i (g.strictMono i.castSucc_lt_succ) le_rfl
        rw [hz1, hz2, show y0.atCut t = y0.atCut (g.val i.succ) from congrArg Subtype.val (g.const i ht.1 ht.2)]
      have hconst_yz : ∀ i : Fin g.n, ∀ t ∈ Ioc (g.val i.castSucc) (g.val i.succ),
          HeckeWeil.AR.gap (y0.atCut t) (z0.atCut t) =
            HeckeWeil.AR.gap (y0.atCut (g.val i.succ)) (z0.atCut (g.val i.succ)) := fun i t ht => by
        have hz1 : z0.atCut t = Wcut i := by change (cut z0 t).1 = Wcut i; rw [hz0_cut]; exact hf_on_interval i ht.1 ht.2
        have hz2 : z0.atCut (g.val i.succ) = Wcut i := by
          change (cut z0 _).1 = Wcut i; rw [hz0_cut]
          exact hf_on_interval i (g.strictMono i.castSucc_lt_succ) le_rfl
        rw [hz1, hz2, show y0.atCut t = y0.atCut (g.val i.succ) from congrArg Subtype.val (g.const i ht.1 ht.2)]
      have h1 : HeckeWeil.AR.gap z0 y0 ≤ L * ((g.n : ℝ) * δ) :=
        hg_le z0 y0 hz0_cap hy0_cap hconst_zw fun t ht =>
          (gap_le_d1 _ _).trans (by rw [← Cut.dist_eq]; exact hcut_dist t ht)
      have h2 : HeckeWeil.AR.gap y0 z0 ≤ L * ((g.n : ℝ) * δ) :=
        hg_le y0 z0 hy0_cap hz0_cap hconst_yz fun t ht =>
          (gap_le_d1 _ _).trans (by rw [← Cut.dist_eq, dist_comm]; exact hcut_dist t ht)
      have hd1_le : d1 z0 y0 ≤ 2 * (L * ((g.n : ℝ) * δ)) := by
        rw [d1_eq]; linarith
      exact (dist_sq_cap hz0_cap hy0_cap).trans (by
        have := mul_le_mul_of_nonneg_left hd1_le hL_nn; linarith)
    have hlt : L * (2 * (L * ((g.n : ℝ) * δ))) < (ε / 2) ^ 2 := by
      have h1 : 2 * L * L * (g.n : ℝ) < (16 * (L + 1) ^ 2 * (g.n + 1 : ℝ) + 1) / 4 := by
        have hg_nn : (0 : ℝ) ≤ g.n := Nat.cast_nonneg _
        nlinarith [sq_nonneg L]
      calc L * (2 * (L * ((g.n : ℝ) * δ)))
          = (2 * L * L * (g.n : ℝ)) * (ε ^ 2 / (16 * (L + 1) ^ 2 * (g.n + 1 : ℝ) + 1)) := by unfold δ; ring
        _ < ((16 * (L + 1) ^ 2 * (g.n + 1 : ℝ) + 1) / 4) * (ε ^ 2 / (16 * (L + 1) ^ 2 * (g.n + 1 : ℝ) + 1)) :=
            mul_lt_mul_of_pos_right h1 (div_pos (sq_pos_of_pos hε) (by positivity))
        _ = (ε / 2) ^ 2 := by field_simp; ring
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) (hsq.trans_lt hlt)
  refine ⟨z, ?_, hz_rflag⟩
  rw [Metric.mem_ball]
  exact (dist_triangle z y x).trans_lt (by linarith [Metric.mem_ball.mp hy_ball])

end DenseRFlag

end Conjectures.Bsd.TiltFresh.Geom
