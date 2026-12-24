import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureTiltFreshFixed.CatBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CatTensor
import Conjectures.Bsd.ClosureTiltFreshFixed.CohBase
import Conjectures.Bsd.ClosureTiltFreshFixed.CohSat
import Conjectures.Bsd.ClosureTiltFreshFixed.FlagCut
import Conjectures.Bsd.ClosureTiltFreshFixed.HeatSLaw

/-!
`PricePair` laws for tilted degrees (`call`, `mass`, `moment`, `H`-Lipschitz),
shift identity for tilted slopes, and `tiltCompat_of_dense` for
`Conjectures.Bsd.ClosureTiltFreshFixed`.
-/

noncomputable section

namespace Conjectures.Bsd.TiltFresh.TiltH

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.TiltFresh.Cat Conjectures.Bsd.TiltFresh.CohH
open Conjectures.Bsd.TiltFresh.Geom Conjectures.Bsd.TiltFresh.HeatH

variable {W : Coh} [W.Metric]

private lemma pair_indic_bot {U : W.G.Cut} (x : U.Flag) :
    pair x (indic (U.bound ⊥)) = 0 := by
  have hb : U.bound ⊥ = (⊥ : Set.Iic U) := Subtype.ext (bot_inf_eq U)
  rw [hb, indic, ind_bot, pair_zero_right]

theorem size_indic_le {U : W.G.Cut} (X : W.G.Cut) :
    size (indic (U.bound X)) ≤ Real.sqrt (len U) := by
  have hsq : size (indic (U.bound X)) ^ 2 = len (U.bound X) := cutTheory_size_sq_ind _
  have hle : len (U.bound X) ≤ len U := len_mono (show X ⊓ U ≤ U from inf_le_right)
  exact le_of_sq_le_sq (by rw [hsq, Real.sq_sqrt (Cut.len_nonneg U)]; exact hle) (Real.sqrt_nonneg _)

private lemma size_indic_eq_sqrt {U : W.G.Cut} (X : W.G.Cut) :
    size (indic (U.bound X)) = Real.sqrt (len (X ⊓ U)) := by
  have hsq : size (indic (U.bound X)) ^ 2 = len (X ⊓ U) := cutTheory_size_sq_ind _
  rw [← hsq, Real.sqrt_sq (size_nonneg _)]

theorem tilt_deg_bot {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut} {n : ℕ}
    (x : Fin n → U.Flag) : ((W.D A).tilt x).deg ⊥ = 0 := by
  rw [Deg.deg_tilt, Coh.D_deg, deg_bot W hA]; simp [pair_indic_bot]

theorem tilt_bdd {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut} {n : ℕ}
    (x : Fin n → U.Flag) :
    ∃ B : ℝ, ∀ ⦃X⦄, W.Reg A X → ((W.D A).tilt x).deg X ≤ B := by
  obtain ⟨c, hc⟩ := Coh.Metric.bdd (W := W) hA
  refine ⟨c + ∑ i, size (x i) * Real.sqrt (len U), fun X hX => ?_⟩
  rw [Deg.deg_tilt, Coh.D_deg]
  exact add_le_add (hc hX) (Finset.sum_le_sum fun i _ =>
    (pair_le _ _).trans (mul_le_mul_of_nonneg_left (size_indic_le X) (size_nonneg _)))

theorem tilt_score_bddAbove {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut} {n : ℕ}
    (x : Fin n → U.Flag) (t : ℝ) :
    BddAbove (((W.D A).tilt x).score t '' {X | ((W.D A).tilt x).Reg X}) := by
  obtain ⟨B, hB⟩ := tilt_bdd hA x
  refine ⟨B + |t| * len (W.η.ob A).full, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  have hX' : W.Reg A X := hX
  have hlen : len X ≤ len (W.η.ob A).full := len_mono hX'.le
  have h1 := hB hX'
  have h2 : -(t * len X) ≤ |t| * len (W.η.ob A).full := calc
    -(t * len X) ≤ |t * len X| := neg_le_abs _
    _ = |t| * len X := by rw [abs_mul, abs_of_nonneg (Cut.len_nonneg X)]
    _ ≤ |t| * len (W.η.ob A).full := mul_le_mul_of_nonneg_left hlen (abs_nonneg t)
  unfold Deg.score; linarith

theorem tilt_supermod {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut} (hU : U = (W.η.ob A).full)
    {n : ℕ} (x : Fin n → U.Flag) {X Y : W.G.Cut} (hX : W.Reg A X) (hY : W.Reg A Y) :
    ((W.D A).tilt x).deg X + ((W.D A).tilt x).deg Y ≤
      ((W.D A).tilt x).deg (X ⊓ Y) + ((W.D A).tilt x).deg (X ⊔ Y) := by
  rw [Deg.deg_tilt, Deg.deg_tilt, Deg.deg_tilt, Deg.deg_tilt, Coh.D_deg]
  have hsm := supermod W hX hY
  have hbound_inf : U.bound (X ⊓ Y) = U.bound X ⊓ U.bound Y := Subtype.ext (by
    change (X ⊓ Y) ⊓ U = (X ⊓ U) ⊓ (Y ⊓ U); rw [inf_inf_distrib_right])
  have hbound_sup : U.bound (X ⊔ Y) = U.bound X ⊔ U.bound Y := Subtype.ext (by
    change (X ⊔ Y) ⊓ U = (X ⊓ U) ⊔ (Y ⊓ U)
    rw [inf_eq_left.mpr (sup_le (hU ▸ hX.le) (hU ▸ hY.le)),
        inf_eq_left.mpr (hU ▸ hX.le), inf_eq_left.mpr (hU ▸ hY.le)])
  have hps : ∀ i, pair (x i) (indic (U.bound X)) + pair (x i) (indic (U.bound Y)) ≤
      pair (x i) (indic (U.bound (X ⊓ Y))) + pair (x i) (indic (U.bound (X ⊔ Y))) := fun i => by
    rw [hbound_inf, hbound_sup]
    have hinf_ind : indic (U.bound X ⊓ U.bound Y) = indic (U.bound X) ⊓ indic (U.bound Y) := by
      apply HeckeWeil.AR.cut_ext; intro t; simp [indic, cut_ind, cut_inf]; split_ifs <;> simp
    have hsup_ind : indic (U.bound X ⊔ U.bound Y) = indic (U.bound X) ⊔ indic (U.bound Y) := by
      apply HeckeWeil.AR.cut_ext; intro t; simp [indic, cut_ind, cut_sup]; split_ifs <;> simp
    rw [hinf_ind, hsup_ind, HeckeWeil.AR.pair_comm (x i), HeckeWeil.AR.pair_comm (x i),
      HeckeWeil.AR.pair_comm (x i), HeckeWeil.AR.pair_comm (x i)]
    exact pair_supermod _ _ _
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hps i
  simp only [Finset.sum_add_distrib] at hsum
  linarith

theorem tilt_pricePair {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut}
    (hU : U = (W.η.ob A).full) {n : ℕ} (x : Fin n → U.Flag) :
    let E := (W.D A).tilt x
    let R := len U
    let m := E.deg U
    PricePair E.H (fun t => E.H (-t) - (m + R * t)) R m := by
  intro E R m
  have hreg_bot : E.Reg ⊥ := reg_bot W hA
  have hreg_U : E.Reg U := hU ▸ reg_full W hA
  have hbdd : ∀ t, BddAbove (E.score t '' {X | E.Reg X}) := tilt_score_bddAbove hA x
  have hne : ∀ t, (E.score t '' {X | E.Reg X}).Nonempty := fun t => ⟨E.score t ⊥, ⊥, hreg_bot, rfl⟩
  have hdeg_bot : E.deg ⊥ = 0 := tilt_deg_bot hA x
  have hXle : ∀ ⦃X⦄, E.Reg X → X ≤ U := fun X hX => hU ▸ hX.le
  have hXlen : ∀ ⦃X⦄, E.Reg X → len X ≤ R := fun X hX => len_mono (hXle hX)
  have hH_ge : ∀ t X, E.Reg X → E.score t X ≤ E.H t := fun t X hX =>
    le_csSup (hbdd t) ⟨X, hX, rfl⟩
  have hH_le : ∀ t a, (∀ X, E.Reg X → E.score t X ≤ a) → E.H t ≤ a := fun t a ha =>
    csSup_le (hne t) (by rintro _ ⟨X, hX, rfl⟩; exact ha X hX)
  refine
    { rate := Cut.len_nonneg U
      call_nonneg := fun t => by simpa [Deg.score, hdeg_bot] using hH_ge t ⊥ hreg_bot
      put_nonneg := fun t => by
        change 0 ≤ E.H (-t) - (m + R * t)
        have h0 := hH_ge (-t) U hreg_U
        have : E.score (-t) U = m + R * t := by unfold Deg.score m R; ring
        linarith
      anti_call := fun s t hst => hH_le t (E.H s) fun X hX =>
        (show E.score t X ≤ E.score s X by unfold Deg.score; nlinarith [Cut.len_nonneg X]).trans (hH_ge s X hX)
      anti_put := fun s t hst => by
        have : E.H (-t) ≤ E.H (-s) + R * (t - s) := hH_le (-t) _ fun X hX =>
          (show E.score (-t) X ≤ E.score (-s) X + R * (t - s) by
            unfold Deg.score; nlinarith [hXlen hX]).trans (add_le_add (hH_ge (-s) X hX) le_rfl)
        linarith
      parity := fun s => by ring
      cont := by
        refine (LipschitzWith.of_dist_le_mul (K := ⟨R, Cut.len_nonneg U⟩) fun s t => ?_).continuous
        change |E.H s - E.H t| ≤ R * |s - t|
        rw [abs_le]
        have step : ∀ a b, E.H a - E.H b ≤ R * |a - b| := fun a b => by
          have : E.H a ≤ E.H b + R * |a - b| := hH_le a _ fun X hX => by
            have h1 : E.score a X - E.score b X ≤ R * |a - b| := by
              unfold Deg.score
              calc E.deg X - a * len X - (E.deg X - b * len X)
                  = (b - a) * len X := by ring
                _ ≤ |b - a| * len X := mul_le_mul_of_nonneg_right (le_abs_self _) (Cut.len_nonneg X)
                _ = |a - b| * len X := by rw [abs_sub_comm]
                _ ≤ |a - b| * R := mul_le_mul_of_nonneg_left (hXlen hX) (abs_nonneg _)
                _ = R * |a - b| := mul_comm _ _
            linarith [hH_ge b X hX]
          linarith
        have hts := step t s; rw [abs_sub_comm] at hts
        exact ⟨by linarith, step s t⟩
      convex := ⟨convex_univ, fun s _ t _ a b ha hb hab => hH_le (a * s + b * t) _ fun X hX => by
        have heq : E.score (a * s + b * t) X = a * E.score s X + b * E.score t X := by
          unfold Deg.score
          calc E.deg X - (a * s + b * t) * len X
              = (a + b) * E.deg X - (a * s + b * t) * len X := by rw [hab, one_mul]
            _ = a * (E.deg X - s * len X) + b * (E.deg X - t * len X) := by ring
        rw [heq]; exact add_le_add (mul_le_mul_of_nonneg_left (hH_ge s X hX) ha)
          (mul_le_mul_of_nonneg_left (hH_ge t X hX) hb)⟩
      call_tail := by
        rw [Metric.tendsto_atTop]; intro ε hε
        have hnot : (⊥, ε / 4) ∉ {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1} := by
          rintro ⟨_, hle⟩; rw [deg_bot W hA] at hle; linarith
        obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp (Coh.Metric.closed (W := W) hA).isOpen_compl
          (⊥, ε / 4) hnot
        let Sx := ∑ i, size (x i)
        have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ => size_nonneg _
        let δ := min δ₁ ((ε / (4 * (Sx + 1))) ^ 2)
        have hδ : 0 < δ := lt_min hδ₁ (sq_pos_of_pos (div_pos hε (by linarith)))
        obtain ⟨B, hB⟩ := tilt_bdd hA x
        refine ⟨max 0 (B / δ), fun t ht => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by simpa [Deg.score, hdeg_bot] using hH_ge t ⊥ hreg_bot)]
        have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
        have htB : B / δ ≤ t := (le_max_right _ _).trans ht
        have hle_eps : E.H t ≤ ε / 2 := hH_le t _ fun X hX => by
          by_cases hlen : len X < δ
          · have hdist : dist (X, ε / 4) (⊥, ε / 4) < δ₁ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              have hdX : dist X ⊥ = len X := by
                rw [Cut.dist_eq]; unfold d1 HeckeWeil.AR.gap; simp [Cut.len_bot]
              rw [hdX]; exact hlen.trans_le (min_le_left _ _)
            have hWdeg : W.deg A X < ε / 4 := by
              by_contra hge; exact hball hdist ⟨hX, not_lt.mp hge⟩
            have hsum : ∑ i, pair (x i) (indic (U.bound X)) ≤ ε / 4 := by
              calc ∑ i, pair (x i) (indic (U.bound X))
                _ ≤ ∑ i, size (x i) * size (indic (U.bound X)) :=
                    Finset.sum_le_sum fun i _ => pair_le _ _
                _ = Sx * Real.sqrt (len (X ⊓ U)) := by rw [← Finset.sum_mul, size_indic_eq_sqrt]
                _ ≤ Sx * Real.sqrt δ := mul_le_mul_of_nonneg_left
                    (Real.sqrt_le_sqrt ((len_mono inf_le_left).trans hlen.le)) hSx
                _ ≤ Sx * (ε / (4 * (Sx + 1))) := mul_le_mul_of_nonneg_left
                    ((Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq
                      (Real.sqrt_sq (div_nonneg hε.le (by linarith)))) hSx
                _ ≤ (Sx + 1) * (ε / (4 * (Sx + 1))) := by gcongr; linarith
                _ = ε / 4 := by field_simp
            have hE : E.deg X < ε / 2 := by rw [Deg.deg_tilt, Coh.D_deg]; linarith
            unfold Deg.score; nlinarith [Cut.len_nonneg X]
          · have h1 : B ≤ t * len X := by
              have := (div_le_iff₀ hδ).mp htB; nlinarith [not_lt.mp hlen]
            unfold Deg.score; linarith [hB hX]
        linarith
      put_tail := by
        rw [Metric.tendsto_atTop]; intro ε hε
        have hnot : (U, W.deg A U + ε / 4) ∉ {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1} := by
          rintro ⟨_, hle⟩; linarith
        obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp (Coh.Metric.closed (W := W) hA).isOpen_compl
          (U, W.deg A U + ε / 4) hnot
        let Sx := ∑ i, size (x i)
        have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ => size_nonneg _
        let δ₂ := (ε / (4 * (Sx + 1))) ^ 2
        have hδ₂ : 0 < δ₂ := sq_pos_of_pos (div_pos hε (by linarith))
        let δ := min δ₁ δ₂
        have hδ : 0 < δ := lt_min hδ₁ hδ₂
        obtain ⟨B, hB⟩ := tilt_bdd hA x
        refine ⟨max 0 ((B - m) / δ), fun t ht => ?_⟩
        have hnn : 0 ≤ E.H (-t) - (m + R * t) := by
          have h0 := hH_ge (-t) U hreg_U
          have : E.score (-t) U = m + R * t := by unfold Deg.score m R; ring
          linarith
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
        have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
        have htB : (B - m) / δ ≤ t := (le_max_right _ _).trans ht
        have hle_eps : E.H (-t) ≤ m + R * t + ε / 2 := hH_le (-t) _ fun X hX => by
          by_cases hgap : R - len X < δ
          · have hdXU : dist X U = R - len X := by
              rw [Cut.dist_eq]; unfold d1 HeckeWeil.AR.gap
              rw [inf_eq_left.mpr (hXle hX), inf_eq_right.mpr (hXle hX)]; unfold R; ring
            have hdist1 : dist (X, W.deg A U + ε / 4) (U, W.deg A U + ε / 4) < δ₁ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, hdXU]
              exact hgap.trans_le (min_le_left _ _)
            have hWdeg : W.deg A X < W.deg A U + ε / 4 := by
              by_contra hge; exact hball hdist1 ⟨hX, not_lt.mp hge⟩
            have hd_ind : dist (indic (U.bound X)) (indic (U.bound U)) ≤ Real.sqrt (R - len X) := by
              have hsq : dist (indic (U.bound X)) (indic (U.bound U)) ^ 2 = R - len X := by
                rw [dist_sq_ind]
                change dist (X ⊓ U) (U ⊓ U) = R - len X
                rw [inf_eq_left.mpr (hXle hX), inf_idem, hdXU]
              exact le_of_sq_le_sq (by rw [hsq, Real.sq_sqrt (sub_nonneg.mpr (hXlen hX))]) (Real.sqrt_nonneg _)
            have htilt_diff : ∑ i, pair (x i) (indic (U.bound X)) -
                ∑ i, pair (x i) (indic (U.bound U)) ≤ ε / 4 := by
              rw [← Finset.sum_sub_distrib]
              calc ∑ i, (pair (x i) (indic (U.bound X)) - pair (x i) (indic (U.bound U)))
                  ≤ ∑ i, size (x i) * dist (indic (U.bound X)) (indic (U.bound U)) :=
                    Finset.sum_le_sum fun i _ => (le_abs_self _).trans
                      (by simpa [mul_comm] using abs_pair_sub_right (x i) (indic (U.bound X)) (indic (U.bound U)))
                _ = Sx * dist (indic (U.bound X)) (indic (U.bound U)) := by rw [Finset.sum_mul]
                _ ≤ Sx * Real.sqrt δ₂ := mul_le_mul_of_nonneg_left
                    (hd_ind.trans (Real.sqrt_le_sqrt (hgap.le.trans (min_le_right _ _)))) hSx
                _ = Sx * (ε / (4 * (Sx + 1))) := by rw [Real.sqrt_sq (div_nonneg hε.le (by linarith))]
                _ ≤ (Sx + 1) * (ε / (4 * (Sx + 1))) := by gcongr; linarith
                _ = ε / 4 := by field_simp
            have hE : E.deg X < m + ε / 2 := by
              have hm : m = W.deg A U + ∑ i, pair (x i) (indic (U.bound U)) := rfl
              rw [Deg.deg_tilt, Coh.D_deg]; linarith
            unfold Deg.score; nlinarith [hXlen hX]
          · have h1 : B - m ≤ t * (R - len X) := by
              have := (div_le_iff₀ hδ).mp htB; nlinarith [not_lt.mp hgap]
            unfold Deg.score; linarith [hB hX]
        linarith }

theorem tilt_slope_call {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut}
    (hU : U = (W.η.ob A).full) {n : ℕ} (x : Fin n → U.Flag) :
    ((W.D A).tilt x).slope.call = ((W.D A).tilt x).H := by
  have hp := tilt_pricePair hA hU x
  let σ : SLaw := ⟨PricePair.law ((W.D A).tilt x).H (len U), hp.int⟩
  exact Classical.epsilon_spec (p := fun τ : SLaw => τ.call = ((W.D A).tilt x).H)
    ⟨σ, funext fun s => hp.call s⟩

theorem tilt_slope_mass {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut}
    (hU : U = (W.η.ob A).full) {n : ℕ} (x : Fin n → U.Flag) :
    ((W.D A).tilt x).slope.mass = len U := by
  have hp := tilt_pricePair hA hU x
  have hcall := tilt_slope_call hA hU x
  have hμ : ((W.D A).tilt x).slope.μ = PricePair.law ((W.D A).tilt x).H (len U) :=
    Strike.ext ((W.D A).tilt x).slope.integrable hp.int fun s =>
      (congrFun hcall s).trans (hp.call s).symm
  unfold SLaw.mass; rw [hμ]; exact hp.mass

theorem tilt_slope_moment {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut}
    (hU : U = (W.η.ob A).full) {n : ℕ} (x : Fin n → U.Flag) :
    ((W.D A).tilt x).slope.moment = ((W.D A).tilt x).deg U := by
  have hp := tilt_pricePair hA hU x
  have hcall := tilt_slope_call hA hU x
  have hmass := tilt_slope_mass hA hU x
  have hdiff : Tendsto (fun t : ℝ => ((W.D A).tilt x).slope.put (-t) -
      (((W.D A).tilt x).H (-t) - (((W.D A).tilt x).deg U + len U * t))) atTop
      (𝓝 (((W.D A).tilt x).deg U - ((W.D A).tilt x).slope.moment)) := by
    refine tendsto_const_nhds.congr fun t => ?_
    have hpar := slaw_parity ((W.D A).tilt x).slope (-t)
    rw [congrFun hcall (-t), hmass] at hpar; linarith
  have hzero : Tendsto (fun t : ℝ => ((W.D A).tilt x).slope.put (-t) -
      (((W.D A).tilt x).H (-t) - (((W.D A).tilt x).deg U + len U * t))) atTop (𝓝 0) := by
    simpa using ((slaw_put_tail ((W.D A).tilt x).slope).comp tendsto_neg_atTop_atBot).sub hp.put_tail
  linarith [tendsto_nhds_unique hdiff hzero]

theorem tilt_H_dist_le {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut}
    {n : ℕ} (x x' : Fin n → U.Flag) (t : ℝ) :
    |((W.D A).tilt x).H t - ((W.D A).tilt x').H t| ≤
      (∑ i, dist (x i) (x' i)) * Real.sqrt (len U) := by
  set D := (∑ i, dist (x i) (x' i)) * Real.sqrt (len U)
  have hdeg : ∀ X, |((W.D A).tilt x).deg X - ((W.D A).tilt x').deg X| ≤ D := fun X => by
    rw [Deg.deg_tilt, Deg.deg_tilt, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    calc |∑ i, (pair (x i) (indic (U.bound X)) - pair (x' i) (indic (U.bound X)))|
        ≤ ∑ i, dist (x i) (x' i) * Real.sqrt (len U) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (abs_pair_sub_left _ _ _).trans (mul_le_mul_of_nonneg_left (size_indic_le X) dist_nonneg))
      _ = D := by rw [← Finset.sum_mul]
  have step : ∀ (u v : Fin n → U.Flag),
      (∀ X, ((W.D A).tilt u).deg X - ((W.D A).tilt v).deg X ≤ D) →
      ((W.D A).tilt u).H t - ((W.D A).tilt v).H t ≤ D := fun u v huv => by
    have hne : (((W.D A).tilt u).score t '' {X | ((W.D A).tilt u).Reg X}).Nonempty :=
      ⟨((W.D A).tilt u).score t ⊥, ⊥, reg_bot W hA, rfl⟩
    have hle : ((W.D A).tilt u).H t ≤ ((W.D A).tilt v).H t + D := csSup_le hne fun _ ⟨X, hX, hEq⟩ => by
      subst hEq
      have h1 : ((W.D A).tilt v).score t X ≤ ((W.D A).tilt v).H t :=
        le_csSup (tilt_score_bddAbove hA v t) ⟨X, hX, rfl⟩
      unfold Deg.score at h1 ⊢; linarith [huv X]
    linarith
  exact abs_le.mpr ⟨by linarith [step x' x fun X => by linarith [(abs_le.mp (hdeg X)).1]],
    step x x' fun X => (abs_le.mp (hdeg X)).2⟩

theorem tilt_shift_call {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut}
    (hU : U = (W.η.ob A).full) {n : ℕ} (x : U.Flag) (xs : Fin n → U.Flag) (c t : ℝ) :
    ((W.D A).tilt (Fin.cons (shift x c) xs)).slope.call t =
      ((W.D A).tilt (Fin.cons x xs)).slope.call (t - c) := by
  rw [congrFun (tilt_slope_call hA hU _) t, congrFun (tilt_slope_call hA hU _) (t - c)]
  unfold Deg.H
  congr 1; apply Set.image_congr; intro X hX
  have hXle : X ≤ U := hU ▸ (show W.Reg A X from hX).le
  have hlen : len (indic (U.bound X)) = len X := by
    rw [len_ind]; change len (X ⊓ U) = len X; rw [inf_eq_left.mpr hXle]
  unfold Deg.score
  rw [Deg.deg_tilt, Deg.deg_tilt, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_zero, pair_shift_left, hlen]
  simp only [Fin.cons_succ]; ring

theorem slaw_mul_shift_call (a b : SLaw) (ca cb t : ℝ)
    (a' b' : SLaw)
    (ha : ∀ s, a'.call s = a.call (s - ca)) (hb : ∀ s, b'.call s = b.call (s - cb)) :
    (a' * b').call t = (a * b).call (t - (ca + cb)) := by
  have hint_m : Integrable id (a.μ.map (· + ca)) :=
    (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mpr
      (a.integrable.add (integrable_const ca))
  have haμ : a'.μ = a.μ.map (· + ca) := by
    apply Strike.ext a'.integrable hint_m; intro s
    change a'.call s = _
    rw [ha s]
    change strike a.μ (s - ca) = ∫ y, max (y - s) 0 ∂(a.μ.map (· + ca))
    rw [integral_map (by fun_prop) (Strike.payoff hint_m s).aestronglyMeasurable]
    show ∫ x, max (x - (s - ca)) 0 ∂a.μ = ∫ x, max (x + ca - s) 0 ∂a.μ
    congr 1; funext x; rw [show x - (s - ca) = x + ca - s by ring]
  have hmeas_b : AEStronglyMeasurable (fun u => b'.call (t - u)) (a.μ.map (· + ca)) :=
    ((Strike.continuous b'.integrable).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  rw [slaw_mul_call a' b' t, slaw_mul_call a b (t - (ca + cb)), haμ,
    integral_map (by fun_prop) hmeas_b]
  congr 1; funext x; rw [hb]; ring_nf

end Conjectures.Bsd.TiltFresh.TiltH
