import Mathlib
import Conjectures.Bsd.ClosureUpperAirSqvfV1

open Conjectures.Bsd.PatchUpperBalletAirV4.BalletV4
open Conjectures.Bsd.UpperAirSqVfV1.Ballet

private lemma deltaV4_pos (q : StripV4) (d : RecipeV4) : 0 < deltaV4 q d := by
  unfold deltaV4
  have hN : (0 : ℝ) < (d.N : ℝ) := lt_of_lt_of_le zero_lt_one d.casts
  have hs : 0 < Real.sqrt q.s := Real.sqrt_pos.mpr q.s_pos
  positivity

private lemma tail_pos (q : StripV4) : 0 < q.tail := by
  unfold OAI.NumberTheory.RankCircuits.Assembly.Strip.tail
  have hC : 0 < q.C := q.clip
  positivity

private lemma premiumV4_nonneg (q : StripV4) (d : RecipeV4) : 0 ≤ premiumV4 q d := by
  unfold premiumV4 OAI.NumberTheory.RankCircuits.Assembly.Strip.taxLog
  have hN : (1 : ℝ) ≤ (d.N : ℝ) := d.casts
  have hηl_pos : 0 < d.η * q.ℓ := mul_pos d.jitter q.pos
  have hηl_le : d.η * q.ℓ ≤ 1 / 100 := by nlinarith [d.small, q.short, d.jitter, q.pos]
  have hge1 : 1 ≤ 2 * (d.N : ℝ) / (d.η * q.ℓ) := by
    rw [le_div_iff₀ hηl_pos]
    linarith
  have hlog : 0 ≤ Real.log (2 * (d.N : ℝ) / (d.η * q.ℓ)) := Real.log_nonneg hge1
  have hamp : 0 < q.amp := q.amp_pos
  have hs : 0 < q.s := q.s_pos
  positivity

theorem Conjectures.Bsd.UpperSvBalletRoomBills : (Conjectures.Bsd.UpperAirSqVfV1.Ballet.SvBalletRoomBills) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d q K hK
    have hK0 : 0 < K := by linarith
    have hN : (0 : ℝ) < (d.N : ℝ) := lt_of_lt_of_le zero_lt_one d.casts
    have hC : 0 < q.C := q.clip
    have hδ : 0 < deltaV4 q d := deltaV4_pos q d
    have ht : 0 < q.tail := tail_pos q
    have hNt : 0 < (d.N : ℝ) * q.tail := mul_pos hN ht
    have hKδ : 0 < K * deltaV4 q d := mul_pos hK0 hδ
    unfold roomV4
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · nlinarith
    · have hδC : 0 < deltaV4 q d * q.C := mul_pos hδ hC
      have h1 : deltaV4 q d * q.C ≤ K * deltaV4 q d * q.C := by nlinarith
      nlinarith
    · nlinarith
  · intro d q
    have hC : 0 < q.C := q.clip
    have hδ : 0 < deltaV4 q d := deltaV4_pos q d
    refine ⟨?_, ?_⟩
    · intro x y hxy
      unfold radius
      nlinarith
    · unfold radius
      nlinarith
  · intro d q m K hm hK
    have hK0 : 0 < K := by linarith
    have hN : (0 : ℝ) < (d.N : ℝ) := lt_of_lt_of_le zero_lt_one d.casts
    have hC : 0 < q.C := q.clip
    have hδ : 0 < deltaV4 q d := deltaV4_pos q d
    have ht : 0 < q.tail := tail_pos q
    have hP : 0 ≤ premiumV4 q d := premiumV4_nonneg q d
    have hroom : 0 < roomV4 d q K := by unfold roomV4; positivity
    have hrate : 0 < rate d q m K := by
      unfold rate
      have h1 : 0 ≤ K * premiumV4 q d := by positivity
      have h2 : 0 < 16 * m * (100 * roomV4 d q K) := by positivity
      linarith
    refine ⟨hrate, ?_, ?_⟩
    · intro x y hxy
      unfold toll
      have hδr : 0 < deltaV4 q d * rate d q m K := mul_pos hδ hrate
      nlinarith
    · unfold factor
      have hpos : 0 ≤ 12800 * m * K + (41 / 2) * m * K ^ 2 := by positivity
      linarith
  · intro d q m K hm hK hloss
    have hK0 : 0 < K := by linarith
    have hN : (0 : ℝ) < (d.N : ℝ) := lt_of_lt_of_le zero_lt_one d.casts
    have hC : 0 < q.C := q.clip
    have hδ : 0 < deltaV4 q d := deltaV4_pos q d
    have ht : 0 < q.tail := tail_pos q
    have hP : 0 ≤ premiumV4 q d := premiumV4_nonneg q d
    have hfac : 0 ≤ factor m K := by unfold factor; positivity
    set N : ℝ := (d.N : ℝ) with hN_def
    set C : ℝ := q.C with hC_def
    set δ : ℝ := deltaV4 q d with hδ_def
    set P : ℝ := premiumV4 q d with hP_def
    set T : ℝ := 1 + C + N * q.tail with hT_def
    have hT : 0 < T := by positivity
    have hstep1 : N * bill d q m K ≤ factor m K * (N * (1 + C) * (δ * P + δ ^ 2 * T)) := by
      have hdiff :
          factor m K * (N * (1 + C) * (δ * P + δ ^ 2 * T)) - N * bill d q m K =
            8 * K * N * (δ * P + (1 + C) * δ ^ 2 * T) +
            12800 * m * K * N * ((1 + C) * δ * P + δ ^ 2 * T) +
            (41 / 2) * m * K ^ 2 * N * ((1 + C) * δ * P + C * δ ^ 2 * T) := by
        unfold bill toll rate roomV4 factor
        rw [hT_def, hP_def, hδ_def, hC_def, hN_def]
        ring
      have hnn :
          0 ≤ 8 * K * N * (δ * P + (1 + C) * δ ^ 2 * T) +
              12800 * m * K * N * ((1 + C) * δ * P + δ ^ 2 * T) +
              (41 / 2) * m * K ^ 2 * N * ((1 + C) * δ * P + C * δ ^ 2 * T) := by
        positivity
      linarith
    exact hstep1.trans (mul_le_mul_of_nonneg_left hloss hfac)
