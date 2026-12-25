import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Conjectures.Collatz.BasinUnitDensity.Density09

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Renewal.GeometryBridge
section
namespace Erdos1135

namespace Tao

namespace TaoSection7RenewalPoint


def toPoint (p : TaoSection7RenewalPoint) : TaoSection7Point :=
  { j := p.j, l := p.l }

@[simp] theorem toPoint_j (p : TaoSection7RenewalPoint) :
    (p.toPoint.j : ℕ) = (p.j : ℕ) :=
  rfl

@[simp] theorem toPoint_l (p : TaoSection7RenewalPoint) :
    p.toPoint.l = p.l :=
  rfl

theorem toPoint_injective :
    Function.Injective TaoSection7RenewalPoint.toPoint := by
  intro p q hpq
  apply TaoSection7RenewalPoint.ext
  · exact congrArg (fun r : TaoSection7Point => r.j) hpq
  · exact congrArg (fun r : TaoSection7Point => r.l) hpq

end TaoSection7RenewalPoint

theorem taoSection7SourceWhiteRenewal_cutoff_iff_toPoint
    {n J : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {p : TaoSection7RenewalPoint} :
    taoSection7SourceWhiteRenewal
        (taoSection7SourceWhiteWCutoff n xi epsilon J) p ↔
      taoSection7SourcePointInDomain J p.toPoint ∧
        taoSection7SourceWhitePoint n xi epsilon p.toPoint := by
  constructor
  · intro h
    rcases h with ⟨_hj, hJ, hwhite⟩
    exact ⟨hJ, hwhite⟩
  · rintro ⟨hJ, hwhite⟩
    exact ⟨p.j.property, hJ,
      hwhite⟩

theorem taoSection7SourceWhitePoint_iff_not_blackPoint
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {p : TaoSection7Point} :
    taoSection7SourceWhitePoint n xi epsilon p ↔
      ¬ taoSection7SourceBlackPoint n xi epsilon p := by
  simpa [taoSection7SourceWhitePoint, taoSection7SourceBlackPoint] using
    (taoSection7White_iff_not_black
      (epsilon := epsilon) (z := taoSection7ThetaResidue n xi p.j p.l))

theorem taoSection7SourceBlackInDomain_toPoint_of_not_cutoffWhite
    {n J : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {p : TaoSection7RenewalPoint}
    (hdomain : taoSection7SourcePointInDomain J p.toPoint)
    (hnotWhite : ¬ taoSection7SourceWhiteRenewal
      (taoSection7SourceWhiteWCutoff n xi epsilon J) p) :
    taoSection7SourceBlackInDomain n xi epsilon J p.toPoint := by
  refine ⟨hdomain, ?_⟩
  classical
  by_contra hblack
  have hwhitePoint : taoSection7SourceWhitePoint n xi epsilon p.toPoint :=
    (taoSection7SourceWhitePoint_iff_not_blackPoint).2 hblack
  exact hnotWhite
    (taoSection7SourceWhiteRenewal_cutoff_iff_toPoint.mpr
      ⟨hdomain, hwhitePoint⟩)

theorem taoSection7TriangleFamilyCoverBlack_renewalPoint
    {n J : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon J) family)
    {p : TaoSection7RenewalPoint}
    (hblack : taoSection7SourceBlackInDomain n xi epsilon J p.toPoint) :
    ∃ Δ ∈ family, Δ.Mem p.toPoint :=
  (hcover p.toPoint).mp hblack

theorem taoSection7SourceTriangleCover_renewalPoint_of_not_cutoffWhite
    {n J : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon J) family)
    {p : TaoSection7RenewalPoint}
    (hdomain : taoSection7SourcePointInDomain J p.toPoint)
    (hnotWhite : ¬ taoSection7SourceWhiteRenewal
      (taoSection7SourceWhiteWCutoff n xi epsilon J) p) :
    ∃ Δ ∈ family, Δ.Mem p.toPoint :=
  taoSection7TriangleFamilyCoverBlack_renewalPoint hcover
    (taoSection7SourceBlackInDomain_toPoint_of_not_cutoffWhite
      hdomain hnotWhite)

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case3Event
section
namespace Erdos1135

namespace Tao

open Finset

open scoped BigOperators

noncomputable def taoSection7Case3WindowWhiteCount
    (W : ℕ → Prop) [DecidablePred W] (P : ℕ) : ℕ :=
  (Finset.range P).sum fun p => if W p then 1 else 0

noncomputable def taoSection7Case3PositiveWhiteCount
    (W : ℕ → Prop) [DecidablePred W] (t : ℕ) : ℕ :=
  (Finset.Icc 1 t).sum fun p => if W p then 1 else 0

theorem taoSection7Case3_positiveOffsets_subset_window
    {P t : ℕ} (ht : t < P) :
    Finset.Icc 1 t ⊆ Finset.range P := by
  intro p hp
  exact Finset.mem_range.2 (lt_of_le_of_lt (Finset.mem_Icc.1 hp).2 ht)

theorem taoSection7Case3_positiveWhiteCount_le_window
    (W : ℕ → Prop) [DecidablePred W] {P t : ℕ} (ht : t < P) :
    taoSection7Case3PositiveWhiteCount W t ≤
      taoSection7Case3WindowWhiteCount W P := by
  unfold taoSection7Case3PositiveWhiteCount taoSection7Case3WindowWhiteCount
  exact Finset.sum_le_sum_of_subset
    (taoSection7Case3_positiveOffsets_subset_window ht)

theorem taoSection7Case3_low_window_forces_nonwhite_in_block
    (W : ℕ → Prop) [DecidablePred W] {P start threshold : ℕ}
    (hlow : taoSection7Case3WindowWhiteCount W P ≤ threshold)
    (hblock : start + threshold < P) :
    ∃ q : ℕ, q ∈ Finset.Icc start (start + threshold) ∧ ¬ W q := by
  by_contra hnone
  have hall : ∀ q : ℕ, q ∈ Finset.Icc start (start + threshold) → W q := by
    intro q hq
    by_contra hW
    exact hnone ⟨q, hq, hW⟩
  let f : ℕ → ℕ := fun q => if W q then 1 else 0
  have hsub : Finset.Icc start (start + threshold) ⊆ Finset.range P := by
    intro q hq
    exact Finset.mem_range.2 (lt_of_le_of_lt (Finset.mem_Icc.1 hq).2 hblock)
  have hsum_card :
      (Finset.Icc start (start + threshold)).sum f =
        (Finset.Icc start (start + threshold)).card := by
    calc
      (Finset.Icc start (start + threshold)).sum f =
          (Finset.Icc start (start + threshold)).sum
            (fun _q : ℕ => (1 : ℕ)) := by
            refine Finset.sum_congr rfl ?_
            intro q hq
            simp [f, hall q hq]
      _ = (Finset.Icc start (start + threshold)).card := by
        simp
  have hcard :
      (Finset.Icc start (start + threshold)).card = threshold + 1 := by
    rw [Nat.card_Icc]
    omega
  have hle_window :
      (Finset.Icc start (start + threshold)).sum f ≤
        taoSection7Case3WindowWhiteCount W P := by
    unfold taoSection7Case3WindowWhiteCount
    exact Finset.sum_le_sum_of_subset hsub
  have hbad : threshold + 1 ≤ threshold := by
    calc
      threshold + 1 =
          (Finset.Icc start (start + threshold)).sum f := by
            rw [hsum_card, hcard]
      _ ≤ taoSection7Case3WindowWhiteCount W P := hle_window
      _ ≤ threshold := hlow
  omega

def taoSection7Case3LargeTriangleEvent
    (pointAt : ℕ → TaoSection7Point)
    (family : Set TaoSection7Triangle)
    (p : ℕ) (s' : ℝ) : Prop :=
  ∃ Δ : TaoSection7Triangle, Δ ∈ family ∧ Δ.Mem (pointAt p) ∧ s' ≤ Δ.size

noncomputable def taoSection7Case3LargeTriangleBoundWithBase
    (base : ℝ) (A p : ℕ) : ℝ :=
  base ^ A * (1 + (p : ℝ)) ^ 3

def TaoSection7Case3EStarUsedOffsetAdmissible
    (m p : ℕ) (s' : ℝ) : Prop :=
  (p : ℝ) ≤ Real.rpow (m : ℝ) ((1 : ℝ) / 10) ∧
    1 ≤ s' ∧
      s' ≤ Real.rpow (m : ℝ) ((2 : ℝ) / 5)

theorem taoSection7SourceBlackPoint_of_not_sourceWhitePoint
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {p : TaoSection7Point}
    (hnotWhite : ¬ taoSection7SourceWhitePoint n xi epsilon p) :
    taoSection7SourceBlackPoint n xi epsilon p := by
  unfold taoSection7SourceWhitePoint at hnotWhite
  unfold taoSection7SourceBlackPoint
  by_contra hnotBlack
  exact hnotWhite
    ((taoSection7White_iff_not_black epsilon
      (taoSection7ThetaResidue n xi p.j p.l)).2 hnotBlack)

theorem taoSection7SourceBlackInDomain_of_not_sourceWhitePoint
    {n J : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {p : TaoSection7Point}
    (hdomain : taoSection7SourcePointInDomain J p)
    (hnotWhite : ¬ taoSection7SourceWhitePoint n xi epsilon p) :
    taoSection7SourceBlackInDomain n xi epsilon J p :=
  ⟨hdomain, taoSection7SourceBlackPoint_of_not_sourceWhitePoint hnotWhite⟩

theorem taoSection7Case3_low_window_produces_source_triangle_offset
    (W : ℕ → Prop) [DecidablePred W]
    (pointAt : ℕ → TaoSection7Point)
    {n J : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle} {P start threshold : ℕ}
    (hlow : taoSection7Case3WindowWhiteCount W P ≤ threshold)
    (hblock : start + threshold < P)
    (hWwhite :
      ∀ q : ℕ, q ∈ Finset.Icc start (start + threshold) →
        (W q ↔ taoSection7SourceWhitePoint n xi epsilon (pointAt q)))
    (hdomain :
      ∀ q : ℕ, q ∈ Finset.Icc start (start + threshold) →
        taoSection7SourcePointInDomain J (pointAt q))
    (hcover :
      TaoSection7TriangleFamilyCoverBlack
        (taoSection7SourceBlackInDomain n xi epsilon J) family) :
    ∃ q : ℕ, q ∈ Finset.Icc start (start + threshold) ∧ ¬ W q ∧
      ∃ Δ : TaoSection7Triangle, Δ ∈ family ∧ Δ.Mem (pointAt q) := by
  rcases taoSection7Case3_low_window_forces_nonwhite_in_block
      W hlow hblock with ⟨q, hq, hnotW⟩
  refine ⟨q, hq, hnotW, ?_⟩
  exact (hcover (pointAt q)).1
    (taoSection7SourceBlackInDomain_of_not_sourceWhitePoint
      (hdomain q hq)
      (by
        intro hwhite
        exact hnotW ((hWwhite q hq).2 hwhite)))

def taoSection7Case3HeightExitBound
    (gapBound : ℕ → ℕ) (q : ℕ) : ℕ :=
  q + gapBound q

def taoSection7Case3ExitGapBoundWithBase (base A q : ℕ) : ℕ :=
  10 * base ^ A * (q + 1) ^ 3

theorem taoSection7Case3ExitGapBoundWithBase_mono (base A : ℕ) :
    Monotone (taoSection7Case3ExitGapBoundWithBase base A) := by
  intro q r hqr
  dsimp [taoSection7Case3ExitGapBoundWithBase]
  gcongr

theorem taoSection7Case3_one_le_ten_mul_log_two :
    (1 : ℝ) ≤ 10 * Real.log 2 := by
  have hlog : (1 / 10 : ℝ) < Real.log 2 :=
    (by norm_num : (1 / 10 : ℝ) < 0.6931471803).trans
      Real.log_two_gt_d9
  nlinarith

theorem taoSection7Case3_exitGapBoundWithBase_real_eq
    (base A q : ℕ) :
    (taoSection7Case3ExitGapBoundWithBase base A q : ℝ) =
      10 * taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) A q := by
  simp [taoSection7Case3ExitGapBoundWithBase,
    taoSection7Case3LargeTriangleBoundWithBase]
  ring

theorem taoSection7Case3_largeTriangleBoundWithBase_le_exitGapBoundWithBase_log_two
    (base A q : ℕ) :
    taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) A q ≤
      (taoSection7Case3ExitGapBoundWithBase base A q : ℝ) * Real.log 2 := by
  have hnonneg :
      0 ≤ taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) A q := by
    simp [taoSection7Case3LargeTriangleBoundWithBase]
    positivity
  have hscale :
      taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) A q ≤
        taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) A q *
          (10 * Real.log 2) := by
    calc
      taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) A q =
          taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) A q * 1 := by
            ring
      _ ≤
          taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) A q *
            (10 * Real.log 2) :=
          mul_le_mul_of_nonneg_left
            taoSection7Case3_one_le_ten_mul_log_two hnonneg
  calc
    taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) A q
        ≤
          taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) A q *
            (10 * Real.log 2) := hscale
    _ = (taoSection7Case3ExitGapBoundWithBase base A q : ℝ) *
          Real.log 2 := by
      rw [taoSection7Case3_exitGapBoundWithBase_real_eq]
      ring

structure TaoSection7Case3RecurrenceScale
    (bound : ℕ → ℝ) (gapBound : ℕ → ℕ) : Prop where
  gap_mono : Monotone gapBound
  sufficient : ∀ q, bound q ≤ (gapBound q : ℝ) * Real.log 2

theorem taoSection7Case3RecurrenceScale_baseKcut
    (base Kcut : ℕ) :
    TaoSection7Case3RecurrenceScale
      (taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) Kcut)
      (taoSection7Case3ExitGapBoundWithBase base Kcut) where
  gap_mono := taoSection7Case3ExitGapBoundWithBase_mono base Kcut
  sufficient :=
    taoSection7Case3_largeTriangleBoundWithBase_le_exitGapBoundWithBase_log_two
      base Kcut

def taoSection7Case3LaterSearchStart
    (gapBound : ℕ → ℕ) (q : ℕ) : ℕ :=
  taoSection7Case3HeightExitBound gapBound q + 1

def taoSection7Case3LaterSearchBound
    (gapBound : ℕ → ℕ) (threshold q : ℕ) : ℕ :=
  taoSection7Case3LaterSearchStart gapBound q + threshold

def taoSection7Case3BaseKcutNextBound (base Kcut T q : ℕ) : ℕ :=
  taoSection7Case3LaterSearchBound
    (taoSection7Case3ExitGapBoundWithBase base Kcut) T q

theorem taoSection7Case3BaseKcutNextBound_mono (base Kcut T : ℕ) :
    Monotone (taoSection7Case3BaseKcutNextBound base Kcut T) := by
  intro q r hqr
  have hgap :
      taoSection7Case3ExitGapBoundWithBase base Kcut q ≤
        taoSection7Case3ExitGapBoundWithBase base Kcut r :=
    taoSection7Case3ExitGapBoundWithBase_mono base Kcut hqr
  dsimp [taoSection7Case3BaseKcutNextBound,
    taoSection7Case3LaterSearchBound,
    taoSection7Case3LaterSearchStart,
    taoSection7Case3HeightExitBound]
  omega

theorem taoSection7Case3_le_baseKcutNextBound (base Kcut T q : ℕ) :
    q ≤ taoSection7Case3BaseKcutNextBound base Kcut T q := by
  dsimp [taoSection7Case3BaseKcutNextBound,
    taoSection7Case3LaterSearchBound,
    taoSection7Case3LaterSearchStart,
    taoSection7Case3HeightExitBound]
  omega

def taoSection7Case3IterateRoom
    (Next : ℕ → ℕ) (R start P : ℕ) : Prop :=
  (Next^[R]) start < P

theorem taoSection7Case3_le_iterate_of_le_self
    (Next : ℕ → ℕ) (hnext : ∀ q : ℕ, q ≤ Next q)
    (R start : ℕ) :
    start ≤ (Next^[R]) start := by
  induction R with
  | zero =>
      simp
  | succ R ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans ih (hnext _)

theorem taoSection7Case3_iterate_le_iterate_of_le
    (Next : ℕ → ℕ) (hnext : ∀ q : ℕ, q ≤ Next q)
    {i R start : ℕ} (hi : i ≤ R) :
    (Next^[i]) start ≤ (Next^[R]) start := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
  subst R
  rw [Nat.add_comm i k, Function.iterate_add_apply]
  exact
    taoSection7Case3_le_iterate_of_le_self
      Next hnext k ((Next^[i]) start)

theorem taoSection7Case3_baseKcutNextBound_iterate_le_iterate_of_le
    {base Kcut T i R start : ℕ} (hi : i ≤ R) :
    ((taoSection7Case3BaseKcutNextBound base Kcut T)^[i]) start ≤
      ((taoSection7Case3BaseKcutNextBound base Kcut T)^[R]) start :=
  taoSection7Case3_iterate_le_iterate_of_le
    (taoSection7Case3BaseKcutNextBound base Kcut T)
    (taoSection7Case3_le_baseKcutNextBound base Kcut T) hi

def taoSection7Case3BaseKcutNextBoundIterateRoom
    (base Kcut T R start P : ℕ) : Prop :=
  taoSection7Case3IterateRoom
    (taoSection7Case3BaseKcutNextBound base Kcut T) R start P

theorem taoSection7Case3_baseKcutNextBound_iterate_lt_of_iterateRoom
    {base Kcut T R start P i : ℕ}
    (hroom :
      taoSection7Case3BaseKcutNextBoundIterateRoom
        base Kcut T R start P)
    (hi : i ≤ R) :
    ((taoSection7Case3BaseKcutNextBound base Kcut T)^[i]) start < P :=
  lt_of_le_of_lt
    (taoSection7Case3_baseKcutNextBound_iterate_le_iterate_of_le
      (base := base) (Kcut := Kcut) (T := T) (start := start) hi)
    hroom

def taoSection7Case3LowWhite
    (W : ℕ → Prop) [DecidablePred W] (P T : ℕ) : Prop :=
  taoSection7Case3WindowWhiteCount W P ≤ T

noncomputable def taoSection7Case3LowWhiteEvent
    {Ω : Type*} (W : Ω → ℕ → Prop) [∀ ω, DecidablePred (W ω)]
    (P T : ℕ) : Set Ω :=
  {ω | taoSection7Case3LowWhite (W ω) P T}

theorem taoSection7Case3WindowWhiteCount_succ_le_of_not_lowWhiteEvent
    {Ω : Type*} {W : Ω → ℕ → Prop} [∀ ω, DecidablePred (W ω)]
    {P T : ℕ} {ω : Ω}
    (hnotLow : ω ∉ taoSection7Case3LowWhiteEvent W P T) :
    T + 1 ≤ taoSection7Case3WindowWhiteCount (W ω) P := by
  have hnot :
      ¬ taoSection7Case3WindowWhiteCount (W ω) P ≤ T := by
    simpa [taoSection7Case3LowWhiteEvent, taoSection7Case3LowWhite]
      using hnotLow
  omega

theorem taoSection7Case3_inner756_nat_Aweight_prefactor_le
    {Aweight : ℕ} (hA : 3 ≤ Aweight) :
    1000 * Aweight ^ 2 * 10 ^ Aweight ≤ 9 * 256 ^ Aweight := by
  induction Aweight, hA using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hratio : 10 * (n + 1) ^ 2 ≤ 256 * n ^ 2 := by
        nlinarith [sq_nonneg (n : ℤ)]
      calc
        1000 * (n + 1) ^ 2 * 10 ^ (n + 1)
            = (1000 * 10 ^ n) * (10 * (n + 1) ^ 2) := by
              ring_nf
        _ ≤ (1000 * 10 ^ n) * (256 * n ^ 2) :=
              Nat.mul_le_mul_left _ hratio
        _ = 256 * (1000 * n ^ 2 * 10 ^ n) := by
              ring
        _ ≤ 256 * (9 * 256 ^ n) := Nat.mul_le_mul_left 256 ih
        _ = 9 * 256 ^ (n + 1) := by
              ring_nf

theorem taoSection7Case3_inner756_AweightPrefactor_Kcut_Ebudget
    {Aweight Kcut : ℕ}
    (hA : 3 ≤ Aweight) (hK : 4 * Aweight ≤ Kcut) :
    (Aweight : ℝ) ^ 2 / ((4 : ℝ) ^ Kcut) ≤
      (9 : ℝ) / (1000 * (10 : ℝ) ^ Aweight) := by
  have hcore :=
    taoSection7Case3_inner756_nat_Aweight_prefactor_le
      (Aweight := Aweight) hA
  have hpow256 : 256 ^ Aweight = 4 ^ (4 * Aweight) := by
    rw [show 256 = 4 ^ 4 by norm_num, pow_mul]
  have h4mono : 4 ^ (4 * Aweight) ≤ 4 ^ Kcut :=
    Nat.pow_le_pow_right (by decide) hK
  have hnat : 1000 * Aweight ^ 2 * 10 ^ Aweight ≤ 9 * 4 ^ Kcut := by
    calc
      1000 * Aweight ^ 2 * 10 ^ Aweight ≤ 9 * 256 ^ Aweight := hcore
      _ = 9 * 4 ^ (4 * Aweight) := by rw [hpow256]
      _ ≤ 9 * 4 ^ Kcut := Nat.mul_le_mul_left 9 h4mono
  have hreal :
      (1000 : ℝ) * (Aweight : ℝ) ^ 2 * (10 : ℝ) ^ Aweight ≤
        (9 : ℝ) * (4 : ℝ) ^ Kcut := by
    exact_mod_cast hnat
  have h4pos : 0 < (4 : ℝ) ^ Kcut := pow_pos (by norm_num) Kcut
  have hdenpos : 0 < (1000 : ℝ) * (10 : ℝ) ^ Aweight := by positivity
  rw [div_le_div_iff₀ h4pos hdenpos]
  simpa [mul_assoc, mul_left_comm, mul_comm] using hreal

theorem taoSection7Case3_inner756_AweightPrefactor_Kcut_FSlack_budget
    {Aweight Kcut : ℕ}
    (hA : 3 ≤ Aweight) (hK : 4 * Aweight ≤ Kcut) :
    (Aweight : ℝ) ^ 2 / ((4 : ℝ) ^ Kcut) +
        1 / ((10 : ℝ) ^ (Aweight + 3)) ≤
      1 / ((10 : ℝ) ^ (Aweight + 2)) := by
  have hE :=
    taoSection7Case3_inner756_AweightPrefactor_Kcut_Ebudget
      (Aweight := Aweight) (Kcut := Kcut) hA hK
  have hden :
      (1000 : ℝ) * (10 : ℝ) ^ Aweight =
        (10 : ℝ) ^ (Aweight + 3) := by
    rw [show Aweight + 3 = 3 + Aweight by omega, pow_add]
    norm_num
  have hsum :
      (9 : ℝ) / (1000 * (10 : ℝ) ^ Aweight) +
          1 / ((10 : ℝ) ^ (Aweight + 3)) =
        1 / ((10 : ℝ) ^ (Aweight + 2)) := by
    rw [hden]
    have h10 :
        (10 : ℝ) ^ (Aweight + 3) =
          (10 : ℝ) ^ (Aweight + 2) * 10 := by
      rw [show Aweight + 3 = Aweight + 2 + 1 by omega, pow_succ]
    rw [h10]
    field_simp [pow_ne_zero _ (by norm_num : (10 : ℝ) ≠ 0)]
    ring
  calc
    (Aweight : ℝ) ^ 2 / ((4 : ℝ) ^ Kcut) +
        1 / ((10 : ℝ) ^ (Aweight + 3))
        ≤ (9 : ℝ) / (1000 * (10 : ℝ) ^ Aweight) +
          1 / ((10 : ℝ) ^ (Aweight + 3)) := by
            exact add_le_add hE le_rfl
    _ = 1 / ((10 : ℝ) ^ (Aweight + 2)) := hsum

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case3TriangleExit
section
namespace Erdos1135

namespace Tao

open scoped BigOperators

theorem taoSection7Case3_verticalDepth_log2_le_size_of_mem
    {Δ : TaoSection7Triangle} {p : TaoSection7Point}
    (hmem : Δ.Mem p) :
    ((Δ.verticalDepth p : ℤ) : ℝ) * Real.log 2 ≤ Δ.size := by
  have hlog9_nonneg : 0 ≤ Real.log 9 :=
    le_of_lt (Real.log_pos (by norm_num))
  have hhorizontal_nonneg :
      0 ≤ ((Δ.horizontalDepth p : ℕ) : ℝ) * Real.log 9 :=
    mul_nonneg (by positivity) hlog9_nonneg
  have hweight_le := TaoSection7Triangle.mem_weight_le_size hmem
  linarith

theorem taoSection7Case3_cornerL_lt_of_mem_and_vertical_growth_log2_gt_size
    {pointAt : ℕ → TaoSection7Point}
    {Δ : TaoSection7Triangle} {p p' : ℕ}
    (hmem : Δ.Mem (pointAt p))
    (hsize_growth :
      Δ.size <
        (((pointAt p').l - (pointAt p).l : ℤ) : ℝ) * Real.log 2) :
    Δ.cornerL < (pointAt p').l := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hvertical_le_size :
      ((Δ.verticalDepth (pointAt p) : ℤ) : ℝ) * Real.log 2 ≤ Δ.size :=
    taoSection7Case3_verticalDepth_log2_le_size_of_mem hmem
  have hmul_lt :
      ((Δ.verticalDepth (pointAt p) : ℤ) : ℝ) * Real.log 2 <
        (((pointAt p').l - (pointAt p).l : ℤ) : ℝ) * Real.log 2 :=
    lt_of_le_of_lt hvertical_le_size hsize_growth
  have hdepth_lt_growth_real :
      ((Δ.verticalDepth (pointAt p) : ℤ) : ℝ) <
        (((pointAt p').l - (pointAt p).l : ℤ) : ℝ) :=
    lt_of_mul_lt_mul_right hmul_lt (le_of_lt hlog2_pos)
  have hdepth_lt_growth :
      Δ.verticalDepth (pointAt p) < (pointAt p').l - (pointAt p).l := by
    exact_mod_cast hdepth_lt_growth_real
  unfold TaoSection7Triangle.verticalDepth at hdepth_lt_growth
  omega

theorem taoSection7Case3_not_mem_of_cornerL_lt
    {Δ : TaoSection7Triangle} {p : TaoSection7Point}
    (hexit_height : Δ.cornerL < p.l) :
    ¬ Δ.Mem p := by
  intro hmem
  exact not_le_of_gt hexit_height hmem.2.1

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.PathGrowth
section
namespace Erdos1135

namespace Tao

theorem taoSection7RenewalPathPoint_l_sub_growth_ge_steps
    {p : TaoSection7RenewalPoint} {holds : List TaoSection7RenewalPoint}
    {n : ℕ}
    (hn : n ≤ holds.length)
    (hall : taoSection7AllHoldIncrementsLGeOne holds) :
    (n : ℤ) ≤
      (taoSection7RenewalPathPoint p holds n).l - p.l := by
  have hgrowth :
      p.l + (n : ℤ) ≤
        (taoSection7RenewalPathPoint p holds n).l :=
    taoSection7RenewalPathPoint_l_growth_ge_steps p holds n hn hall
  omega

theorem taoSection7Case3_sourceVerticalGrowth_of_scale_path
    {p : TaoSection7RenewalPoint} {holds : List TaoSection7RenewalPoint}
    {bound : ℕ → ℝ} {gapBound : ℕ → ℕ}
    {q candidate : ℕ}
    (hscale : TaoSection7Case3RecurrenceScale bound gapBound)
    (hcandidate :
      taoSection7Case3HeightExitBound gapBound q < candidate)
    (hlen : candidate - q ≤ holds.length)
    (hall : taoSection7AllHoldIncrementsLGeOne holds) :
    bound q ≤
      ((((taoSection7RenewalPathPoint p holds (candidate - q)).toPoint.l -
        p.toPoint.l : ℤ) : ℝ) * Real.log 2) := by
  have hlog2_nonneg : 0 ≤ Real.log 2 :=
    le_of_lt (Real.log_pos (by norm_num))
  have hgap_le_steps : gapBound q ≤ candidate - q := by
    dsimp [taoSection7Case3HeightExitBound] at hcandidate
    omega
  have hgrowth_int :
      ((candidate - q : ℕ) : ℤ) ≤
        (taoSection7RenewalPathPoint p holds (candidate - q)).l - p.l :=
    taoSection7RenewalPathPoint_l_sub_growth_ge_steps hlen hall
  have hgap_growth_int :
      ((gapBound q : ℕ) : ℤ) ≤
        (taoSection7RenewalPathPoint p holds (candidate - q)).l - p.l :=
    le_trans (by exact_mod_cast hgap_le_steps) hgrowth_int
  have hgap_growth_real :
      (gapBound q : ℝ) ≤
        (((taoSection7RenewalPathPoint p holds (candidate - q)).l -
          p.l : ℤ) : ℝ) := by
    exact_mod_cast hgap_growth_int
  exact (hscale.sufficient q).trans (by
    simpa [TaoSection7RenewalPoint.toPoint] using
      mul_le_mul_of_nonneg_right hgap_growth_real hlog2_nonneg)

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case3CutoffAlignment
section
namespace Erdos1135

namespace Tao

open Finset

def taoSection7Case3SourceCutoffPointW
    (pointAt : ℕ → TaoSection7Point)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ) (J : ℕ) (p : ℕ) : Prop :=
  taoSection7SourcePointInDomain J (pointAt p) ∧
    taoSection7SourceWhitePoint n xi epsilon (pointAt p)

theorem taoSection7Case3WindowWhiteCount_congr_range
    (W W' : ℕ → Prop) [DecidablePred W] [DecidablePred W']
    {P : ℕ}
    (halign : ∀ p : ℕ, p < P → (W p ↔ W' p)) :
    taoSection7Case3WindowWhiteCount W P =
      taoSection7Case3WindowWhiteCount W' P := by
  unfold taoSection7Case3WindowWhiteCount
  refine Finset.sum_congr rfl ?_
  intro p hp
  have hp_lt : p < P := Finset.mem_range.mp hp
  by_cases hW : W p
  · have hW' : W' p := (halign p hp_lt).mp hW
    simp [hW, hW']
  · have hW' : ¬ W' p := by
      intro h'
      exact hW ((halign p hp_lt).mpr h')
    simp [hW, hW']

theorem taoSection7Case3_sourceActualW_iff_sourceCutoffPointW_toPoint
    (renewalAt : ℕ → TaoSection7RenewalPoint)
    {n p : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ} :
    taoSection7SourceActualW n xi epsilon (renewalAt p) ↔
      taoSection7Case3SourceCutoffPointW
        (fun q => (renewalAt q).toPoint) n xi epsilon (n / 2) p := by
  simpa [taoSection7SourceActualW, taoSection7Case3SourceCutoffPointW] using
    (taoSection7SourceWhiteRenewal_cutoff_iff_toPoint
      (n := n) (J := n / 2) (xi := xi) (epsilon := epsilon)
      (p := renewalAt p))

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case3Stopping
section
namespace Erdos1135

namespace Tao

def TaoSection7Case3AfterTriangleHit
    (pointAt : ℕ → TaoSection7Point)
    (family : Set TaoSection7Triangle)
    (old : TaoSection7Triangle) (t : ℕ) : Prop :=
  old.cornerL < (pointAt t).l ∧
    ∃ Γ : TaoSection7Triangle, Γ ∈ family ∧ Γ.Mem (pointAt t)

def TaoSection7Case3FirstAfterTriangleHitFrom
    (pointAt : ℕ → TaoSection7Point)
    (family : Set TaoSection7Triangle)
    (old : TaoSection7Triangle) (q t : ℕ) : Prop :=
  q < t ∧
    TaoSection7Case3AfterTriangleHit pointAt family old t ∧
      ∀ s : ℕ, q < s → s < t →
        ¬ TaoSection7Case3AfterTriangleHit pointAt family old s

theorem taoSection7Case3_afterTriangleHit_new_triangle
    {pointAt : ℕ → TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {old : TaoSection7Triangle} {t : ℕ}
    (hhit : TaoSection7Case3AfterTriangleHit pointAt family old t) :
    ∃ Γ : TaoSection7Triangle,
      Γ ∈ family ∧ Γ.Mem (pointAt t) ∧ Γ ≠ old := by
  rcases hhit with ⟨hexit_height, Γ, hΓ, hmemΓ⟩
  refine ⟨Γ, hΓ, hmemΓ, ?_⟩
  intro hΓ_eq
  subst hΓ_eq
  exact taoSection7Case3_not_mem_of_cornerL_lt hexit_height hmemΓ

def taoSection7Lemma710CurrentM (n : ℕ) (p : TaoSection7Point) : ℝ :=
  ((n / 2 - (p.j : ℕ) : ℕ) : ℝ)

theorem taoSection7Lemma710_verticalDepth_le_log9_div_log2_mul_currentM_of_domain
    {n : ℕ} {old : TaoSection7Triangle} {p : TaoSection7Point}
    (hmem : old.Mem p)
    (hdomain : taoSection7SourcePointInDomain (n / 2) p)
    (hright :
      TaoSection7TriangleRightEdgeInStrip ((n / 2 : ℕ) : ℝ) old) :
    ((old.verticalDepth p : ℤ) : ℝ) ≤
      (Real.log 9 / Real.log 2) * taoSection7Lemma710CurrentM n p := by
  refine
    TaoSection7Triangle.verticalDepth_le_log9_div_log2_mul_rightGap_of_mem_rightEdge
      (old := old) (p := p) (S := ((old.verticalDepth p : ℤ) : ℝ))
      (M := taoSection7Lemma710CurrentM n p) (cutoff := ((n / 2 : ℕ) : ℝ))
      hmem rfl hright ?_
  unfold taoSection7Lemma710CurrentM
  dsimp [TaoSection7Point.jReal]
  rw [Nat.cast_sub hdomain]

structure TaoSection7Lemma710CurrentScaleControls
    (n : ℕ) (old : TaoSection7Triangle) (p : TaoSection7Point)
    (M S : ℝ) : Prop where
  M_def : M = taoSection7Lemma710CurrentM n p
  S_def : S = ((old.verticalDepth p : ℤ) : ℝ)
  domain : taoSection7SourcePointInDomain (n / 2) p
  M_large : 1 < M
  logM_pos : 0 < Real.log M
  S_nonneg : 0 ≤ S
  hMlower : M / (Real.log M)^2 ≤ S
  upper_752 : S ≤ (Real.log 9 / Real.log 2) * M

namespace TaoSection7Lemma710CurrentScaleControls

end TaoSection7Lemma710CurrentScaleControls

namespace TaoSection7Case3AllWindowSourceFacts

end TaoSection7Case3AllWindowSourceFacts

namespace TaoSection7Case3RecursiveEncounterChain

end TaoSection7Case3RecursiveEncounterChain

namespace TaoSection7Case3RecursiveFirstHitChain

def tR? : List (ℕ × TaoSection7Triangle) → ℕ → Option ℕ
  | [], _ => none
  | _step :: _rest, 0 => none
  | step :: _rest, 1 => some step.1
  | _step :: rest, R + 2 => tR? rest (R + 1)

end TaoSection7Case3RecursiveFirstHitChain

def TaoSection7Case3TriangleHit
    (pointAt : ℕ → TaoSection7Point)
    (family : Set TaoSection7Triangle) (t : ℕ) : Prop :=
  ∃ Γ : TaoSection7Triangle, Γ ∈ family ∧ Γ.Mem (pointAt t)

structure TaoSection7Case3StoppingTransition
    (pointAt : ℕ → TaoSection7Point)
    (family : Set TaoSection7Triangle)
    (q : ℕ) (old : TaoSection7Triangle)
    (first : ℕ) (Γ : TaoSection7Triangle) : Prop where
  first_after_exit :
    TaoSection7Case3FirstAfterTriangleHitFrom pointAt family old q first
  new_mem_family : Γ ∈ family
  new_mem : Γ.Mem (pointAt first)
  new_ne_old : Γ ≠ old

theorem taoSection7Case3_firstAfterTriangleHitFrom_time_eq
    {pointAt : ℕ → TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {old : TaoSection7Triangle} {q first first' : ℕ}
    (hfirst :
      TaoSection7Case3FirstAfterTriangleHitFrom
        pointAt family old q first)
    (hfirst' :
      TaoSection7Case3FirstAfterTriangleHitFrom
        pointAt family old q first') :
    first = first' := by
  by_contra hne
  by_cases hlt : first < first'
  · exact hfirst'.2.2 first hfirst.1 hlt hfirst.2.1
  · have hgt : first' < first := by omega
    exact hfirst.2.2 first' hfirst'.1 hgt hfirst'.2.1

theorem taoSection7Triangle_eq_of_familyPairwiseDisjoint_mem
    {family : Set TaoSection7Triangle}
    {Δ Γ : TaoSection7Triangle} {p : TaoSection7Point}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hΔ : Δ ∈ family) (hΓ : Γ ∈ family)
    (hΔ_mem : Δ.Mem p) (hΓ_mem : Γ.Mem p) :
    Δ = Γ := by
  by_contra hne
  exact
    TaoSection7TriangleFamilyPairwiseDisjoint.no_common_mem
      hpair hΔ hΓ hne hΔ_mem hΓ_mem

namespace TaoSection7Case3StoppingTransition

theorem pair_eq_of_pairwiseDisjoint
    {pointAt : ℕ → TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {q : ℕ} {old Γ Γ' : TaoSection7Triangle}
    {first first' : ℕ}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hstep :
      TaoSection7Case3StoppingTransition
        pointAt family q old first Γ)
    (hstep' :
      TaoSection7Case3StoppingTransition
        pointAt family q old first' Γ') :
    (first, Γ) = (first', Γ') := by
  have hfirst_eq : first = first' :=
    taoSection7Case3_firstAfterTriangleHitFrom_time_eq
      hstep.first_after_exit hstep'.first_after_exit
  subst hfirst_eq
  have hΓ_eq : Γ = Γ' :=
    taoSection7Triangle_eq_of_familyPairwiseDisjoint_mem
      hpair hstep.new_mem_family hstep'.new_mem_family
      hstep.new_mem hstep'.new_mem
  subst hΓ_eq
  rfl

end TaoSection7Case3StoppingTransition

namespace TaoSection7Case3InitialStoppingStep

end TaoSection7Case3InitialStoppingStep

namespace TaoSection7Case3FirstHitSourceProvenance

end TaoSection7Case3FirstHitSourceProvenance

namespace TaoSection7Case3FirstHitAcceptedTransition

end TaoSection7Case3FirstHitAcceptedTransition

namespace TaoSection7Case3StoppingTransition

end TaoSection7Case3StoppingTransition

inductive TaoSection7Case3StoppingTail
    (pointAt : ℕ → TaoSection7Point)
    (family : Set TaoSection7Triangle) :
    ℕ → TaoSection7Triangle → List (ℕ × TaoSection7Triangle) → Prop
  | nil (q : ℕ) (old : TaoSection7Triangle) :
      TaoSection7Case3StoppingTail pointAt family q old []
  | cons {q first : ℕ} {old Γ : TaoSection7Triangle}
      {rest : List (ℕ × TaoSection7Triangle)}
      (hstep :
        TaoSection7Case3StoppingTransition
          pointAt family q old first Γ)
      (htail :
        TaoSection7Case3StoppingTail pointAt family first Γ rest) :
      TaoSection7Case3StoppingTail
        pointAt family q old ((first, Γ) :: rest)

namespace TaoSection7Case3NoLaterBlackAfterExit

end TaoSection7Case3NoLaterBlackAfterExit

def TaoSection7Case3StoppingLast? :
    List (ℕ × TaoSection7Triangle) → Option (ℕ × TaoSection7Triangle)
  | [] => none
  | [step] => some step
  | _step :: rest => TaoSection7Case3StoppingLast? rest

namespace TaoSection7Case3StoppingTerminal

end TaoSection7Case3StoppingTerminal

namespace TaoSection7Case3RecursiveEncounterChain

end TaoSection7Case3RecursiveEncounterChain

namespace TaoSection7Case3StoppingTail

theorem head_step
    {pointAt : ℕ → TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {q first : ℕ} {old Γ : TaoSection7Triangle}
    {rest : List (ℕ × TaoSection7Triangle)}
    (htail :
      TaoSection7Case3StoppingTail
        pointAt family q old ((first, Γ) :: rest)) :
    TaoSection7Case3StoppingTransition pointAt family q old first Γ := by
  cases htail with
  | cons hstep _htail => exact hstep

theorem tail
    {pointAt : ℕ → TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {q first : ℕ} {old Γ : TaoSection7Triangle}
    {rest : List (ℕ × TaoSection7Triangle)}
    (htail :
      TaoSection7Case3StoppingTail
        pointAt family q old ((first, Γ) :: rest)) :
    TaoSection7Case3StoppingTail pointAt family first Γ rest := by
  cases htail with
  | cons _hstep htail => exact htail

end TaoSection7Case3StoppingTail

namespace TaoSection7Case3StoppingPrefix

end TaoSection7Case3StoppingPrefix

namespace TaoSection7Case3SourceStoppingRun

def r (steps : List (ℕ × TaoSection7Triangle)) : ℕ :=
  steps.length

def tR? : List (ℕ × TaoSection7Triangle) → ℕ → Option ℕ
  | [], _ => none
  | _step :: _rest, 0 => none
  | step :: _rest, 1 => some step.1
  | _step :: rest, R + 2 => tR? rest (R + 1)

def HasAtLeast (steps : List (ℕ × TaoSection7Triangle)) (R : ℕ) : Prop :=
  R ≤ r steps

def HasTWithinWindow
    (steps : List (ℕ × TaoSection7Triangle)) (R P : ℕ) : Prop :=
  ∃ t : ℕ, tR? steps R = some t ∧ t < P

theorem tR?_some_length_le
    {steps : List (ℕ × TaoSection7Triangle)} {R tR : ℕ}
    (htR : tR? steps R = some tR) :
    R ≤ steps.length := by
  induction steps generalizing R tR with
  | nil =>
      cases R <;> simp [tR?] at htR
  | cons step rest ih =>
      cases R with
      | zero =>
          simp
      | succ Rpred =>
          cases Rpred with
          | zero =>
              simp
          | succ Rtail =>
              have hrest :
                  Rtail + 1 ≤ rest.length :=
                ih (R := Rtail + 1) (tR := tR) (by
                  simpa [tR?] using htR)
              simp
              omega

theorem tR?_isSome_pos
    {steps : List (ℕ × TaoSection7Triangle)} {R : ℕ}
    (h : (tR? steps R).isSome = true) :
    0 < R := by
  cases R with
  | zero =>
      cases steps <;> simp [tR?] at h
  | succ R =>
      exact Nat.succ_pos R

theorem hasTWithinWindow_of_hasAtLeast_all_ltP
    {steps : List (ℕ × TaoSection7Triangle)} {R P : ℕ}
    (hRpos : 0 < R)
    (hR : HasAtLeast steps R)
    (hall : ∀ step ∈ steps, step.1 < P) :
    HasTWithinWindow steps R P := by
  induction steps generalizing R with
  | nil =>
      simp [HasAtLeast, r] at hR
      omega
  | cons step rest ih =>
      cases R with
      | zero =>
          omega
      | succ Rpred =>
          cases Rpred with
          | zero =>
              refine ⟨step.1, ?_, ?_⟩
              · simp [tR?]
              · exact hall step (by simp)
          | succ Rtail =>
              have hRtail_pos : 0 < Rtail + 1 := by omega
              have hRtail :
                  HasAtLeast rest (Rtail + 1) := by
                simp [HasAtLeast, r] at hR ⊢
                omega
              have hall_tail : ∀ tailStep ∈ rest, tailStep.1 < P := by
                intro tailStep htailStep
                exact hall tailStep (by simp [htailStep])
              rcases ih hRtail_pos hRtail hall_tail with
                ⟨t, htR, htP⟩
              refine ⟨t, ?_, htP⟩
              simpa [tR?] using htR

namespace PrefixWindowData

end PrefixWindowData

end TaoSection7Case3SourceStoppingRun

namespace TaoSection7Case3ActualRunSourceIdentity

end TaoSection7Case3ActualRunSourceIdentity

namespace TaoSection7Case3ConstructedSourceStoppingRunData

end TaoSection7Case3ConstructedSourceStoppingRunData

namespace TaoSection7Case3StoppingPrefix

end TaoSection7Case3StoppingPrefix

namespace TaoSection7Case3PrefixRInputs

end TaoSection7Case3PrefixRInputs

namespace TaoSection7Case3ActualRunSourceIdentity

end TaoSection7Case3ActualRunSourceIdentity

namespace TaoSection7Case3IndexedRebasedSourceUpdateWithGap

end TaoSection7Case3IndexedRebasedSourceUpdateWithGap

namespace TaoSection7Case3OneStepRebasedSourceUpdateWithGap

end TaoSection7Case3OneStepRebasedSourceUpdateWithGap

namespace TaoSection7Case3ChosenActiveStepWithGap

end TaoSection7Case3ChosenActiveStepWithGap

namespace TaoSection7Case3ChosenActiveLocalUsedStepWithGap

end TaoSection7Case3ChosenActiveLocalUsedStepWithGap

namespace TaoSection7Case3BoundedLocalUsedTrace

end TaoSection7Case3BoundedLocalUsedTrace

namespace TaoSection7Case3ActualRunSourceIdentity

end TaoSection7Case3ActualRunSourceIdentity

namespace TaoSection7Case3StoppingTail

end TaoSection7Case3StoppingTail

namespace TaoSection7Case3StoppingPrefix

end TaoSection7Case3StoppingPrefix

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79MarkovSourceWhiteMinBound

end Lemma79MarkovSourceWhiteMinBound

namespace Lemma79RepairedTailOnRGeR

end Lemma79RepairedTailOnRGeR

namespace Lemma79SourceFSlackMomentPacket

end Lemma79SourceFSlackMomentPacket

namespace Lemma79MarkovSourceWhiteMinBoundInputs

end Lemma79MarkovSourceWhiteMinBoundInputs

end TaoSection7Case3SourceStoppingRun

namespace TaoSection7Case3ActualRunSourceIdentity

end TaoSection7Case3ActualRunSourceIdentity

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79SourceFSlackMomentPacket

end Lemma79SourceFSlackMomentPacket

end TaoSection7Case3SourceStoppingRun

namespace TaoSection7Case3ActiveSourceStateWithGap

end TaoSection7Case3ActiveSourceStateWithGap

namespace TaoSection7Case3ActiveSourceTraceWithGap

end TaoSection7Case3ActiveSourceTraceWithGap

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma710PostStoppedKernel
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Lemma710

theorem renewalPathPoint_append_prefix_add
    (start : TaoSection7RenewalPoint) :
    ∀ (pre tail : List TaoSection7RenewalPoint) (p : ℕ),
      taoSection7RenewalPathPoint start (pre ++ tail) (pre.length + p) =
        taoSection7RenewalPathPoint
          (taoSection7RenewalPathPoint start pre pre.length) tail p
  | [], tail, p => by simp
  | h :: pre, tail, p => by
      simpa [taoSection7RenewalPathPoint, Nat.succ_add] using
        renewalPathPoint_append_prefix_add (start + h) pre tail p

theorem renewalPathPoint_take_eq_of_le
    (start : TaoSection7RenewalPoint) :
    ∀ (holds : List TaoSection7RenewalPoint) (n m : ℕ),
      n ≤ m →
        taoSection7RenewalPathPoint start (holds.take m) n =
          taoSection7RenewalPathPoint start holds n
  | holds, 0, m, _hm => by simp
  | [], n + 1, m, _hm => by simp
  | h :: hs, n + 1, 0, hm => by omega
  | h :: hs, n + 1, m + 1, hm => by
      have hn : n ≤ m := Nat.succ_le_succ_iff.mp hm
      simpa [taoSection7RenewalPathPoint] using
        renewalPathPoint_take_eq_of_le (start + h) hs n m hn

def EprimeVerticalSourceEvent
    (start : TaoSection7RenewalPoint) (old : TaoSection7Triangle)
    (sourceThreshold : ℝ)
    (full : List TaoSection7RenewalPoint) : Prop :=
  sourceThreshold ≤
    (((taoSection7RenewalPathPoint start full full.length).l -
      old.cornerL : ℤ) : ℝ)

def EprimeHorizontalSourceEvent
    (start : TaoSection7RenewalPoint)
    (horizontalCenter sourceThreshold : ℝ)
    (full : List TaoSection7RenewalPoint) : Prop :=
  sourceThreshold ≤
    |(((taoSection7RenewalPathPoint start full full.length).j : ℕ) : ℝ) -
      horizontalCenter|

end TaoSection7Lemma710

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma710EprimeProbability
section
namespace Erdos1135

namespace Tao

namespace TaoSection7Lemma710

def EprimeSourceEvent
    (start : TaoSection7RenewalPoint) (old : TaoSection7Triangle)
    (horizontalCenter verticalSourceThreshold horizontalSourceThreshold : ℝ)
    (full : List TaoSection7RenewalPoint) : Prop :=
  EprimeVerticalSourceEvent start old verticalSourceThreshold full ∨
    EprimeHorizontalSourceEvent start horizontalCenter horizontalSourceThreshold full

end TaoSection7Lemma710

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma77HorizontalMarginal
section
namespace Erdos1135

namespace Tao

open scoped BigOperators

noncomputable section

namespace TaoSection7Lemma77

def relativeVerticalOvershoot (s : ℕ) (ell : ℤ) : ℤ :=
  ell - (s : ℤ)

theorem relativeVerticalOvershoot_pos_of_lt
    {s : ℕ} {ell : ℤ} (hlt : (s : ℤ) < ell) :
    0 < relativeVerticalOvershoot s ell := by
  exact sub_pos.mpr hlt

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma77FirstPassageEndpoint
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Lemma77

def lemma77CenteredHorizontalDisplacement (s r : ℕ) : ℝ :=
  (r : ℝ) - (s : ℝ) / 4

def lemma77PointwiseEndpointKernel
    (A B C D : ℝ) (s r : ℕ) (overshoot : ℤ) : ℝ :=
  C * ((1 + (s : ℝ)) ^ (-(1 / 2 : ℝ))) *
    (Real.exp
        (-A * ((lemma77CenteredHorizontalDisplacement s r) ^ 2 /
          (1 + (s : ℝ)))) +
      Real.exp (-B * |lemma77CenteredHorizontalDisplacement s r|)) *
    Real.exp (-D * (overshoot : ℝ))

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end
