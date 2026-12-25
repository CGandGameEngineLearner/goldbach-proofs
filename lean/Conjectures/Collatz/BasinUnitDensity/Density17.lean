import Conjectures.Collatz.BasinUnitDensity.Density16

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Renewal.Lemma79Restart
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def lemma79ShiftSteps (k : ℕ)
    (steps : List (ℕ × TaoSection7Triangle)) :
    List (ℕ × TaoSection7Triangle) :=
  steps.map fun step => (k + step.1, step.2)

@[simp] theorem lemma79_tR?_shiftSteps
    (k : ℕ) (steps : List (ℕ × TaoSection7Triangle)) (R : ℕ) :
    tR? (lemma79ShiftSteps k steps) R =
      (tR? steps R).map (fun t => k + t) := by
  induction steps generalizing R with
  | nil =>
      cases R <;> simp [lemma79ShiftSteps, tR?]
  | cons step rest ih =>
      cases R with
      | zero => simp [lemma79ShiftSteps, tR?]
      | succ Rpred =>
          cases Rpred with
          | zero => simp [lemma79ShiftSteps, tR?]
          | succ Rtail =>
              simpa [lemma79ShiftSteps, tR?] using ih (Rtail + 1)

theorem lemma79StoppingLast?_shiftSteps
    (k : ℕ) (steps : List (ℕ × TaoSection7Triangle)) :
    TaoSection7Case3StoppingLast? (lemma79ShiftSteps k steps) =
      (TaoSection7Case3StoppingLast? steps).map
        (fun step => (k + step.1, step.2)) := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      cases rest with
      | nil => simp [lemma79ShiftSteps, TaoSection7Case3StoppingLast?]
      | cons next rest =>
          simpa [lemma79ShiftSteps, TaoSection7Case3StoppingLast?] using ih

def lemma79RestartPointAt
    (pointAt : ℕ -> TaoSection7Point) (k u : ℕ) : TaoSection7Point :=
  pointAt (k + u)

theorem lemma79FirstAfterTriangleHitFrom_restart_iff
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle)
    (old : TaoSection7Triangle) (k q t : ℕ) :
    TaoSection7Case3FirstAfterTriangleHitFrom
        (lemma79RestartPointAt pointAt k) family old q t ↔
      TaoSection7Case3FirstAfterTriangleHitFrom
        pointAt family old (k + q) (k + t) := by
  constructor
  · rintro ⟨hqt, hhit, hminimal⟩
    refine ⟨by omega, ?_, ?_⟩
    · simpa [TaoSection7Case3AfterTriangleHit,
        lemma79RestartPointAt] using hhit
    · intro s hqs hst hhitS
      have hks : k ≤ s := by omega
      let u := s - k
      have hku : k + u = s := Nat.add_sub_of_le hks
      apply hminimal u (by omega) (by omega)
      simpa [TaoSection7Case3AfterTriangleHit,
        lemma79RestartPointAt, hku] using hhitS
  · rintro ⟨hqt, hhit, hminimal⟩
    refine ⟨by omega, ?_, ?_⟩
    · simpa [TaoSection7Case3AfterTriangleHit,
        lemma79RestartPointAt] using hhit
    · intro u hqu hut hhitU
      apply hminimal (k + u) (by omega) (by omega)
      simpa [TaoSection7Case3AfterTriangleHit,
        lemma79RestartPointAt] using hhitU

theorem lemma79CutoffTrace_eq_of_noHit_ge
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {H H' : ℕ}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hle : H ≤ H')
    (hno : ∀ q : ℕ, H ≤ q ->
      ¬ TaoSection7Case3TriangleHit pointAt family q) :
    lemma79CutoffTrace pointAt family H =
      lemma79CutoffTrace pointAt family H' := by
  have hsmall := lemma79CutoffTrace_spec pointAt family H
  have hglobal :=
    lemma79BoundedInclusiveTrace_complete_of_noHit_ge hsmall hno
  have hlarge : Lemma79BoundedInclusiveTrace pointAt family H'
      (lemma79CutoffTrace pointAt family H) :=
    { trace_prefix := hsmall.trace_prefix
      all_stop_lt := by
        intro step hmem
        exact (hsmall.all_stop_lt step hmem).trans_le hle
      terminal_empty := by
        intro hnil q _hq
        exact hglobal.1 hnil q
      terminal_last := by
        intro last hlast q hlast_q _hq
        exact hglobal.2 last hlast q hlast_q }
  exact Lemma79BoundedInclusiveTrace.steps_eq_of_pairwiseDisjoint
    hpair hlarge (lemma79CutoffTrace_spec pointAt family H')

theorem lemma79HoldPathCutoffTrace_restart_padding
    {n C k : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon C) family)
    (hlen : C ≤ full.length) :
    lemma79CutoffTrace
        (lemma79RestartPointAt
          (lemma79HoldPathPointAt start full) k) family (C - k) =
      lemma79CutoffTrace
        (lemma79RestartPointAt
          (lemma79HoldPathPointAt start full) k) family C := by
  apply lemma79CutoffTrace_eq_of_noHit_ge hpair (Nat.sub_le C k)
  intro q hq
  have hglobal := lemma79HoldPath_noTriangleHit_ge_cutoff
    (start := start) (full := full) hcover hlen (k + q) (by omega)
  simpa [TaoSection7Case3TriangleHit, lemma79RestartPointAt] using hglobal

theorem lemma79HoldPathPointAt_drop_add
    (start : TaoSection7RenewalPoint)
    (full : List TaoSection7RenewalPoint)
    (k u : ℕ) :
    lemma79HoldPathPointAt
        (taoSection7RenewalPathPoint start full k)
        (full.drop k) u =
      lemma79HoldPathPointAt start full (k + u) := by
  apply congrArg TaoSection7RenewalPoint.toPoint
  exact taoSection7RenewalPathPoint_drop_add start full k u

def lemma79HoldPathRestartPointAt
    (start : TaoSection7RenewalPoint)
    (full : List TaoSection7RenewalPoint)
    (k u : ℕ) : TaoSection7Point :=
  lemma79HoldPathPointAt
    (taoSection7RenewalPathPoint start full k) (full.drop k) u

@[simp] theorem lemma79HoldPathRestartPointAt_eq
    (start : TaoSection7RenewalPoint)
    (full : List TaoSection7RenewalPoint)
    (k u : ℕ) :
    lemma79HoldPathRestartPointAt start full k u =
      lemma79HoldPathPointAt start full (k + u) := by
  exact lemma79HoldPathPointAt_drop_add start full k u

theorem lemma79PositiveWhiteCount_succ
    (W : ℕ -> Prop) [DecidablePred W] (t : ℕ) :
    taoSection7Case3PositiveWhiteCount W (t + 1) =
      taoSection7Case3PositiveWhiteCount W t +
        (if W (t + 1) then 1 else 0) := by
  unfold taoSection7Case3PositiveWhiteCount
  rw [Finset.sum_Icc_succ_top]
  omega

theorem lemma79PositiveWhiteCount_add
    (W : ℕ -> Prop) [DecidablePred W] (k t : ℕ) :
    taoSection7Case3PositiveWhiteCount W (k + t) =
      taoSection7Case3PositiveWhiteCount W k +
        taoSection7Case3PositiveWhiteCount (fun u => W (k + u)) t := by
  induction t with
  | zero => simp [taoSection7Case3PositiveWhiteCount]
  | succ t ih =>
      calc
        taoSection7Case3PositiveWhiteCount W (k + (t + 1)) =
            taoSection7Case3PositiveWhiteCount W (k + t) +
              (if W (k + t + 1) then 1 else 0) := by
                simpa [Nat.add_assoc] using
                  lemma79PositiveWhiteCount_succ W (k + t)
        _ = (taoSection7Case3PositiveWhiteCount W k +
              taoSection7Case3PositiveWhiteCount (fun u => W (k + u)) t) +
              (if W (k + t + 1) then 1 else 0) := by rw [ih]
        _ = taoSection7Case3PositiveWhiteCount W k +
              (taoSection7Case3PositiveWhiteCount (fun u => W (k + u)) t +
                (if W (k + (t + 1)) then 1 else 0)) := by
                  simp [Nat.add_assoc]
        _ = taoSection7Case3PositiveWhiteCount W k +
              taoSection7Case3PositiveWhiteCount
                (fun u => W (k + u)) (t + 1) := by
                  rw [lemma79PositiveWhiteCount_succ]

theorem lemma79CutoffWhiteCount_add
    (pointAt : ℕ -> TaoSection7Point)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (C k t : ℕ) :
    lemma79CutoffWhiteCount pointAt n xi epsilon C (k + t) =
      lemma79CutoffWhiteCount pointAt n xi epsilon C k +
        lemma79CutoffWhiteCount
          (fun u => pointAt (k + u)) n xi epsilon C t := by
  simpa [lemma79CutoffWhiteCount, taoSection7Case3PositiveWhiteCount] using
    lemma79PositiveWhiteCount_add
      (fun q =>
        taoSection7SourceWhiteWCutoff n xi epsilon C
          ((pointAt q).j : ℕ) (pointAt q).l) k t

theorem lemma79HoldPathCutoffWhiteCount_restart_add
    (start : TaoSection7RenewalPoint)
    (full : List TaoSection7RenewalPoint)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (C k t : ℕ) :
    lemma79CutoffWhiteCount
        (lemma79HoldPathPointAt start full) n xi epsilon C (k + t) =
      lemma79CutoffWhiteCount
          (lemma79HoldPathPointAt start full) n xi epsilon C k +
        lemma79CutoffWhiteCount
          (lemma79HoldPathRestartPointAt start full k)
          n xi epsilon C t := by
  rw [lemma79CutoffWhiteCount_add]
  apply congrArg
    (fun count =>
      lemma79CutoffWhiteCount
          (lemma79HoldPathPointAt start full) n xi epsilon C k + count)
  apply lemma79CutoffWhiteCount_congr
  intro q _hq
  exact (lemma79HoldPathRestartPointAt_eq start full k q).symm

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79FirstExit
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

structure Lemma79FirstExitCertificate
    (pointAt : ℕ -> TaoSection7Point)
    (old : TaoSection7Triangle) (p k1 : ℕ) : Prop where
  entry_lt_exit : p < k1
  before_exit_le :
    ∀ q : ℕ, p < q -> q < k1 -> (pointAt q).l ≤ old.cornerL
  at_after_exit_lt :
    ∀ q : ℕ, k1 ≤ q -> old.cornerL < (pointAt q).l

theorem Lemma79FirstExitCertificate.no_afterTriangleHit_before
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {old : TaoSection7Triangle} {p k1 q : ℕ}
    (h : Lemma79FirstExitCertificate pointAt old p k1)
    (hpq : p < q) (hqk : q < k1) :
    ¬ TaoSection7Case3AfterTriangleHit pointAt family old q := by
  intro hhit
  exact (not_lt_of_ge (h.before_exit_le q hpq hqk)) hhit.1

theorem lemma79StoppingTail_shift
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {q : ℕ} {old : TaoSection7Triangle}
    {steps : List (ℕ × TaoSection7Triangle)}
    (k : ℕ)
    (htail : TaoSection7Case3StoppingTail
      (lemma79RestartPointAt pointAt k) family q old steps) :
    TaoSection7Case3StoppingTail pointAt family (k + q) old
      (lemma79ShiftSteps k steps) := by
  induction htail with
  | nil q old =>
      simpa [lemma79ShiftSteps] using
        TaoSection7Case3StoppingTail.nil
          (pointAt := pointAt) (family := family) (k + q) old
  | @cons q first old Gamma rest hstep htail ih =>
      exact TaoSection7Case3StoppingTail.cons
        { first_after_exit :=
            (lemma79FirstAfterTriangleHitFrom_restart_iff
              pointAt family old k q first).1 hstep.first_after_exit
          new_mem_family := hstep.new_mem_family
          new_mem := by
            simpa [lemma79RestartPointAt] using hstep.new_mem
          new_ne_old := hstep.new_ne_old }
        ih

theorem lemma79InclusiveStoppingPrefix_shift_after_firstExit
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {old : TaoSection7Triangle} {p k1 : ℕ}
    {steps : List (ℕ × TaoSection7Triangle)}
    (hexit : Lemma79FirstExitCertificate pointAt old p k1)
    (hprefix : Lemma79InclusiveStoppingPrefix
      (lemma79RestartPointAt pointAt k1) family steps) :
    TaoSection7Case3StoppingTail pointAt family p old
      (lemma79ShiftSteps k1 steps) := by
  cases hprefix with
  | nil =>
      simpa [lemma79ShiftSteps] using
        TaoSection7Case3StoppingTail.nil
          (pointAt := pointAt) (family := family) p old
  | @cons first Gamma rest hfirst hGamma hGamma_mem htail =>
      have htransition : TaoSection7Case3StoppingTransition
          pointAt family p old (k1 + first) Gamma := by
        refine
          { first_after_exit := ?_
            new_mem_family := hGamma
            new_mem := ?_
            new_ne_old := ?_ }
        · refine
            ⟨hexit.entry_lt_exit.trans_le (Nat.le_add_right k1 first), ?_, ?_⟩
          · refine ⟨hexit.at_after_exit_lt (k1 + first) (by omega), ?_⟩
            rcases hfirst.1 with ⟨Delta, hDelta, hDelta_mem⟩
            exact ⟨Delta, hDelta, by
              simpa [lemma79RestartPointAt] using hDelta_mem⟩
          · intro q hpq hqfirst hhit
            by_cases hqk : q < k1
            · exact hexit.no_afterTriangleHit_before hpq hqk hhit
            · have hkq : k1 ≤ q := Nat.le_of_not_gt hqk
              let u := q - k1
              have hku : k1 + u = q := Nat.add_sub_of_le hkq
              have hufirst : u < first := by omega
              apply hfirst.2 u hufirst
              rcases hhit.2 with ⟨Delta, hDelta, hDelta_mem⟩
              exact ⟨Delta, hDelta, by
                simpa [lemma79RestartPointAt, hku] using hDelta_mem⟩
        · simpa [lemma79RestartPointAt] using hGamma_mem
        · intro hEq
          subst Gamma
          exact taoSection7Case3_not_mem_of_cornerL_lt
            (hexit.at_after_exit_lt (k1 + first) (by omega))
            (by simpa [lemma79RestartPointAt] using hGamma_mem)
      exact TaoSection7Case3StoppingTail.cons htransition
        (lemma79StoppingTail_shift k1 htail)

theorem lemma79BoundedInclusiveTrace_shift_after_firstExit
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {old : TaoSection7Triangle} {C p k1 : ℕ}
    {steps : List (ℕ × TaoSection7Triangle)}
    (hexit : Lemma79FirstExitCertificate pointAt old p k1)
    (htrace : Lemma79BoundedInclusiveTrace
      (lemma79RestartPointAt pointAt k1) family (C - k1) steps) :
    Lemma79BoundedStoppingTail pointAt family p old C
      (lemma79ShiftSteps k1 steps) := by
  refine
    { trace_tail :=
        lemma79InclusiveStoppingPrefix_shift_after_firstExit
          hexit htrace.trace_prefix
      all_stop_lt := ?_
      terminal_empty := ?_
      terminal_last := ?_ }
  · intro step hstep
    rcases List.mem_map.mp hstep with ⟨localStep, hlocalStep, rfl⟩
    have hlt := htrace.all_stop_lt localStep hlocalStep
    omega
  · intro hnil q hpq hqC
    have hsteps : steps = [] := by
      cases steps with
      | nil => rfl
      | cons step rest => simp [lemma79ShiftSteps] at hnil
    by_cases hqk : q < k1
    · exact hexit.no_afterTriangleHit_before hpq hqk
    · have hkq : k1 ≤ q := Nat.le_of_not_gt hqk
      let u := q - k1
      have hku : k1 + u = q := Nat.add_sub_of_le hkq
      have huC : u < C - k1 := by omega
      intro hhit
      apply htrace.terminal_empty hsteps u huC
      rcases hhit.2 with ⟨Delta, hDelta, hDelta_mem⟩
      exact ⟨Delta, hDelta, by
        simpa [lemma79RestartPointAt, hku] using hDelta_mem⟩
  · intro last hlast q hlast_q hqC
    have hmap := lemma79StoppingLast?_shiftSteps k1 steps
    have hsome : Option.map
        (fun step : ℕ × TaoSection7Triangle =>
          (k1 + step.1, step.2))
        (TaoSection7Case3StoppingLast? steps) = some last := by
      rw [← hmap]
      exact hlast
    rcases Option.map_eq_some_iff.mp hsome with
      ⟨localLast, hlocalLast, hlocalEq⟩
    subst last
    have hkq : k1 ≤ q := by omega
    let u := q - k1
    have hku : k1 + u = q := Nat.add_sub_of_le hkq
    have hlast_u : localLast.1 < u := by omega
    have huC : u < C - k1 := by omega
    intro hhit
    apply htrace.terminal_last localLast hlocalLast u hlast_u huC
    simpa [TaoSection7Case3AfterTriangleHit,
      lemma79RestartPointAt, hku] using hhit

theorem lemma79CutoffTrace_tail_eq_shift_firstExit
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {C p k1 : ℕ} {old : TaoSection7Triangle}
    {rest : List (ℕ × TaoSection7Triangle)}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hexit : Lemma79FirstExitCertificate pointAt old p k1)
    (htrace : Lemma79BoundedInclusiveTrace pointAt family C
      ((p, old) :: rest)) :
    rest = lemma79ShiftSteps k1
      (lemma79CutoffTrace
        (lemma79RestartPointAt pointAt k1) family (C - k1)) := by
  exact Lemma79BoundedStoppingTail.steps_eq_of_pairwiseDisjoint
    hpair htrace.toBoundedStoppingTail
      (lemma79BoundedInclusiveTrace_shift_after_firstExit hexit
        (lemma79CutoffTrace_spec
          (lemma79RestartPointAt pointAt k1) family (C - k1)))

theorem lemma79HoldPathCutoffTrace_tail_eq_shift_firstExit_padded
    {n C p k1 : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    {old : TaoSection7Triangle}
    {rest : List (ℕ × TaoSection7Triangle)}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon C) family)
    (hlen : C ≤ full.length)
    (hexit : Lemma79FirstExitCertificate
      (lemma79HoldPathPointAt start full) old p k1)
    (htrace : Lemma79BoundedInclusiveTrace
      (lemma79HoldPathPointAt start full) family C
      ((p, old) :: rest)) :
    rest = lemma79ShiftSteps k1
      (lemma79CutoffTrace
        (lemma79RestartPointAt
          (lemma79HoldPathPointAt start full) k1) family C) := by
  calc
    rest = lemma79ShiftSteps k1
        (lemma79CutoffTrace
          (lemma79RestartPointAt
            (lemma79HoldPathPointAt start full) k1) family (C - k1)) :=
      lemma79CutoffTrace_tail_eq_shift_firstExit hpair hexit htrace
    _ = lemma79ShiftSteps k1
        (lemma79CutoffTrace
          (lemma79RestartPointAt
            (lemma79HoldPathPointAt start full) k1) family C) := by
      rw [lemma79HoldPathCutoffTrace_restart_padding hpair hcover hlen]

theorem lemma79RenewalPathPoint_l_ge_start_of_all_nonneg
    (start : TaoSection7RenewalPoint)
    (full : List TaoSection7RenewalPoint)
    (q : ℕ)
    (hall : ∀ h, h ∈ full -> 0 ≤ h.l) :
    start.l ≤ (taoSection7RenewalPathPoint start full q).l := by
  have hnonneg :=
    TaoSection7Lemma77.lemma77HoldPrefixVerticalIncrement_nonneg_of_all_l_nonneg
      start q full hall
  simpa [TaoSection7Lemma77.lemma77HoldPrefixVerticalIncrement,
    TaoSection7Lemma77.prefixVerticalIncrement] using hnonneg

theorem lemma79RenewalPathPoint_l_mono_of_all_nonneg
    (start : TaoSection7RenewalPoint)
    (full : List TaoSection7RenewalPoint)
    (k u : ℕ)
    (hall : ∀ h, h ∈ full -> 0 ≤ h.l) :
    (taoSection7RenewalPathPoint start full k).l ≤
      (taoSection7RenewalPathPoint start full (k + u)).l := by
  have htail : ∀ h, h ∈ full.drop k -> 0 ≤ h.l := by
    intro h hh
    exact hall h (List.mem_of_mem_drop hh)
  have hmono := lemma79RenewalPathPoint_l_ge_start_of_all_nonneg
    (taoSection7RenewalPathPoint start full k) (full.drop k) u htail
  rw [taoSection7RenewalPathPoint_drop_add] at hmono
  exact hmono

def lemma79EntryVerticalGap
    (old : TaoSection7Triangle) (entry : TaoSection7Point) : ℕ :=
  (old.cornerL - entry.l).toNat

theorem lemma79EntryVerticalGap_coe_of_mem
    {old : TaoSection7Triangle} {entry : TaoSection7Point}
    (hmem : old.Mem entry) :
    old.cornerL - entry.l = (lemma79EntryVerticalGap old entry : ℤ) := by
  symm
  exact Int.toNat_of_nonneg (sub_nonneg.mpr hmem.2.1)

theorem lemma79FirstExitCertificate_of_holdPath_firstPassage
    (start : TaoSection7RenewalPoint)
    (full : List TaoSection7RenewalPoint)
    (old : TaoSection7Triangle) (p gap K : ℕ)
    (hgap :
      old.cornerL -
          (taoSection7RenewalPathPoint start full p).l = (gap : ℤ))
    (hfirst : TaoSection7Lemma710.VerticalFirstPassagePrefix
      (taoSection7RenewalPathPoint start full p) gap K
        ((full.drop p).take K))
    (hall : ∀ h, h ∈ full.drop p -> 0 ≤ h.l) :
    Lemma79FirstExitCertificate
      (lemma79HoldPathPointAt start full) old p (p + K) := by
  let entry := taoSection7RenewalPathPoint start full p
  let suffix := full.drop p
  have hbase : entry.l + (gap : ℤ) = old.cornerL := by
    dsimp [entry]
    omega
  have htake : ∀ u : ℕ, u ≤ K ->
      taoSection7RenewalPathPoint entry (suffix.take K) u =
        taoSection7RenewalPathPoint entry suffix u := by
    intro u hu
    exact TaoSection7Lemma710.renewalPathPoint_take_eq_of_le
      entry suffix u K hu
  refine
    { entry_lt_exit := by
        have := hfirst.K_pos
        omega
      before_exit_le := ?_
      at_after_exit_lt := ?_ }
  · intro q hpq hqexit
    let u := q - p
    have hpu : p + u = q := Nat.add_sub_of_le (Nat.le_of_lt hpq)
    have huK : u < K := by omega
    have hminimal := hfirst.minimal u huK
    have hminimal' :
        (taoSection7RenewalPathPoint entry (suffix.take K) u).l ≤
          entry.l + (gap : ℤ) := by
      simpa [entry, suffix] using hminimal
    have hlocal :
        (taoSection7RenewalPathPoint entry suffix u).l ≤
          old.cornerL := by
      calc
        (taoSection7RenewalPathPoint entry suffix u).l =
            (taoSection7RenewalPathPoint
              entry (suffix.take K) u).l := by
                rw [htake u (Nat.le_of_lt huK)]
        _ ≤ entry.l + (gap : ℤ) := hminimal'
        _ = old.cornerL := hbase
    have hglobal := taoSection7RenewalPathPoint_drop_add start full p u
    simpa [lemma79HoldPathPointAt, entry, suffix, hpu, hglobal] using hlocal
  · intro q hqexit
    let u := q - (p + K)
    have hqeq : p + K + u = q := Nat.add_sub_of_le hqexit
    have hcross' :
        entry.l + (gap : ℤ) <
          (taoSection7RenewalPathPoint entry (suffix.take K) K).l := by
      simpa [entry, suffix] using hfirst.crosses
    have hcross :
        old.cornerL <
          (taoSection7RenewalPathPoint entry suffix K).l := by
      calc
        old.cornerL = entry.l + (gap : ℤ) := hbase.symm
        _ < (taoSection7RenewalPathPoint
              entry (suffix.take K) K).l := hcross'
        _ = (taoSection7RenewalPathPoint entry suffix K).l := by
          rw [htake K le_rfl]
    have hmono := lemma79RenewalPathPoint_l_mono_of_all_nonneg
      entry suffix K u hall
    have hlocal :
        old.cornerL <
          (taoSection7RenewalPathPoint entry suffix (K + u)).l :=
      hcross.trans_le hmono
    have hglobal := taoSection7RenewalPathPoint_drop_add
      start full p (K + u)
    have hpKu : p + (K + u) = q := by omega
    simpa [lemma79HoldPathPointAt, entry, suffix, hpKu, hglobal] using hlocal

noncomputable def lemma79HoldFirstExitCut
    (start : TaoSection7RenewalPoint)
    (full : List TaoSection7RenewalPoint)
    (p gap : ℕ) : ℕ :=
  lemma79VerticalFirstPassageCut
    (taoSection7RenewalPathPoint start full p) gap (full.drop p)

theorem lemma79FirstExitCertificate_of_decodedHoldSource
    (start : TaoSection7RenewalPoint)
    (old : TaoSection7Triangle)
    (p : ℕ) (src : List (ℕ × List ℕ))
    (hentry : old.Mem
      (lemma79HoldPathPointAt start
        (lemma79DecodeHoldSourcePrefixes src) p))
    (hroom :
      p + lemma79EntryVerticalGap old
          (lemma79HoldPathPointAt start
            (lemma79DecodeHoldSourcePrefixes src) p) + 1 ≤ src.length) :
    let full := lemma79DecodeHoldSourcePrefixes src
    let gap := lemma79EntryVerticalGap old
      (lemma79HoldPathPointAt start full p)
    let K := lemma79HoldFirstExitCut start full p gap
    Lemma79FirstExitCertificate
      (lemma79HoldPathPointAt start full) old p (p + K) := by
  dsimp only
  let full := lemma79DecodeHoldSourcePrefixes src
  let entry := taoSection7RenewalPathPoint start full p
  let gap := lemma79EntryVerticalGap old entry.toPoint
  let K := lemma79HoldFirstExitCut start full p gap
  have hp : p ≤ src.length := by omega
  have hroom' : p + gap + 1 ≤ src.length := by
    simpa [gap, entry, full, lemma79HoldPathPointAt] using hroom
  have hsuffix_len : (src.drop p).length = src.length - p := by simp
  have hgap_room : gap + 1 ≤ (src.drop p).length := by
    rw [hsuffix_len]
    omega
  have hfirstRaw := lemma79VerticalFirstPassagePrefix_take_cut_decode
    entry gap (src.drop p) hgap_room
  have hdecode_drop :
      lemma79DecodeHoldSourcePrefixes (src.drop p) = full.drop p := by
    simp [lemma79DecodeHoldSourcePrefixes, full, List.map_drop]
  have hK :
      lemma79VerticalFirstPassageCut entry gap (full.drop p) = K := by
    rfl
  have hfirst : TaoSection7Lemma710.VerticalFirstPassagePrefix
      entry gap K ((full.drop p).take K) := by
    simpa [hdecode_drop, hK] using hfirstRaw
  have hallFull := lemma79DecodeHoldSourcePrefixes_all_l_ge_one src
  have hall : ∀ h, h ∈ full.drop p -> 0 ≤ h.l := by
    intro h hh
    have hone : (1 : ℤ) ≤ h.l :=
      hallFull h (by exact List.mem_of_mem_drop hh)
    omega
  apply lemma79FirstExitCertificate_of_holdPath_firstPassage
    start full old p gap K
  · simpa [entry, full, gap, lemma79HoldPathPointAt] using
      lemma79EntryVerticalGap_coe_of_mem hentry
  · simpa [entry] using hfirst
  · exact hall

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79FirstEntryCount
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem lemma79PositiveWhiteCount_eq_pred_of_before_and_not_at
    (W : ℕ -> Prop) [DecidablePred W] (p : ℕ)
    (hbefore : ∀ q : ℕ, q < p -> W q)
    (hat : ¬ W p) :
    taoSection7Case3PositiveWhiteCount W p = p.pred := by
  cases p with
  | zero => simp [taoSection7Case3PositiveWhiteCount]
  | succ p =>
      have hprefix : taoSection7Case3PositiveWhiteCount W p = p := by
        unfold taoSection7Case3PositiveWhiteCount
        calc
          (Finset.Icc 1 p).sum (fun q => if W q then 1 else 0) =
              (Finset.Icc 1 p).sum (fun _q => 1) := by
                apply Finset.sum_congr rfl
                intro q hq
                rw [ite_eq_left (hbefore q (by
                  have hle := (Finset.mem_Icc.mp hq).2
                  omega))]
          _ = (Finset.Icc 1 p).card := by simp
          _ = p := by simp
      rw [lemma79PositiveWhiteCount_succ, hprefix, ite_eq_right hat]
      simp

theorem lemma79HoldPathPoint_j_mono
    (start : TaoSection7RenewalPoint)
    (full : List TaoSection7RenewalPoint)
    {q p : ℕ} (hqp : q ≤ p) :
    ((lemma79HoldPathPointAt start full q).j : ℕ) ≤
      ((lemma79HoldPathPointAt start full p).j : ℕ) := by
  let u := p - q
  have hqu : q + u = p := Nat.add_sub_of_le hqp
  let atQ := taoSection7RenewalPathPoint start full q
  have hj :=
    TaoSection7Lemma77.lemma77RenewalPathPoint_j_eq_start_add_horizontalDelta
      atQ u (full.drop q)
  have hpath := taoSection7RenewalPathPoint_drop_add start full q u
  change ((taoSection7RenewalPathPoint start full q).j : ℕ) ≤
    ((taoSection7RenewalPathPoint start full p).j : ℕ)
  rw [← hqu, ← hpath]
  dsimp [atQ] at hj
  omega

theorem lemma79HoldPathCutoffWhiteCount_firstEntry
    {n C p : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon C) family)
    (hfirst : Lemma79FirstTriangleHitFromZero
      (lemma79HoldPathPointAt start full) family p) :
    lemma79CutoffWhiteCount
      (lemma79HoldPathPointAt start full) n xi epsilon C p = p.pred := by
  let pointAt := lemma79HoldPathPointAt start full
  let W : ℕ -> Prop := fun q =>
    taoSection7SourceWhiteWCutoff n xi epsilon C
      ((pointAt q).j : ℕ) (pointAt q).l
  have hentryBlack :
      taoSection7SourceBlackInDomain n xi epsilon C (pointAt p) :=
    (hcover (pointAt p)).mpr hfirst.1
  have hbefore : ∀ q : ℕ, q < p -> W q := by
    intro q hqp
    have hjmono := lemma79HoldPathPoint_j_mono start full
      (Nat.le_of_lt hqp)
    have hqDomain : ((pointAt q).j : ℕ) ≤ C := by
      have hpDomain := taoSection7SourceBlackInDomain_domain hentryBlack
      have hjmono' : ((pointAt q).j : ℕ) ≤ ((pointAt p).j : ℕ) := by
        simpa [pointAt] using hjmono
      exact hjmono'.trans hpDomain
    have hqWhitePoint :
        taoSection7SourceWhitePoint n xi epsilon (pointAt q) := by
      apply taoSection7SourceWhitePoint_iff_not_blackPoint.mpr
      intro hqBlack
      have hqBlackDomain :
          taoSection7SourceBlackInDomain n xi epsilon C (pointAt q) :=
        ⟨hqDomain, hqBlack⟩
      exact hfirst.2 q hqp ((hcover (pointAt q)).mp hqBlackDomain)
    refine ⟨(pointAt q).j.property, hqDomain, ?_⟩
    simpa [taoSection7SourceWhitePoint] using! hqWhitePoint
  have hat : ¬ W p := by
    rintro ⟨_hpj, _hpC, hpWhite⟩
    have hpWhitePoint :
        taoSection7SourceWhitePoint n xi epsilon (pointAt p) := by
      simpa [taoSection7SourceWhitePoint] using! hpWhite
    exact (taoSection7SourceWhitePoint_iff_not_blackPoint.mp hpWhitePoint)
      hentryBlack.2
  change taoSection7Case3PositiveWhiteCount W p = p.pred
  exact lemma79PositiveWhiteCount_eq_pred_of_before_and_not_at
    W p hbefore hat

theorem lemma79HoldPathCutoffWhiteCount_firstEntry_add
    {n C p : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon C) family)
    (hfirst : Lemma79FirstTriangleHitFromZero
      (lemma79HoldPathPointAt start full) family p)
    (K : ℕ) :
    lemma79CutoffWhiteCount
        (lemma79HoldPathPointAt start full) n xi epsilon C (p + K) =
      p.pred +
        lemma79CutoffWhiteCount
          (lemma79HoldPathRestartPointAt start full p)
          n xi epsilon C K := by
  rw [lemma79HoldPathCutoffWhiteCount_restart_add,
    lemma79HoldPathCutoffWhiteCount_firstEntry hcover hfirst]

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79Recurrence
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79_tR?_cons_succ_of_pos
    (step : ℕ × TaoSection7Triangle)
    (rest : List (ℕ × TaoSection7Triangle))
    {R : ℕ} (hR : 0 < R) :
    tR? (step :: rest) (R + 1) = tR? rest R := by
  cases R with
  | zero => omega
  | succ R => simp [tR?]

theorem lemma79_tR?_eq_map_restart_of_trace_eq_tail_eq
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {C p k1 R : ℕ} {old : TaoSection7Triangle}
    {rest : List (ℕ × TaoSection7Triangle)}
    (hR : 2 ≤ R)
    (htrace : lemma79CutoffTrace pointAt family C = (p, old) :: rest)
    (htail : rest = lemma79ShiftSteps k1
      (lemma79CutoffTrace
        (lemma79RestartPointAt pointAt k1) family C)) :
    tR? (lemma79CutoffTrace pointAt family C) R =
      Option.map (fun t => k1 + t)
        (tR? (lemma79CutoffTrace
          (lemma79RestartPointAt pointAt k1) family C) (R - 1)) := by
  have hprev : 0 < R - 1 := by omega
  have hsucc : R - 1 + 1 = R := by omega
  calc
    tR? (lemma79CutoffTrace pointAt family C) R =
        tR? ((p, old) :: rest) R := by rw [htrace]
    _ = tR? rest (R - 1) := by
      rw [← hsucc]
      exact lemma79_tR?_cons_succ_of_pos (p, old) rest hprev
    _ = tR? (lemma79ShiftSteps k1
          (lemma79CutoffTrace
            (lemma79RestartPointAt pointAt k1) family C)) (R - 1) := by
      rw [htail]
    _ = Option.map (fun t => k1 + t)
          (tR? (lemma79CutoffTrace
            (lemma79RestartPointAt pointAt k1) family C) (R - 1)) :=
      lemma79_tR?_shiftSteps _ _ _

theorem lemma79CutoffTailMoment_recurrence_of_trace_eq_tail_eq
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {n C p k1 R : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {old : TaoSection7Triangle}
    {rest : List (ℕ × TaoSection7Triangle)}
    (hR : 2 ≤ R)
    (htrace : lemma79CutoffTrace pointAt family C = (p, old) :: rest)
    (htail : rest = lemma79ShiftSteps k1
      (lemma79CutoffTrace
        (lemma79RestartPointAt pointAt k1) family C)) :
    lemma79CutoffTailMoment pointAt family n xi epsilon C R =
      Real.exp
          (-(lemma79CutoffWhiteCount pointAt n xi epsilon C k1 : ℝ) +
            epsilon) *
        lemma79CutoffTailMoment
          (lemma79RestartPointAt pointAt k1)
          family n xi epsilon C (R - 1) := by
  have haccess := lemma79_tR?_eq_map_restart_of_trace_eq_tail_eq
    (pointAt := pointAt) (family := family) hR htrace htail
  cases hlocal : tR? (lemma79CutoffTrace
      (lemma79RestartPointAt pointAt k1) family C) (R - 1) with
  | none =>
      have hglobal : tR? (lemma79CutoffTrace pointAt family C) R = none := by
        simpa [hlocal] using haccess
      simp [lemma79CutoffTailMoment, hglobal, hlocal]
  | some t =>
      have hglobal : tR? (lemma79CutoffTrace pointAt family C) R =
          some (k1 + t) := by
        simpa [hlocal] using haccess
      have hcount := lemma79CutoffWhiteCount_add
        pointAt n xi epsilon C k1 t
      have hcount' :
          lemma79CutoffWhiteCount pointAt n xi epsilon C (k1 + t) =
            lemma79CutoffWhiteCount pointAt n xi epsilon C k1 +
              lemma79CutoffWhiteCount
                (lemma79RestartPointAt pointAt k1)
                n xi epsilon C t := by
        simpa [lemma79RestartPointAt] using! hcount
      rw [lemma79CutoffTailMoment_eq_exp_of_tR? hglobal,
        lemma79CutoffTailMoment_eq_exp_of_tR? hlocal,
        ← Real.exp_add]
      rw [hcount']
      congr 1
      push_cast
      have hR_eq : (R : ℝ) = (R - 1 : ℕ) + 1 := by
        have hR_nat : R = R - 1 + 1 := by omega
        exact_mod_cast hR_nat
      rw [hR_eq]
      ring

theorem lemma79RestartPointAt_holdPath_eq
    (start : TaoSection7RenewalPoint)
    (full : List TaoSection7RenewalPoint)
    (k : ℕ) :
    lemma79RestartPointAt (lemma79HoldPathPointAt start full) k =
      lemma79HoldPathRestartPointAt start full k := by
  funext u
  exact (lemma79HoldPathRestartPointAt_eq start full k u).symm

theorem lemma79HoldPathCutoffTailMoment_recurrence
    {n C p k1 R : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    {old : TaoSection7Triangle}
    {rest : List (ℕ × TaoSection7Triangle)}
    (hR : 2 ≤ R)
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon C) family)
    (hlen : C ≤ full.length)
    (hexit : Lemma79FirstExitCertificate
      (lemma79HoldPathPointAt start full) old p k1)
    (htrace : Lemma79BoundedInclusiveTrace
      (lemma79HoldPathPointAt start full) family C
      ((p, old) :: rest)) :
    lemma79CutoffTailMoment
        (lemma79HoldPathPointAt start full)
        family n xi epsilon C R =
      Real.exp
          (-(lemma79CutoffWhiteCount
              (lemma79HoldPathPointAt start full)
              n xi epsilon C k1 : ℝ) + epsilon) *
        lemma79CutoffTailMoment
          (lemma79HoldPathRestartPointAt start full k1)
          family n xi epsilon C (R - 1) := by
  have hcanonical : lemma79CutoffTrace
      (lemma79HoldPathPointAt start full) family C =
      (p, old) :: rest :=
    Lemma79BoundedInclusiveTrace.steps_eq_of_pairwiseDisjoint
      hpair (lemma79CutoffTrace_spec
        (lemma79HoldPathPointAt start full) family C) htrace
  have htail :=
    lemma79HoldPathCutoffTrace_tail_eq_shift_firstExit_padded
      hpair hcover hlen hexit htrace
  have hrec :=
    lemma79CutoffTailMoment_recurrence_of_trace_eq_tail_eq
      (pointAt := lemma79HoldPathPointAt start full)
      (family := family) (n := n) (xi := xi) (epsilon := epsilon)
      hR hcanonical htail
  rw [lemma79RestartPointAt_holdPath_eq start full k1] at hrec
  exact hrec

theorem lemma79HoldPathCutoffTailMoment_recurrence_firstEntry
    {n C p K R : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    {old : TaoSection7Triangle}
    {rest : List (ℕ × TaoSection7Triangle)}
    (hR : 2 ≤ R)
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon C) family)
    (hlen : C ≤ full.length)
    (hexit : Lemma79FirstExitCertificate
      (lemma79HoldPathPointAt start full) old p (p + K))
    (htrace : Lemma79BoundedInclusiveTrace
      (lemma79HoldPathPointAt start full) family C
      ((p, old) :: rest)) :
    lemma79CutoffTailMoment
        (lemma79HoldPathPointAt start full)
        family n xi epsilon C R =
      Real.exp
          (-((p.pred + lemma79CutoffWhiteCount
              (lemma79HoldPathRestartPointAt start full p)
              n xi epsilon C K : ℕ) : ℝ) + epsilon) *
        lemma79CutoffTailMoment
          (lemma79HoldPathRestartPointAt start full (p + K))
          family n xi epsilon C (R - 1) := by
  have hfirst := htrace.trace_prefix.head_first_hit
  have hcount := lemma79HoldPathCutoffWhiteCount_firstEntry_add
    hcover hfirst K
  rw [← hcount]
  exact lemma79HoldPathCutoffTailMoment_recurrence
    hR hpair hcover hlen hexit htrace

theorem lemma79HoldPathCutoffTailMoment_one_firstEntry
    {n C p : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    {old : TaoSection7Triangle}
    {rest : List (ℕ × TaoSection7Triangle)}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon C) family)
    (htrace : Lemma79BoundedInclusiveTrace
      (lemma79HoldPathPointAt start full) family C
      ((p, old) :: rest)) :
    lemma79CutoffTailMoment
        (lemma79HoldPathPointAt start full)
        family n xi epsilon C 1 =
      Real.exp (-(p.pred : ℝ) + epsilon) := by
  have hcanonical : lemma79CutoffTrace
      (lemma79HoldPathPointAt start full) family C =
      (p, old) :: rest :=
    Lemma79BoundedInclusiveTrace.steps_eq_of_pairwiseDisjoint
      hpair (lemma79CutoffTrace_spec
        (lemma79HoldPathPointAt start full) family C) htrace
  have hfirst := htrace.trace_prefix.head_first_hit
  have hcount := lemma79HoldPathCutoffWhiteCount_firstEntry hcover hfirst
  simp [lemma79CutoffTailMoment, hcanonical, hcount, tR?]

theorem lemma79HoldPathCutoffTailMoment_one_le_exp
    {n C p : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    {old : TaoSection7Triangle}
    {rest : List (ℕ × TaoSection7Triangle)}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon C) family)
    (htrace : Lemma79BoundedInclusiveTrace
      (lemma79HoldPathPointAt start full) family C
      ((p, old) :: rest)) :
    lemma79CutoffTailMoment
        (lemma79HoldPathPointAt start full)
        family n xi epsilon C 1 ≤ Real.exp epsilon := by
  rw [lemma79HoldPathCutoffTailMoment_one_firstEntry hpair hcover htrace]
  apply Real.exp_le_exp.mpr
  have hpred : 0 ≤ (p.pred : ℝ) := by positivity
  linarith

theorem lemma79CutoffTailMoment_eq_zero_of_trace_eq_nil
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {n C R : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hR : 0 < R)
    (htrace : lemma79CutoffTrace pointAt family C = []) :
    lemma79CutoffTailMoment pointAt family n xi epsilon C R = 0 := by
  apply lemma79CutoffTailMoment_eq_zero_of_r_lt
  simp [htrace, r, hR]

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79R2Pointwise
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem lemma79CutoffWhiteCount_one_le_of_white_at
    {pointAt : ℕ -> TaoSection7Point}
    {n C K : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hK : 0 < K)
    (hwhite :
      taoSection7SourceWhiteWCutoff n xi epsilon C
        ((pointAt K).j : ℕ) (pointAt K).l) :
    1 ≤ lemma79CutoffWhiteCount pointAt n xi epsilon C K := by
  unfold lemma79CutoffWhiteCount
  have hmem : K ∈ Finset.Icc 1 K := by
    simp only [Finset.mem_Icc]
    omega
  have hsingle :
      (if taoSection7SourceWhiteWCutoff n xi epsilon C
          ((pointAt K).j : ℕ) (pointAt K).l then 1 else 0) ≤
        ∑ q ∈ Finset.Icc 1 K,
          if taoSection7SourceWhiteWCutoff n xi epsilon C
              ((pointAt q).j : ℕ) (pointAt q).l then 1 else 0 :=
    Finset.single_le_sum
      (f := fun q =>
        if taoSection7SourceWhiteWCutoff n xi epsilon C
            ((pointAt q).j : ℕ) (pointAt q).l then 1 else 0)
      (fun _ _ => Nat.zero_le _) hmem
  simpa [hwhite] using hsingle

theorem lemma79HoldPathCutoffTailMoment_one_le_exp_total
    {n C : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon C) family) :
    lemma79CutoffTailMoment
        (lemma79HoldPathPointAt start full)
        family n xi epsilon C 1 ≤ Real.exp epsilon := by
  have htrace :=
    lemma79CutoffTrace_spec
      (lemma79HoldPathPointAt start full) family C
  cases hsteps :
      lemma79CutoffTrace
        (lemma79HoldPathPointAt start full) family C with
  | nil =>
      rw [lemma79CutoffTailMoment_eq_zero_of_trace_eq_nil
        (R := 1) (by omega) hsteps]
      exact (Real.exp_pos epsilon).le
  | cons step rest =>
      rcases step with ⟨p, old⟩
      rw [hsteps] at htrace
      exact lemma79HoldPathCutoffTailMoment_one_le_exp
        hpair hcover htrace

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79R2Aggregation
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79_pmfENNExpectation_partition_of_key
    {Omega Key : Type*} (mu : PMF Omega)
    (Parent : Set Omega) (key : Omega -> Key) (F : Omega -> ENNReal) :
    lemma79PMFENNExpectation mu (Parent.indicator F) =
      ∑' k, lemma79PMFENNExpectation mu
        ((lemma79KeyAtom Parent key k).indicator F) := by
  classical
  unfold lemma79PMFENNExpectation
  calc
    (∑' omega, mu omega * Parent.indicator F omega) =
        ∑' omega, ∑' k,
          mu omega *
            (lemma79KeyAtom Parent key k).indicator F omega := by
      apply tsum_congr
      intro omega
      by_cases hParent : omega ∈ Parent
      · rw [tsum_eq_single (key omega)]
        · simp [lemma79KeyAtom, Set.indicator, hParent]
        · intro k hne
          have hkey_ne : key omega ≠ k := fun h => hne h.symm
          simp [lemma79KeyAtom, Set.indicator, hParent, hkey_ne]
      · simp [lemma79KeyAtom, Set.indicator, hParent]
    _ = ∑' k, ∑' omega,
        mu omega *
          (lemma79KeyAtom Parent key k).indicator F omega := by
      rw [tsum_comm]

theorem lemma79_pmfENNExpectation_le_mul_of_key
    {Omega Key : Type*} (mu : PMF Omega)
    (Parent : Set Omega) (key : Omega -> Key)
    (F : Omega -> ENNReal) (C : ENNReal)
    (hlocal : ∀ k,
      lemma79PMFENNExpectation mu
          ((lemma79KeyAtom Parent key k).indicator F) ≤
        mu.toOuterMeasure (lemma79KeyAtom Parent key k) * C) :
    lemma79PMFENNExpectation mu (Parent.indicator F) ≤
      mu.toOuterMeasure Parent * C := by
  rw [lemma79_pmfENNExpectation_partition_of_key]
  calc
    (∑' k, lemma79PMFENNExpectation mu
        ((lemma79KeyAtom Parent key k).indicator F)) ≤
        ∑' k, mu.toOuterMeasure (lemma79KeyAtom Parent key k) * C :=
      tsum_le_tsum hlocal
    _ = (∑' k, mu.toOuterMeasure (lemma79KeyAtom Parent key k)) * C := by
      rw [ENNReal.tsum_mul_right]
    _ = mu.toOuterMeasure Parent * C := by
      rw [← lemma79_pmfToOuterMeasure_partition_of_key]

theorem lemma79CutoffTailMoment_eq_zero_of_headKey_eq_none
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {n C R : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hR : 0 < R)
    (hkey :
      lemma79BoundedInclusiveTraceHeadKey pointAt family C = none) :
    lemma79CutoffTailMoment
        pointAt family n xi epsilon C R = 0 := by
  have hhead :
      lemma79InclusiveTraceHeadKey pointAt
          (lemma79CutoffTrace pointAt family C) = none := by
    simpa [lemma79BoundedInclusiveTraceHeadKey, lemma79CutoffTrace] using hkey
  have htrace : lemma79CutoffTrace pointAt family C = [] :=
    (lemma79InclusiveTraceHeadKey_eq_none_iff
      pointAt (lemma79CutoffTrace pointAt family C)).1 hhead
  exact lemma79CutoffTailMoment_eq_zero_of_trace_eq_nil hR htrace

noncomputable def lemma79HoldPathHeadKey
    (start : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle) (C : ℕ)
    (full : List TaoSection7RenewalPoint) :
    Option (ℕ × TaoSection7Point) :=
  lemma79BoundedInclusiveTraceHeadKey
    (lemma79HoldPathPointAt start full) family C

noncomputable def lemma79HoldPathCutoffTailMomentENN
    (start : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (C R : ℕ) (full : List TaoSection7RenewalPoint) : ENNReal :=
  ENNReal.ofReal
    (lemma79CutoffTailMoment
      (lemma79HoldPathPointAt start full)
      family n xi epsilon C R)

theorem lemma79HoldPathCutoffTailMomentENN_eq_zero_of_headKey_none
    {start : TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    {n C R : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {full : List TaoSection7RenewalPoint}
    (hR : 0 < R)
    (hkey : lemma79HoldPathHeadKey start family C full = none) :
    lemma79HoldPathCutoffTailMomentENN
        start family n xi epsilon C R full = 0 := by
  unfold lemma79HoldPathCutoffTailMomentENN
  rw [lemma79CutoffTailMoment_eq_zero_of_headKey_eq_none hR hkey]
  simp

theorem lemma79_holdList_cutoffTailMomentENN_noneKey_eq_zero
    (J : ℕ) (start : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (R : ℕ) (hR : 0 < R) :
    lemma79PMFENNExpectation
        (taoSection7HoldListPMF J)
        ((lemma79KeyAtom Set.univ
          (lemma79HoldPathHeadKey start family J) none).indicator
            (lemma79HoldPathCutoffTailMomentENN
              start family n xi epsilon J R)) = 0 := by
  unfold lemma79PMFENNExpectation
  rw [tsum_eq_zero_iff]
  intro full
  by_cases hmem :
      full ∈ lemma79KeyAtom Set.univ
        (lemma79HoldPathHeadKey start family J) none
  · have hkey :
        lemma79HoldPathHeadKey start family J full = none := hmem.2
    rw [Set.indicator_of_mem hmem,
      lemma79HoldPathCutoffTailMomentENN_eq_zero_of_headKey_none hR hkey,
      mul_zero]
  · simp [Set.indicator, hmem]

theorem lemma79_holdList_cutoffTailMomentENN_le_of_someKey_bounds
    (J : ℕ) (start : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (R : ℕ) (hR : 0 < R) (D : ENNReal)
    (hsome : ∀ k : ℕ × TaoSection7Point,
      lemma79PMFENNExpectation
          (taoSection7HoldListPMF J)
          ((lemma79KeyAtom Set.univ
            (lemma79HoldPathHeadKey start family J) (some k)).indicator
              (lemma79HoldPathCutoffTailMomentENN
                start family n xi epsilon J R)) ≤
        (taoSection7HoldListPMF J).toOuterMeasure
            (lemma79KeyAtom Set.univ
              (lemma79HoldPathHeadKey start family J) (some k)) * D) :
    lemma79PMFENNExpectation
        (taoSection7HoldListPMF J)
        (lemma79HoldPathCutoffTailMomentENN
          start family n xi epsilon J R) ≤ D := by
  have hlocal :
      ∀ k : Option (ℕ × TaoSection7Point),
        lemma79PMFENNExpectation
            (taoSection7HoldListPMF J)
            ((lemma79KeyAtom Set.univ
              (lemma79HoldPathHeadKey start family J) k).indicator
                (lemma79HoldPathCutoffTailMomentENN
                  start family n xi epsilon J R)) ≤
          (taoSection7HoldListPMF J).toOuterMeasure
              (lemma79KeyAtom Set.univ
                (lemma79HoldPathHeadKey start family J) k) * D := by
    intro k
    cases k with
    | none =>
        rw [lemma79_holdList_cutoffTailMomentENN_noneKey_eq_zero
          J start family n xi epsilon R hR]
        exact bot_le
    | some k => exact hsome k
  have hagg :=
    lemma79_pmfENNExpectation_le_mul_of_key
      (taoSection7HoldListPMF J) Set.univ
      (lemma79HoldPathHeadKey start family J)
      (lemma79HoldPathCutoffTailMomentENN
        start family n xi epsilon J R) D hlocal
  have huniv :
      (taoSection7HoldListPMF J).toOuterMeasure Set.univ = 1 :=
    ((taoSection7HoldListPMF J).toOuterMeasure_apply_eq_one_iff Set.univ).2
      (Set.subset_univ _)
  simpa [huniv] using hagg

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79R2Scalar
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

noncomputable def lemma79R2ContractionFactor : ℝ :=
  1 - (1 - Real.exp (-1)) / 2

theorem lemma79R2ContractionFactor_le_exp_neg
    {epsilon : ℝ}
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon) :
    lemma79R2ContractionFactor ≤ Real.exp (-epsilon) := by
  have hexpOne : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h ⊢
    exact h
  have hexpNegOne : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg]
    simpa [one_div] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hexpOne)
  have hfactor :
      lemma79R2ContractionFactor ≤ (3 / 4 : ℝ) := by
    unfold lemma79R2ContractionFactor
    linarith
  have hepsilon := hscalar.epsilon_le_one_hundredth
  have hthreeQuarter : (3 / 4 : ℝ) ≤ 1 - epsilon := by
    linarith
  exact hfactor.trans (hthreeQuarter.trans (Real.one_sub_le_exp_neg epsilon))

theorem lemma79_exp_add_two_epsilon_mul_r2Contraction_le
    {epsilon x : ℝ}
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon) :
    Real.exp (x + 2 * epsilon) * lemma79R2ContractionFactor ≤
      Real.exp (x + epsilon) := by
  calc
    Real.exp (x + 2 * epsilon) * lemma79R2ContractionFactor ≤
        Real.exp (x + 2 * epsilon) * Real.exp (-epsilon) :=
      mul_le_mul_of_nonneg_left
        (lemma79R2ContractionFactor_le_exp_neg hscalar)
        (Real.exp_pos _).le
    _ = Real.exp (x + epsilon) := by
      rw [← Real.exp_add]
      congr 1
      ring

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79R2EndpointContraction
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

noncomputable def lemma79R2EndpointWeight
    {Omega : Type*} (White : Set Omega) (omega : Omega) : ENNReal :=
  by
    classical
    exact if omega ∈ White then ENNReal.ofReal (Real.exp (-1)) else 1

theorem lemma79PMFENNExpectation_add
    {Omega : Type*} (mu : PMF Omega) (F G : Omega -> ENNReal) :
    lemma79PMFENNExpectation mu (fun omega => F omega + G omega) =
      lemma79PMFENNExpectation mu F + lemma79PMFENNExpectation mu G := by
  unfold lemma79PMFENNExpectation
  calc
    (∑' omega, mu omega * (F omega + G omega)) =
        ∑' omega, (mu omega * F omega + mu omega * G omega) := by
      apply tsum_congr
      intro omega
      rw [mul_add]
    _ = (∑' omega, mu omega * F omega) +
        ∑' omega, mu omega * G omega := tsum_add

theorem lemma79PMFENNExpectation_indicator_const
    {Omega : Type*} (mu : PMF Omega) (Event : Set Omega) (C : ENNReal) :
    lemma79PMFENNExpectation mu (Event.indicator fun _ => C) =
      mu.toOuterMeasure Event * C := by
  classical
  calc
    lemma79PMFENNExpectation mu (Event.indicator fun _ => C) =
        lemma79PMFENNExpectation mu
          (fun omega => (Event.indicator (fun _ => 1) omega) * C) := by
      apply congrArg (lemma79PMFENNExpectation mu)
      funext omega
      by_cases hmem : omega ∈ Event <;>
        simp [Set.indicator, hmem]
    _ = lemma79PMFENNExpectation mu
          (Event.indicator fun _ => 1) * C :=
      lemma79PMFENNExpectation_mul_const
        mu (Event.indicator fun _ => 1) C
    _ = _ := by
      rw [lemma79PMFENNExpectation_indicator_one_eq_toOuterMeasure]

theorem lemma79PMFENNExpectation_r2EndpointWeight_eq
    {Omega : Type*} (mu : PMF Omega) (White : Set Omega) :
    lemma79PMFENNExpectation mu (lemma79R2EndpointWeight White) =
      ENNReal.ofReal (Real.exp (-1)) +
        mu.toOuterMeasure Whiteᶜ *
          ENNReal.ofReal (1 - Real.exp (-1)) := by
  classical
  have hexp0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hexp1 : Real.exp (-1) ≤ 1 := by
    simp
  have hdiff0 : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr hexp1
  have hone :
      ENNReal.ofReal (Real.exp (-1)) +
          ENNReal.ofReal (1 - Real.exp (-1)) = 1 := by
    rw [← ENNReal.ofReal_add hexp0 hdiff0]
    convert ENNReal.ofReal_one using 1; ring
  have hpoint :
      lemma79R2EndpointWeight White =
        fun omega =>
          ENNReal.ofReal (Real.exp (-1)) +
            Whiteᶜ.indicator
              (fun _ => ENNReal.ofReal (1 - Real.exp (-1))) omega := by
    funext omega
    by_cases hwhite : omega ∈ White
    · simp [lemma79R2EndpointWeight, Set.indicator, hwhite]
    · have hcomp : omega ∈ Whiteᶜ := hwhite
      simp [lemma79R2EndpointWeight, Set.indicator, hwhite, hcomp, hone]
  rw [hpoint, lemma79PMFENNExpectation_add]
  rw [lemma79PMFENNExpectation_indicator_const]
  have huniv :
      mu.toOuterMeasure Set.univ = 1 :=
    (mu.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
  have hconst :
      lemma79PMFENNExpectation mu
          (fun _ => ENNReal.ofReal (Real.exp (-1))) =
        ENNReal.ofReal (Real.exp (-1)) := by
    calc
      _ = lemma79PMFENNExpectation mu
          (Set.univ.indicator
            fun _ => ENNReal.ofReal (Real.exp (-1))) := by
        apply congrArg (lemma79PMFENNExpectation mu)
        funext omega
        simp
      _ = mu.toOuterMeasure Set.univ *
          ENNReal.ofReal (Real.exp (-1)) :=
        lemma79PMFENNExpectation_indicator_const
          mu Set.univ (ENNReal.ofReal (Real.exp (-1)))
      _ = _ := by simp [huniv]
  rw [hconst]

theorem lemma79PMFENNExpectation_r2EndpointWeight_le_contraction
    {Omega : Type*} (mu : PMF Omega) (White : Set Omega)
    (hmass : (1 / 2 : ℝ) ≤ (mu.toOuterMeasure White).toReal) :
    lemma79PMFENNExpectation mu (lemma79R2EndpointWeight White) ≤
      ENNReal.ofReal lemma79R2ContractionFactor := by
  have huniv :
      mu.toOuterMeasure Set.univ = 1 :=
    (mu.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
  have hfinite (Event : Set Omega) : mu.toOuterMeasure Event ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      mu.toOuterMeasure Event ≤ mu.toOuterMeasure Set.univ :=
        mu.toOuterMeasure.mono (Set.subset_univ Event)
      _ = 1 := huniv
  have hcar : mu.toOuterMeasure.IsCaratheodory White := by
    change @MeasurableSet Omega mu.toOuterMeasure.caratheodory White
    rw [PMF.toOuterMeasure_caratheodory]
    trivial
  have hsplitENN :
      mu.toOuterMeasure Set.univ =
        mu.toOuterMeasure (Set.univ ∩ White) +
          mu.toOuterMeasure (Set.univ \ White) :=
    hcar Set.univ
  have hsplit :
      1 = (mu.toOuterMeasure White).toReal +
        (mu.toOuterMeasure Whiteᶜ).toReal := by
    have h := congrArg ENNReal.toReal hsplitENN
    simpa [huniv, ENNReal.toReal_add, hfinite, Set.sdiff_eq] using h
  have hcompReal :
      (mu.toOuterMeasure Whiteᶜ).toReal ≤ (1 / 2 : ℝ) := by
    linarith
  have hcomp :
      mu.toOuterMeasure Whiteᶜ ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    apply (ENNReal.toReal_le_toReal
      (hfinite Whiteᶜ) ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact hcompReal
  rw [lemma79PMFENNExpectation_r2EndpointWeight_eq]
  calc
    ENNReal.ofReal (Real.exp (-1)) +
        mu.toOuterMeasure Whiteᶜ *
          ENNReal.ofReal (1 - Real.exp (-1)) ≤
      ENNReal.ofReal (Real.exp (-1)) +
        ENNReal.ofReal (1 / 2 : ℝ) *
          ENNReal.ofReal (1 - Real.exp (-1)) := by
      gcongr
    _ = ENNReal.ofReal lemma79R2ContractionFactor := by
      have hexp0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
      have hexp1 : Real.exp (-1) ≤ 1 := by
        simp
      have hdiff0 : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr hexp1
      rw [← ENNReal.ofReal_mul (p := (1 / 2 : ℝ))
        (q := 1 - Real.exp (-1)) (by norm_num)]
      rw [← ENNReal.ofReal_add hexp0
        (mul_nonneg (by norm_num) hdiff0)]
      congr 1
      unfold lemma79R2ContractionFactor
      ring

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79R2MasterTransport
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79_holdList_pmfENNExpectation_comp_take_eq_of_le
    {J B : ℕ} (hJB : J ≤ B) (F : List TaoSection7RenewalPoint -> ENNReal) :
    lemma79PMFENNExpectation (taoSection7HoldListPMF B)
        (F ∘ fun full => full.take J) =
      lemma79PMFENNExpectation (taoSection7HoldListPMF J) F := by
  calc
    lemma79PMFENNExpectation (taoSection7HoldListPMF B)
        (F ∘ fun full => full.take J) =
        lemma79PMFENNExpectation
          ((taoSection7HoldListPMF B).map fun full => full.take J) F :=
      (lemma79PMFENNExpectation_map
        (taoSection7HoldListPMF B) (fun full => full.take J) F).symm
    _ = _ := by rw [taoSection7HoldListPMF_map_take_eq_of_le hJB]

theorem lemma79_holdList_preimage_mass_eq_of_le
    {J B : ℕ} (hJB : J ≤ B)
    (Event : Set (List TaoSection7RenewalPoint)) :
    (taoSection7HoldListPMF B).toOuterMeasure
        ((fun full => full.take J) ⁻¹' Event) =
      (taoSection7HoldListPMF J).toOuterMeasure Event := by
  calc
    (taoSection7HoldListPMF B).toOuterMeasure
        ((fun full => full.take J) ⁻¹' Event) =
        ((taoSection7HoldListPMF B).map
          fun full => full.take J).toOuterMeasure Event :=
      (PMF.toOuterMeasure_map_apply
        (fun full : List TaoSection7RenewalPoint => full.take J)
        (taoSection7HoldListPMF B) Event).symm
    _ = _ := by rw [taoSection7HoldListPMF_map_take_eq_of_le hJB]

theorem lemma79HoldPathHeadKey_take
    (start : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle) (C : ℕ)
    (full : List TaoSection7RenewalPoint) :
    lemma79HoldPathHeadKey start family C full =
      lemma79HoldPathHeadKey start family C (full.take C) := by
  exact lemma79HoldPathInclusiveTraceHeadKey_take

theorem lemma79HoldPathCutoffTailMomentENN_take
    {n C R : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family) :
    lemma79HoldPathCutoffTailMomentENN
        start family n xi epsilon C R full =
      lemma79HoldPathCutoffTailMomentENN
        start family n xi epsilon C R (full.take C) := by
  unfold lemma79HoldPathCutoffTailMomentENN
  rw [lemma79HoldPathCutoffTailMoment_take hpair]

theorem lemma79_holdList_keyAtom_mass_eq_of_le
    {J B : ℕ} (hJB : J ≤ B)
    (start : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (key : Option (ℕ × TaoSection7Point)) :
    (taoSection7HoldListPMF B).toOuterMeasure
        (lemma79KeyAtom Set.univ
          (lemma79HoldPathHeadKey start family J) key) =
      (taoSection7HoldListPMF J).toOuterMeasure
        (lemma79KeyAtom Set.univ
          (lemma79HoldPathHeadKey start family J) key) := by
  let Event :=
    lemma79KeyAtom Set.univ
      (lemma79HoldPathHeadKey start family J) key
  have hatom :
      lemma79KeyAtom Set.univ
          (lemma79HoldPathHeadKey start family J) key =
        (fun full : List TaoSection7RenewalPoint => full.take J) ⁻¹' Event := by
    ext full
    simp only [Event, lemma79KeyAtom, Set.mem_ofPred_eq, Set.mem_univ,
      true_and, Set.mem_preimage]
    rw [lemma79HoldPathHeadKey_take]
  calc
    (taoSection7HoldListPMF B).toOuterMeasure
        (lemma79KeyAtom Set.univ
          (lemma79HoldPathHeadKey start family J) key) =
        (taoSection7HoldListPMF B).toOuterMeasure
          ((fun full : List TaoSection7RenewalPoint => full.take J) ⁻¹' Event) :=
      congrArg (taoSection7HoldListPMF B).toOuterMeasure hatom
    _ = (taoSection7HoldListPMF J).toOuterMeasure Event :=
      lemma79_holdList_preimage_mass_eq_of_le hJB Event
    _ = _ := rfl

theorem lemma79_holdList_keyAtom_cutoffTailMomentENN_expectation_eq_of_le
    {J B n R : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hJB : J ≤ B)
    (start : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (key : Option (ℕ × TaoSection7Point)) :
    lemma79PMFENNExpectation
        (taoSection7HoldListPMF B)
        ((lemma79KeyAtom Set.univ
          (lemma79HoldPathHeadKey start family J) key).indicator
            (lemma79HoldPathCutoffTailMomentENN
              start family n xi epsilon J R)) =
      lemma79PMFENNExpectation
        (taoSection7HoldListPMF J)
        ((lemma79KeyAtom Set.univ
          (lemma79HoldPathHeadKey start family J) key).indicator
            (lemma79HoldPathCutoffTailMomentENN
              start family n xi epsilon J R)) := by
  let Event :=
    lemma79KeyAtom Set.univ
      (lemma79HoldPathHeadKey start family J) key
  let F :=
    Event.indicator
      (lemma79HoldPathCutoffTailMomentENN
        start family n xi epsilon J R)
  calc
    lemma79PMFENNExpectation
        (taoSection7HoldListPMF B)
        (Event.indicator
          (lemma79HoldPathCutoffTailMomentENN
            start family n xi epsilon J R)) =
        lemma79PMFENNExpectation
          (taoSection7HoldListPMF B)
          (F ∘ fun full => full.take J) := by
      apply congrArg (lemma79PMFENNExpectation (taoSection7HoldListPMF B))
      funext full
      have hmem : full ∈ Event ↔ full.take J ∈ Event := by
        simp only [Event, lemma79KeyAtom, Set.mem_ofPred_eq, Set.mem_univ,
          true_and]
        rw [lemma79HoldPathHeadKey_take]
      have hstat :
          lemma79HoldPathCutoffTailMomentENN
              start family n xi epsilon J R full =
            lemma79HoldPathCutoffTailMomentENN
              start family n xi epsilon J R (full.take J) :=
        lemma79HoldPathCutoffTailMomentENN_take
          (n := n) (C := J) (R := R) (xi := xi)
          (epsilon := epsilon) (start := start) (full := full)
          (family := family) hpair
      change
        Event.indicator
            (lemma79HoldPathCutoffTailMomentENN
              start family n xi epsilon J R) full =
          Event.indicator
            (lemma79HoldPathCutoffTailMomentENN
              start family n xi epsilon J R) (full.take J)
      by_cases hfull : full ∈ Event
      · rw [Set.indicator_of_mem hfull,
          Set.indicator_of_mem (hmem.mp hfull)]
        exact hstat
      · have hshort : full.take J ∉ Event := fun h => hfull (hmem.mpr h)
        simp [Set.indicator, hfull, hshort]
    _ = lemma79PMFENNExpectation (taoSection7HoldListPMF J) F :=
      lemma79_holdList_pmfENNExpectation_comp_take_eq_of_le hJB F
    _ = _ := rfl

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79ClockDeath
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem Lemma79FirstExitCertificate.exit_le_of_stoppingTransition
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {old Gamma : TaoSection7Triangle}
    {p k1 t : ℕ}
    (hexit : Lemma79FirstExitCertificate pointAt old p k1)
    (hstep :
      TaoSection7Case3StoppingTransition
        pointAt family p old t Gamma) :
    k1 ≤ t := by
  by_contra hnot
  have htk1 : t < k1 := Nat.lt_of_not_ge hnot
  exact hexit.no_afterTriangleHit_before
    hstep.first_after_exit.1 htk1 hstep.first_after_exit.2.1

theorem Lemma79BoundedInclusiveTrace.r_lt_two_of_cutoff_le_firstExit
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {old : TaoSection7Triangle}
    {C p k1 : ℕ}
    {rest : List (ℕ × TaoSection7Triangle)}
    (htrace :
      Lemma79BoundedInclusiveTrace
        pointAt family C ((p, old) :: rest))
    (hexit : Lemma79FirstExitCertificate pointAt old p k1)
    (hcut : C ≤ k1) :
    r ((p, old) :: rest) < 2 := by
  cases rest with
  | nil =>
      simp [r]
  | cons step rest =>
      rcases step with ⟨t, Gamma⟩
      have hstep :
          TaoSection7Case3StoppingTransition
            pointAt family p old t Gamma :=
        TaoSection7Case3StoppingTail.head_step
          htrace.toBoundedStoppingTail.trace_tail
      have hexit_le : k1 ≤ t :=
        hexit.exit_le_of_stoppingTransition hstep
      have htC : t < C :=
        htrace.all_stop_lt (t, Gamma) (by simp)
      omega

theorem lemma79CutoffTailMoment_eq_zero_of_cutoff_le_firstExit
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {n C p k1 R : ℕ}
    {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {old : TaoSection7Triangle}
    {rest : List (ℕ × TaoSection7Triangle)}
    (hR : 2 ≤ R)
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (htrace :
      Lemma79BoundedInclusiveTrace
        pointAt family C ((p, old) :: rest))
    (hexit : Lemma79FirstExitCertificate pointAt old p k1)
    (hcut : C ≤ k1) :
    lemma79CutoffTailMoment pointAt family n xi epsilon C R = 0 := by
  have hcanonical :=
    lemma79CutoffTrace_spec pointAt family C
  have hsteps :
      (p, old) :: rest = lemma79CutoffTrace pointAt family C :=
    htrace.steps_eq_of_pairwiseDisjoint hpair hcanonical
  apply lemma79CutoffTailMoment_eq_zero_of_r_lt
  rw [← hsteps]
  exact (htrace.r_lt_two_of_cutoff_le_firstExit hexit hcut).trans_le hR

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79R2MasterAtom
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

def lemma79RenewalPointOfPoint
    (p : TaoSection7Point) : TaoSection7RenewalPoint :=
  { j := p.j, l := p.l }

@[simp] theorem lemma79RenewalPointOfPoint_toPoint
    (p : TaoSection7Point) :
    (lemma79RenewalPointOfPoint p).toPoint = p := by
  rfl

theorem lemma79_exists_decodedHoldSource_of_holdListPMF_ne_zero
    {B : ℕ} {full : List TaoSection7RenewalPoint}
    (hfull : taoSection7HoldListPMF B full ≠ 0) :
    ∃ src : List (ℕ × List ℕ),
      taoSection7HoldSourcePrefixListPMF B src ≠ 0 ∧
        lemma79DecodeHoldSourcePrefixes src = full := by
  have hmem : full ∈ (taoSection7HoldListPMF B).support := hfull
  rw [← taoSection7HoldSourcePrefixListPMF_map_holdPoint_eq B] at hmem
  rcases (PMF.mem_support_map_iff _ _ _).mp hmem with
    ⟨src, hsrc, hdecode⟩
  exact ⟨src, hsrc, by
    simpa [lemma79DecodeHoldSourcePrefixes] using hdecode⟩

theorem lemma79_decodedHoldSource_length_of_ne_zero
    {B : ℕ} {src : List (ℕ × List ℕ)}
    (hsrc : taoSection7HoldSourcePrefixListPMF B src ≠ 0) :
    src.length = B := by
  by_contra hne
  exact hsrc
    (taoSection7HoldSourcePrefixListPMF_apply_eq_zero_of_length_ne
      B src hne)

theorem lemma79HoldPathHeadKey_entry_eq
    {origin : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    {C p : ℕ} {entryPoint : TaoSection7Point}
    (hkey :
      lemma79BoundedInclusiveTraceHeadKey
          (lemma79HoldPathPointAt origin full) family C =
        some (p, entryPoint)) :
    (taoSection7RenewalPathPoint origin full p).toPoint = entryPoint := by
  exact (lemma79BoundedInclusiveTraceHeadKey_some_spec hkey).2.1.symm

theorem lemma79VerticalFirstPassageCut_take_gap_add_one_eq_of_decoded
    (entry : TaoSection7RenewalPoint) (gap : ℕ)
    (src : List (ℕ × List ℕ))
    (hroom : gap + 1 ≤ src.length) :
    lemma79VerticalFirstPassageCut entry gap
        ((lemma79DecodeHoldSourcePrefixes src).take (gap + 1)) =
      lemma79VerticalFirstPassageCut entry gap
        (lemma79DecodeHoldSourcePrefixes src) := by
  let full := lemma79DecodeHoldSourcePrefixes src
  let K := lemma79VerticalFirstPassageCut entry gap full
  have hcert :=
    lemma79VerticalFirstPassagePrefix_take_cut_decode_and_le
      entry gap src hroom
  have hfirst :
      TaoSection7Lemma710.VerticalFirstPassagePrefix
        entry gap K (full.take K) := by
    simpa [full, K] using hcert.1
  change lemma79VerticalFirstPassageCut entry gap
      (full.take (gap + 1)) = K
  apply lemma79VerticalFirstPassageCut_eq_of_take_eq hfirst
  rw [List.take_take]
  rw [Nat.min_eq_left hcert.2]

theorem lemma79CanonicalFirstExitData_of_decodedHoldSource
    (origin : TaoSection7RenewalPoint)
    (old : TaoSection7Triangle)
    (p : ℕ) (src : List (ℕ × List ℕ))
    (hentry : old.Mem
      (lemma79HoldPathPointAt origin
        (lemma79DecodeHoldSourcePrefixes src) p))
    (hroom :
      p + lemma79EntryVerticalGap old
          (lemma79HoldPathPointAt origin
            (lemma79DecodeHoldSourcePrefixes src) p) + 1 ≤ src.length) :
    let full := lemma79DecodeHoldSourcePrefixes src
    let entry := taoSection7RenewalPathPoint origin full p
    let gap := lemma79EntryVerticalGap old entry.toPoint
    let block := (full.drop p).take (gap + 1)
    let K := lemma79VerticalFirstPassageCut entry gap block
    Lemma79FirstExitCertificate
        (lemma79HoldPathPointAt origin full) old p (p + K) ∧
      lemma77RenewalPointOfRelativeEndpoint entry
          (lemma77CanonicalStoppedEndpoint entry gap block) =
        taoSection7RenewalPathPoint origin full (p + K) ∧
      K ≤ gap + 1 := by
  dsimp only
  let full := lemma79DecodeHoldSourcePrefixes src
  let entry := taoSection7RenewalPathPoint origin full p
  let gap := lemma79EntryVerticalGap old entry.toPoint
  let suffix := full.drop p
  let block := suffix.take (gap + 1)
  let Kfull := lemma79VerticalFirstPassageCut entry gap suffix
  let K := lemma79VerticalFirstPassageCut entry gap block
  have hp : p ≤ src.length := by omega
  have hdecodeDrop :
      lemma79DecodeHoldSourcePrefixes (src.drop p) = suffix := by
    simp [lemma79DecodeHoldSourcePrefixes, suffix, full, List.map_drop]
  have hgapRoom : gap + 1 ≤ (src.drop p).length := by
    simp only [List.length_drop]
    have hroom' : p + gap + 1 ≤ src.length := by
      simpa [gap, entry, full, lemma79HoldPathPointAt] using hroom
    omega
  have hcertBound :=
    lemma79VerticalFirstPassagePrefix_take_cut_decode_and_le
      entry gap (src.drop p) hgapRoom
  have hfirst :
      TaoSection7Lemma710.VerticalFirstPassagePrefix
        entry gap Kfull (suffix.take Kfull) := by
    simpa [hdecodeDrop, Kfull] using hcertBound.1
  have hKfullLe : Kfull ≤ gap + 1 := by
    simpa [hdecodeDrop, Kfull] using hcertBound.2
  have hcut : K = Kfull := by
    dsimp [K, block]
    calc
      lemma79VerticalFirstPassageCut entry gap
          (suffix.take (gap + 1)) =
          lemma79VerticalFirstPassageCut entry gap
            (lemma79DecodeHoldSourcePrefixes (src.drop p)) := by
              simpa [hdecodeDrop] using
                lemma79VerticalFirstPassageCut_take_gap_add_one_eq_of_decoded
                  entry gap (src.drop p) hgapRoom
      _ = Kfull := by rw [hdecodeDrop]
  have hexit :
      Lemma79FirstExitCertificate
        (lemma79HoldPathPointAt origin full) old p (p + K) := by
    have hdecoded :=
      lemma79FirstExitCertificate_of_decodedHoldSource
        origin old p src hentry hroom
    simpa [full, entry, gap, Kfull, lemma79HoldFirstExitCut, hcut] using! hdecoded
  have hblockTake : block.take K = suffix.take K := by
    dsimp [block]
    rw [List.take_take]
    simp [Nat.min_eq_left (hcut.trans_le hKfullLe)]
  have hfirstK :
      TaoSection7Lemma710.VerticalFirstPassagePrefix
        entry gap K (suffix.take K) := by
    simpa [hcut] using hfirst
  have hendpoint :
      lemma77RenewalPointOfRelativeEndpoint entry
          (lemma77CanonicalStoppedEndpoint entry gap block) =
        taoSection7RenewalPathPoint origin full (p + K) := by
    unfold lemma77CanonicalStoppedEndpoint
    rw [show lemma79VerticalFirstPassageCut entry gap block = K by rfl]
    rw [hblockTake]
    calc
      lemma77RenewalPointOfRelativeEndpoint entry
          (lemma77EndpointOfPrefix entry (suffix.take K)) =
          taoSection7RenewalPathPoint entry
            (suffix.take K) (suffix.take K).length :=
        lemma77RenewalPointOfRelativeEndpoint_endpointOfPrefix
          entry (suffix.take K)
      _ = taoSection7RenewalPathPoint entry (suffix.take K) K := by
        rw [hfirstK.length_eq]
      _ = taoSection7RenewalPathPoint entry suffix K :=
        TaoSection7Lemma710.renewalPathPoint_take_eq_of_le
          entry suffix K K le_rfl
      _ = taoSection7RenewalPathPoint origin full (p + K) := by
        dsimp [entry, suffix]
        exact taoSection7RenewalPathPoint_drop_add origin full p K
  exact ⟨hexit, hendpoint, hcut.trans_le hKfullLe⟩

theorem lemma79CanonicalFirstExitData_of_holdListPMF_ne_zero
    {origin entry : TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    {C B p : ℕ} {full : List TaoSection7RenewalPoint}
    (old : TaoSection7Triangle)
    (hfull : taoSection7HoldListPMF B full ≠ 0)
    (hkey :
      lemma79BoundedInclusiveTraceHeadKey
          (lemma79HoldPathPointAt origin full) family C =
        some (p, entry.toPoint))
    (hentry : old.Mem entry.toPoint)
    (hroom :
      p + lemma79EntryVerticalGap old entry.toPoint + 1 ≤ B) :
    let gap := lemma79EntryVerticalGap old entry.toPoint
    let block := (full.drop p).take (gap + 1)
    let K := lemma79VerticalFirstPassageCut entry gap block
    K = lemma79HoldFirstExitCut origin full p gap ∧
      Lemma79FirstExitCertificate
        (lemma79HoldPathPointAt origin full) old p (p + K) ∧
      lemma77RenewalPointOfRelativeEndpoint entry
          (lemma77CanonicalStoppedEndpoint entry gap block) =
        taoSection7RenewalPathPoint origin full (p + K) ∧
      K ≤ gap + 1 := by
  dsimp only
  rcases lemma79_exists_decodedHoldSource_of_holdListPMF_ne_zero hfull with
    ⟨src, hsrc, hdecode⟩
  have hsrcLen := lemma79_decodedHoldSource_length_of_ne_zero hsrc
  have hentryEq :
      taoSection7RenewalPathPoint origin full p = entry :=
    TaoSection7RenewalPoint.toPoint_injective
      (lemma79HoldPathHeadKey_entry_eq hkey)
  have hentrySrc : old.Mem
      (lemma79HoldPathPointAt origin
        (lemma79DecodeHoldSourcePrefixes src) p) := by
    rw [hdecode]
    simpa [lemma79HoldPathPointAt, hentryEq] using hentry
  have hroomSrc :
      p + lemma79EntryVerticalGap old
          (lemma79HoldPathPointAt origin
            (lemma79DecodeHoldSourcePrefixes src) p) + 1 ≤ src.length := by
    rw [hdecode, hsrcLen]
    simpa [lemma79HoldPathPointAt, hentryEq] using hroom
  let gap := lemma79EntryVerticalGap old entry.toPoint
  let block := (full.drop p).take (gap + 1)
  let K := lemma79VerticalFirstPassageCut entry gap block
  have hdropRoom : gap + 1 ≤ (src.drop p).length := by
    simp only [List.length_drop]
    omega
  have hdecodeDrop :
      lemma79DecodeHoldSourcePrefixes (src.drop p) = full.drop p := by
    simpa [lemma79DecodeHoldSourcePrefixes, List.map_drop] using
      congrArg (List.drop p) hdecode
  have hcutLocal :=
    lemma79VerticalFirstPassageCut_take_gap_add_one_eq_of_decoded
      entry gap (src.drop p) hdropRoom
  have hK :
      K = lemma79HoldFirstExitCut origin full p gap := by
    simpa [K, block, lemma79HoldFirstExitCut, hentryEq, hdecodeDrop]
      using hcutLocal
  have hdata :=
    lemma79CanonicalFirstExitData_of_decodedHoldSource
      origin old p src hentrySrc hroomSrc
  have hdata' :
      Lemma79FirstExitCertificate
          (lemma79HoldPathPointAt origin full) old p (p + K) ∧
        lemma77RenewalPointOfRelativeEndpoint entry
            (lemma77CanonicalStoppedEndpoint entry gap block) =
          taoSection7RenewalPathPoint origin full (p + K) ∧
        K ≤ gap + 1 := by
    simpa [hdecode, hentryEq, gap, block, K] using hdata
  exact ⟨hK, hdata'⟩

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79R2PositiveKey
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79_exists_supported_firstEntry_of_keyAtom_ne_zero
    (J : ℕ) (start : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (p : ℕ) (entryPoint : TaoSection7Point)
    (hmass :
      (taoSection7HoldListPMF J).toOuterMeasure
          (lemma79KeyAtom Set.univ
            (lemma79HoldPathHeadKey start family J)
            (some (p, entryPoint))) ≠ 0) :
    ∃ full : List TaoSection7RenewalPoint,
      taoSection7HoldListPMF J full ≠ 0 ∧
        lemma79HoldPathHeadKey start family J full =
          some (p, entryPoint) ∧
        p < J ∧
        entryPoint = lemma79HoldPathPointAt start full p ∧
        Lemma79FirstTriangleHitFromZero
          (lemma79HoldPathPointAt start full) family p := by
  let mu := taoSection7HoldListPMF J
  let atom :=
    lemma79KeyAtom Set.univ
      (lemma79HoldPathHeadKey start family J)
      (some (p, entryPoint))
  have hnotDisjoint : ¬ Disjoint mu.support atom := by
    intro hdisjoint
    exact hmass
      ((PMF.toOuterMeasure_apply_eq_zero_iff mu atom).2 hdisjoint)
  rcases Set.not_disjoint_iff.mp hnotDisjoint with
    ⟨full, hfull, hatom⟩
  have hkey :
      lemma79HoldPathHeadKey start family J full =
        some (p, entryPoint) := by
    exact hatom.2
  have hspec := lemma79BoundedInclusiveTraceHeadKey_some_spec hkey
  exact ⟨full, hfull, hkey, hspec.1, hspec.2.1, hspec.2.2⟩

theorem lemma79_exists_supported_firstEntry_unique_canonicalTriangle
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (J : ℕ) (start : TaoSection7RenewalPoint)
    (p : ℕ) (entryPoint : TaoSection7Point)
    (hmass :
      (taoSection7HoldListPMF J).toOuterMeasure
          (lemma79KeyAtom Set.univ
            (lemma79HoldPathHeadKey start
              (taoSection7CanonicalTriangleFamily hxi hscalar) J)
            (some (p, entryPoint))) ≠ 0) :
    ∃ full : List TaoSection7RenewalPoint,
      taoSection7HoldListPMF J full ≠ 0 ∧
        lemma79HoldPathHeadKey start
            (taoSection7CanonicalTriangleFamily hxi hscalar) J full =
          some (p, entryPoint) ∧
        p < J ∧
        entryPoint = lemma79HoldPathPointAt start full p ∧
        ∃ Delta : TaoSection7Triangle,
          Delta ∈ taoSection7CanonicalTriangleFamily hxi hscalar ∧
          Delta.Mem entryPoint ∧
          ∀ Gamma : TaoSection7Triangle,
            Gamma ∈ taoSection7CanonicalTriangleFamily hxi hscalar ->
            Gamma.Mem entryPoint -> Gamma = Delta := by
  rcases lemma79_exists_supported_firstEntry_of_keyAtom_ne_zero
      J start (taoSection7CanonicalTriangleFamily hxi hscalar)
      p entryPoint hmass with
    ⟨full, hfull, hkey, hpJ, hentry, hfirst⟩
  rcases hfirst.1 with ⟨Delta, hDelta, hDeltaMem⟩
  refine ⟨full, hfull, hkey, hpJ, hentry, Delta, hDelta, ?_, ?_⟩
  · simpa [hentry] using hDeltaMem
  · intro Gamma hGamma hGammaMem
    exact
      (taoSection7CanonicalTriangleFamily_eq_of_common_mem
        hxi hscalar hGamma hDelta hGammaMem
          (by simpa [hentry] using hDeltaMem))

theorem lemma79_exists_canonicalTrace_cons_of_headKey
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    {C p : ℕ} {entryPoint : TaoSection7Point}
    {Delta : TaoSection7Triangle}
    (hkey :
      lemma79HoldPathHeadKey start
          (taoSection7CanonicalTriangleFamily hxi hscalar) C full =
        some (p, entryPoint))
    (hDelta : Delta ∈ taoSection7CanonicalTriangleFamily hxi hscalar)
    (hDeltaMem : Delta.Mem entryPoint) :
    ∃ rest : List (ℕ × TaoSection7Triangle),
      Lemma79BoundedInclusiveTrace
        (lemma79HoldPathPointAt start full)
        (taoSection7CanonicalTriangleFamily hxi hscalar) C
        ((p, Delta) :: rest) := by
  let pointAt := lemma79HoldPathPointAt start full
  let family := taoSection7CanonicalTriangleFamily hxi hscalar
  let steps := lemma79CutoffTrace pointAt family C
  have htrace := lemma79CutoffTrace_spec pointAt family C
  change Lemma79BoundedInclusiveTrace pointAt family C steps at htrace
  have hhead : lemma79InclusiveTraceHeadKey pointAt steps =
      some (p, entryPoint) := by
    simpa [pointAt, family, steps, lemma79CutoffTrace,
      lemma79HoldPathHeadKey, lemma79BoundedInclusiveTraceHeadKey] using hkey
  cases hsteps : steps with
  | nil =>
      rw [hsteps] at hhead
      simp at hhead
  | cons step rest =>
      rcases step with ⟨q, Gamma⟩
      rw [hsteps] at hhead htrace
      simp only [lemma79InclusiveTraceHeadKey_cons,
        Option.some.injEq, Prod.mk.injEq] at hhead
      rcases hhead with ⟨rfl, hentry⟩
      cases hprefix : htrace.trace_prefix with
      | cons hfirst hGamma hGammaMem htail =>
          have hGammaEq : Gamma = Delta :=
            taoSection7CanonicalTriangleFamily_eq_of_common_mem
              hxi hscalar hGamma hDelta hGammaMem
                (by simpa [hentry] using hDeltaMem)
          subst Gamma
          exact ⟨rest, htrace⟩

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79R2PositiveKeyBound
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79PMFENNExpectation_indicator_eq_zero_of_mass_eq_zero
    {Omega : Type*} (mu : PMF Omega) (Event : Set Omega)
    (F : Omega -> ENNReal)
    (hmass : mu.toOuterMeasure Event = 0) :
    lemma79PMFENNExpectation mu (Event.indicator F) = 0 := by
  have hdisjoint : Disjoint mu.support Event :=
    (PMF.toOuterMeasure_apply_eq_zero_iff mu Event).1 hmass
  unfold lemma79PMFENNExpectation
  rw [tsum_eq_zero_iff]
  intro omega
  by_cases hEvent : omega ∈ Event
  · have hmu : mu omega = 0 := by
      by_contra hne
      exact (Set.disjoint_left.1 hdisjoint) hne hEvent
    simp [hmu]
  · simp [Set.indicator, hEvent]

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end
