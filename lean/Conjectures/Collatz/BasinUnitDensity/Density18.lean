import Conjectures.Collatz.BasinUnitDensity.Density17

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Renewal.Lemma79PostExitFreshTail
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79RawHoldFirstPassageFixedTailSplitPMF_eq_holdList_map
    (N J : ℕ) (entry : TaoSection7RenewalPoint) (gap : ℕ) :
    lemma79RawHoldFirstPassageFixedTailSplitPMF N J entry gap =
      (taoSection7HoldListPMF N).map
        (lemma79VerticalFirstPassageFixedTailSplit J entry gap) := by
  unfold lemma79RawHoldFirstPassageFixedTailSplitPMF
  change
    (taoSection7HoldSourcePrefixListPMF N).map
        (lemma79VerticalFirstPassageFixedTailSplit J entry gap ∘
          lemma79DecodeHoldSourcePrefixes) = _
  rw [← PMF.map_comp]
  change
    ((taoSection7HoldSourcePrefixListPMF N).map
        (fun xs => xs.map fun x =>
          taoSection7HoldPointOfPrefix x.1 x.2)).map
      (lemma79VerticalFirstPassageFixedTailSplit J entry gap) = _
  rw [taoSection7HoldSourcePrefixListPMF_map_holdPoint_eq]

theorem lemma79VerticalFirstPassageFixedTailSplit_snd_eq_global_drop
    (p J N : ℕ) (entry : TaoSection7RenewalPoint) (gap : ℕ)
    (full : List TaoSection7RenewalPoint)
    (hroom :
      lemma79VerticalFirstPassageCut entry gap
          ((full.drop p).take N) + J ≤ N) :
    let K := lemma79VerticalFirstPassageCut entry gap
      ((full.drop p).take N)
    (lemma79VerticalFirstPassageFixedTailSplit J entry gap
        ((full.drop p).take N)).2 =
      (full.drop (p + K)).take J := by
  dsimp only
  unfold lemma79VerticalFirstPassageFixedTailSplit
  dsimp only
  rw [List.drop_take, List.take_take]
  rw [Nat.min_eq_left (by omega)]
  simp [List.drop_drop]

theorem lemma79_holdList_firstEntryKey_firstPassageFixedTailExpectation_of_add_le
    {origin entry : TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    {C B p gap J : ℕ}
    (hpC : p < C)
    (hroom : p + (gap + 1 + J) ≤ B)
    (G : List TaoSection7RenewalPoint ×
      List TaoSection7RenewalPoint -> ENNReal) :
    lemma79PMFENNExpectation
        (taoSection7HoldListPMF B)
        ((lemma79KeyAtom Set.univ
          (lemma79HoldPathHeadKey origin family C)
          (some (p, entry.toPoint))).indicator
            (fun full =>
              G (lemma79VerticalFirstPassageFixedTailSplit J entry gap
                ((full.drop p).take (gap + 1 + J))))) =
      (taoSection7HoldListPMF B).toOuterMeasure
          (lemma79KeyAtom Set.univ
            (lemma79HoldPathHeadKey origin family C)
            (some (p, entry.toPoint))) *
        lemma79PMFENNExpectation
          (lemma79RawHoldFirstPassageFixedTailSplitPMF
            (gap + 1 + J) J entry gap) G := by
  let N := gap + 1 + J
  let future : List TaoSection7RenewalPoint -> ENNReal :=
    fun block =>
      G (lemma79VerticalFirstPassageFixedTailSplit J entry gap block)
  have hfactor :=
    lemma79_holdList_firstEntryKey_freshBlockExpectation_of_add_le
      (start := origin) (family := family) (C := C)
      (p := p) (N := N) (B := B) (entry := entry.toPoint)
      hpC (by simpa [N] using hroom) future
  have hkeyMass :=
    lemma79_holdList_firstEntryKey_mass_eq_prefixMass_of_add_le
      (start := origin) (family := family) (C := C)
      (p := p) (N := N) (B := B) (entry := entry.toPoint)
      hpC (by simpa [N] using hroom)
  have hfuture :
      lemma79PMFENNExpectation (taoSection7HoldListPMF N) future =
        lemma79PMFENNExpectation
          (lemma79RawHoldFirstPassageFixedTailSplitPMF N J entry gap) G := by
    calc
      lemma79PMFENNExpectation (taoSection7HoldListPMF N) future =
          lemma79PMFENNExpectation
            ((taoSection7HoldListPMF N).map
              (lemma79VerticalFirstPassageFixedTailSplit J entry gap)) G :=
        (lemma79PMFENNExpectation_map
          (taoSection7HoldListPMF N)
          (lemma79VerticalFirstPassageFixedTailSplit J entry gap) G).symm
      _ = _ := by
        rw [← lemma79RawHoldFirstPassageFixedTailSplitPMF_eq_holdList_map]
  rw [← hkeyMass, hfuture] at hfactor
  simpa [N, future, lemma79KeyAtom, lemma79HoldPathHeadKey] using hfactor

theorem lemma79_holdList_firstEntryKey_firstPassageFixedTailWeightedExpectation_le
    {origin entry : TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    {C B p gap J : ℕ}
    (hpC : p < C)
    (hroom : p + (gap + 1 + J) ≤ B)
    (prefixWeight : List TaoSection7RenewalPoint -> ENNReal)
    (future : TaoSection7RenewalPoint ->
      List TaoSection7RenewalPoint -> ENNReal)
    (D : ENNReal)
    (hfuture : ∀ endpoint,
      lemma79PMFENNExpectation
        (taoSection7HoldListPMF J) (future endpoint) ≤ D) :
    lemma79PMFENNExpectation
        (taoSection7HoldListPMF B)
        ((lemma79KeyAtom Set.univ
          (lemma79HoldPathHeadKey origin family C)
          (some (p, entry.toPoint))).indicator
            (fun full =>
              let pair :=
                lemma79VerticalFirstPassageFixedTailSplit J entry gap
                  ((full.drop p).take (gap + 1 + J))
              prefixWeight pair.1 *
                future
                  (taoSection7RenewalPathPoint
                    entry pair.1 pair.1.length)
                  pair.2)) ≤
      (taoSection7HoldListPMF B).toOuterMeasure
          (lemma79KeyAtom Set.univ
            (lemma79HoldPathHeadKey origin family C)
            (some (p, entry.toPoint))) *
        (D * lemma79PMFENNExpectation
          (lemma79RawHoldFirstPassagePrefixPMF J entry gap)
          prefixWeight) := by
  let G : List TaoSection7RenewalPoint ×
      List TaoSection7RenewalPoint -> ENNReal :=
    fun pair =>
      prefixWeight pair.1 *
        future
          (taoSection7RenewalPathPoint entry pair.1 pair.1.length)
          pair.2
  have hexact :=
    lemma79_holdList_firstEntryKey_firstPassageFixedTailExpectation_of_add_le
      (origin := origin) (entry := entry) (family := family)
      (C := C) (B := B) (p := p) (gap := gap) (J := J)
      hpC hroom G
  have htower :=
    lemma79_rawHoldFirstPassageFixedTailSplit_weightedExpectation_le
      J entry gap prefixWeight future D hfuture
  calc
    lemma79PMFENNExpectation
        (taoSection7HoldListPMF B)
        ((lemma79KeyAtom Set.univ
          (lemma79HoldPathHeadKey origin family C)
          (some (p, entry.toPoint))).indicator
            (fun full =>
              let pair :=
                lemma79VerticalFirstPassageFixedTailSplit J entry gap
                  ((full.drop p).take (gap + 1 + J))
              prefixWeight pair.1 *
                future
                  (taoSection7RenewalPathPoint
                    entry pair.1 pair.1.length)
                  pair.2)) =
        (taoSection7HoldListPMF B).toOuterMeasure
            (lemma79KeyAtom Set.univ
              (lemma79HoldPathHeadKey origin family C)
              (some (p, entry.toPoint))) *
          lemma79PMFENNExpectation
            (lemma79RawHoldFirstPassageFixedTailSplitPMF
              (gap + 1 + J) J entry gap) G := by
      simpa [G] using hexact
    _ ≤ (taoSection7HoldListPMF B).toOuterMeasure
            (lemma79KeyAtom Set.univ
              (lemma79HoldPathHeadKey origin family C)
              (some (p, entry.toPoint))) *
          (D * lemma79PMFENNExpectation
            (lemma79RawHoldFirstPassagePrefixPMF J entry gap)
            prefixWeight) :=
      mul_le_mul_right htower _

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79R3MasterAtom
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79VerticalFirstPassageCut_take_gap_add_one_add_eq_of_decoded
    (entry : TaoSection7RenewalPoint) (gap J : ℕ)
    (src : List (ℕ × List ℕ))
    (hroom : gap + 1 + J ≤ src.length) :
    lemma79VerticalFirstPassageCut entry gap
        ((lemma79DecodeHoldSourcePrefixes src).take (gap + 1 + J)) =
      lemma79VerticalFirstPassageCut entry gap
        ((lemma79DecodeHoldSourcePrefixes src).take (gap + 1)) := by
  have hshortRoom : gap + 1 ≤ (src.take (gap + 1 + J)).length := by
    simp only [List.length_take]
    rw [Nat.min_eq_left hroom]
    omega
  have hcut :=
    lemma79VerticalFirstPassageCut_take_gap_add_one_eq_of_decoded
      entry gap (src.take (gap + 1 + J)) hshortRoom
  simpa [lemma79DecodeHoldSourcePrefixes, List.map_take,
    List.take_take, Nat.min_eq_left (by omega : gap + 1 ≤ gap + 1 + J)]
    using hcut.symm

theorem lemma79VerticalFirstPassageCut_take_gap_add_one_add_eq_of_holdListPMF_ne_zero
    {B p : ℕ} (entry : TaoSection7RenewalPoint) (gap J : ℕ)
    {full : List TaoSection7RenewalPoint}
    (hfull : taoSection7HoldListPMF B full ≠ 0)
    (hroom : p + (gap + 1 + J) ≤ B) :
    lemma79VerticalFirstPassageCut entry gap
        ((full.drop p).take (gap + 1 + J)) =
      lemma79VerticalFirstPassageCut entry gap
        ((full.drop p).take (gap + 1)) := by
  rcases lemma79_exists_decodedHoldSource_of_holdListPMF_ne_zero hfull with
    ⟨src, hsrc, hdecode⟩
  have hsrcLen := lemma79_decodedHoldSource_length_of_ne_zero hsrc
  have hdecodeDrop :
      lemma79DecodeHoldSourcePrefixes (src.drop p) = full.drop p := by
    simpa [lemma79DecodeHoldSourcePrefixes, List.map_drop] using
      congrArg (List.drop p) hdecode
  have htailRoom : gap + 1 + J ≤ (src.drop p).length := by
    simp only [List.length_drop]
    rw [hsrcLen]
    omega
  simpa [hdecodeDrop] using
    (lemma79VerticalFirstPassageCut_take_gap_add_one_add_eq_of_decoded
      entry gap J (src.drop p) htailRoom)

theorem lemma79FirstPassageFixedTailData_of_holdListPMF_ne_zero
    {origin entry : TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    {C B p gap J : ℕ} {full : List TaoSection7RenewalPoint}
    (old : TaoSection7Triangle)
    (hfull : taoSection7HoldListPMF B full ≠ 0)
    (hkey :
      lemma79BoundedInclusiveTraceHeadKey
          (lemma79HoldPathPointAt origin full) family C =
        some (p, entry.toPoint))
    (hentry : old.Mem entry.toPoint)
    (hgap : lemma79EntryVerticalGap old entry.toPoint = gap)
    (hroom : p + (gap + 1 + J) ≤ B) :
    let block := (full.drop p).take (gap + 1 + J)
    let K := lemma79VerticalFirstPassageCut entry gap block
    let pair :=
      lemma79VerticalFirstPassageFixedTailSplit J entry gap block
    Lemma79FirstExitCertificate
        (lemma79HoldPathPointAt origin full) old p (p + K) ∧
      taoSection7RenewalPathPoint entry pair.1 pair.1.length =
        taoSection7RenewalPathPoint origin full (p + K) ∧
      pair.2 = (full.drop (p + K)).take J ∧
      K ≤ gap + 1 := by
  dsimp only
  let short := (full.drop p).take (gap + 1)
  let block := (full.drop p).take (gap + 1 + J)
  let Kshort := lemma79VerticalFirstPassageCut entry gap short
  let K := lemma79VerticalFirstPassageCut entry gap block
  let pair := lemma79VerticalFirstPassageFixedTailSplit J entry gap block
  have hroomShort :
      p + lemma79EntryVerticalGap old entry.toPoint + 1 ≤ B := by
    rw [hgap]
    omega
  have hdata :
      Kshort = lemma79HoldFirstExitCut origin full p gap ∧
        Lemma79FirstExitCertificate
          (lemma79HoldPathPointAt origin full) old p (p + Kshort) ∧
        lemma77RenewalPointOfRelativeEndpoint entry
            (lemma77CanonicalStoppedEndpoint entry gap short) =
          taoSection7RenewalPathPoint origin full (p + Kshort) ∧
        Kshort ≤ gap + 1 := by
    simpa [short, Kshort, hgap] using
      (lemma79CanonicalFirstExitData_of_holdListPMF_ne_zero
        (family := family) (C := C) old hfull hkey hentry hroomShort)
  rcases hdata with ⟨_hrawCut, hexitShort, hendpointShort, hKshortLe⟩
  have hcut : K = Kshort := by
    dsimp [K, Kshort, block, short]
    exact
      lemma79VerticalFirstPassageCut_take_gap_add_one_add_eq_of_holdListPMF_ne_zero
        entry gap J hfull hroom
  have hexit :
      Lemma79FirstExitCertificate
        (lemma79HoldPathPointAt origin full) old p (p + K) := by
    simpa [hcut] using hexitShort
  have hrelative :
      lemma77RenewalPointOfRelativeEndpoint entry
          (lemma77EndpointOfPrefix entry pair.1) =
        taoSection7RenewalPathPoint origin full (p + K) := by
    have hKshortLong : Kshort ≤ gap + 1 + J :=
      hKshortLe.trans (Nat.le_add_right (gap + 1) J)
    simpa [pair, lemma79VerticalFirstPassageFixedTailSplit,
      block, K, short, Kshort, hcut, lemma77CanonicalStoppedEndpoint,
      List.take_take, Nat.min_eq_left hKshortLe,
      Nat.min_eq_left hKshortLong] using hendpointShort
  have hendpoint :
      taoSection7RenewalPathPoint entry pair.1 pair.1.length =
        taoSection7RenewalPathPoint origin full (p + K) := by
    exact
      (lemma77RenewalPointOfRelativeEndpoint_endpointOfPrefix
        entry pair.1).symm.trans hrelative
  have hKLe : K ≤ gap + 1 := hcut.trans_le hKshortLe
  have hfresh : pair.2 = (full.drop (p + K)).take J := by
    have hKRoom : K + J ≤ gap + 1 + J :=
      Nat.add_le_add_right hKLe J
    dsimp [pair, block, K]
    exact
      lemma79VerticalFirstPassageFixedTailSplit_snd_eq_global_drop
        p J (gap + 1 + J) entry gap full
          (by simpa [K, block] using hKRoom)
  exact ⟨hexit, hendpoint, hfresh, hKLe⟩

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79R3Prefix
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79_rawHoldFirstPassagePrefix_r2EndpointWeight_le_contraction
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    {Delta : TaoSection7Triangle}
    (hDelta : Delta ∈ taoSection7CanonicalTriangleFamily hxi hscalar)
    {entry : TaoSection7RenewalPoint} {gap L J : ℕ}
    (hentry : Delta.Mem entry.toPoint)
    (hgap : lemma79EntryVerticalGap Delta entry.toPoint = gap)
    (hlocalizedMass :
      (1 / 2 : ℝ) ≤
        ((lemma77CanonicalFirstPassageEndpointPMF entry gap).toOuterMeasure
          (lemma77CanonicalLocalizedEndpointEvent gap L)).toReal)
    (hcollar : taoSection7Case2HorizontalCollar L ^ 2 + (L : ℝ) ^ 2 ≤
      taoSection7TriangleSeparation epsilon ^ 2) :
    let White : Set (ℕ × ℤ) :=
      {x | taoSection7SourceActualW n xi epsilon
        (lemma77RenewalPointOfRelativeEndpoint entry x)}
    lemma79PMFENNExpectation
        (lemma79RawHoldFirstPassagePrefixPMF J entry gap)
        (fun pre =>
          lemma79R2EndpointWeight White
            (lemma77EndpointOfPrefix entry pre)) ≤
      ENNReal.ofReal lemma79R2ContractionFactor := by
  dsimp only
  let White : Set (ℕ × ℤ) :=
    {x | taoSection7SourceActualW n xi epsilon
      (lemma77RenewalPointOfRelativeEndpoint entry x)}
  have hdepth : Delta.verticalDepth entry.toPoint = (gap : ℤ) := by
    rw [← hgap]
    exact lemma79EntryVerticalGap_coe_of_mem hentry
  have hwhiteMass :
      (1 / 2 : ℝ) ≤
        ((lemma77CanonicalFirstPassageEndpointPMF entry gap).toOuterMeasure
          White).toReal :=
    lemma79CanonicalFirstPassage_localizedExitWhite_mass_ge_half
      hxi hscalar hDelta hentry hdepth hlocalizedMass hcollar
  rw [lemma79_rawHoldFirstPassagePrefixPMF_eq_canonical]
  calc
    lemma79PMFENNExpectation
        (lemma77CanonicalFirstPassagePrefixPMF entry gap)
        (fun pre =>
          lemma79R2EndpointWeight White
            (lemma77EndpointOfPrefix entry pre)) =
        lemma79PMFENNExpectation
          (lemma77CanonicalFirstPassageEndpointPMF entry gap)
          (lemma79R2EndpointWeight White) := by
      unfold lemma77CanonicalFirstPassageEndpointPMF
      exact (lemma79PMFENNExpectation_map
        (lemma77CanonicalFirstPassagePrefixPMF entry gap)
        (lemma77EndpointOfPrefix entry)
        (lemma79R2EndpointWeight White)).symm
    _ ≤ ENNReal.ofReal lemma79R2ContractionFactor :=
      lemma79PMFENNExpectation_r2EndpointWeight_le_contraction
        (lemma77CanonicalFirstPassageEndpointPMF entry gap)
        White hwhiteMass

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79R3Pointwise
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem lemma79CutoffTailMoment_nonneg
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (C R : ℕ) :
    0 ≤ lemma79CutoffTailMoment pointAt family n xi epsilon C R := by
  unfold lemma79CutoffTailMoment
  split <;> positivity

theorem lemma79HoldPathCutoffTailMomentENN_restart_eq_freshTail
    {n J R k : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    {origin endpoint : TaoSection7RenewalPoint}
    {full fresh : List TaoSection7RenewalPoint}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hendpoint :
      endpoint = taoSection7RenewalPathPoint origin full k)
    (hfresh : fresh = (full.drop k).take J) :
    ENNReal.ofReal
        (lemma79CutoffTailMoment
          (lemma79HoldPathRestartPointAt origin full k)
          family n xi epsilon J R) =
      lemma79HoldPathCutoffTailMomentENN
        endpoint family n xi epsilon J R fresh := by
  change
    lemma79HoldPathCutoffTailMomentENN
        (taoSection7RenewalPathPoint origin full k)
        family n xi epsilon J R (full.drop k) =
      lemma79HoldPathCutoffTailMomentENN
        endpoint family n xi epsilon J R fresh
  calc
    lemma79HoldPathCutoffTailMomentENN
        (taoSection7RenewalPathPoint origin full k)
        family n xi epsilon J R (full.drop k) =
        lemma79HoldPathCutoffTailMomentENN
          (taoSection7RenewalPathPoint origin full k)
          family n xi epsilon J R ((full.drop k).take J) :=
      lemma79HoldPathCutoffTailMomentENN_take hpair
    _ = _ := by rw [← hendpoint, ← hfresh]

theorem lemma79HoldPathCutoffTailMoment_le_firstExitWeight_mul_restart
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
        family n xi epsilon C R ≤
      Real.exp (-(p.pred : ℝ) + epsilon) *
        (if taoSection7SourceWhiteWCutoff n xi epsilon C
            ((lemma79HoldPathRestartPointAt start full p K).j : ℕ)
            (lemma79HoldPathRestartPointAt start full p K).l
          then Real.exp (-1) else 1) *
        lemma79CutoffTailMoment
          (lemma79HoldPathRestartPointAt start full (p + K))
          family n xi epsilon C (R - 1) := by
  let count :=
    lemma79CutoffWhiteCount
      (lemma79HoldPathRestartPointAt start full p)
      n xi epsilon C K
  have hrec :=
    lemma79HoldPathCutoffTailMoment_recurrence_firstEntry
      hR hpair hcover hlen hexit htrace
  rw [hrec]
  have hfuture0 :
      0 ≤ lemma79CutoffTailMoment
        (lemma79HoldPathRestartPointAt start full (p + K))
        family n xi epsilon C (R - 1) :=
    lemma79CutoffTailMoment_nonneg _ _ _ _ _ _ _
  by_cases hwhite :
      taoSection7SourceWhiteWCutoff n xi epsilon C
        ((lemma79HoldPathRestartPointAt start full p K).j : ℕ)
        (lemma79HoldPathRestartPointAt start full p K).l
  · have hK : 0 < K := by
      have := hexit.entry_lt_exit
      omega
    have hcount : 1 ≤ count :=
      lemma79CutoffWhiteCount_one_le_of_white_at hK hwhite
    have hcoeff :
        Real.exp
            (-((p.pred + count : ℕ) : ℝ) + epsilon) ≤
          Real.exp (-(p.pred : ℝ) + epsilon) * Real.exp (-1) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_add]
      have hcountReal : (1 : ℝ) ≤ (count : ℝ) := by exact_mod_cast hcount
      linarith
    rw [ite_eq_left hwhite]
    exact mul_le_mul_of_nonneg_right hcoeff hfuture0
  · have hcoeff :
        Real.exp
            (-((p.pred + count : ℕ) : ℝ) + epsilon) ≤
          Real.exp (-(p.pred : ℝ) + epsilon) := by
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_add]
      have hcount0 : (0 : ℝ) ≤ (count : ℝ) := Nat.cast_nonneg _
      linarith
    rw [ite_eq_right hwhite, mul_one]
    exact mul_le_mul_of_nonneg_right hcoeff hfuture0

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79R3AtomBound
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79HoldPathCutoffTailMomentENN_le_firstPassagePair
    {n J B p gap R : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (hJ : J = n / 2)
    (hR : 2 ≤ R)
    {origin entry : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    {Delta : TaoSection7Triangle}
    (hfull : taoSection7HoldListPMF B full ≠ 0)
    (hkey :
      lemma79HoldPathHeadKey origin
          (taoSection7CanonicalTriangleFamily hxi hscalar) J full =
        some (p, entry.toPoint))
    (hDelta : Delta ∈ taoSection7CanonicalTriangleFamily hxi hscalar)
    (hentry : Delta.Mem entry.toPoint)
    (hgap : lemma79EntryVerticalGap Delta entry.toPoint = gap)
    (hroom : p + (gap + 1 + J) ≤ B) :
    let block := (full.drop p).take (gap + 1 + J)
    let pair :=
      lemma79VerticalFirstPassageFixedTailSplit J entry gap block
    let White : Set (ℕ × ℤ) :=
      {x | taoSection7SourceActualW n xi epsilon
        (lemma77RenewalPointOfRelativeEndpoint entry x)}
    lemma79HoldPathCutoffTailMomentENN
        origin (taoSection7CanonicalTriangleFamily hxi hscalar)
        n xi epsilon J R full ≤
      ENNReal.ofReal (Real.exp (-(p.pred : ℝ) + epsilon)) *
        (lemma79R2EndpointWeight White
            (lemma77EndpointOfPrefix entry pair.1) *
          lemma79HoldPathCutoffTailMomentENN
            (taoSection7RenewalPathPoint entry pair.1 pair.1.length)
            (taoSection7CanonicalTriangleFamily hxi hscalar)
            n xi epsilon J (R - 1) pair.2) := by
  dsimp only
  let family := taoSection7CanonicalTriangleFamily hxi hscalar
  let block := (full.drop p).take (gap + 1 + J)
  let K := lemma79VerticalFirstPassageCut entry gap block
  let pair := lemma79VerticalFirstPassageFixedTailSplit J entry gap block
  let endpointCoord := lemma77EndpointOfPrefix entry pair.1
  let endpoint := taoSection7RenewalPathPoint entry pair.1 pair.1.length
  let White : Set (ℕ × ℤ) :=
    {x | taoSection7SourceActualW n xi epsilon
      (lemma77RenewalPointOfRelativeEndpoint entry x)}
  let prefactor := ENNReal.ofReal
    (Real.exp (-(p.pred : ℝ) + epsilon))
  have hpJ : p < J :=
    (lemma79BoundedInclusiveTraceHeadKey_some_spec hkey).1
  have hpairwise : TaoSection7TriangleFamilyPairwiseDisjoint family := by
    simpa [family] using
      taoSection7CanonicalTriangleFamily_pairwiseDisjoint hxi hscalar
  have hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon J) family := by
    simpa [family, hJ] using
      taoSection7CanonicalTriangleFamily_cover hxi hscalar
  rcases lemma79_exists_canonicalTrace_cons_of_headKey
      hxi hscalar hkey hDelta hentry with ⟨rest, htrace⟩
  have hlenB : full.length = B := by
    by_contra hne
    exact hfull
      (taoSection7HoldListPMF_apply_eq_zero_of_length_ne B full hne)
  have hJB : J ≤ B := by omega
  have hlenJ : J ≤ full.length := by rw [hlenB]; exact hJB
  have hdata :
      Lemma79FirstExitCertificate
          (lemma79HoldPathPointAt origin full) Delta p (p + K) ∧
        endpoint = taoSection7RenewalPathPoint origin full (p + K) ∧
        pair.2 = (full.drop (p + K)).take J ∧
        K ≤ gap + 1 := by
    simpa [family, block, K, pair, endpoint,
      lemma79HoldPathHeadKey] using
      (lemma79FirstPassageFixedTailData_of_holdListPMF_ne_zero
        (family := family) (C := J) Delta hfull
        (by simpa [lemma79HoldPathHeadKey] using hkey)
        hentry hgap hroom)
  rcases hdata with ⟨hexit, hendpoint, hfresh, _hKLe⟩
  have hrelative :
      lemma77RenewalPointOfRelativeEndpoint entry endpointCoord =
        taoSection7RenewalPathPoint origin full (p + K) := by
    exact
      (lemma77RenewalPointOfRelativeEndpoint_endpointOfPrefix
        entry pair.1).trans hendpoint
  have hrestart :
      lemma79HoldPathRestartPointAt origin full p K =
        (lemma77RenewalPointOfRelativeEndpoint entry endpointCoord).toPoint := by
    rw [lemma79HoldPathRestartPointAt_eq]
    unfold lemma79HoldPathPointAt
    exact congrArg TaoSection7RenewalPoint.toPoint hrelative.symm
  have hwhiteIff :
      endpointCoord ∈ White ↔
        taoSection7SourceWhiteWCutoff n xi epsilon J
          ((lemma79HoldPathRestartPointAt origin full p K).j : ℕ)
          (lemma79HoldPathRestartPointAt origin full p K).l := by
    rw [hrestart]
    simp [White, taoSection7SourceActualW,
      taoSection7SourceWhiteRenewal, hJ]
  have hfutureEq :
      ENNReal.ofReal
          (lemma79CutoffTailMoment
            (lemma79HoldPathRestartPointAt origin full (p + K))
            family n xi epsilon J (R - 1)) =
        lemma79HoldPathCutoffTailMomentENN
          endpoint family n xi epsilon J (R - 1) pair.2 := by
    exact lemma79HoldPathCutoffTailMomentENN_restart_eq_freshTail
      hpairwise hendpoint hfresh
  by_cases hdead : J ≤ p + K
  · have hzero :
        lemma79CutoffTailMoment
            (lemma79HoldPathPointAt origin full)
            family n xi epsilon J R = 0 :=
      lemma79CutoffTailMoment_eq_zero_of_cutoff_le_firstExit
        (R := R) (by omega) hpairwise (by simpa [family] using htrace)
        hexit hdead
    change ENNReal.ofReal
        (lemma79CutoffTailMoment
          (lemma79HoldPathPointAt origin full)
          family n xi epsilon J R) ≤ _
    rw [hzero]
    simp only [ENNReal.ofReal_zero]
    exact bot_le
  · have hreal :=
      lemma79HoldPathCutoffTailMoment_le_firstExitWeight_mul_restart
        (R := R) hR hpairwise hcover hlenJ hexit
          (by simpa [family] using htrace)
    by_cases hwhite : endpointCoord ∈ White
    · have hwhiteGlobal := hwhiteIff.mp hwhite
      rw [ite_eq_left hwhiteGlobal] at hreal
      unfold lemma79HoldPathCutoffTailMomentENN
      calc
        ENNReal.ofReal
            (lemma79CutoffTailMoment
              (lemma79HoldPathPointAt origin full)
              family n xi epsilon J R) ≤
            ENNReal.ofReal
              ((Real.exp (-(p.pred : ℝ) + epsilon) * Real.exp (-1)) *
                lemma79CutoffTailMoment
                  (lemma79HoldPathRestartPointAt origin full (p + K))
                  family n xi epsilon J (R - 1)) :=
          ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (Real.exp (-(p.pred : ℝ) + epsilon)) *
            (ENNReal.ofReal (Real.exp (-1)) *
              ENNReal.ofReal
                (lemma79CutoffTailMoment
                  (lemma79HoldPathRestartPointAt origin full (p + K))
                  family n xi epsilon J (R - 1))) := by
          rw [ENNReal.ofReal_mul
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          ac_rfl
        _ = prefactor *
            (lemma79R2EndpointWeight White endpointCoord *
              lemma79HoldPathCutoffTailMomentENN
                endpoint family n xi epsilon J (R - 1) pair.2) := by
          rw [hfutureEq]
          simp [prefactor, lemma79R2EndpointWeight, hwhite]
    · have hwhiteGlobal :
          ¬ taoSection7SourceWhiteWCutoff n xi epsilon J
            ((lemma79HoldPathRestartPointAt origin full p K).j : ℕ)
            (lemma79HoldPathRestartPointAt origin full p K).l :=
        fun h => hwhite (hwhiteIff.mpr h)
      rw [ite_eq_right hwhiteGlobal, mul_one] at hreal
      unfold lemma79HoldPathCutoffTailMomentENN
      calc
        ENNReal.ofReal
            (lemma79CutoffTailMoment
              (lemma79HoldPathPointAt origin full)
              family n xi epsilon J R) ≤
            ENNReal.ofReal
              (Real.exp (-(p.pred : ℝ) + epsilon) *
                lemma79CutoffTailMoment
                  (lemma79HoldPathRestartPointAt origin full (p + K))
                  family n xi epsilon J (R - 1)) :=
          ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (Real.exp (-(p.pred : ℝ) + epsilon)) *
            ENNReal.ofReal
              (lemma79CutoffTailMoment
                (lemma79HoldPathRestartPointAt origin full (p + K))
                family n xi epsilon J (R - 1)) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        _ = prefactor *
            (lemma79R2EndpointWeight White endpointCoord *
              lemma79HoldPathCutoffTailMomentENN
                endpoint family n xi epsilon J (R - 1) pair.2) := by
          rw [hfutureEq]
          simp [prefactor, lemma79R2EndpointWeight, hwhite]

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79OneStepBound
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79_canonical_someKey_step_of_cutoff_eq
    (L : ℕ)
    (hlocalizedMass : ∀ start s,
      (1 / 2 : ℝ) ≤
        ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
          (lemma77CanonicalLocalizedEndpointEvent s L)).toReal)
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (hcollar :
      taoSection7Case2HorizontalCollar L ^ 2 + (L : ℝ) ^ 2 ≤
        taoSection7TriangleSeparation epsilon ^ 2)
    {R : ℕ} (hR : 2 ≤ R)
    (hfuture : ∀ endpoint : TaoSection7RenewalPoint,
      lemma79PMFENNExpectation
          (taoSection7HoldListPMF (n / 2))
          (lemma79HoldPathCutoffTailMomentENN endpoint
            (taoSection7CanonicalTriangleFamily hxi hscalar)
            n xi epsilon (n / 2) (R - 1)) ≤
        ENNReal.ofReal (Real.exp epsilon))
    (origin : TaoSection7RenewalPoint)
    {J : ℕ} (hJ : J = n / 2)
    (p : ℕ) (entryPoint : TaoSection7Point) :
    let family := taoSection7CanonicalTriangleFamily hxi hscalar
    lemma79PMFENNExpectation
        (taoSection7HoldListPMF J)
        ((lemma79KeyAtom Set.univ
          (lemma79HoldPathHeadKey origin family J)
          (some (p, entryPoint))).indicator
            (lemma79HoldPathCutoffTailMomentENN
              origin family n xi epsilon J R)) ≤
      (taoSection7HoldListPMF J).toOuterMeasure
          (lemma79KeyAtom Set.univ
            (lemma79HoldPathHeadKey origin family J)
            (some (p, entryPoint))) *
        ENNReal.ofReal (Real.exp epsilon) := by
  dsimp only
  let family := taoSection7CanonicalTriangleFamily hxi hscalar
  let shortAtom :=
    lemma79KeyAtom Set.univ
      (lemma79HoldPathHeadKey origin family J)
      (some (p, entryPoint))
  by_cases hmass :
      (taoSection7HoldListPMF J).toOuterMeasure shortAtom = 0
  · have hzero :=
      lemma79PMFENNExpectation_indicator_eq_zero_of_mass_eq_zero
        (taoSection7HoldListPMF J) shortAtom
        (lemma79HoldPathCutoffTailMomentENN
          origin family n xi epsilon J R) hmass
    change
      lemma79PMFENNExpectation
          (taoSection7HoldListPMF J)
          (shortAtom.indicator
            (lemma79HoldPathCutoffTailMomentENN
              origin family n xi epsilon J R)) ≤
        (taoSection7HoldListPMF J).toOuterMeasure shortAtom *
          ENNReal.ofReal (Real.exp epsilon)
    rw [hzero, hmass]
    simp
  · rcases lemma79_exists_supported_firstEntry_unique_canonicalTriangle
      hxi hscalar J origin p entryPoint hmass with
      ⟨_short, _hshort, _hshortKey, hpJ, _hentryShort,
        Delta, hDelta, hDeltaMem, _hDeltaUnique⟩
    let entry := lemma79RenewalPointOfPoint entryPoint
    let gap := lemma79EntryVerticalGap Delta entryPoint
    let B := p + (gap + 1 + J)
    let longAtom :=
      lemma79KeyAtom Set.univ
        (lemma79HoldPathHeadKey origin family J)
        (some (p, entryPoint))
    let White : Set (ℕ × ℤ) :=
      {x | taoSection7SourceActualW n xi epsilon
        (lemma77RenewalPointOfRelativeEndpoint entry x)}
    let prefixWeight : List TaoSection7RenewalPoint -> ENNReal :=
      fun pre =>
        lemma79R2EndpointWeight White
          (lemma77EndpointOfPrefix entry pre)
    let future : TaoSection7RenewalPoint ->
        List TaoSection7RenewalPoint -> ENNReal :=
      fun endpoint tail =>
        lemma79HoldPathCutoffTailMomentENN endpoint family
          n xi epsilon J (R - 1) tail
    let towerIntegrand : List TaoSection7RenewalPoint -> ENNReal :=
      fun full =>
        let pair := lemma79VerticalFirstPassageFixedTailSplit
          J entry gap ((full.drop p).take (gap + 1 + J))
        prefixWeight pair.1 *
          future
            (taoSection7RenewalPathPoint entry pair.1 pair.1.length)
            pair.2
    let prefactor : ENNReal :=
      ENNReal.ofReal (Real.exp (-(p.pred : ℝ) + epsilon))
    have hJB : J ≤ B := by omega
    have hroom : p + (gap + 1 + J) ≤ B := by omega
    have hpair : TaoSection7TriangleFamilyPairwiseDisjoint family := by
      simpa [family] using
        taoSection7CanonicalTriangleFamily_pairwiseDisjoint hxi hscalar
    have hgap : lemma79EntryVerticalGap Delta entry.toPoint = gap := by
      simp [entry, gap]
    have hvalue : ∀ full : List TaoSection7RenewalPoint,
        taoSection7HoldListPMF B full ≠ 0 ->
        longAtom.indicator
            (lemma79HoldPathCutoffTailMomentENN
              origin family n xi epsilon J R) full ≤
          longAtom.indicator towerIntegrand full * prefactor := by
      intro full hfull
      by_cases hatom : full ∈ longAtom
      · have hkey :
          lemma79HoldPathHeadKey origin family J full =
            some (p, entry.toPoint) := by
          simpa [longAtom, entry] using hatom.2
        have hpoint :=
          lemma79HoldPathCutoffTailMomentENN_le_firstPassagePair
            (B := B) (R := R) hxi hscalar hJ hR hfull
            (by simpa [family] using hkey) hDelta
            (by simpa [entry] using hDeltaMem) hgap hroom
        rw [Set.indicator_of_mem hatom, Set.indicator_of_mem hatom]
        simpa [family, towerIntegrand, prefixWeight, future,
          prefactor, White, entry, gap] using hpoint.trans_eq (by ac_rfl)
      · simp [Set.indicator, hatom]
    have hsummand : ∀ full : List TaoSection7RenewalPoint,
        taoSection7HoldListPMF B full *
            longAtom.indicator
              (lemma79HoldPathCutoffTailMomentENN
                origin family n xi epsilon J R) full ≤
          taoSection7HoldListPMF B full *
            (longAtom.indicator towerIntegrand full * prefactor) := by
      intro full
      by_cases hfull : taoSection7HoldListPMF B full = 0
      · simp [hfull]
      · exact mul_le_mul_right (hvalue full hfull) _
    have htoTower :
        lemma79PMFENNExpectation
            (taoSection7HoldListPMF B)
            (longAtom.indicator
              (lemma79HoldPathCutoffTailMomentENN
                origin family n xi epsilon J R)) ≤
          lemma79PMFENNExpectation
              (taoSection7HoldListPMF B)
              (longAtom.indicator towerIntegrand) * prefactor := by
      calc
        _ ≤ lemma79PMFENNExpectation
              (taoSection7HoldListPMF B)
              (fun full => longAtom.indicator towerIntegrand full * prefactor) := by
          unfold lemma79PMFENNExpectation
          exact tsum_le_tsum hsummand
        _ = lemma79PMFENNExpectation
              (taoSection7HoldListPMF B)
              (longAtom.indicator towerIntegrand) * prefactor :=
          lemma79PMFENNExpectation_mul_const
            (taoSection7HoldListPMF B)
            (longAtom.indicator towerIntegrand) prefactor
    have hfutureJ : ∀ endpoint,
        lemma79PMFENNExpectation
            (taoSection7HoldListPMF J) (future endpoint) ≤
          ENNReal.ofReal (Real.exp epsilon) := by
      intro endpoint
      simpa [future, family, hJ] using hfuture endpoint
    have htower :
        lemma79PMFENNExpectation
            (taoSection7HoldListPMF B)
            (longAtom.indicator towerIntegrand) ≤
          (taoSection7HoldListPMF B).toOuterMeasure longAtom *
            (ENNReal.ofReal (Real.exp epsilon) *
              lemma79PMFENNExpectation
                (lemma79RawHoldFirstPassagePrefixPMF J entry gap)
                prefixWeight) := by
      simpa [family, longAtom, towerIntegrand] using!
        (lemma79_holdList_firstEntryKey_firstPassageFixedTailWeightedExpectation_le
          (origin := origin) (entry := entry) (family := family)
          (C := J) (B := B) (p := p) (gap := gap) (J := J)
          hpJ hroom prefixWeight future
          (ENNReal.ofReal (Real.exp epsilon)) hfutureJ)
    have hprefix :
        lemma79PMFENNExpectation
            (lemma79RawHoldFirstPassagePrefixPMF J entry gap)
            prefixWeight ≤
          ENNReal.ofReal lemma79R2ContractionFactor := by
      simpa [prefixWeight, White] using
        (lemma79_rawHoldFirstPassagePrefix_r2EndpointWeight_le_contraction
          hxi hscalar hDelta (entry := entry) (gap := gap) (L := L)
          (J := J) (by simpa [entry] using hDeltaMem) hgap
          (hlocalizedMass entry gap) hcollar)
    have hscalarReal :
        (Real.exp (-(p.pred : ℝ) + epsilon) * Real.exp epsilon) *
            lemma79R2ContractionFactor ≤
          Real.exp epsilon := by
      calc
        (Real.exp (-(p.pred : ℝ) + epsilon) * Real.exp epsilon) *
              lemma79R2ContractionFactor =
            Real.exp (-(p.pred : ℝ) + 2 * epsilon) *
              lemma79R2ContractionFactor := by
          rw [← Real.exp_add]
          congr 2
          ring
        _ ≤ Real.exp (-(p.pred : ℝ) + epsilon) :=
          lemma79_exp_add_two_epsilon_mul_r2Contraction_le hscalar
        _ ≤ Real.exp epsilon := Real.exp_le_exp.mpr (by
          have hpred : 0 ≤ (p.pred : ℝ) := Nat.cast_nonneg _
          linarith)
    have hscalarENN :
        (prefactor * ENNReal.ofReal (Real.exp epsilon)) *
            ENNReal.ofReal lemma79R2ContractionFactor ≤
          ENNReal.ofReal (Real.exp epsilon) := by
      dsimp [prefactor]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [← ENNReal.ofReal_mul
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hscalarReal
    have hlong :
        lemma79PMFENNExpectation
            (taoSection7HoldListPMF B)
            (longAtom.indicator
              (lemma79HoldPathCutoffTailMomentENN
                origin family n xi epsilon J R)) ≤
          (taoSection7HoldListPMF B).toOuterMeasure longAtom *
            ENNReal.ofReal (Real.exp epsilon) := by
      calc
        _ ≤ lemma79PMFENNExpectation
              (taoSection7HoldListPMF B)
              (longAtom.indicator towerIntegrand) * prefactor := htoTower
        _ ≤ ((taoSection7HoldListPMF B).toOuterMeasure longAtom *
              (ENNReal.ofReal (Real.exp epsilon) *
                lemma79PMFENNExpectation
                  (lemma79RawHoldFirstPassagePrefixPMF J entry gap)
                  prefixWeight)) * prefactor :=
          mul_le_mul_left htower prefactor
        _ ≤ ((taoSection7HoldListPMF B).toOuterMeasure longAtom *
              (ENNReal.ofReal (Real.exp epsilon) *
                ENNReal.ofReal lemma79R2ContractionFactor)) * prefactor :=
          mul_le_mul_left
            (mul_le_mul_right
              (mul_le_mul_right hprefix
                (ENNReal.ofReal (Real.exp epsilon)))
              ((taoSection7HoldListPMF B).toOuterMeasure longAtom))
            prefactor
        _ = (taoSection7HoldListPMF B).toOuterMeasure longAtom *
              ((prefactor * ENNReal.ofReal (Real.exp epsilon)) *
                ENNReal.ofReal lemma79R2ContractionFactor) := by
          ac_rfl
        _ ≤ (taoSection7HoldListPMF B).toOuterMeasure longAtom *
              ENNReal.ofReal (Real.exp epsilon) :=
          mul_le_mul_right hscalarENN _
    have hExpPull :=
      lemma79_holdList_keyAtom_cutoffTailMomentENN_expectation_eq_of_le
        hJB origin family hpair (some (p, entryPoint))
        (n := n) (R := R) (xi := xi) (epsilon := epsilon)
    have hMassPull :=
      lemma79_holdList_keyAtom_mass_eq_of_le
        hJB origin family (some (p, entryPoint))
    calc
      lemma79PMFENNExpectation
          (taoSection7HoldListPMF J)
          (shortAtom.indicator
            (lemma79HoldPathCutoffTailMomentENN
              origin family n xi epsilon J R)) =
          lemma79PMFENNExpectation
            (taoSection7HoldListPMF B)
            (longAtom.indicator
              (lemma79HoldPathCutoffTailMomentENN
                origin family n xi epsilon J R)) := by
        simpa [shortAtom, longAtom] using hExpPull.symm
      _ ≤ (taoSection7HoldListPMF B).toOuterMeasure longAtom *
          ENNReal.ofReal (Real.exp epsilon) := hlong
      _ = (taoSection7HoldListPMF J).toOuterMeasure shortAtom *
          ENNReal.ofReal (Real.exp epsilon) := by
        rw [hMassPull]

theorem lemma79_canonical_step
    (L : ℕ)
    (hlocalizedMass : ∀ start s,
      (1 / 2 : ℝ) ≤
        ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
          (lemma77CanonicalLocalizedEndpointEvent s L)).toReal)
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (hcollar :
      taoSection7Case2HorizontalCollar L ^ 2 + (L : ℝ) ^ 2 ≤
        taoSection7TriangleSeparation epsilon ^ 2)
    {R : ℕ} (hR : 2 ≤ R)
    (hfuture : ∀ endpoint : TaoSection7RenewalPoint,
      lemma79PMFENNExpectation
          (taoSection7HoldListPMF (n / 2))
          (lemma79HoldPathCutoffTailMomentENN endpoint
            (taoSection7CanonicalTriangleFamily hxi hscalar)
            n xi epsilon (n / 2) (R - 1)) ≤
        ENNReal.ofReal (Real.exp epsilon))
    (origin : TaoSection7RenewalPoint) :
    lemma79PMFENNExpectation
        (taoSection7HoldListPMF (n / 2))
        (lemma79HoldPathCutoffTailMomentENN origin
          (taoSection7CanonicalTriangleFamily hxi hscalar)
          n xi epsilon (n / 2) R) ≤
      ENNReal.ofReal (Real.exp epsilon) := by
  apply lemma79_holdList_cutoffTailMomentENN_le_of_someKey_bounds
    (n / 2) origin (taoSection7CanonicalTriangleFamily hxi hscalar)
    n xi epsilon R (by omega) (ENNReal.ofReal (Real.exp epsilon))
  rintro ⟨p, entryPoint⟩
  exact lemma79_canonical_someKey_step_of_cutoff_eq
    L hlocalizedMass hxi hscalar hcollar hR hfuture origin rfl p entryPoint

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79AllRBound
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79PMFENNExpectation_le_const
    {Omega : Type*} (mu : PMF Omega)
    (F : Omega -> ENNReal) (C : ENNReal)
    (hF : ∀ omega, F omega ≤ C) :
    lemma79PMFENNExpectation mu F ≤ C := by
  calc
    lemma79PMFENNExpectation mu F ≤
        lemma79PMFENNExpectation mu (fun _ => C) := by
      unfold lemma79PMFENNExpectation
      apply tsum_le_tsum
      intro omega
      exact mul_le_mul_right (hF omega) _
    _ = (∑' omega, mu omega) * C := by
      unfold lemma79PMFENNExpectation
      exact ENNReal.tsum_mul_right
    _ = C := by rw [PMF.tsum_coe, one_mul]

theorem lemma79_canonical_R0
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (origin : TaoSection7RenewalPoint) :
    lemma79PMFENNExpectation
        (taoSection7HoldListPMF (n / 2))
        (lemma79HoldPathCutoffTailMomentENN origin
          (taoSection7CanonicalTriangleFamily hxi hscalar)
          n xi epsilon (n / 2) 0) ≤
      ENNReal.ofReal (Real.exp epsilon) := by
  apply lemma79PMFENNExpectation_le_const
  intro full
  simp [lemma79HoldPathCutoffTailMomentENN]

theorem lemma79_canonical_R1
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (origin : TaoSection7RenewalPoint) :
    lemma79PMFENNExpectation
        (taoSection7HoldListPMF (n / 2))
        (lemma79HoldPathCutoffTailMomentENN origin
          (taoSection7CanonicalTriangleFamily hxi hscalar)
          n xi epsilon (n / 2) 1) ≤
      ENNReal.ofReal (Real.exp epsilon) := by
  let family := taoSection7CanonicalTriangleFamily hxi hscalar
  have hpair : TaoSection7TriangleFamilyPairwiseDisjoint family := by
    simpa [family] using
      taoSection7CanonicalTriangleFamily_pairwiseDisjoint hxi hscalar
  have hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2)) family := by
    simpa [family] using
      taoSection7CanonicalTriangleFamily_cover hxi hscalar
  apply lemma79PMFENNExpectation_le_const
  intro full
  unfold lemma79HoldPathCutoffTailMomentENN
  exact ENNReal.ofReal_le_ofReal
    (lemma79HoldPathCutoffTailMoment_one_le_exp_total hpair hcover)

theorem lemma79_canonical_all_R
    (L : ℕ)
    (hlocalizedMass : ∀ start s,
      (1 / 2 : ℝ) ≤
        ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
          (lemma77CanonicalLocalizedEndpointEvent s L)).toReal)
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (hcollar :
      taoSection7Case2HorizontalCollar L ^ 2 + (L : ℝ) ^ 2 ≤
        taoSection7TriangleSeparation epsilon ^ 2) :
    ∀ R : ℕ, ∀ origin : TaoSection7RenewalPoint,
      lemma79PMFENNExpectation
          (taoSection7HoldListPMF (n / 2))
          (lemma79HoldPathCutoffTailMomentENN origin
            (taoSection7CanonicalTriangleFamily hxi hscalar)
            n xi epsilon (n / 2) R) ≤
        ENNReal.ofReal (Real.exp epsilon) := by
  intro R
  induction R using Nat.strong_induction_on with
  | ind R ih =>
      intro origin
      match R with
      | 0 => exact lemma79_canonical_R0 hxi hscalar origin
      | 1 => exact lemma79_canonical_R1 hxi hscalar origin
      | R + 2 =>
          apply lemma79_canonical_step
            L hlocalizedMass hxi hscalar hcollar (R := R + 2) (by omega)
          intro endpoint
          exact ih (R + 1) (by omega) endpoint

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79NativeMarkov
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79_pmfToOuterMeasure_gt_mul_le_expectation
    {Omega : Type*} (mu : PMF Omega)
    (F : Omega -> ENNReal) (cutoff : ENNReal) :
    mu.toOuterMeasure {omega | cutoff < F omega} * cutoff ≤
      lemma79PMFENNExpectation mu F := by
  let Event : Set Omega := {omega | cutoff < F omega}
  rw [← lemma79PMFENNExpectation_indicator_one_eq_toOuterMeasure]
  rw [← lemma79PMFENNExpectation_mul_const]
  unfold lemma79PMFENNExpectation
  apply tsum_le_tsum
  intro omega
  by_cases hEvent : omega ∈ Event
  · have hcutoff : cutoff ≤ F omega := le_of_lt hEvent
    have hmem : cutoff < F omega := by simpa [Event] using hEvent
    simp only [Set.indicator, Set.mem_ofPred_eq, hmem, ite_true, one_mul]
    change mu omega * cutoff ≤ mu omega * F omega
    exact mul_le_mul_right hcutoff _
  · have hnot : ¬ cutoff < F omega := by simpa [Event] using hEvent
    simp [Set.indicator, hnot]

theorem lemma79_pmfToOuterMeasure_le_mul_le_expectation
    {Omega : Type*} (mu : PMF Omega)
    (F : Omega -> ENNReal) (cutoff : ENNReal) :
    mu.toOuterMeasure {omega | cutoff ≤ F omega} * cutoff ≤
      lemma79PMFENNExpectation mu F := by
  let Event : Set Omega := {omega | cutoff ≤ F omega}
  rw [← lemma79PMFENNExpectation_indicator_one_eq_toOuterMeasure]
  rw [← lemma79PMFENNExpectation_mul_const]
  unfold lemma79PMFENNExpectation
  apply tsum_le_tsum
  intro omega
  by_cases hEvent : omega ∈ Event
  · have hcutoff : cutoff ≤ F omega := by simpa [Event] using hEvent
    simp only [Set.indicator, Set.mem_ofPred_eq, hcutoff, ite_true, one_mul]
    exact mul_le_mul_right hcutoff _
  · have hnot : ¬ cutoff ≤ F omega := by simpa [Event] using hEvent
    simp [Set.indicator, hnot]

theorem lemma79_pmfToOuterMeasure_base_mul_scale_gt_le_inv
    {Omega : Type*} (mu : PMF Omega)
    (F : Omega -> ENNReal) (base scale : ENNReal)
    (hbase0 : base ≠ 0) (hbaseTop : base ≠ ⊤)
    (hmean : lemma79PMFENNExpectation mu F ≤ base) :
    mu.toOuterMeasure {omega | base * scale < F omega} ≤ scale⁻¹ := by
  have hmarkov :=
    lemma79_pmfToOuterMeasure_gt_mul_le_expectation
      mu F (base * scale)
  have hbaseMul :
      base *
          (mu.toOuterMeasure {omega | base * scale < F omega} * scale) ≤
        base := by
    calc
      _ = mu.toOuterMeasure {omega | base * scale < F omega} *
            (base * scale) := by ac_rfl
      _ ≤ lemma79PMFENNExpectation mu F := hmarkov
      _ ≤ base := hmean
  have hmassScale :
      mu.toOuterMeasure {omega | base * scale < F omega} * scale ≤ 1 := by
    apply (ENNReal.mul_le_mul_iff_right hbase0 hbaseTop).mp
    simpa using hbaseMul
  have hdiv :
      mu.toOuterMeasure {omega | base * scale < F omega} ≤ 1 / scale :=
    (ENNReal.le_div_iff_mul_le
      (a := mu.toOuterMeasure {omega | base * scale < F omega})
      (b := scale) (c := (1 : ENNReal))
      (Or.inr one_ne_zero)
      (Or.inr (by simp : (1 : ENNReal) ≠ ⊤))).2
      hmassScale
  simpa [one_div] using hdiv

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79Case3EventAdapter
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem lemma79CutoffWhiteCount_eq_case3PositiveWhiteCount
    (pointAt : ℕ -> TaoSection7Point)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (C t : ℕ) :
    lemma79CutoffWhiteCount pointAt n xi epsilon C t =
      taoSection7Case3PositiveWhiteCount
        (taoSection7Case3SourceCutoffPointW
          pointAt n xi epsilon C) t := by
  unfold lemma79CutoffWhiteCount taoSection7Case3PositiveWhiteCount
  apply Finset.sum_congr rfl
  intro q _hq
  congr 1
  apply propext
  change
    (∃ hj : 0 < ((pointAt q).j : ℕ),
        ((pointAt q).j : ℕ) ≤ C ∧
          taoSection7SourceWhitePoint n xi epsilon
            ({j := ⟨(pointAt q).j, hj⟩, l := (pointAt q).l} :
              TaoSection7Point)) ↔
      ((pointAt q).j : ℕ) ≤ C ∧
        taoSection7SourceWhitePoint n xi epsilon (pointAt q)
  constructor
  · rintro ⟨hj, hjC, hwhite⟩
    refine ⟨hjC, ?_⟩
    have hpoint :
        ({j := ⟨(pointAt q).j, hj⟩, l := (pointAt q).l} :
            TaoSection7Point) = pointAt q := by
      have hjEq :
          (⟨(pointAt q).j, hj⟩ : ℕ+) = (pointAt q).j := by
        apply Subtype.ext
        rfl
      exact congrArg₂ TaoSection7Point.mk hjEq rfl
    simpa [hpoint] using hwhite
  · rintro ⟨hjC, hwhite⟩
    exact ⟨(pointAt q).j.property, hjC, hwhite⟩

theorem lemma79CutoffTailMoment_eq_case3PositiveWhiteCount_of_tR?
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {n C R t : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (ht : tR? (lemma79CutoffTrace pointAt family C) R = some t) :
    lemma79CutoffTailMoment pointAt family n xi epsilon C R =
      Real.exp
        (-(taoSection7Case3PositiveWhiteCount
              (taoSection7Case3SourceCutoffPointW
                pointAt n xi epsilon C) t : ℝ) +
          epsilon * (R : ℝ)) := by
  rw [lemma79CutoffTailMoment_eq_exp_of_tR? ht]
  rw [lemma79CutoffWhiteCount_eq_case3PositiveWhiteCount]

noncomputable def lemma79CanonicalFSlackEvent
    (origin : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (C R Amarkov : ℕ) : Set (List TaoSection7RenewalPoint) :=
  {full |
    (10 : ℝ) ^ (Amarkov + 2) * Real.exp epsilon <
      lemma79CutoffTailMoment
        (lemma79HoldPathPointAt origin full)
        family n xi epsilon C R}

theorem lemma79CanonicalFSlackEvent_eq_native
    (origin : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (C R Amarkov : ℕ) :
    lemma79CanonicalFSlackEvent
        origin family n xi epsilon C R Amarkov =
      {full |
        (10 : ENNReal) ^ (Amarkov + 2) *
            ENNReal.ofReal (Real.exp epsilon) <
          lemma79HoldPathCutoffTailMomentENN
            origin family n xi epsilon C R full} := by
  ext full
  change
    (10 : ℝ) ^ (Amarkov + 2) * Real.exp epsilon <
        lemma79CutoffTailMoment
          (lemma79HoldPathPointAt origin full)
          family n xi epsilon C R ↔
      (10 : ENNReal) ^ (Amarkov + 2) *
          ENNReal.ofReal (Real.exp epsilon) <
        ENNReal.ofReal
          (lemma79CutoffTailMoment
            (lemma79HoldPathPointAt origin full)
            family n xi epsilon C R)
  have hpow :
      (10 : ENNReal) ^ (Amarkov + 2) =
        ENNReal.ofReal ((10 : ℝ) ^ (Amarkov + 2)) := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  rw [hpow]
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]

noncomputable def lemma79CanonicalSurviveWithinPEvent
    (origin : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (C R P : ℕ) : Set (List TaoSection7RenewalPoint) :=
  {full | ∃ t,
    tR? (lemma79CutoffTrace
      (lemma79HoldPathPointAt origin full) family C) R = some t ∧
      t < P}

theorem lemma79CanonicalLowWhite_inter_surviveWithinP_subset_fSlack
    (origin : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (C R P threshold Amarkov : ℕ)
    (hroom :
      (threshold : ℝ) + ((Amarkov + 2 : ℕ) : ℝ) * Real.log 10 +
          epsilon <
        epsilon * (R : ℝ)) :
    taoSection7Case3LowWhiteEvent
          (fun full => taoSection7Case3SourceCutoffPointW
            (lemma79HoldPathPointAt origin full) n xi epsilon C)
          P threshold ∩
        lemma79CanonicalSurviveWithinPEvent origin family C R P ⊆
      lemma79CanonicalFSlackEvent
        origin family n xi epsilon C R Amarkov := by
  intro full hfull
  rcases hfull.2 with ⟨t, ht, htP⟩
  by_contra hout
  have hnotCutoff :
      ¬ ((10 : ℝ) ^ (Amarkov + 2) * Real.exp epsilon <
        lemma79CutoffTailMoment
          (lemma79HoldPathPointAt origin full)
          family n xi epsilon C R) := by
    simpa [lemma79CanonicalFSlackEvent] using hout
  have hmomentLe :
      lemma79CutoffTailMoment
          (lemma79HoldPathPointAt origin full)
          family n xi epsilon C R ≤
        (10 : ℝ) ^ (Amarkov + 2) * Real.exp epsilon :=
    le_of_not_gt hnotCutoff
  have hmomentEq :=
    lemma79CutoffTailMoment_eq_case3PositiveWhiteCount_of_tR?
      (n := n) (xi := xi) (epsilon := epsilon) ht
  rw [hmomentEq] at hmomentLe
  have hpowExp :
      (10 : ℝ) ^ (Amarkov + 2) =
        Real.exp (((Amarkov + 2 : ℕ) : ℝ) * Real.log 10) := by
    calc
      (10 : ℝ) ^ (Amarkov + 2) =
          (Real.exp (Real.log 10)) ^ (Amarkov + 2) := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 10)]
      _ = Real.exp (((Amarkov + 2 : ℕ) : ℝ) * Real.log 10) :=
        (Real.exp_nat_mul (Real.log 10) (Amarkov + 2)).symm
  have hcutoffEq :
      (10 : ℝ) ^ (Amarkov + 2) * Real.exp epsilon =
        Real.exp
          (((Amarkov + 2 : ℕ) : ℝ) * Real.log 10 + epsilon) := by
    rw [hpowExp, ← Real.exp_add]
  rw [hcutoffEq] at hmomentLe
  have hargLe := Real.exp_le_exp.mp hmomentLe
  let W : ℕ -> Prop :=
    taoSection7Case3SourceCutoffPointW
      (lemma79HoldPathPointAt origin full) n xi epsilon C
  have hthresholdReal :
      (threshold : ℝ) <
        (taoSection7Case3PositiveWhiteCount W t : ℝ) := by
    dsimp [W] at hargLe ⊢
    linarith
  have hthreshold :
      threshold < taoSection7Case3PositiveWhiteCount W t := by
    exact_mod_cast hthresholdReal
  have hpositiveLe :
      taoSection7Case3PositiveWhiteCount W t ≤
        taoSection7Case3WindowWhiteCount W P :=
    taoSection7Case3_positiveWhiteCount_le_window W htP
  have hlow : taoSection7Case3WindowWhiteCount W P ≤ threshold := by
    simpa [taoSection7Case3LowWhiteEvent, taoSection7Case3LowWhite, W]
      using hfull.1
  omega

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.PMFExpectationThreeRegion
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

theorem taoSection7PMFExpectation_mono_of_support
    {Ω : Type*} (μ : PMF Ω) {F G : Ω → ℝ}
    (hFsum : Summable fun ω => (μ ω).toReal * F ω)
    (hGsum : Summable fun ω => (μ ω).toReal * G ω)
    (hFG : ∀ ω, μ ω ≠ 0 → F ω ≤ G ω) :
    taoSection7PMFExpectation μ F ≤ taoSection7PMFExpectation μ G := by
  have hpoint : ∀ ω, (μ ω).toReal * F ω ≤ (μ ω).toReal * G ω := by
    intro ω
    by_cases hμ : μ ω = 0
    · simp [hμ]
    · exact mul_le_mul_of_nonneg_left (hFG ω hμ) ENNReal.toReal_nonneg
  unfold taoSection7PMFExpectation
  exact hFsum.tsum_le_tsum hpoint hGsum

theorem taoSection7PMFExpectation_summable_and_le_of_support
    {Ω : Type*} (μ : PMF Ω) {F G : Ω → ℝ}
    (hF0 : ∀ ω, μ ω ≠ 0 → 0 ≤ F ω)
    (hFG : ∀ ω, μ ω ≠ 0 → F ω ≤ G ω)
    (hGsum : Summable fun ω => (μ ω).toReal * G ω) :
    Summable (fun ω => (μ ω).toReal * F ω) ∧
      taoSection7PMFExpectation μ F ≤ taoSection7PMFExpectation μ G := by
  have hnonneg : ∀ ω, 0 ≤ (μ ω).toReal * F ω := by
    intro ω
    by_cases hμ : μ ω = 0
    · simp [hμ]
    · exact mul_nonneg ENNReal.toReal_nonneg (hF0 ω hμ)
  have hpoint : ∀ ω, (μ ω).toReal * F ω ≤ (μ ω).toReal * G ω := by
    intro ω
    by_cases hμ : μ ω = 0
    · simp [hμ]
    · exact mul_le_mul_of_nonneg_left (hFG ω hμ) ENNReal.toReal_nonneg
  have hFsum : Summable fun ω => (μ ω).toReal * F ω :=
    Summable.of_nonneg_of_le hnonneg hpoint hGsum
  exact ⟨hFsum,
    taoSection7PMFExpectation_mono_of_support μ hFsum hGsum hFG⟩

theorem taoSection7PMFEventMass_ne_top
    {Ω : Type*} (μ : PMF Ω) (E : Set Ω) :
    μ.toOuterMeasure E ≠ ⊤ := by
  have huniv : μ.toOuterMeasure Set.univ = 1 :=
    (μ.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  calc
    μ.toOuterMeasure E ≤ μ.toOuterMeasure Set.univ :=
      μ.toOuterMeasure.mono (Set.subset_univ E)
    _ = 1 := huniv

theorem taoSection7PMFEventMass_le_add_of_support_cover
    {Ω : Type*} (μ : PMF Ω) {Middle E F : Set Ω}
    (hcover :
      ∀ ω, μ ω ≠ 0 → ω ∈ Middle → ω ∈ E ∪ F) :
    μ.toOuterMeasure Middle ≤
      μ.toOuterMeasure E + μ.toOuterMeasure F := by
  calc
    μ.toOuterMeasure Middle ≤ μ.toOuterMeasure (E ∪ F) := by
      apply μ.toOuterMeasure_mono
      intro ω hω
      exact hcover ω ((μ.mem_support_iff ω).1 hω.2) hω.1
    _ ≤ μ.toOuterMeasure E + μ.toOuterMeasure F :=
      MeasureTheory.measure_union_le E F

theorem taoSection7PMFEventMass_mono
    {Ω : Type*} (μ : PMF Ω) {E E' : Set Ω} (hEE' : E ⊆ E') :
    (μ.toOuterMeasure E).toReal ≤ (μ.toOuterMeasure E').toReal :=
  ENNReal.toReal_mono (taoSection7PMFEventMass_ne_top μ E')
    (μ.toOuterMeasure.mono hEE')

theorem taoSection7PMFEventMass_le_one
    {Ω : Type*} (μ : PMF Ω) (E : Set Ω) :
    (μ.toOuterMeasure E).toReal ≤ 1 := by
  have hmono := taoSection7PMFEventMass_mono μ (Set.subset_univ E)
  have huniv : μ.toOuterMeasure Set.univ = 1 :=
    (μ.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
  simpa [huniv] using hmono

theorem taoSection7PMFExpectation_summable_and_le_threeRegion
    {Ω : Type*} (μ : PMF Ω) (Bad Low : Set Ω) (F : Ω → ℝ)
    {badCap lowCap goodCap : ℝ}
    (_hbadCap0 : 0 ≤ badCap) (_hlowCap0 : 0 ≤ lowCap)
    (_hgoodCap0 : 0 ≤ goodCap)
    (hF0 : ∀ ω, μ ω ≠ 0 → 0 ≤ F ω)
    (hbad : ∀ ω, μ ω ≠ 0 → ω ∈ Bad → F ω ≤ badCap)
    (hlow : ∀ ω, μ ω ≠ 0 → ω ∉ Bad → ω ∈ Low → F ω ≤ lowCap)
    (hgood : ∀ ω, μ ω ≠ 0 → ω ∉ Bad → ω ∉ Low → F ω ≤ goodCap) :
    Summable (fun ω => (μ ω).toReal * F ω) ∧
      taoSection7PMFExpectation μ F ≤
        badCap * (μ.toOuterMeasure Bad).toReal +
          lowCap * (μ.toOuterMeasure (Badᶜ ∩ Low)).toReal +
            goodCap * (μ.toOuterMeasure ((Bad ∪ Low)ᶜ)).toReal := by
  classical
  let mass : Ω → ℝ := fun ω => (μ ω).toReal
  let badMass : Ω → ℝ := Bad.indicator mass
  let lowMass : Ω → ℝ := (Badᶜ ∩ Low).indicator mass
  let goodMass : Ω → ℝ := ((Bad ∪ Low)ᶜ).indicator mass
  let cap : Ω → ℝ := fun ω =>
    badCap * Bad.indicator (fun _ => (1 : ℝ)) ω +
      lowCap * (Badᶜ ∩ Low).indicator (fun _ => (1 : ℝ)) ω +
        goodCap * ((Bad ∪ Low)ᶜ).indicator (fun _ => (1 : ℝ)) ω
  let major : Ω → ℝ := fun ω =>
    badCap * badMass ω + lowCap * lowMass ω + goodCap * goodMass ω
  have hmassSum : Summable mass := by
    simpa [mass] using ENNReal.summable_toReal μ.tsum_coe_ne_top
  have hbadMassSum : Summable badMass := by
    simpa [badMass] using hmassSum.indicator Bad
  have hlowMassSum : Summable lowMass := by
    simpa [lowMass] using hmassSum.indicator (Badᶜ ∩ Low)
  have hgoodMassSum : Summable goodMass := by
    simpa [goodMass] using hmassSum.indicator ((Bad ∪ Low)ᶜ)
  have hbadTermSum : Summable fun ω => badCap * badMass ω :=
    hbadMassSum.mul_left badCap
  have hlowTermSum : Summable fun ω => lowCap * lowMass ω :=
    hlowMassSum.mul_left lowCap
  have hgoodTermSum : Summable fun ω => goodCap * goodMass ω :=
    hgoodMassSum.mul_left goodCap
  have hmajorSum : Summable major := by
    dsimp [major]
    exact (hbadTermSum.add hlowTermSum).add hgoodTermSum
  have hweightedCap : ∀ ω, mass ω * cap ω = major ω := by
    intro ω
    by_cases hBad : ω ∈ Bad <;> by_cases hLow : ω ∈ Low <;>
      simp [mass, badMass, lowMass, goodMass, cap, major, hBad, hLow] <;> ring
  have hcapSum : Summable fun ω => (μ ω).toReal * cap ω := by
    refine hmajorSum.congr ?_
    intro ω
    simpa [mass] using (hweightedCap ω).symm
  have hFcap : ∀ ω, μ ω ≠ 0 → F ω ≤ cap ω := by
    intro ω hμ
    by_cases hBad : ω ∈ Bad
    · simpa [cap, hBad] using hbad ω hμ hBad
    · by_cases hLow : ω ∈ Low
      · simpa [cap, hBad, hLow] using hlow ω hμ hBad hLow
      · simpa [cap, hBad, hLow] using hgood ω hμ hBad hLow
  have hmono := taoSection7PMFExpectation_summable_and_le_of_support
    μ hF0 hFcap hcapSum
  have hcapExpectation :
      taoSection7PMFExpectation μ cap =
        badCap * (μ.toOuterMeasure Bad).toReal +
          lowCap * (μ.toOuterMeasure (Badᶜ ∩ Low)).toReal +
            goodCap * (μ.toOuterMeasure ((Bad ∪ Low)ᶜ)).toReal := by
    unfold taoSection7PMFExpectation
    change (∑' ω, mass ω * cap ω) = _
    calc
      (∑' ω, mass ω * cap ω) = ∑' ω, major ω :=
        tsum_congr hweightedCap
      _ = (∑' ω, badCap * badMass ω) +
          (∑' ω, lowCap * lowMass ω) +
            ∑' ω, goodCap * goodMass ω := by
        dsimp [major]
        rw [(hbadTermSum.add hlowTermSum).tsum_add hgoodTermSum,
          hbadTermSum.tsum_add hlowTermSum]
      _ = badCap * (∑' ω, badMass ω) +
          lowCap * (∑' ω, lowMass ω) +
            goodCap * (∑' ω, goodMass ω) := by
        rw [tsum_mul_left, tsum_mul_left, tsum_mul_left]
      _ = badCap * (μ.toOuterMeasure Bad).toReal +
          lowCap * (μ.toOuterMeasure (Badᶜ ∩ Low)).toReal +
            goodCap * (μ.toOuterMeasure ((Bad ∪ Low)ᶜ)).toReal := by
        simp only [badMass, lowMass, goodMass, mass]
        rw [← pmf_eventMass_toReal_eq_tsum_indicator,
          ← pmf_eventMass_toReal_eq_tsum_indicator,
          ← pmf_eventMass_toReal_eq_tsum_indicator]
  exact ⟨hmono.1, hmono.2.trans_eq hcapExpectation⟩

theorem taoSection7PMFExpectation_zeroSafe_closeout
    {Ω : Type*} (μ : PMF Ω) {payload weight : Ω → ℝ} {c : ℝ}
    (hc : 0 ≤ c)
    (hpayload0 : ∀ ω, μ ω ≠ 0 → 0 ≤ payload ω)
    (hsumWeight : Summable fun ω => (μ ω).toReal * weight ω)
    (hdom : ∀ ω, μ ω ≠ 0 → payload ω ≤ c * weight ω)
    (hweight_le_one : taoSection7PMFExpectation μ weight ≤ 1) :
    Summable (fun ω => (μ ω).toReal * payload ω) ∧
      taoSection7PMFExpectation μ payload ≤ c := by
  have hscaledSum :
      Summable fun ω => (μ ω).toReal * (c * weight ω) := by
    refine (hsumWeight.mul_left c).congr ?_
    intro ω
    ring
  have hmono := taoSection7PMFExpectation_summable_and_le_of_support
    μ hpayload0 hdom hscaledSum
  have hscale :
      taoSection7PMFExpectation μ (fun ω => c * weight ω) =
        c * taoSection7PMFExpectation μ weight := by
    unfold taoSection7PMFExpectation
    calc
      (∑' ω, (μ ω).toReal * (c * weight ω)) =
          ∑' ω, c * ((μ ω).toReal * weight ω) := by
        apply tsum_congr
        intro ω
        ring
      _ = c * ∑' ω, (μ ω).toReal * weight ω := by rw [tsum_mul_left]
  refine ⟨hmono.1, hmono.2.trans ?_⟩
  calc
    taoSection7PMFExpectation μ (fun ω => c * weight ω) =
        c * taoSection7PMFExpectation μ weight := hscale
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hweight_le_one hc
    _ = c := mul_one c

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Outer754HorizontalFactor
section
namespace Erdos1135

namespace Tao

noncomputable section

def taoSection7Case3Outer754LargeHorizontalEvent
    {Omega : Type*} (Jtot : Omega -> ℕ) (m : ℕ) : Set Omega :=
  {omega | 9 * m <= 10 * Jtot omega}

noncomputable def taoSection7Case3Outer754HorizontalScalar
    (A m Jtot : ℕ) : ℝ :=
  (((max (1 - (Jtot : ℝ) / (m : ℝ)) ((m : ℝ)⁻¹)) ^ A)⁻¹)

noncomputable def taoSection7Case3Outer754HorizontalFactor
    {Omega : Type*} (A m : ℕ) (Jtot : Omega -> ℕ) : Omega -> ℝ :=
  fun omega => taoSection7Case3Outer754HorizontalScalar A m (Jtot omega)

theorem taoSection7Case3Outer754HorizontalFactor_nonneg
    {Omega : Type*} {A m : ℕ} {Jtot : Omega -> ℕ} :
    ∀ omega : Omega,
      0 <= taoSection7Case3Outer754HorizontalFactor A m Jtot omega := by
  intro omega
  unfold taoSection7Case3Outer754HorizontalFactor
    taoSection7Case3Outer754HorizontalScalar
  positivity

theorem taoSection7Case3Outer754HorizontalFactor_le_m_pow
    {Omega : Type*} {A m : ℕ} {Jtot : Omega -> ℕ}
    (hm : 1 <= m) :
    ∀ omega : Omega,
      taoSection7Case3Outer754HorizontalFactor A m Jtot omega <=
        (m : ℝ) ^ A := by
  intro omega
  unfold taoSection7Case3Outer754HorizontalFactor
    taoSection7Case3Outer754HorizontalScalar
  let x : ℝ := max (1 - (Jtot omega : ℝ) / (m : ℝ)) ((m : ℝ)⁻¹)
  have hmpos_nat : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hmpos_nat
  have hminv_pos : 0 < ((m : ℝ)⁻¹) := inv_pos.mpr hmpos
  have hbase_lb : ((m : ℝ)⁻¹) <= x := by
    dsimp [x]
    exact le_max_right _ _
  have hbase_pos : 0 < x := lt_of_lt_of_le hminv_pos hbase_lb
  have hinv_le : x⁻¹ <= (m : ℝ) := by
    have h := (inv_le_inv₀ hbase_pos hminv_pos).mpr hbase_lb
    simpa using h
  have hinv_nonneg : 0 <= x⁻¹ := inv_nonneg.mpr (le_of_lt hbase_pos)
  calc
    (x ^ A)⁻¹ = x⁻¹ ^ A := by rw [inv_pow]
    _ <= (m : ℝ) ^ A := pow_le_pow_left₀ hinv_nonneg hinv_le A

theorem taoSection7Case3Outer754HorizontalFactor_le_ten_pow_of_not_largeHorizontal
    {Omega : Type*} {A m : ℕ} {Jtot : Omega -> ℕ}
    (hm : 1 <= m) :
    ∀ omega : Omega,
      omega ∉ taoSection7Case3Outer754LargeHorizontalEvent Jtot m ->
        taoSection7Case3Outer754HorizontalFactor A m Jtot omega <=
          (10 : ℝ) ^ A := by
  intro omega hnot
  unfold taoSection7Case3Outer754HorizontalFactor
    taoSection7Case3Outer754HorizontalScalar
  let x : ℝ := max (1 - (Jtot omega : ℝ) / (m : ℝ)) ((m : ℝ)⁻¹)
  have hmpos_nat : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hmpos_nat
  have hnot_le : ¬ 9 * m <= 10 * Jtot omega := by
    simpa [taoSection7Case3Outer754LargeHorizontalEvent] using hnot
  have hnat_lt : 10 * Jtot omega < 9 * m := Nat.lt_of_not_ge hnot_le
  have hreal_lt : (10 : ℝ) * (Jtot omega : ℝ) < 9 * (m : ℝ) := by
    exact_mod_cast hnat_lt
  have hdiv_lt : (Jtot omega : ℝ) / (m : ℝ) < (9 : ℝ) / 10 := by
    rw [div_lt_iff₀' hmpos]
    nlinarith
  have hbase_lb : (1 / 10 : ℝ) <= x := by
    dsimp [x]
    apply le_max_of_le_left
    nlinarith
  have hbase_pos : 0 < x :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10) hbase_lb
  have hinv_le : x⁻¹ <= (10 : ℝ) := by
    have h :=
      (inv_le_inv₀ hbase_pos (by norm_num : (0 : ℝ) < 1 / 10)).mpr hbase_lb
    norm_num at h
    exact h
  have hinv_nonneg : 0 <= x⁻¹ := inv_nonneg.mpr (le_of_lt hbase_pos)
  calc
    (x ^ A)⁻¹ = x⁻¹ ^ A := by rw [inv_pow]
    _ <= (10 : ℝ) ^ A := pow_le_pow_left₀ hinv_nonneg hinv_le A

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Outer754SourceWeight
section
namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoSection7Case3Outer754ExponentialFactor
    {Ω : Type*} (epsilon : ℝ) (whiteCount : Ω → ℕ) : Ω → ℝ :=
  fun ω => Real.exp (-(epsilon ^ 3) * (whiteCount ω : ℝ))

noncomputable def taoSection7Case3Outer754SourceExponentialFactor
    {Ω : Type*} (P : ℕ) (epsilon : ℝ)
    (W : Ω → ℕ → Prop) [∀ ω, DecidablePred (W ω)] : Ω → ℝ :=
  taoSection7Case3Outer754ExponentialFactor epsilon
    (fun ω => taoSection7Case3WindowWhiteCount (W ω) P)

noncomputable def taoSection7Case3Outer754SourceWeight
    {Ω : Type*} (A m P : ℕ) (epsilon : ℝ)
    (Jtot : Ω → ℕ)
    (W : Ω → ℕ → Prop) [∀ ω, DecidablePred (W ω)] : Ω → ℝ :=
  fun ω =>
    taoSection7Case3Outer754SourceExponentialFactor P epsilon W ω *
      taoSection7Case3Outer754HorizontalFactor A m Jtot ω

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79EndpointFreshCoordinates
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79EndpointFresh_pathPoint_eq_relativeEndpoint
    (entry : TaoSection7RenewalPoint) (endpoint : ℕ × ℤ)
    (fresh : List TaoSection7RenewalPoint) (P : ℕ) :
    taoSection7RenewalPathPoint
        (lemma77RenewalPointOfRelativeEndpoint entry endpoint) fresh P =
      lemma77RenewalPointOfRelativeEndpoint entry
        (endpoint.1 + lemma77HoldPrefixHorizontalDelta P fresh,
          endpoint.2 + lemma77HoldPrefixVerticalIncrement entry P fresh) := by
  let origin := lemma77RenewalPointOfRelativeEndpoint entry endpoint
  have hvertical :
      lemma77HoldPrefixVerticalIncrement origin P fresh =
        lemma77HoldPrefixVerticalIncrement entry P fresh :=
    lemma77HoldPrefixVerticalIncrement_start_eq origin entry P fresh
  have hpath_l :
      (taoSection7RenewalPathPoint origin fresh P).l =
        origin.l + lemma77HoldPrefixVerticalIncrement origin P fresh := by
    change (taoSection7RenewalPathPoint origin fresh P).l =
      origin.l +
        ((taoSection7RenewalPathPoint origin fresh P).l - origin.l)
    omega
  change taoSection7RenewalPathPoint origin fresh P = _
  apply TaoSection7RenewalPoint.ext
  · apply PNat.eq
    rw [lemma77RenewalPathPoint_j_eq_start_add_horizontalDelta]
    simp only [origin, lemma77RenewalPointOfRelativeEndpoint_j]
    omega
  · rw [hpath_l, hvertical]
    simp only [origin, lemma77RenewalPointOfRelativeEndpoint_l]
    omega

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79EndpointFreshLaw
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

noncomputable def lemma79CanonicalEndpointFreshPMF
    (J : ℕ) (entry : TaoSection7RenewalPoint) (gap : ℕ) :
    PMF ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
  (lemma77CanonicalFirstPassageEndpointPMF entry gap).bind fun endpoint =>
    (taoSection7HoldListPMF J).map fun fresh => (endpoint, fresh)

theorem lemma79CanonicalEndpointFreshPMF_apply
    (J : ℕ) (entry : TaoSection7RenewalPoint) (gap : ℕ)
    (endpoint : ℕ × ℤ) (fresh : List TaoSection7RenewalPoint) :
    lemma79CanonicalEndpointFreshPMF J entry gap (endpoint, fresh) =
      lemma77CanonicalFirstPassageEndpointPMF entry gap endpoint *
        taoSection7HoldListPMF J fresh := by
  unfold lemma79CanonicalEndpointFreshPMF
  exact lemma79_prefixFreshTail_bind_apply
    (lemma77CanonicalFirstPassageEndpointPMF entry gap)
    (taoSection7HoldListPMF J) endpoint fresh

theorem lemma79CanonicalEndpointFreshPMF_nonzero_support
    {J : ℕ} {entry : TaoSection7RenewalPoint} {gap : ℕ}
    {endpoint : ℕ × ℤ} {fresh : List TaoSection7RenewalPoint}
    (hne :
      lemma79CanonicalEndpointFreshPMF J entry gap (endpoint, fresh) ≠ 0) :
    0 < endpoint.1 ∧ (gap : ℤ) < endpoint.2 ∧ fresh.length = J := by
  rcases endpoint with ⟨r, ell⟩
  have hprod :
      lemma77CanonicalFirstPassageEndpointPMF entry gap (r, ell) *
          taoSection7HoldListPMF J fresh ≠ 0 := by
    rw [← lemma79CanonicalEndpointFreshPMF_apply]
    exact hne
  have hendpoint :
      lemma77CanonicalFirstPassageEndpointPMF entry gap (r, ell) ≠ 0 :=
    left_ne_zero_of_mul hprod
  have hfresh : taoSection7HoldListPMF J fresh ≠ 0 :=
    right_ne_zero_of_mul hprod
  have hendpointSupport :=
    lemma77CanonicalFirstPassageEndpointPMF_nonzero_support hendpoint
  have hlength : fresh.length = J := by
    by_contra hlength
    exact hfresh
      (taoSection7HoldListPMF_apply_eq_zero_of_length_ne J fresh hlength)
  exact ⟨hendpointSupport.1, hendpointSupport.2, hlength⟩

theorem lemma79CanonicalEndpointFreshPMF_horizontalAdvance_pos
    {J P : ℕ} {entry : TaoSection7RenewalPoint} {gap : ℕ}
    {endpoint : ℕ × ℤ} {fresh : List TaoSection7RenewalPoint}
    (hne :
      lemma79CanonicalEndpointFreshPMF J entry gap (endpoint, fresh) ≠ 0) :
    0 < endpoint.1 + lemma77HoldPrefixHorizontalDelta P fresh :=
  Nat.add_pos_left
    (lemma79CanonicalEndpointFreshPMF_nonzero_support hne).1 _

theorem lemma79CanonicalEndpointFreshPMF_all_R
    (L : ℕ)
    (hlocalizedMass : ∀ start s,
      (1 / 2 : ℝ) ≤
        ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
          (lemma77CanonicalLocalizedEndpointEvent s L)).toReal)
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (hcollar :
      taoSection7Case2HorizontalCollar L ^ 2 + (L : ℝ) ^ 2 ≤
        taoSection7TriangleSeparation epsilon ^ 2)
    (entry : TaoSection7RenewalPoint) (gap R : ℕ) :
    lemma79PMFENNExpectation
        (lemma79CanonicalEndpointFreshPMF (n / 2) entry gap)
        (fun pair =>
          lemma79HoldPathCutoffTailMomentENN
            (lemma77RenewalPointOfRelativeEndpoint entry pair.1)
            (taoSection7CanonicalTriangleFamily hxi hscalar)
            n xi epsilon (n / 2) R pair.2) ≤
      ENNReal.ofReal (Real.exp epsilon) := by
  unfold lemma79CanonicalEndpointFreshPMF
  let C := ENNReal.ofReal (Real.exp epsilon)
  let future : (ℕ × ℤ) → List TaoSection7RenewalPoint → ENNReal :=
    fun endpoint fresh =>
      lemma79HoldPathCutoffTailMomentENN
        (lemma77RenewalPointOfRelativeEndpoint entry endpoint)
        (taoSection7CanonicalTriangleFamily hxi hscalar)
        n xi epsilon (n / 2) R fresh
  have htower := lemma79_pmfENNExpectation_bind_pair_prefix_mul_le
    (lemma77CanonicalFirstPassageEndpointPMF entry gap)
    (taoSection7HoldListPMF (n / 2))
    (fun _ => (1 : ENNReal)) future C
    (fun endpoint => by
      simpa [future, C] using
        (lemma79_canonical_all_R L hlocalizedMass hxi hscalar hcollar R
          (lemma77RenewalPointOfRelativeEndpoint entry endpoint)))
  have hconstant :
      lemma79PMFENNExpectation
          (lemma77CanonicalFirstPassageEndpointPMF entry gap)
          (fun _ => (1 : ENNReal) * C) ≤ C := by
    apply lemma79PMFENNExpectation_le_const
    intro endpoint
    simp
  exact (by simpa [future, C] using htower.trans hconstant)

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QmHorizontalNormalization
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem taoSection7Case1InvPow_eq_inv_m_pow_mul_outer754HorizontalScalar
    (A m : ℕ) (r : ℕ+) (hm : 1 <= m) :
    taoSection7Case1InvPow A m r =
      ((m : ℝ) ^ A)⁻¹ *
        taoSection7Case3Outer754HorizontalScalar A m (r : ℕ) := by
  have hmposNat : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hmposNat
  by_cases hrm : (r : ℕ) < m
  · have hsub : 1 <= m - (r : ℕ) := by omega
    have hsubposNat : 0 < m - (r : ℕ) := by omega
    have hsubpos : 0 < (((m - (r : ℕ) : ℕ) : ℝ)) := by
      exact_mod_cast hsubposNat
    have hbase :
        1 - (r : ℝ) / (m : ℝ) =
          ((m - (r : ℕ) : ℕ) : ℝ) / (m : ℝ) := by
      rw [Nat.cast_sub hrm.le]
      field_simp [hmpos.ne']
    have hfloor :
        (m : ℝ)⁻¹ <= 1 - (r : ℝ) / (m : ℝ) := by
      rw [hbase, inv_eq_one_div]
      exact (div_le_div_iff_of_pos_right hmpos).2 (by
        exact_mod_cast hsub)
    have hmax :
        max (1 - (r : ℝ) / (m : ℝ)) ((m : ℝ)⁻¹) =
          ((m - (r : ℕ) : ℕ) : ℝ) / (m : ℝ) := by
      rw [max_eq_left hfloor, hbase]
    unfold taoSection7Case1InvPow
      taoSection7Case3Outer754HorizontalScalar
    rw [max_eq_left hsub, hmax, ← inv_pow, ← inv_pow, ← mul_pow]
    apply congrArg (fun x : ℝ => x ^ A)
    field_simp [hmpos.ne', hsubpos.ne']
  · have hmr : m <= (r : ℕ) := by omega
    have hnatMax : max (m - (r : ℕ)) 1 = 1 := by omega
    have hratio : (1 : ℝ) <= (r : ℝ) / (m : ℝ) := by
      apply (le_div_iff₀ hmpos).2
      simpa using (show (m : ℝ) <= (r : ℝ) by exact_mod_cast hmr)
    have hfloor :
        1 - (r : ℝ) / (m : ℝ) <= (m : ℝ)⁻¹ :=
      (sub_nonpos.mpr hratio).trans (inv_nonneg.mpr hmpos.le)
    unfold taoSection7Case1InvPow
      taoSection7Case3Outer754HorizontalScalar
    rw [hnatMax, max_eq_right hfloor]
    norm_num only [Nat.cast_one, inv_one, one_pow]
    rw [← inv_pow, ← inv_pow, inv_inv, ← mul_pow,
      inv_mul_cancel₀ hmpos.ne', one_pow]

theorem taoSection7SourceActualQ_horizontalAdvance_le_normalized
    {Omega : Type*} {n A m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 <= epsilon) (hm : 1 <= m)
    {start : TaoSection7RenewalPoint}
    (hstart : taoSection7QmBoundary (n / 2) m start)
    (endpoint : Omega -> TaoSection7RenewalPoint)
    (Jtot : Omega -> ℕ) (omega : Omega)
    (hJtot : 1 <= Jtot omega)
    (hendpoint_j :
      ((endpoint omega).j : ℕ) = (start.j : ℕ) + Jtot omega) :
    taoSection7SourceActualQ n xi epsilon (endpoint omega) <=
      ((m : ℝ) ^ A)⁻¹ *
          taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon *
        taoSection7Case3Outer754HorizontalFactor A m Jtot omega := by
  let r : ℕ+ := ⟨Jtot omega, hJtot⟩
  let h : TaoSection7RenewalPoint :=
    { j := r, l := (endpoint omega).l - start.l }
  have hendpoint : endpoint omega = start + h := by
    apply TaoSection7RenewalPoint.ext
    · apply PNat.eq
      exact hendpoint_j
    · simp [h]
  have hQ := taoSection7SourceActualQ_add_hold_le_case1InvPow_mul_qmPrev
    (n := n) (A := A) (m := m) (xi := xi) (epsilon := epsilon)
    hepsilon hstart h
  have hnormalize :=
    taoSection7Case1InvPow_eq_inv_m_pow_mul_outer754HorizontalScalar
      A m r hm
  rw [hendpoint]
  calc
    taoSection7SourceActualQ n xi epsilon (start + h) <=
        taoSection7Case1InvPow A m r *
          taoSection7SourceActualQmAtCutoff
            n A (m - 1) xi epsilon := by
      simpa [h] using hQ
    _ = ((m : ℝ) ^ A)⁻¹ *
          taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon *
        taoSection7Case3Outer754HorizontalFactor A m Jtot omega := by
      rw [hnormalize]
      unfold taoSection7Case3Outer754HorizontalFactor
      dsimp [r]
      ring

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshDomain
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

def lemma79EndpointFreshOrigin
    (entry : TaoSection7RenewalPoint)
    (atom : (ℕ × ℤ) × List TaoSection7RenewalPoint) :
    TaoSection7RenewalPoint :=
  lemma77RenewalPointOfRelativeEndpoint entry atom.1

def lemma79EndpointFreshHorizontalAdvance
    (P : ℕ) (atom : (ℕ × ℤ) × List TaoSection7RenewalPoint) : ℕ :=
  atom.1.1 + lemma77HoldPrefixHorizontalDelta P atom.2

def lemma79EndpointFreshPointAt
    (entry : TaoSection7RenewalPoint)
    (atom : (ℕ × ℤ) × List TaoSection7RenewalPoint)
    (p : ℕ) : TaoSection7Point :=
  (taoSection7RenewalPathPoint
    (lemma79EndpointFreshOrigin entry atom) atom.2 p).toPoint

theorem lemma79CanonicalEndpointFreshPMF_actualQ_at_le_normalized
    {n A m P J : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 <= epsilon) (hm : 1 <= m)
    {entry : TaoSection7RenewalPoint} {gap : ℕ}
    {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint}
    (hboundary : taoSection7QmBoundary (n / 2) m entry)
    (hne : lemma79CanonicalEndpointFreshPMF J entry gap atom ≠ 0) :
    taoSection7SourceActualQ n xi epsilon
        (taoSection7RenewalPathPoint
          (lemma79EndpointFreshOrigin entry atom) atom.2 P) <=
      ((m : ℝ) ^ A)⁻¹ *
          taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon *
        taoSection7Case3Outer754HorizontalFactor A m
          (lemma79EndpointFreshHorizontalAdvance P) atom := by
  let endpointAt :
      ((ℕ × ℤ) × List TaoSection7RenewalPoint) ->
        TaoSection7RenewalPoint :=
    fun z => taoSection7RenewalPathPoint
      (lemma79EndpointFreshOrigin entry z) z.2 P
  have hJtot : 1 <= lemma79EndpointFreshHorizontalAdvance P atom :=
    lemma79CanonicalEndpointFreshPMF_horizontalAdvance_pos hne
  have hendpoint_j :
      ((endpointAt atom).j : ℕ) =
        (entry.j : ℕ) + lemma79EndpointFreshHorizontalAdvance P atom := by
    rw [lemma77RenewalPathPoint_j_eq_start_add_horizontalDelta]
    simp [lemma79EndpointFreshOrigin,
      lemma79EndpointFreshHorizontalAdvance]
    omega
  simpa [endpointAt] using
    (taoSection7SourceActualQ_horizontalAdvance_le_normalized
      (Omega := (ℕ × ℤ) × List TaoSection7RenewalPoint)
      hepsilon hm hboundary endpointAt
      (lemma79EndpointFreshHorizontalAdvance P) atom hJtot hendpoint_j)

theorem lemma79EndpointFreshPrefix_sourceDomain_of_not_largeHorizontal
    {n m P Jtot : ℕ}
    {entry : TaoSection7RenewalPoint}
    (hboundary : taoSection7QmBoundary (n / 2) m entry)
    (hnotLarge : ¬ 9 * m <= 10 * Jtot)
    (endpoint : ℕ × ℤ)
    (fresh : List TaoSection7RenewalPoint)
    (hprefix :
      ∀ p, p <= P ->
        endpoint.1 + lemma77HoldPrefixHorizontalDelta p fresh <= Jtot) :
    ∀ p, p <= P ->
      taoSection7SourcePointInDomain (n / 2)
        (taoSection7RenewalPathPoint
          (lemma77RenewalPointOfRelativeEndpoint entry endpoint)
          fresh p).toPoint := by
  intro p hp
  have hJtot_lt_m : Jtot < m := by omega
  have hprefix_p := hprefix p hp
  unfold taoSection7SourcePointInDomain
  change
    ((taoSection7RenewalPathPoint
      (lemma77RenewalPointOfRelativeEndpoint entry endpoint)
      fresh p).j : ℕ) <= n / 2
  rw [lemma77RenewalPathPoint_j_eq_start_add_horizontalDelta]
  rw [lemma77RenewalPointOfRelativeEndpoint_j]
  unfold taoSection7QmBoundary at hboundary
  omega

theorem lemma79CanonicalEndpointFreshPMF_sourceDomain_of_not_largeHorizontal
    {n m P J : ℕ}
    {entry : TaoSection7RenewalPoint} {gap : ℕ}
    {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint}
    (hboundary : taoSection7QmBoundary (n / 2) m entry)
    (hPJ : P <= J)
    (hne : lemma79CanonicalEndpointFreshPMF J entry gap atom ≠ 0)
    (hnotLarge :
      atom ∉ taoSection7Case3Outer754LargeHorizontalEvent
        (lemma79EndpointFreshHorizontalAdvance P) m) :
    P <= atom.2.length ∧
      ∀ p, p <= P ->
        taoSection7SourcePointInDomain (n / 2)
          (lemma79EndpointFreshPointAt entry atom p) := by
  have hlength :=
    (lemma79CanonicalEndpointFreshPMF_nonzero_support hne).2.2
  have hP_length : P <= atom.2.length := by omega
  have hnot :
      ¬ 9 * m <=
        10 * lemma79EndpointFreshHorizontalAdvance P atom := by
    simpa [taoSection7Case3Outer754LargeHorizontalEvent] using hnotLarge
  have hprefix : ∀ p, p <= P ->
      atom.1.1 + lemma77HoldPrefixHorizontalDelta p atom.2 <=
        lemma79EndpointFreshHorizontalAdvance P atom := by
    intro p hp
    have hmono := lemma79HoldPathPoint_j_mono
      (lemma79EndpointFreshOrigin entry atom) atom.2 hp
    change
      ((taoSection7RenewalPathPoint
        (lemma79EndpointFreshOrigin entry atom) atom.2 p).j : ℕ) <=
      ((taoSection7RenewalPathPoint
        (lemma79EndpointFreshOrigin entry atom) atom.2 P).j : ℕ) at hmono
    rw [lemma77RenewalPathPoint_j_eq_start_add_horizontalDelta,
      lemma77RenewalPathPoint_j_eq_start_add_horizontalDelta] at hmono
    simp only [lemma79EndpointFreshOrigin,
      lemma77RenewalPointOfRelativeEndpoint_j] at hmono
    simpa [lemma79EndpointFreshHorizontalAdvance] using hmono
  refine ⟨hP_length, ?_⟩
  simpa [lemma79EndpointFreshPointAt, lemma79EndpointFreshOrigin] using
    (lemma79EndpointFreshPrefix_sourceDomain_of_not_largeHorizontal
      hboundary hnot atom.1 atom.2 hprefix)

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end
