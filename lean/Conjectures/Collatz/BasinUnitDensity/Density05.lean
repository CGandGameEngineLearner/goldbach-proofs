import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Conjectures.Collatz.BasinUnitDensity.Density04

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Fourier.Section7SChiActualQ
section
open scoped BigOperators Topology

namespace Erdos1135

namespace Tao

private theorem taoSection7HoldPointOfPrefix_length_eq_sourceHitPoint
    (pre : List ℕ) :
    taoSection7HoldPointOfPrefix pre.length pre =
      taoSection7SourceHitPoint (1 : ℕ+) 0 pre := by
  apply TaoSection7RenewalPoint.ext
  · apply Subtype.ext
    change pre.length + 1 = 1 + pre.length
    omega
  · simp [taoSection7HoldPointOfPrefix, taoSection7HoldTerminalSum,
      taoSection7SourceHitPoint]

private theorem taoSection7HoldPointOfPrefix_length_eq_increment
    (pre : List ℕ) :
    taoSection7HoldPointOfPrefix pre.length pre =
      taoSection7HoldIncrementOfPrefix pre := by
  apply TaoSection7RenewalPoint.ext
  · apply Subtype.ext
    change pre.length + 1 = 1 + pre.length
    omega
  · simp [taoSection7HoldPointOfPrefix, taoSection7HoldTerminalSum,
      taoSection7HoldIncrementOfPrefix]

private theorem taoSection7HoldSourcePrefixPMF_toReal_ne_zero_support
    {m : ℕ} {pre : List ℕ}
    (h : (taoSection7HoldSourcePrefixPMF (m, pre)).toReal ≠ 0) :
    m = pre.length ∧ taoSection7NoThree pre := by
  have hinner :
      (taoSection7PascalPrimeSourceListPMF m pre).toReal ≠ 0 := by
    intro hzero
    rw [taoSection7HoldSourcePrefixPMF_apply_toReal, hzero, mul_zero] at h
    exact h rfl
  have hpmf : taoSection7PascalPrimeSourceListPMF m pre ≠ 0 := by
    intro hzero
    rw [hzero] at hinner
    exact hinner rfl
  have hlen : m = pre.length := by
    by_contra hne
    exact hpmf (taoSection7PascalPrimeSourceListPMF_apply_eq_zero_of_length_ne
      m pre (fun hlen => hne hlen.symm))
  exact ⟨hlen,
    taoSection7PascalPrimeSourceListPMF_apply_ne_zero_noThree hpmf⟩

private theorem taoSection7HoldSourcePrefixListPMF_toReal_ne_zero_support
    {N : ℕ} {xs : List (ℕ × List ℕ)}
    (h : (taoSection7HoldSourcePrefixListPMF N xs).toReal ≠ 0) :
    xs.length = N ∧
      ∀ x ∈ xs, x.1 = x.2.length ∧ taoSection7NoThree x.2 := by
  have hlen : xs.length = N := by
    by_contra hne
    have hzero := taoSection7HoldSourcePrefixListPMF_apply_eq_zero_of_length_ne
      N xs hne
    rw [hzero] at h
    exact h rfl
  refine ⟨hlen, ?_⟩
  induction N generalizing xs with
  | zero =>
      have hnil : xs = [] := by simpa using hlen
      subst xs
      simp
  | succ N ih =>
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
          have hprod :
              (taoSection7HoldSourcePrefixPMF x).toReal *
                  (taoSection7HoldSourcePrefixListPMF N xs).toReal ≠ 0 := by
            simpa [taoSection7HoldSourcePrefixListPMF_succ_apply_cons,
              ENNReal.toReal_mul] using h
          have hhead : (taoSection7HoldSourcePrefixPMF x).toReal ≠ 0 := by
            intro hzero
            exact hprod (by rw [hzero, zero_mul])
          have htail :
              (taoSection7HoldSourcePrefixListPMF N xs).toReal ≠ 0 := by
            intro hzero
            exact hprod (by rw [hzero, mul_zero])
          have hlenTail : xs.length = N := by simpa using hlen
          have hsTail := ih htail hlenTail
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact taoSection7HoldSourcePrefixPMF_toReal_ne_zero_support hhead
          · exact hsTail y hy

private theorem taoSection7HoldPoint_map_eq_increments_of_supported
    (xs : List (ℕ × List ℕ))
    (hsupp : ∀ x ∈ xs, x.1 = x.2.length) :
    xs.map (fun x => taoSection7HoldPointOfPrefix x.1 x.2) =
      taoSection7HoldIncrementsOfPrefixes (xs.map Prod.snd) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := hsupp x (by simp)
      have htail : ∀ y ∈ xs, y.1 = y.2.length := by
        intro y hy
        exact hsupp y (by simp [hy])
      rw [List.map_cons, taoSection7HoldIncrementsOfPrefixes]
      simp only [List.map_cons]
      rw [ih htail]
      congr 1
      rcases x with ⟨m, pre⟩
      rw [hx]
      exact taoSection7HoldPointOfPrefix_length_eq_increment pre

private noncomputable def taoSection7RealizedHoldListQFinite
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop) :
    List TaoSection7RenewalPoint → ℝ
  | [] => 0
  | p :: hs => taoSection7QFinite epsilon W p hs

private theorem taoSection7RealizedHoldListQFinite_nonneg
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop) :
    ∀ hs, 0 ≤ taoSection7RealizedHoldListQFinite epsilon W hs
  | [] => by simp [taoSection7RealizedHoldListQFinite]
  | p :: hs => taoSection7QFinite_nonneg epsilon W p hs

private theorem taoSection7RealizedHoldListQFinite_le_one
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint → Prop) :
    ∀ hs, taoSection7RealizedHoldListQFinite epsilon W hs ≤ 1
  | [] => by simp [taoSection7RealizedHoldListQFinite]
  | p :: hs => taoSection7QFinite_le_one hepsilon W p hs

private theorem taoSection7PascalExpectation_eq_sourceHistoryExpectation
    (n : ℕ) (xi : ZMod (3 ^ n)) :
    (∑' bs : List ℕ,
      (taoSection7PascalSourceListPMF (n / 2) bs).toReal *
        taoSection7FactorProduct
          (taoSection7SourceFThreeFactor n xi) bs) =
      ∑' xs : List (ℕ × List ℕ),
        (taoSection7HoldSourcePrefixListPMF (n / 2) xs).toReal *
          taoSection7FactorProduct
            (taoSection7SourceFThreeFactor n xi)
            (taoSection7RawPrefixOfHoldBlocks (n / 2) xs) := by
  have htransport := pmf_map_weighted_tsum_toReal_eq_of_bounded01
    (taoSection7HoldSourcePrefixListPMF (n / 2))
    (taoSection7RawPrefixOfHoldBlocks (n / 2))
    (taoSection7FactorProduct (taoSection7SourceFThreeFactor n xi))
    (fun bs => taoSection7FactorProductFrom_nonneg
      (taoSection7SourceFThreeFactor_nonneg n xi) 1 0 bs)
    (fun bs => taoSection7FactorProduct_le_one
      (taoSection7SourceFThreeFactor_nonneg n xi)
      (taoSection7SourceFThreeFactor_le_one n xi) bs)
  rw [taoSection7HoldSourcePrefixListPMF_map_rawPrefix_self] at htransport
  exact htransport.2.2

private theorem taoSection7SourceHistory_weighted_factor_le_realizedQFinite
    (n : ℕ) (xi : ZMod (3 ^ n)) {epsilon : ℝ}
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1)
    (hJ : 0 < n / 2) (xs : List (ℕ × List ℕ)) :
    (taoSection7HoldSourcePrefixListPMF (n / 2) xs).toReal *
        taoSection7FactorProduct (taoSection7SourceFThreeFactor n xi)
          (taoSection7RawPrefixOfHoldBlocks (n / 2) xs) ≤
      (taoSection7HoldSourcePrefixListPMF (n / 2) xs).toReal *
        taoSection7RealizedHoldListQFinite epsilon
          (taoSection7SourceActualW n xi epsilon)
          (xs.map fun x => taoSection7HoldPointOfPrefix x.1 x.2) := by
  by_cases hmass :
      (taoSection7HoldSourcePrefixListPMF (n / 2) xs).toReal = 0
  · simp [hmass]
  · have hsupp :=
      taoSection7HoldSourcePrefixListPMF_toReal_ne_zero_support hmass
    cases xs with
    | nil =>
        have hzero : n / 2 = 0 := by simpa using hsupp.1.symm
        exact (Nat.ne_of_gt hJ hzero).elim
    | cons x tail =>
        rcases x with ⟨m, pre⟩
        have hhead := hsupp.2 (m, pre) (by simp)
        have htail :
            ∀ y ∈ tail, y.1 = y.2.length ∧ taoSection7NoThree y.2 := by
          intro y hy
          exact hsupp.2 y (by simp [hy])
        have hmap :
            tail.map (fun y => taoSection7HoldPointOfPrefix y.1 y.2) =
              taoSection7HoldIncrementsOfPrefixes (tail.map Prod.snd) := by
          exact taoSection7HoldPoint_map_eq_increments_of_supported tail
            (fun y hy => (htail y hy).1)
        have hm : m = pre.length := by simpa using hhead.1
        subst m
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        change
          taoSection7FactorProduct (taoSection7SourceFThreeFactor n xi)
              ((taoSection7SourceBlocks
                (pre :: tail.map Prod.snd)).take (n / 2)) ≤ _
        simp only [List.map_cons, taoSection7RealizedHoldListQFinite]
        rw [taoSection7HoldPointOfPrefix_length_eq_sourceHitPoint pre, hmap]
        exact
          taoSection7SourceFThreeFactorProduct_take_sourceBlocks_le_qfinite_cutoff
            n xi (n / 2) hepsilon0 hepsilon1 pre (tail.map Prod.snd)
            hhead.2 (by
              intro q hq
              rcases List.mem_map.mp hq with ⟨y, hy, rfl⟩
              exact (htail y hy).2)

private theorem taoSection7SourceHistoryExpectation_le_holdListQFinite
    (n : ℕ) (xi : ZMod (3 ^ n)) {epsilon : ℝ}
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1)
    (hJ : 0 < n / 2) :
    (∑' xs : List (ℕ × List ℕ),
      (taoSection7HoldSourcePrefixListPMF (n / 2) xs).toReal *
        taoSection7FactorProduct (taoSection7SourceFThreeFactor n xi)
          (taoSection7RawPrefixOfHoldBlocks (n / 2) xs)) ≤
      ∑' hs : List TaoSection7RenewalPoint,
        (taoSection7HoldListPMF (n / 2) hs).toReal *
          taoSection7RealizedHoldListQFinite epsilon
            (taoSection7SourceActualW n xi epsilon) hs := by
  have hraw := pmf_map_weighted_tsum_toReal_eq_of_bounded01
    (taoSection7HoldSourcePrefixListPMF (n / 2))
    (taoSection7RawPrefixOfHoldBlocks (n / 2))
    (taoSection7FactorProduct (taoSection7SourceFThreeFactor n xi))
    (fun bs => taoSection7FactorProductFrom_nonneg
      (taoSection7SourceFThreeFactor_nonneg n xi) 1 0 bs)
    (fun bs => taoSection7FactorProduct_le_one
      (taoSection7SourceFThreeFactor_nonneg n xi)
      (taoSection7SourceFThreeFactor_le_one n xi) bs)
  rw [taoSection7HoldSourcePrefixListPMF_map_rawPrefix_self] at hraw
  have hhold := pmf_map_weighted_tsum_toReal_eq_of_bounded01
    (taoSection7HoldSourcePrefixListPMF (n / 2))
    (fun xs => xs.map fun x => taoSection7HoldPointOfPrefix x.1 x.2)
    (taoSection7RealizedHoldListQFinite epsilon
      (taoSection7SourceActualW n xi epsilon))
    (taoSection7RealizedHoldListQFinite_nonneg epsilon _)
    (taoSection7RealizedHoldListQFinite_le_one hepsilon0 _)
  rw [taoSection7HoldSourcePrefixListPMF_map_holdPoint_eq] at hhold
  calc
    _ ≤ ∑' xs : List (ℕ × List ℕ),
        (taoSection7HoldSourcePrefixListPMF (n / 2) xs).toReal *
          taoSection7RealizedHoldListQFinite epsilon
            (taoSection7SourceActualW n xi epsilon)
            (xs.map fun x => taoSection7HoldPointOfPrefix x.1 x.2) :=
      hraw.2.1.tsum_le_tsum
        (taoSection7SourceHistory_weighted_factor_le_realizedQFinite
          n xi hepsilon0 hepsilon1 hJ) hhold.2.1
    _ = _ := hhold.2.2.symm

private theorem taoSection7HoldListRealizedQFiniteExpectation_eq_terminalApprox
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) (K : ℕ)
    (W : TaoSection7RenewalPoint → Prop) :
    (∑' hs : List TaoSection7RenewalPoint,
      (taoSection7HoldListPMF (K + 1) hs).toReal *
        taoSection7RealizedHoldListQFinite epsilon W hs) =
      taoSection7HoldExpectationFull
        (fun p => taoSection7QFiniteTerminalOneApprox K epsilon W p) := by
  have hnil :
      (taoSection7HoldListPMF (K + 1) ([] : List TaoSection7RenewalPoint)).toReal *
          taoSection7RealizedHoldListQFinite epsilon W [] = 0 := by
    simp [taoSection7RealizedHoldListQFinite]
  have hmass :
      Summable fun x : TaoSection7RenewalPoint × List TaoSection7RenewalPoint =>
        (taoSection7HoldPMF x.1).toReal *
          (taoSection7HoldListPMF K x.2).toReal :=
    taoSection7HoldPMF_mul_holdListPMF_summable_toReal K
  have hsum :
      Summable fun x : TaoSection7RenewalPoint × List TaoSection7RenewalPoint =>
        (taoSection7HoldPMF x.1).toReal *
          (taoSection7HoldListPMF K x.2).toReal *
          taoSection7QFinite epsilon W x.1 x.2 := by
    refine Summable.of_norm_bounded hmass ?_
    intro x
    have hm0 : 0 ≤ (taoSection7HoldPMF x.1).toReal *
        (taoSection7HoldListPMF K x.2).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hq0 : 0 ≤ taoSection7QFinite epsilon W x.1 x.2 :=
      taoSection7QFinite_nonneg epsilon W x.1 x.2
    have hq1 : taoSection7QFinite epsilon W x.1 x.2 ≤ 1 :=
      taoSection7QFinite_le_one hepsilon W x.1 x.2
    have hqabs : |taoSection7QFinite epsilon W x.1 x.2| ≤ 1 := by
      rw [abs_of_nonneg hq0]
      exact hq1
    calc
      ‖(taoSection7HoldPMF x.1).toReal *
          (taoSection7HoldListPMF K x.2).toReal *
          taoSection7QFinite epsilon W x.1 x.2‖ =
          ((taoSection7HoldPMF x.1).toReal *
            (taoSection7HoldListPMF K x.2).toReal) *
            |taoSection7QFinite epsilon W x.1 x.2| := by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm0]
      _ ≤ ((taoSection7HoldPMF x.1).toReal *
            (taoSection7HoldListPMF K x.2).toReal) * 1 := by
              exact mul_le_mul_of_nonneg_left hqabs hm0
      _ = (taoSection7HoldPMF x.1).toReal *
            (taoSection7HoldListPMF K x.2).toReal := by ring
  have hfiber :
      ∀ p : TaoSection7RenewalPoint,
        Summable fun hs : List TaoSection7RenewalPoint =>
          (taoSection7HoldPMF p).toReal *
            (taoSection7HoldListPMF K hs).toReal *
            taoSection7QFinite epsilon W p hs := by
    intro p
    have hinner := taoSection7QFiniteTerminalOneApprox_summable
      (K := K) hepsilon W p
    simpa [mul_assoc] using hinner.mul_left (taoSection7HoldPMF p).toReal
  calc
    (∑' hs : List TaoSection7RenewalPoint,
      (taoSection7HoldListPMF (K + 1) hs).toReal *
        taoSection7RealizedHoldListQFinite epsilon W hs) =
        ∑' x : TaoSection7RenewalPoint × List TaoSection7RenewalPoint,
          (taoSection7HoldListPMF (K + 1) (x.1 :: x.2)).toReal *
            taoSection7RealizedHoldListQFinite epsilon W (x.1 :: x.2) := by
          exact taoSection7_tsum_list_eq_tsum_cons_of_nil_zero hnil
    _ = ∑' x : TaoSection7RenewalPoint × List TaoSection7RenewalPoint,
        (taoSection7HoldPMF x.1).toReal *
          (taoSection7HoldListPMF K x.2).toReal *
          taoSection7QFinite epsilon W x.1 x.2 := by
          apply tsum_congr
          intro x
          rw [taoSection7HoldListPMF_succ_apply_cons, ENNReal.toReal_mul]
          rfl
    _ = ∑' p : TaoSection7RenewalPoint,
        (taoSection7HoldPMF p).toReal *
          (∑' hs : List TaoSection7RenewalPoint,
            (taoSection7HoldListPMF K hs).toReal *
              taoSection7QFinite epsilon W p hs) := by
          rw [Summable.tsum_prod' hsum hfiber]
          apply tsum_congr
          intro p
          simpa [mul_assoc] using
            (tsum_mul_left
              (a := (taoSection7HoldPMF p).toReal)
              (f := fun hs : List TaoSection7RenewalPoint =>
                (taoSection7HoldListPMF K hs).toReal *
                  taoSection7QFinite epsilon W p hs))
    _ = taoSection7HoldExpectationFull
        (fun p => taoSection7QFiniteTerminalOneApprox K epsilon W p) := rfl

theorem norm_taoSection7SChi_le_holdExpectation_sourceActualQ
    (n : ℕ) (xi : ZMod (3 ^ n))
    {epsilon : ℝ} (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1) :
    ‖taoSection7SChi n xi‖ ≤
      taoSection7HoldExpectationFull
        (taoSection7SourceActualQ n xi epsilon) := by
  calc
    ‖taoSection7SChi n xi‖ ≤
        ∑' bs : List ℕ,
          (taoSection7PascalSourceListPMF (n / 2) bs).toReal *
            taoSection7FactorProduct
              (taoSection7SourceFThreeFactor n xi) bs :=
      norm_taoSection7SChi_le_pascalSource_expectation n xi
    _ ≤ taoSection7HoldExpectationFull
        (taoSection7SourceActualQ n xi epsilon) := by
      by_cases hJ0 : n / 2 = 0
      · have hraw :
            (∑' bs : List ℕ,
              (taoSection7PascalSourceListPMF (n / 2) bs).toReal *
                taoSection7FactorProduct
                  (taoSection7SourceFThreeFactor n xi) bs) = 1 := by
          rw [hJ0, tsum_eq_single ([] : List ℕ)]
          · simp [taoSection7PascalSourceListPMF,
              taoSection7FactorProduct, taoSection7FactorProductFrom]
          · intro bs hbs
            cases bs with
            | nil => exact (hbs rfl).elim
            | cons b bs =>
                simp [taoSection7PascalSourceListPMF]
        have hQ :
            taoSection7SourceActualQ n xi epsilon =
              fun _p : TaoSection7RenewalPoint => 1 := by
          funext p
          apply taoSection7SourceActualQ_eq_one_of_cutoff_lt hepsilon0
          rw [hJ0]
          exact p.j.property
        rw [hraw, hQ]
        unfold taoSection7HoldExpectationFull
        simpa using (le_of_eq taoSection7HoldPMF_tsum_toReal.symm)
      · have hJ : 0 < n / 2 := Nat.pos_of_ne_zero hJ0
        obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero hJ0
        calc
          (∑' bs : List ℕ,
              (taoSection7PascalSourceListPMF (n / 2) bs).toReal *
                taoSection7FactorProduct
                  (taoSection7SourceFThreeFactor n xi) bs) =
              ∑' xs : List (ℕ × List ℕ),
                (taoSection7HoldSourcePrefixListPMF (n / 2) xs).toReal *
                  taoSection7FactorProduct
                    (taoSection7SourceFThreeFactor n xi)
                    (taoSection7RawPrefixOfHoldBlocks (n / 2) xs) :=
            taoSection7PascalExpectation_eq_sourceHistoryExpectation n xi
          _ ≤ ∑' hs : List TaoSection7RenewalPoint,
                (taoSection7HoldListPMF (n / 2) hs).toReal *
                  taoSection7RealizedHoldListQFinite epsilon
                    (taoSection7SourceActualW n xi epsilon) hs :=
            taoSection7SourceHistoryExpectation_le_holdListQFinite
              n xi hepsilon0 hepsilon1 hJ
          _ = taoSection7HoldExpectationFull
                (fun p =>
                  taoSection7QFiniteTerminalOneApprox K epsilon
                    (taoSection7SourceActualW n xi epsilon) p) := by
            rw [hK]
            exact taoSection7HoldListRealizedQFiniteExpectation_eq_terminalApprox
              hepsilon0 K (taoSection7SourceActualW n xi epsilon)
          _ = taoSection7HoldExpectationFull
                (taoSection7SourceActualQ n xi epsilon) := by
            unfold taoSection7HoldExpectationFull
            apply tsum_congr
            intro p
            rw [taoSection7SourceActualQ_eq_terminalOneApprox_of_le
              hepsilon0 p K (by
                calc
                  n / 2 = K + 1 := hK
                  _ ≤ (p.j : ℕ) + K := by
                    simpa [Nat.add_comm] using!
                      Nat.add_le_add_right p.j.property K)]

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Probability.FullL1
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

theorem taoPMF_summable_toReal {α : Type*} (p : PMF α) :
    Summable fun a : α => (p a).toReal := by
  refine ENNReal.summable_toReal ?_
  rw [PMF.tsum_coe p]
  norm_num

theorem pmfOuterMass_toReal_eq_tsum_indicator
    {α : Type*} (p : PMF α) (E : Set α) :
    (p.toOuterMeasure E).toReal =
      ∑' a : α, E.indicator (fun a => (p a).toReal) a := by
  classical
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro a
    by_cases h : a ∈ E <;> simp [Set.indicator, h]
  · intro a
    by_cases h : a ∈ E <;>
      simp [Set.indicator, h, PMF.apply_ne_top p a]

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Probability.Geom2ListProjectivity
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem geom2PNatListPMF_map_take_low_eq (r L : ℕ) :
    (geom2PNatListPMF (r + L)).map (fun as => as.take r) =
      geom2PNatListPMF r := by
  induction r with
  | zero =>
      rw [Nat.zero_add]
      change PMF.map (fun as : List ℕ+ => as.take 0)
          (geom2PNatListPMF L) = PMF.pure []
      exact PMF.map_const (geom2PNatListPMF L) ([] : List ℕ+)
  | succ r ih =>
      rw [Nat.succ_add]
      change PMF.map (fun as : List ℕ+ => as.take (r + 1))
          (geom2PNat.bind fun a =>
            (geom2PNatListPMF (r + L)).map fun as => a :: as) =
        geom2PNat.bind fun a =>
          (geom2PNatListPMF r).map fun as => a :: as
      rw [PMF.map_bind]
      congr
      funext a
      calc
        PMF.map (fun as : List ℕ+ => as.take (r + 1))
            (PMF.map (fun as : List ℕ+ => a :: as)
              (geom2PNatListPMF (r + L))) =
          PMF.map
              ((fun as : List ℕ+ => as.take (r + 1)) ∘
                (fun as : List ℕ+ => a :: as))
              (geom2PNatListPMF (r + L)) := by
            rw [PMF.map_comp]
        _ = PMF.map (fun as : List ℕ+ => a :: as.take r)
              (geom2PNatListPMF (r + L)) := by
            apply congrArg (fun f => PMF.map f (geom2PNatListPMF (r + L)))
            funext as
            rw [Function.comp_apply]
            rw [List.take_cons (Nat.succ_pos r)]
            simp
        _ = PMF.map ((fun as : List ℕ+ => a :: as) ∘
              (fun as : List ℕ+ => as.take r))
              (geom2PNatListPMF (r + L)) := rfl
        _ = PMF.map (fun as : List ℕ+ => a :: as)
              (PMF.map (fun as : List ℕ+ => as.take r)
                (geom2PNatListPMF (r + L))) := by
            rw [← PMF.map_comp]
        _ = PMF.map (fun as : List ℕ+ => a :: as)
              (geom2PNatListPMF r) := by rw [ih]

theorem geom2PNatListPMF_map_take_drop_low_eq (K N : ℕ) :
    (geom2PNatListPMF (K + N)).map
        (fun full => (full.take K, full.drop K)) =
      (geom2PNatListPMF K).bind fun pre =>
        (geom2PNatListPMF N).map fun future => (pre, future) := by
  induction K with
  | zero =>
      rw [Nat.zero_add]
      change
        (geom2PNatListPMF N).map
            (fun full => (full.take 0, full.drop 0)) =
          (PMF.pure []).bind fun pre =>
            (geom2PNatListPMF N).map fun future => (pre, future)
      rw [PMF.pure_bind]
      apply congrArg (fun f => (geom2PNatListPMF N).map f)
      funext full
      simp
  | succ K ih =>
      rw [Nat.succ_add]
      change
        (geom2PNat.bind fun h =>
            (geom2PNatListPMF (K + N)).map fun hs => h :: hs).map
            (fun full => (full.take (K + 1), full.drop (K + 1))) =
          (geom2PNat.bind fun h =>
            (geom2PNatListPMF K).map fun hs => h :: hs).bind fun pre =>
              (geom2PNatListPMF N).map fun future => (pre, future)
      rw [PMF.map_bind, PMF.bind_bind]
      congr
      funext h
      calc
        ((geom2PNatListPMF (K + N)).map fun hs => h :: hs).map
            (fun full => (full.take (K + 1), full.drop (K + 1))) =
            (geom2PNatListPMF (K + N)).map
              (fun hs => (h :: hs.take K, hs.drop K)) := by
                rw [PMF.map_comp]
                apply congrArg
                  (fun f => (geom2PNatListPMF (K + N)).map f)
                funext hs
                simp [Function.comp_apply]
        _ = ((geom2PNatListPMF (K + N)).map
              (fun hs => (hs.take K, hs.drop K))).map
              (fun pair => (h :: pair.1, pair.2)) := by
                rw [PMF.map_comp]
                apply congrArg
                  (fun f => (geom2PNatListPMF (K + N)).map f)
                funext hs
                rfl
        _ = ((geom2PNatListPMF K).bind fun pre =>
              (geom2PNatListPMF N).map fun future =>
                (pre, future)).map
              (fun pair => (h :: pair.1, pair.2)) := by rw [ih]
        _ = (geom2PNatListPMF K).bind fun pre =>
              (geom2PNatListPMF N).map fun future =>
                (h :: pre, future) := by
                rw [PMF.map_bind]
                congr
                funext pre
                rw [PMF.map_comp]
                apply congrArg
                  (fun f => (geom2PNatListPMF N).map f)
                funext future
                rfl
        _ = ((geom2PNatListPMF K).map fun pre => h :: pre).bind
              (fun pre =>
                (geom2PNatListPMF N).map fun future =>
                  (pre, future)) := by
                rw [PMF.bind_map]
                rfl

theorem geom2PNatListPMF_map_drop_low_eq (K N : ℕ) :
    (geom2PNatListPMF (K + N)).map (fun full => full.drop K) =
      geom2PNatListPMF N := by
  calc
    (geom2PNatListPMF (K + N)).map (fun full => full.drop K) =
        ((geom2PNatListPMF (K + N)).map
          (fun full => (full.take K, full.drop K))).map Prod.snd := by
            rw [PMF.map_comp]
            rfl
    _ = ((geom2PNatListPMF K).bind fun pre =>
          (geom2PNatListPMF N).map fun future => (pre, future)).map
        Prod.snd := by
      rw [geom2PNatListPMF_map_take_drop_low_eq]
    _ = (geom2PNatListPMF K).bind (fun _ => geom2PNatListPMF N) := by
      rw [PMF.map_bind]
      apply congrArg (PMF.bind (geom2PNatListPMF K))
      funext pre
      rw [PMF.map_comp]
      simpa [Function.comp_def] using!
        (PMF.map_id (geom2PNatListPMF N))
    _ = geom2PNatListPMF N := PMF.bind_const _ _

theorem geom2PNatListPMF_map_take_low_eq_of_le
    {r T : ℕ} (h : r ≤ T) :
    (geom2PNatListPMF T).map (fun as => as.take r) =
      geom2PNatListPMF r := by
  simpa [Nat.add_sub_of_le h] using
    (geom2PNatListPMF_map_take_low_eq r (T - r))

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.OffsetInjectivity
section
namespace Erdos1135

namespace Tao

def taoOffsetNum : List ℕ+ → ℕ
  | [] => 0
  | a :: as => 3 ^ as.length + 2 ^ (a : ℕ) * taoOffsetNum as

theorem taoOffsetNum_odd_cons (a : ℕ+) (as : List ℕ+) :
    Odd (taoOffsetNum (a :: as)) := by
  have h3 : Odd (3 ^ as.length) := Odd.pow (by norm_num : Odd 3)
  have h2 : Even (2 ^ (a : ℕ) * taoOffsetNum as) := by
    have ha : 0 < (a : ℕ) := a.2
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha) with ⟨k, hk⟩
    refine ⟨2 ^ k * taoOffsetNum as, ?_⟩
    rw [hk, pow_succ, Nat.mul_assoc]
    ring_nf
  simpa [taoOffsetNum] using h3.add_even h2

theorem taoOffsetList_eq_num_div (as : List ℕ+) :
    taoOffsetList as =
      (taoOffsetNum as : ℚ) / (2 : ℚ) ^ taoTupleWeight as := by
  induction as with
  | nil =>
      simp [taoOffsetList, taoOffsetNum, taoTupleWeight]
  | cons a as ih =>
      simp [taoOffsetList, taoOffsetNum, taoTupleWeight, ih, pow_add]
      field_simp [pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)]

theorem pow_weight_mul_taoOffsetList_eq_num (as : List ℕ+) :
    (2 : ℚ) ^ taoTupleWeight as * taoOffsetList as = taoOffsetNum as := by
  rw [taoOffsetList_eq_num_div]
  field_simp [pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)]

theorem factorization_two_pow_mul_odd {a m : ℕ} (hm : Odd m) :
    (2 ^ a * m).factorization 2 = a := by
  have hm_ne : m ≠ 0 := by
    exact Nat.ne_of_gt hm.pos
  have hpow_ne : 2 ^ a ≠ 0 := by
    exact pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)
  have hnot_dvd : ¬ 2 ∣ m := by
    simpa [even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr hm)
  have hmfac : m.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnot_dvd
  rw [Nat.factorization_mul hpow_ne hm_ne]
  rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2)]
  simp [hmfac]

theorem two_pow_mul_odd_cancel {a b m n : ℕ}
    (hm : Odd m) (hn : Odd n) (h : 2 ^ a * m = 2 ^ b * n) :
    a = b ∧ m = n := by
  have ha_eq : a = b := by
    calc
      a = (2 ^ a * m).factorization 2 := by
        rw [factorization_two_pow_mul_odd hm]
      _ = (2 ^ b * n).factorization 2 := by rw [h]
      _ = b := by
        rw [factorization_two_pow_mul_odd hn]
  refine ⟨ha_eq, ?_⟩
  subst b
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < (2 : ℕ)) a) h

theorem taoOffsetNum_injective_of_length_weight {as bs : List ℕ+}
    (hlen : as.length = bs.length)
    (hweight : taoTupleWeight as = taoTupleWeight bs)
    (hnum : taoOffsetNum as = taoOffsetNum bs) :
    as = bs := by
  induction as generalizing bs with
  | nil =>
      cases bs with
      | nil => rfl
      | cons b bs =>
          simp at hlen
  | cons a as ih =>
      cases bs with
      | nil =>
          simp at hlen
      | cons b bs =>
          have htail_len : as.length = bs.length := Nat.succ.inj hlen
          have hnum_expanded :
              3 ^ as.length + 2 ^ (a : ℕ) * taoOffsetNum as =
                3 ^ bs.length + 2 ^ (b : ℕ) * taoOffsetNum bs := by
            simpa [taoOffsetNum] using hnum
          have hmul :
              2 ^ (a : ℕ) * taoOffsetNum as =
                2 ^ (b : ℕ) * taoOffsetNum bs := by
            have hsame :
                3 ^ as.length + 2 ^ (a : ℕ) * taoOffsetNum as =
                  3 ^ as.length + 2 ^ (b : ℕ) * taoOffsetNum bs := by
              simpa [htail_len] using hnum_expanded
            exact Nat.add_left_cancel_iff.mp hsame
          cases as with
          | nil =>
              cases bs with
              | nil =>
                  have hab_nat : (a : ℕ) = (b : ℕ) := by
                    simpa [taoTupleWeight] using hweight
                  exact congrArg (fun x : ℕ+ => [x]) (Subtype.ext hab_nat)
              | cons b' bs' =>
                  simp at htail_len
          | cons a' as' =>
              cases bs with
              | nil =>
                  simp at htail_len
              | cons b' bs' =>
                  rcases two_pow_mul_odd_cancel
                      (taoOffsetNum_odd_cons a' as')
                      (taoOffsetNum_odd_cons b' bs') hmul with
                    ⟨hab_nat, htail_num⟩
                  have htail_weight :
                      taoTupleWeight (a' :: as') = taoTupleWeight (b' :: bs') := by
                    simpa [taoTupleWeight, hab_nat] using hweight
                  have htail_eq :
                      a' :: as' = b' :: bs' :=
                    ih (bs := b' :: bs') htail_len htail_weight htail_num
                  have hab : a = b := Subtype.ext hab_nat
                  simp [hab, htail_eq]

theorem taoOffsetList_injective_of_length {as bs : List ℕ+}
    (hlen : as.length = bs.length)
    (h : taoOffsetList as = taoOffsetList bs) :
    as = bs := by
  induction as generalizing bs with
  | nil =>
      cases bs with
      | nil => rfl
      | cons b bs =>
          simp at hlen
  | cons a as ih =>
      cases bs with
      | nil =>
          simp at hlen
      | cons b bs =>
          have hdiv :
              (taoOffsetNum (a :: as) : ℚ) /
                  (2 : ℚ) ^ taoTupleWeight (a :: as) =
                (taoOffsetNum (b :: bs) : ℚ) /
                  (2 : ℚ) ^ taoTupleWeight (b :: bs) := by
            simpa [taoOffsetList_eq_num_div] using h
          have hcrossQ :
              (taoOffsetNum (a :: as) : ℚ) *
                  (2 : ℚ) ^ taoTupleWeight (b :: bs) =
                (taoOffsetNum (b :: bs) : ℚ) *
                  (2 : ℚ) ^ taoTupleWeight (a :: as) := by
            have hden_a :
                (2 : ℚ) ^ taoTupleWeight (a :: as) ≠ 0 :=
              pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)
            have hden_b :
                (2 : ℚ) ^ taoTupleWeight (b :: bs) ≠ 0 :=
              pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)
            field_simp [hden_a, hden_b] at hdiv
            simpa [mul_comm, mul_left_comm, mul_assoc] using hdiv
          have hcrossNat :
              taoOffsetNum (a :: as) * 2 ^ taoTupleWeight (b :: bs) =
                taoOffsetNum (b :: bs) * 2 ^ taoTupleWeight (a :: as) := by
            exact_mod_cast hcrossQ
          have hpowCross :
              2 ^ taoTupleWeight (b :: bs) * taoOffsetNum (a :: as) =
                2 ^ taoTupleWeight (a :: as) * taoOffsetNum (b :: bs) := by
            simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hcrossNat
          rcases two_pow_mul_odd_cancel
              (taoOffsetNum_odd_cons a as)
              (taoOffsetNum_odd_cons b bs) hpowCross with
            ⟨hweight_sym, hnum⟩
          exact taoOffsetNum_injective_of_length_weight hlen hweight_sym.symm hnum

theorem taoLemma62_offset_injective {as bs : List ℕ+}
    (hlen : as.length = bs.length)
    (h : taoOffsetList as = taoOffsetList bs) :
    as = bs :=
  taoOffsetList_injective_of_length hlen h

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.AffineReverse
section
namespace Erdos1135

namespace Tao

@[simp] theorem taoTupleWeight_nil : taoTupleWeight [] = 0 := by
  rfl

@[simp] theorem taoTupleWeight_cons (a : ℕ+) (as : List ℕ+) :
    taoTupleWeight (a :: as) = (a : ℕ) + taoTupleWeight as := by
  simp [taoTupleWeight]

theorem taoTupleWeight_reverse (as : List ℕ+) :
    taoTupleWeight as.reverse = taoTupleWeight as := by
  unfold taoTupleWeight
  simp only [List.map_eq_flatMap]
  induction as with
  | nil => simp
  | cons a as ih =>
      simp [List.reverse_cons, List.flatMap_append, Nat.add_comm]
      simpa [List.map_eq_flatMap] using ih

theorem taoTupleWeight_append (xs ys : List ℕ+) :
    taoTupleWeight (xs ++ ys) = taoTupleWeight xs + taoTupleWeight ys := by
  simp [taoTupleWeight, List.map_append]

theorem taoOffsetList_append (xs ys : List ℕ+) :
    taoOffsetList (xs ++ ys) =
      ((3 : ℚ) ^ ys.length / (2 : ℚ) ^ taoTupleWeight ys) *
        taoOffsetList xs + taoOffsetList ys := by
  induction xs with
  | nil => simp [taoOffsetList]
  | cons a xs ih =>
      rw [List.cons_append, taoOffsetList, ih]
      rw [taoOffsetList]
      have h2y : (2 : ℚ) ^ taoTupleWeight ys ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      have h2x : (2 : ℚ) ^ taoTupleWeight xs ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      have h2a : (2 : ℚ) ^ (a : ℕ) ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      simp [taoTupleWeight, List.map_append, List.length_append, pow_add]
      field_simp [h2y, h2x, h2a]
      ring

theorem taoOffsetList_reverse_cons (a : ℕ+) (as : List ℕ+) :
    taoOffsetList (a :: as).reverse =
      ((1 : ℚ) + 3 * taoOffsetList as.reverse) / (2 : ℚ) ^ (a : ℕ) := by
  rw [List.reverse_cons, taoOffsetList_append]
  simp [taoOffsetList, taoTupleWeight]
  ring

theorem taoOffsetNum_append (xs ys : List ℕ+) :
    taoOffsetNum (xs ++ ys) =
      3 ^ ys.length * taoOffsetNum xs +
        2 ^ taoTupleWeight xs * taoOffsetNum ys := by
  induction xs with
  | nil => simp [taoOffsetNum, taoTupleWeight]
  | cons a xs ih =>
      simp [taoOffsetNum, taoTupleWeight, ih, List.length_append, pow_add]
      ring_nf

theorem taoOffsetNum_reverse_cons (a : ℕ+) (as : List ℕ+) :
    taoOffsetNum (a :: as).reverse =
      2 ^ taoTupleWeight as + 3 * taoOffsetNum as.reverse := by
  rw [List.reverse_cons, taoOffsetNum_append]
  simp [taoOffsetNum, taoTupleWeight_reverse, Nat.add_comm]

private noncomputable def affineReverseTwoUnit (n : ℕ) :
    (ZMod (3 ^ n))ˣ :=
  ZMod.unitOfCoprime 2
    (Nat.Coprime.pow_right n (by decide : Nat.Coprime 2 3))

private theorem affineReverseTwoUnit_coe (n : ℕ) :
    (affineReverseTwoUnit n : ZMod (3 ^ n)) = 2 := by
  simp [affineReverseTwoUnit]

theorem taoZModThreePow_inv_two_pow_add (n a b : ℕ) :
    (((2 : ZMod (3 ^ n)) ^ (a + b))⁻¹) =
      (((2 : ZMod (3 ^ n)) ^ a)⁻¹) *
        (((2 : ZMod (3 ^ n)) ^ b)⁻¹) := by
  calc
    (((2 : ZMod (3 ^ n)) ^ (a + b))⁻¹) =
        (((((affineReverseTwoUnit n) ^ (a + b) :
          (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n)))⁻¹) := by
            simp [affineReverseTwoUnit_coe]
    _ = (((((affineReverseTwoUnit n) ^ (a + b))⁻¹ :
          (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n))) := by
            rw [ZMod.inv_coe_unit]
    _ = (((((affineReverseTwoUnit n) ^ a)⁻¹ *
          ((affineReverseTwoUnit n) ^ b)⁻¹ : (ZMod (3 ^ n))ˣ) :
          ZMod (3 ^ n))) := by
            congr 1
            rw [pow_add]
            simp [mul_comm]
    _ = (((2 : ZMod (3 ^ n)) ^ a)⁻¹) *
          (((2 : ZMod (3 ^ n)) ^ b)⁻¹) := by
            rw [Units.val_mul, ← ZMod.inv_coe_unit, ← ZMod.inv_coe_unit]
            simp [affineReverseTwoUnit_coe]

theorem taoZModThreePow_inv_two_pow_mul (n a : ℕ) :
    (((2 : ZMod (3 ^ n)) ^ a)⁻¹) *
        ((2 : ZMod (3 ^ n)) ^ a) = 1 := by
  let u : (ZMod (3 ^ n))ˣ := (affineReverseTwoUnit n) ^ a
  have hu : (u : ZMod (3 ^ n)) = (2 : ZMod (3 ^ n)) ^ a := by
    simp [u, affineReverseTwoUnit_coe]
  rw [← hu, ZMod.inv_coe_unit]
  change ((↑(u⁻¹ * u) : ZMod (3 ^ n))) = 1
  simp

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Probability.Geom2ListReverse
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem geom2PNatListMass_reverse (as : List ℕ+) :
    geom2PNatListMass as.reverse = geom2PNatListMass as := by
  simp only [geom2PNatListMass_eq_inv_pow, taoTupleWeight_reverse]

theorem geom2PNatListPMF_apply_reverse (n : ℕ) (as : List ℕ+) :
    geom2PNatListPMF n as.reverse = geom2PNatListPMF n as := by
  by_cases hlen : as.length = n
  · apply (ENNReal.toReal_eq_toReal_iff'
      (PMF.apply_ne_top (geom2PNatListPMF n) as.reverse)
      (PMF.apply_ne_top (geom2PNatListPMF n) as)).mp
    have hlenr : as.reverse.length = n := by simpa using hlen
    calc
      (geom2PNatListPMF n as.reverse).toReal =
          geom2PNatListMass as.reverse := by
        simpa only [hlenr] using
          geom2PNatListPMF_apply_length_toReal as.reverse
      _ = geom2PNatListMass as := geom2PNatListMass_reverse as
      _ = (geom2PNatListPMF n as).toReal := by
        simpa only [hlen] using
          (geom2PNatListPMF_apply_length_toReal as).symm
  · have hlenr : as.reverse.length ≠ n := by simpa using hlen
    rw [geom2PNatListPMF_apply_eq_zero_of_length_ne n as.reverse hlenr,
      geom2PNatListPMF_apply_eq_zero_of_length_ne n as hlen]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.AffineEnvelope
section
namespace Erdos1135

namespace Tao

theorem taoOffsetList_nonneg (as : List ℕ+) :
    0 ≤ taoOffsetList as := by
  induction as with
  | nil => simp [taoOffsetList]
  | cons a as ih =>
      rw [taoOffsetList]
      exact add_nonneg
        (div_nonneg (pow_nonneg (by norm_num) _)
          (pow_nonneg (by norm_num) _)) ih

theorem taoOffsetList_le_three_pow_length (as : List ℕ+) :
    taoOffsetList as ≤ (3 : ℚ) ^ as.length := by
  induction as with
  | nil => simp [taoOffsetList]
  | cons a as ih =>
      have hhead :
          (3 : ℚ) ^ as.length /
              (2 : ℚ) ^ taoTupleWeight (a :: as) ≤
            (3 : ℚ) ^ as.length :=
        div_le_self (pow_nonneg (by norm_num) _)
          (one_le_pow₀ (by norm_num))
      calc
        taoOffsetList (a :: as) =
            (3 : ℚ) ^ as.length /
                (2 : ℚ) ^ taoTupleWeight (a :: as) + taoOffsetList as := rfl
        _ ≤ (3 : ℚ) ^ as.length + (3 : ℚ) ^ as.length := add_le_add hhead ih
        _ ≤ (3 : ℚ) ^ (a :: as).length := by
          rw [List.length_cons, pow_succ]
          have hp : 0 ≤ (3 : ℚ) ^ as.length := pow_nonneg (by norm_num) _
          nlinarith

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.AffineOdd
section
namespace Erdos1135

namespace Tao

theorem taoAffList_nat_eq_num_div
    (as : List ℕ+) (N : ℕ) :
    taoAffList as (N : ℚ) =
      ((3 ^ as.length * N + taoOffsetNum as : ℕ) : ℚ) /
        ((2 ^ taoTupleWeight as : ℕ) : ℚ) := by
  rw [taoAffList_closed, taoOffsetList_eq_num_div]
  push_cast
  field_simp

theorem taoAffList_eq_nat_iff_cleared
    (as : List ℕ+) (N M : ℕ) :
    taoAffList as (N : ℚ) = (M : ℚ) ↔
      3 ^ as.length * N + taoOffsetNum as =
        2 ^ taoTupleWeight as * M := by
  rw [taoAffList_nat_eq_num_div]
  have hden : (((2 ^ taoTupleWeight as : ℕ) : ℕ) : ℚ) ≠ 0 := by
    positivity
  constructor
  · intro h
    field_simp [hden] at h
    have hnat :
        3 ^ as.length * N + taoOffsetNum as =
          2 ^ taoTupleWeight as * M := by
      exact_mod_cast h
    exact hnat
  · intro h
    apply (div_eq_iff hden).2
    have hnat :
        3 ^ as.length * N + taoOffsetNum as =
          M * 2 ^ taoTupleWeight as := by
      simpa [Nat.mul_comm] using h
    exact_mod_cast hnat

theorem taoAffList_oddNat_decode
    (as : List ℕ+) (N M : ℕ) (hM : Odd M)
    (hAff : taoAffList as (N : ℚ) = (M : ℚ)) :
    ∃ hN : Odd N,
      syracuseValuationPNatList as.length N hN = as ∧
        (syracuse^[as.length]) N = M := by
  induction as generalizing N with
  | nil =>
      have hNM : N = M := by
        simpa [taoAffList] using hAff
      subst M
      exact ⟨hM, by simp [syracuseValuationPNatList], by simp⟩
  | cons a tail ih =>
      have hcleared :=
        (taoAffList_eq_nat_iff_cleared (a :: tail) N M).mp hAff
      have hexpanded :
          3 ^ tail.length * (3 * N + 1) +
              2 ^ (a : ℕ) * taoOffsetNum tail =
            2 ^ (a : ℕ) * (2 ^ taoTupleWeight tail * M) := by
        calc
          3 ^ tail.length * (3 * N + 1) +
                2 ^ (a : ℕ) * taoOffsetNum tail =
              3 ^ (a :: tail).length * N + taoOffsetNum (a :: tail) := by
                simp [taoOffsetNum, pow_succ]
                ring
          _ = 2 ^ taoTupleWeight (a :: tail) * M := hcleared
          _ = 2 ^ (a : ℕ) * (2 ^ taoTupleWeight tail * M) := by
                simp [taoTupleWeight, pow_add]
                ring
      have hdiv_rhs :
          2 ^ (a : ℕ) ∣ 2 ^ (a : ℕ) * (2 ^ taoTupleWeight tail * M) :=
        dvd_mul_right _ _
      have hdiv_sum :
          2 ^ (a : ℕ) ∣
            3 ^ tail.length * (3 * N + 1) +
              2 ^ (a : ℕ) * taoOffsetNum tail := by
        rw [hexpanded]
        exact hdiv_rhs
      have hdiv_offset :
          2 ^ (a : ℕ) ∣ 2 ^ (a : ℕ) * taoOffsetNum tail :=
        dvd_mul_right _ _
      have hdiv_product :
          2 ^ (a : ℕ) ∣ 3 ^ tail.length * (3 * N + 1) :=
        (Nat.dvd_add_iff_left hdiv_offset).mpr hdiv_sum
      have hcoprime : Nat.Coprime (2 ^ (a : ℕ)) (3 ^ tail.length) :=
        Nat.Coprime.pow (a : ℕ) tail.length (by decide : Nat.Coprime 2 3)
      have hdiv_head : 2 ^ (a : ℕ) ∣ 3 * N + 1 :=
        hcoprime.dvd_of_dvd_mul_left hdiv_product
      rcases hdiv_head with ⟨N₁, hN₁⟩
      have hfactor :
          2 ^ (a : ℕ) *
              (3 ^ tail.length * N₁ + taoOffsetNum tail) =
            2 ^ (a : ℕ) * (2 ^ taoTupleWeight tail * M) := by
        rw [← hexpanded]
        rw [hN₁]
        ring
      have htailCleared :
          3 ^ tail.length * N₁ + taoOffsetNum tail =
            2 ^ taoTupleWeight tail * M :=
        Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) (a : ℕ)) hfactor
      have htailAff : taoAffList tail (N₁ : ℚ) = (M : ℚ) :=
        (taoAffList_eq_nat_iff_cleared tail N₁ M).2 htailCleared
      rcases ih N₁ htailAff with ⟨hN₁odd, htailValues, htailIterate⟩
      have hNodd : Odd N := by
        rcases Nat.even_or_odd N with hNeven | hNodd
        · rcases hNeven with ⟨q, hq⟩
          obtain ⟨r, hr⟩ : ∃ r, (a : ℕ) = r + 1 := by
            exact Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt a.2)
          have hheadEven : Even (3 * N + 1) := by
            refine ⟨2 ^ r * N₁, ?_⟩
            rw [hN₁, hr, pow_succ]
            ring
          rcases hheadEven with ⟨b, hb⟩
          omega
        · exact hNodd
      have hfactorization :
          2 ^ (a : ℕ) * N₁ =
            2 ^ syracuseExponent N * syracuse N :=
        hN₁.symm.trans (two_pow_syracuseExponent_mul_syracuse N).symm
      rcases two_pow_mul_odd_cancel hN₁odd (syracuse_odd N) hfactorization with
        ⟨ha, hnext⟩
      have hhead :
          (⟨syracuseExponent N, syracuseExponent_pos_of_odd hNodd⟩ : ℕ+) = a :=
        Subtype.ext ha.symm
      have htailValues' :
          syracuseValuationPNatList tail.length (syracuse N) (syracuse_odd N) =
            tail := by
        simpa [hnext] using htailValues
      have hvalues :
          syracuseValuationPNatList (a :: tail).length N hNodd = a :: tail := by
        simp [syracuseValuationPNatList, hhead, htailValues']
      have hiterate : (syracuse^[(a :: tail).length]) N = M := by
        simpa [Function.iterate_succ_apply, hnext] using htailIterate
      exact ⟨hNodd, hvalues, hiterate⟩

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.OddSource
section
namespace Erdos1135

namespace Tao

abbrev TaoOddNat : Type :=
  {N : ℕ // Odd N}

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.AffineResidue
section
namespace Erdos1135

namespace Tao

noncomputable section

open scoped ZMod

noncomputable def taoAffineOffsetZMod
    (q : ℕ) (as : List ℕ+) : ZMod (3 ^ q) :=
  (taoOffsetNum as : ZMod (3 ^ q)) *
    (((2 : ZMod (3 ^ q)) ^ taoTupleWeight as)⁻¹)

def taoAffineSourceCandidate (q : ℕ) (as : List ℕ+) (M : ℕ) : ℕ :=
  (2 ^ taoTupleWeight as * M - taoOffsetNum as) / 3 ^ q

private theorem two_zmod_three_pow_isUnit (q : ℕ) :
    IsUnit (2 : ZMod (3 ^ q)) := by
  simpa using
    (ZMod.unitOfCoprime 2
      (Nat.Coprime.pow_right q (by decide : Nat.Coprime 2 3))).isUnit

private theorem two_pow_zmod_three_pow_isUnit (q S : ℕ) :
    IsUnit ((2 : ZMod (3 ^ q)) ^ S) :=
  (two_zmod_three_pow_isUnit q).pow S

theorem taoAffineOffsetZMod_eq_iff_cleared
    (q : ℕ) (as : List ℕ+) (M : ℕ) :
    (M : ZMod (3 ^ q)) = taoAffineOffsetZMod q as ↔
      (((2 ^ taoTupleWeight as * M : ℕ) : ZMod (3 ^ q))) =
        (taoOffsetNum as : ZMod (3 ^ q)) := by
  let a : ZMod (3 ^ q) := (2 : ZMod (3 ^ q)) ^ taoTupleWeight as
  have ha : IsUnit a := two_pow_zmod_three_pow_isUnit q (taoTupleWeight as)
  have hainv : a * a⁻¹ = 1 := ZMod.mul_inv_of_unit a ha
  have hainv' : a⁻¹ * a = 1 := ZMod.inv_mul_of_unit a ha
  rw [taoAffineOffsetZMod]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  change (M : ZMod (3 ^ q)) = (taoOffsetNum as : ZMod (3 ^ q)) * a⁻¹ ↔
    a * (M : ZMod (3 ^ q)) = (taoOffsetNum as : ZMod (3 ^ q))
  constructor
  · intro h
    rw [h]
    calc
      a * ((taoOffsetNum as : ZMod (3 ^ q)) * a⁻¹) =
          (taoOffsetNum as : ZMod (3 ^ q)) * (a * a⁻¹) := by ring
      _ = (taoOffsetNum as : ZMod (3 ^ q)) := by rw [hainv, mul_one]
  · intro h
    calc
      (M : ZMod (3 ^ q)) = 1 * (M : ZMod (3 ^ q)) := by rw [one_mul]
      _ = (a⁻¹ * a) * (M : ZMod (3 ^ q)) := by rw [hainv']
      _ = a⁻¹ * (a * (M : ZMod (3 ^ q))) := by ring
      _ = a⁻¹ * (taoOffsetNum as : ZMod (3 ^ q)) := by rw [h]
      _ = (taoOffsetNum as : ZMod (3 ^ q)) * a⁻¹ := by ring

theorem taoOffsetNum_le_two_pow_weight_mul_three_pow_length
    (as : List ℕ+) :
    taoOffsetNum as ≤ 2 ^ taoTupleWeight as * 3 ^ as.length := by
  have hrat :
      (taoOffsetNum as : ℚ) ≤
        ((2 ^ taoTupleWeight as * 3 ^ as.length : ℕ) : ℚ) := by
    calc
      (taoOffsetNum as : ℚ) =
          (2 : ℚ) ^ taoTupleWeight as * taoOffsetList as :=
        (pow_weight_mul_taoOffsetList_eq_num as).symm
      _ ≤ (2 : ℚ) ^ taoTupleWeight as * (3 : ℚ) ^ as.length :=
        mul_le_mul_of_nonneg_left (taoOffsetList_le_three_pow_length as)
          (by positivity)
      _ = ((2 ^ taoTupleWeight as * 3 ^ as.length : ℕ) : ℚ) := by
        norm_num
  exact_mod_cast hrat

theorem taoAffList_oddNat_injective
    (as : List ℕ+) (M : ℕ) {N N' : TaoOddNat}
    (hN : taoAffList as (N.1 : ℚ) = (M : ℚ))
    (hN' : taoAffList as (N'.1 : ℚ) = (M : ℚ)) :
    N = N' := by
  have hclear := (taoAffList_eq_nat_iff_cleared as N.1 M).mp hN
  have hclear' := (taoAffList_eq_nat_iff_cleared as N'.1 M).mp hN'
  have hmul : 3 ^ as.length * N.1 = 3 ^ as.length * N'.1 := by
    omega
  apply Subtype.ext
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) as.length) hmul

theorem taoAffineSourceCandidate_eq_of_taoAffList_eq
    {q : ℕ} {as : List ℕ+} (hlen : as.length = q)
    {N M : ℕ} (hAff : taoAffList as (N : ℚ) = (M : ℚ)) :
    taoAffineSourceCandidate q as M = N := by
  have hclear := (taoAffList_eq_nat_iff_cleared as N M).mp hAff
  simp only [taoAffineSourceCandidate]
  rw [← hclear]
  simp [hlen]

theorem taoAffineOffsetZMod_eq_of_taoAffList_eq
    {q : ℕ} {as : List ℕ+} (hlen : as.length = q)
    {N : TaoOddNat} {M : ℕ}
    (hAff : taoAffList as (N.1 : ℚ) = (M : ℚ)) :
    (M : ZMod (3 ^ q)) = taoAffineOffsetZMod q as := by
  have hclear := (taoAffList_eq_nat_iff_cleared as N.1 M).mp hAff
  have hcast := congrArg (fun x : ℕ => (x : ZMod (3 ^ q))) hclear
  apply (taoAffineOffsetZMod_eq_iff_cleared q as M).2
  simpa [hlen] using hcast.symm

theorem taoAffineOffsetZMod_eq_iff_existsUnique_oddNat
    {q : ℕ} {as : List ℕ+} (hlen : as.length = q)
    {M : ℕ} (hM : Odd M) (hroom : 2 * 3 ^ q < M) :
    (M : ZMod (3 ^ q)) = taoAffineOffsetZMod q as ↔
      ∃! N : TaoOddNat,
        taoAffList as (N.1 : ℚ) = (M : ℚ) := by
  constructor
  · intro hcompat
    have hclearedZ :=
      (taoAffineOffsetZMod_eq_iff_cleared q as M).mp hcompat
    let S := taoTupleWeight as
    let C := taoOffsetNum as
    let Q := 3 ^ q
    let A := 2 ^ S * M
    have hQpos : 0 < Q := by positivity
    have hQM : Q < M := by
      dsimp only [Q]
      omega
    have hCbound : C ≤ 2 ^ S * Q := by
      dsimp only [C, S, Q]
      simpa only [hlen] using
        taoOffsetNum_le_two_pow_weight_mul_three_pow_length as
    have hpowPos : 0 < 2 ^ S := by positivity
    have hmulRoom : 2 ^ S * Q < 2 ^ S * M :=
      (Nat.mul_lt_mul_left hpowPos).2 hQM
    have hCA : C ≤ A := hCbound.trans (hmulRoom.le)
    have hmod : Nat.ModEq Q A C := by
      dsimp only [Q, A, C, S]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hclearedZ
    have hdiv : Q ∣ A - C :=
      (Nat.modEq_iff_dvd' hCA).mp hmod.symm
    let N := (A - C) / Q
    have hQN : Q * N = A - C := by
      dsimp only [N]
      exact Nat.mul_div_cancel' hdiv
    have hclearNat : Q * N + C = A := by
      rw [hQN, Nat.sub_add_cancel hCA]
    have hclearAff :
        3 ^ as.length * N + taoOffsetNum as =
          2 ^ taoTupleWeight as * M := by
      simpa only [Q, N, A, C, S, hlen] using hclearNat
    have hAff : taoAffList as (N : ℚ) = (M : ℚ) :=
      (taoAffList_eq_nat_iff_cleared as N M).2 hclearAff
    rcases taoAffList_oddNat_decode as N M hM hAff with
      ⟨hNodd, _hvalues, _hiterate⟩
    let Nodd : TaoOddNat := ⟨N, hNodd⟩
    refine ⟨Nodd, ?_, ?_⟩
    · simpa only [Nodd] using hAff
    · intro N' hN'
      exact taoAffList_oddNat_injective as M hN' (by
        simpa only [Nodd] using hAff)
  · rintro ⟨N, hAff, _hunique⟩
    exact taoAffineOffsetZMod_eq_of_taoAffList_eq hlen hAff

theorem existsUnique_taoAffList_eq_of_affineOffsetZMod
    {q : ℕ} {as : List ℕ+} (hlen : as.length = q)
    {M : ℕ} (hM : Odd M) (hroom : 2 * 3 ^ q < M)
    (hcompat : (M : ZMod (3 ^ q)) = taoAffineOffsetZMod q as) :
    ∃! N : TaoOddNat,
      taoAffList as (N.1 : ℚ) = (M : ℚ) :=
  (taoAffineOffsetZMod_eq_iff_existsUnique_oddNat hlen hM hroom).mp hcompat

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section5.AffineSourceLaw
section
namespace Erdos1135

namespace Tao

noncomputable section

def taoAffineOffsetZModAt (N : ℕ) (as : List ℕ+) : ZMod (3 ^ N) :=
  (taoOffsetNum as : ZMod (3 ^ N)) *
    (((2 : ZMod (3 ^ N)) ^ taoTupleWeight as)⁻¹)

theorem taoAffineOffsetZModAt_self (q : ℕ) (as : List ℕ+) :
    taoAffineOffsetZModAt q as = taoAffineOffsetZMod q as := by
  rfl

theorem taoAffineOffsetZModAt_reverse_cons
    (N : ℕ) (a : ℕ+) (as : List ℕ+) :
    taoAffineOffsetZModAt N (a :: as).reverse =
      (((2 : ZMod (3 ^ N)) ^ (a : ℕ))⁻¹) *
        (1 + 3 * taoAffineOffsetZModAt N as.reverse) := by
  have hweightCons :
      taoTupleWeight (a :: as) = (a : ℕ) + taoTupleWeight as := by
    exact taoTupleWeight_cons a as
  unfold taoAffineOffsetZModAt
  rw [taoOffsetNum_reverse_cons, taoTupleWeight_reverse (a :: as),
    hweightCons, taoTupleWeight_reverse as]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [taoZModThreePow_inv_two_pow_add]
  calc
    ((2 : ZMod (3 ^ N)) ^ taoTupleWeight as +
          3 * (taoOffsetNum as.reverse : ZMod (3 ^ N))) *
        ((((2 : ZMod (3 ^ N)) ^ (a : ℕ))⁻¹) *
          (((2 : ZMod (3 ^ N)) ^ taoTupleWeight as)⁻¹)) =
      (((2 : ZMod (3 ^ N)) ^ (a : ℕ))⁻¹) *
        ((((2 : ZMod (3 ^ N)) ^ taoTupleWeight as)⁻¹) *
            ((2 : ZMod (3 ^ N)) ^ taoTupleWeight as) +
          3 * ((taoOffsetNum as.reverse : ZMod (3 ^ N)) *
            (((2 : ZMod (3 ^ N)) ^ taoTupleWeight as)⁻¹))) := by
              ring
    _ = (((2 : ZMod (3 ^ N)) ^ (a : ℕ))⁻¹) *
        (1 + 3 * ((taoOffsetNum as.reverse : ZMod (3 ^ N)) *
          (((2 : ZMod (3 ^ N)) ^ taoTupleWeight as)⁻¹))) := by
      rw [taoZModThreePow_inv_two_pow_mul]

theorem taoSection7OffsetPrefix_cons
    (N k : ℕ) (a : ℕ+) (as : List ℕ+) :
    taoSection7OffsetPrefix N (k + 1) (a :: as) =
      (((2 : ZMod (3 ^ N)) ^ (a : ℕ))⁻¹) *
        (1 + 3 * taoSection7OffsetPrefix N k as) := by
  unfold taoSection7OffsetPrefix taoSection7OffsetSummand
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, List.take_succ_cons, List.take_zero,
    taoTupleWeight_cons, taoTupleWeight_nil, Nat.add_zero]
  have hshift :
    (∑ i ∈ Finset.range k,
        (3 : ZMod (3 ^ N)) ^ (i + 1) *
          (((2 : ZMod (3 ^ N)) ^
            ((a : ℕ) + taoTupleWeight (as.take (i + 1))))⁻¹)) =
      ∑ i ∈ Finset.range k,
        (((2 : ZMod (3 ^ N)) ^ (a : ℕ))⁻¹) *
          (3 * ((3 : ZMod (3 ^ N)) ^ i *
            (((2 : ZMod (3 ^ N)) ^
              taoTupleWeight (as.take (i + 1)))⁻¹))) := by
    apply Finset.sum_congr rfl
    intro i _hi
    rw [taoZModThreePow_inv_two_pow_add, pow_succ']
    ring
  rw [hshift]
  have hfactor :
      (∑ i ∈ Finset.range k,
        (((2 : ZMod (3 ^ N)) ^ (a : ℕ))⁻¹) *
          (3 * ((3 : ZMod (3 ^ N)) ^ i *
            (((2 : ZMod (3 ^ N)) ^
              taoTupleWeight (as.take (i + 1)))⁻¹)))) =
        (((2 : ZMod (3 ^ N)) ^ (a : ℕ))⁻¹) *
          (3 * (∑ i ∈ Finset.range k,
            (3 : ZMod (3 ^ N)) ^ i *
              (((2 : ZMod (3 ^ N)) ^
                taoTupleWeight (as.take (i + 1)))⁻¹))) := by
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
  rw [hfactor]
  ring

theorem taoAffineOffsetZModAt_reverse_eq_offsetPrefix
    (N : ℕ) (as : List ℕ+) :
    taoAffineOffsetZModAt N as.reverse =
      taoSection7OffsetPrefix N as.length as := by
  induction as with
  | nil =>
      simp [taoAffineOffsetZModAt, taoOffsetNum, taoTupleWeight,
        taoSection7OffsetPrefix]
  | cons a as ih =>
      rw [List.length_cons, taoAffineOffsetZModAt_reverse_cons,
        taoSection7OffsetPrefix_cons, ih]

theorem taoAffineOffsetZMod_reverse_eq_taoSection7OffsetZMod
    {n : ℕ} {as : List ℕ+} (hlen : as.length = n) :
    taoAffineOffsetZMod n as.reverse = taoSection7OffsetZMod n as := by
  rw [← taoAffineOffsetZModAt_self]
  rw [taoAffineOffsetZModAt_reverse_eq_offsetPrefix]
  rw [hlen]
  exact (taoSection7OffsetZMod_eq_offsetPrefix n as).symm

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.MixingStatement
section
open scoped BigOperators

open scoped ZMod

namespace Erdos1135

namespace Tao

def zmodSameResidueModPow (m n : ℕ) (x y : ZMod (3 ^ n)) : Prop :=
  x.val % (3 ^ m) = y.val % (3 ^ m)

noncomputable def zmodPowFiberSum (m n : ℕ) (c : ZMod (3 ^ n) → ℝ)
    (y : ZMod (3 ^ n)) : ℝ := by
  classical
  exact ∑ y' : ZMod (3 ^ n), if zmodSameResidueModPow m n y' y then c y' else 0

noncomputable def zmodPowFiberAverageScale (m n : ℕ) : ℝ :=
  ((3 ^ m : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ)

noncomputable def taoZModPowOscillation (m n : ℕ)
    (c : ZMod (3 ^ n) → ℝ) : ℝ := by
  classical
  exact
    ∑ y : ZMod (3 ^ n),
      |c y - zmodPowFiberAverageScale m n * zmodPowFiberSum m n c y|

@[simp] theorem taoZModPowOscillation_zero (m n : ℕ) :
    taoZModPowOscillation m n (fun _ => 0) = 0 := by
  simp [taoZModPowOscillation, zmodPowFiberSum]

noncomputable def syracPMFMassVector (n : ℕ) : ZMod (3 ^ n) → ℝ :=
  fun y => (syracPMF n y).toReal

noncomputable def syracFineScaleOscillation (m n : ℕ) : ℝ :=
  taoZModPowOscillation m n (syracPMFMassVector n)

def syracFineScaleMixingAt (A : ℕ) (C : ℝ) : Prop :=
  ∀ n m : ℕ, 1 ≤ m → m ≤ n →
    syracFineScaleOscillation m n ≤ C / (m : ℝ) ^ A

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.ModulusProjection
section
open scoped BigOperators

open scoped ZMod

namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoZModThreeProjection
    {r T : ℕ} (h : r ≤ T) :
    ZMod (3 ^ T) →+* ZMod (3 ^ r) :=
  ZMod.castHom (Nat.pow_dvd_pow 3 h) (ZMod (3 ^ r))

@[simp]
theorem taoZModThreeProjection_natCast
    {r T : ℕ} (h : r ≤ T) (a : ℕ) :
    taoZModThreeProjection h (a : ZMod (3 ^ T)) =
      (a : ZMod (3 ^ r)) := by
  unfold taoZModThreeProjection
  rw [ZMod.castHom_apply]
  exact ZMod.cast_natCast (Nat.pow_dvd_pow 3 h) a

@[simp]
theorem taoZModThreeProjection_three_pow
    {r T : ℕ} (h : r ≤ T) (i : ℕ) :
    taoZModThreeProjection h
        ((3 : ZMod (3 ^ T)) ^ i) =
      (3 : ZMod (3 ^ r)) ^ i := by
  rw [map_pow]
  exact congrArg (fun z : ZMod (3 ^ r) => z ^ i)
    (taoZModThreeProjection_natCast h 3)

private noncomputable def taoZModThreeTwoUnit
    (n : ℕ) : (ZMod (3 ^ n))ˣ :=
  ZMod.unitOfCoprime 2
    (Nat.Coprime.pow_right n
      (by decide : Nat.Coprime 2 3))

private theorem taoZModThreeTwoUnit_coe (n : ℕ) :
    (taoZModThreeTwoUnit n : ZMod (3 ^ n)) = 2 := by
  simp [taoZModThreeTwoUnit]

private theorem taoZModThreeProjection_twoUnit
    {r T : ℕ} (h : r ≤ T) :
    taoZModThreeProjection h
        (taoZModThreeTwoUnit T : ZMod (3 ^ T)) =
      (taoZModThreeTwoUnit r : ZMod (3 ^ r)) := by
  simpa only [taoZModThreeTwoUnit_coe,Nat.cast_ofNat] using
    (taoZModThreeProjection_natCast h 2)

private theorem taoZModThreeProjection_twoUnit_pow_inv
    {r T : ℕ} (h : r ≤ T) (k : ℕ) :
    taoZModThreeProjection h
        (((taoZModThreeTwoUnit T) ^ k)⁻¹ :
          (ZMod (3 ^ T))ˣ) =
      (((taoZModThreeTwoUnit r) ^ k)⁻¹ :
        (ZMod (3 ^ r))ˣ) := by
  change
    ((Units.map (taoZModThreeProjection h)
        (((taoZModThreeTwoUnit T) ^ k)⁻¹) :
          (ZMod (3 ^ r))ˣ) : ZMod (3 ^ r)) =
      (((taoZModThreeTwoUnit r) ^ k)⁻¹ :
        (ZMod (3 ^ r))ˣ)
  have hu :
      Units.map (taoZModThreeProjection h)
          (taoZModThreeTwoUnit T) =
        taoZModThreeTwoUnit r := by
    apply Units.ext
    exact taoZModThreeProjection_twoUnit h
  rw [map_inv, map_pow, hu]

@[simp]
theorem taoZModThreeProjection_inv_two_pow
    {r T : ℕ} (h : r ≤ T) (k : ℕ) :
    taoZModThreeProjection h
        (((2 : ZMod (3 ^ T)) ^ k)⁻¹) =
      (((2 : ZMod (3 ^ r)) ^ k)⁻¹) := by
  calc
    taoZModThreeProjection h
        (((2 : ZMod (3 ^ T)) ^ k)⁻¹) =
      taoZModThreeProjection h
        (((((taoZModThreeTwoUnit T) ^ k :
            (ZMod (3 ^ T))ˣ) : ZMod (3 ^ T)))⁻¹) := by
          simp [taoZModThreeTwoUnit_coe]
    _ = taoZModThreeProjection h
        (((((taoZModThreeTwoUnit T) ^ k)⁻¹ :
            (ZMod (3 ^ T))ˣ) : ZMod (3 ^ T))) := by
          rw [ZMod.inv_coe_unit]
    _ = (((((taoZModThreeTwoUnit r) ^ k)⁻¹ :
          (ZMod (3 ^ r))ˣ) : ZMod (3 ^ r))) := by
          exact taoZModThreeProjection_twoUnit_pow_inv h k
    _ = (((2 : ZMod (3 ^ r)) ^ k)⁻¹) := by
          rw [← ZMod.inv_coe_unit]
          simp [taoZModThreeTwoUnit_coe]

private theorem taoSection7OffsetSummand_take_of_lt
    (N r : ℕ) (as : List ℕ+) {i : ℕ} (hi : i < r) :
    taoSection7OffsetSummand N (as.take r) i =
      taoSection7OffsetSummand N as i := by
  have hir : i + 1 ≤ r := Nat.succ_le_iff.mpr hi
  simp only [taoSection7OffsetSummand, List.take_take,
    Nat.min_eq_left hir]

private theorem taoSection7OffsetSummand_eq_zero_of_le
    (N : ℕ) (as : List ℕ+) {i : ℕ} (hNi : N ≤ i) :
    taoSection7OffsetSummand N as i = 0 := by
  unfold taoSection7OffsetSummand
  have hpow : (3 : ZMod (3 ^ N)) ^ i = 0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      (ZMod.natCast_pow_eq_zero_of_le 3 hNi)
  rw [hpow, zero_mul]

private theorem taoSection7OffsetSummand_projection
    {r T : ℕ} (h : r ≤ T) (as : List ℕ+) (i : ℕ) :
    taoZModThreeProjection h
        (taoSection7OffsetSummand T as i) =
      taoSection7OffsetSummand r as i := by
  unfold taoSection7OffsetSummand
  rw [map_mul, taoZModThreeProjection_three_pow,
    taoZModThreeProjection_inv_two_pow]

theorem taoSection7OffsetZMod_projection_eq_take_of_le
    {r T : ℕ} (h : r ≤ T) (as : List ℕ+) :
    taoZModThreeProjection h
        (taoSection7OffsetZMod T as) =
      taoSection7OffsetZMod r (as.take r) := by
  rw [taoSection7OffsetZMod_eq_offsetPrefix T as]
  rw [taoSection7OffsetZMod_eq_offsetPrefix r (as.take r)]
  unfold taoSection7OffsetPrefix
  rw [map_sum]
  calc
    (∑ i ∈ Finset.range T,
        taoZModThreeProjection h
          (taoSection7OffsetSummand T as i)) =
      ∑ i ∈ Finset.range r,
        taoZModThreeProjection h
          (taoSection7OffsetSummand T as i) := by
        symm
        apply Finset.sum_subset (Finset.range_mono h)
        intro i _hiT hir
        have hri : r ≤ i :=
          Nat.le_of_not_gt
            (fun hi => hir (Finset.mem_range.mpr hi))
        rw [taoSection7OffsetSummand_projection h]
        exact taoSection7OffsetSummand_eq_zero_of_le r as hri
    _ = ∑ i ∈ Finset.range r,
        taoSection7OffsetSummand r as i := by
        apply Finset.sum_congr rfl
        intro i _hi
        exact taoSection7OffsetSummand_projection h as i
    _ = ∑ i ∈ Finset.range r,
        taoSection7OffsetSummand r (as.take r) i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact
          (taoSection7OffsetSummand_take_of_lt
            r r as (Finset.mem_range.mp hi)).symm

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.ConductorProjectivity
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem geom2PNatListPMF_map_take_eq (r L : ℕ) :
    (geom2PNatListPMF (r + L)).map (fun as => as.take r) =
      geom2PNatListPMF r := by
  induction r with
  | zero =>
      rw [Nat.zero_add]
      change PMF.map (fun as : List ℕ+ => as.take 0)
          (geom2PNatListPMF L) = PMF.pure []
      exact PMF.map_const (geom2PNatListPMF L) ([] : List ℕ+)
  | succ r ih =>
      rw [Nat.succ_add]
      change PMF.map (fun as : List ℕ+ => as.take (r + 1))
          (geom2PNat.bind fun a =>
            (geom2PNatListPMF (r + L)).map fun as => a :: as) =
        geom2PNat.bind fun a =>
          (geom2PNatListPMF r).map fun as => a :: as
      rw [PMF.map_bind]
      congr
      funext a
      calc
        PMF.map (fun as : List ℕ+ => as.take (r + 1))
            (PMF.map (fun as : List ℕ+ => a :: as)
              (geom2PNatListPMF (r + L))) =
          PMF.map
              ((fun as : List ℕ+ => as.take (r + 1)) ∘
                (fun as : List ℕ+ => a :: as))
              (geom2PNatListPMF (r + L)) := by
            rw [PMF.map_comp]
        _ = PMF.map (fun as : List ℕ+ => a :: as.take r)
              (geom2PNatListPMF (r + L)) := by
            apply congrArg (fun f => PMF.map f (geom2PNatListPMF (r + L)))
            funext as
            rw [Function.comp_apply]
            rw [List.take_cons (Nat.succ_pos r)]
            simp
        _ = PMF.map ((fun as : List ℕ+ => a :: as) ∘
              (fun as : List ℕ+ => as.take r))
              (geom2PNatListPMF (r + L)) := rfl
        _ = PMF.map (fun as : List ℕ+ => a :: as)
              (PMF.map (fun as : List ℕ+ => as.take r)
                (geom2PNatListPMF (r + L))) := by
            rw [← PMF.map_comp]
        _ = PMF.map (fun as : List ℕ+ => a :: as)
              (geom2PNatListPMF r) := by
            rw [ih]

theorem geom2PNatListPMF_map_take_drop_eq
    (K N : ℕ) :
    (geom2PNatListPMF (K + N)).map
        (fun full => (full.take K, full.drop K)) =
      (geom2PNatListPMF K).bind fun pre =>
        (geom2PNatListPMF N).map fun future => (pre, future) := by
  induction K with
  | zero =>
      rw [Nat.zero_add]
      change
        (geom2PNatListPMF N).map
            (fun full => (full.take 0, full.drop 0)) =
          (PMF.pure []).bind fun pre =>
            (geom2PNatListPMF N).map fun future => (pre, future)
      rw [PMF.pure_bind]
      apply congrArg (fun f => (geom2PNatListPMF N).map f)
      funext full
      simp
  | succ K ih =>
      rw [Nat.succ_add]
      change
        (geom2PNat.bind fun h =>
            (geom2PNatListPMF (K + N)).map fun hs => h :: hs).map
            (fun full => (full.take (K + 1), full.drop (K + 1))) =
          (geom2PNat.bind fun h =>
            (geom2PNatListPMF K).map fun hs => h :: hs).bind fun pre =>
              (geom2PNatListPMF N).map fun future => (pre, future)
      rw [PMF.map_bind, PMF.bind_bind]
      congr
      funext h
      calc
        ((geom2PNatListPMF (K + N)).map fun hs => h :: hs).map
            (fun full => (full.take (K + 1), full.drop (K + 1))) =
            (geom2PNatListPMF (K + N)).map
              (fun hs => (h :: hs.take K, hs.drop K)) := by
                rw [PMF.map_comp]
                apply congrArg
                  (fun f => (geom2PNatListPMF (K + N)).map f)
                funext hs
                simp [Function.comp_apply]
        _ = ((geom2PNatListPMF (K + N)).map
              (fun hs => (hs.take K, hs.drop K))).map
              (fun pair => (h :: pair.1, pair.2)) := by
                rw [PMF.map_comp]
                apply congrArg
                  (fun f => (geom2PNatListPMF (K + N)).map f)
                funext hs
                rfl
        _ = ((geom2PNatListPMF K).bind fun pre =>
              (geom2PNatListPMF N).map fun future =>
                (pre, future)).map
              (fun pair => (h :: pair.1, pair.2)) := by
                rw [ih]
        _ = (geom2PNatListPMF K).bind fun pre =>
              (geom2PNatListPMF N).map fun future =>
                (h :: pre, future) := by
                rw [PMF.map_bind]
                congr
                funext pre
                rw [PMF.map_comp]
                apply congrArg
                  (fun f => (geom2PNatListPMF N).map f)
                funext future
                rfl
        _ = ((geom2PNatListPMF K).map fun pre => h :: pre).bind
              (fun pre =>
                (geom2PNatListPMF N).map fun future =>
                  (pre, future)) := by
                rw [PMF.bind_map]
                rfl

theorem geom2PNatListPMF_map_take_eq_of_le
    {r T : ℕ} (h : r ≤ T) :
    (geom2PNatListPMF T).map (fun as => as.take r) =
      geom2PNatListPMF r := by
  simpa [Nat.add_sub_of_le h] using
    (geom2PNatListPMF_map_take_eq r (T - r))

theorem syracPMF_map_taoZModThreeProjection_eq_of_le
    {r T : ℕ} (h : r ≤ T) :
    (syracPMF T).map (taoZModThreeProjection h) =
      syracPMF r := by
  rw [syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod T]
  rw [syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod r]
  rw [PMF.map_comp]
  have hfun :
      taoZModThreeProjection h ∘
          (fun as : List ℕ+ => taoSection7OffsetZMod T as) =
        (fun as : List ℕ+ => taoSection7OffsetZMod r as) ∘
          (fun as : List ℕ+ => as.take r) := by
    funext as
    exact taoSection7OffsetZMod_projection_eq_take_of_le h as
  rw [hfun]
  rw [← PMF.map_comp]
  rw [geom2PNatListPMF_map_take_eq_of_le h]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.ConductorDFT
section
open scoped ZMod

namespace Erdos1135

namespace Tao

noncomputable section

private theorem taoForwardDFTKernel_three_pow_mul_natCast
    (r j x eta : ℕ) :
    taoForwardDFTKernel
        (x : ZMod (3 ^ (r + j)))
        ((3 : ZMod (3 ^ (r + j))) ^ j * eta) =
      taoForwardDFTKernel
        (x : ZMod (3 ^ r))
        (eta : ZMod (3 ^ r)) := by
  unfold taoForwardDFTKernel
  have hhigh :
      (x : ZMod (3 ^ (r + j))) *
          ((3 : ZMod (3 ^ (r + j))) ^ j * eta) =
        (x * (3 ^ j * eta) : ℕ) := by
    simp only [Nat.cast_mul, Nat.cast_pow]
    norm_num
  have hlow :
      (x : ZMod (3 ^ r)) * (eta : ZMod (3 ^ r)) =
        (x * eta : ℕ) := by
    simp only [Nat.cast_mul]
  rw [hhigh, hlow]
  rw [show -((x * (3 ^ j * eta) : ℕ) : ZMod (3 ^ (r + j))) =
      ((-(x * (3 ^ j * eta) : ℕ) : ℤ) : ZMod (3 ^ (r + j))) by norm_num]
  rw [show -((x * eta : ℕ) : ZMod (3 ^ r)) =
      ((-(x * eta : ℕ) : ℤ) : ZMod (3 ^ r)) by norm_num]
  change
    ZMod.stdAddChar
        (((-(x * (3 ^ j * eta) : ℕ) : ℤ) :
          ZMod (3 ^ (r + j)))) =
      ZMod.stdAddChar
        (((-(x * eta : ℕ) : ℤ) : ZMod (3 ^ r)))
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

theorem taoForwardDFTKernel_three_pow_mul_eq_projection
    (r j : ℕ) (x eta : ZMod (3 ^ (r + j))) :
    taoForwardDFTKernel x
        ((3 : ZMod (3 ^ (r + j))) ^ j * eta) =
      taoForwardDFTKernel
        (taoZModThreeProjection (Nat.le_add_right r j) x)
        (taoZModThreeProjection (Nat.le_add_right r j) eta) := by
  conv_lhs =>
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val eta]
  conv_rhs =>
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val eta]
  simp only [taoZModThreeProjection_natCast]
  exact taoForwardDFTKernel_three_pow_mul_natCast r j x.val eta.val

theorem dft_syracPMF_three_pow_mul_eq_projection
    (r j : ℕ) (eta : ZMod (3 ^ (r + j))) :
    ZMod.dft (pmfComplexMass (syracPMF (r + j)))
        ((3 : ZMod (3 ^ (r + j))) ^ j * eta) =
      ZMod.dft (pmfComplexMass (syracPMF r))
        (taoZModThreeProjection (Nat.le_add_right r j) eta) := by
  let pi := taoZModThreeProjection (Nat.le_add_right r j)
  calc
    ZMod.dft (pmfComplexMass (syracPMF (r + j)))
        ((3 : ZMod (3 ^ (r + j))) ^ j * eta) =
      ∑' x : ZMod (3 ^ (r + j)),
        taoForwardDFTKernel x
            ((3 : ZMod (3 ^ (r + j))) ^ j * eta) *
          (((syracPMF (r + j) x).toReal : ℝ) : ℂ) := by
            have hsource :=
              tao_dft_pmfComplexMass_map_apply
                (syracPMF (r + j)) (fun x => x)
                ((3 : ZMod (3 ^ (r + j))) ^ j * eta)
            have hmap :
                (syracPMF (r + j)).map (fun x => x) =
                  syracPMF (r + j) := by
              exact PMF.map_id (syracPMF (r + j))
            rw [hmap] at hsource
            exact hsource
    _ = ∑' x : ZMod (3 ^ (r + j)),
        taoForwardDFTKernel (pi x) (pi eta) *
          (((syracPMF (r + j) x).toReal : ℝ) : ℂ) := by
            apply tsum_congr
            intro x
            rw [taoForwardDFTKernel_three_pow_mul_eq_projection]
    _ = ZMod.dft (pmfComplexMass ((syracPMF (r + j)).map pi))
          (pi eta) := by
            exact
              (tao_dft_pmfComplexMass_map_apply
                (syracPMF (r + j)) pi (pi eta)).symm
    _ = ZMod.dft (pmfComplexMass (syracPMF r)) (pi eta) := by
            rw [syracPMF_map_taoZModThreeProjection_eq_of_le]

theorem syracPMFPrimitivePolynomialDecayAt.dft_three_pow_mul_le
    {A : ℕ} {C : ℝ} (hdecay : syracPMFPrimitivePolynomialDecayAt A C)
    {r j : ℕ} (hr : 1 ≤ r) {eta : ZMod (3 ^ (r + j))}
    (heta : zmodThreePrimitive r
      (taoZModThreeProjection (Nat.le_add_right r j) eta)) :
    ‖ZMod.dft (pmfComplexMass (syracPMF (r + j)))
        ((3 : ZMod (3 ^ (r + j))) ^ j * eta)‖ ≤
      C / (r : ℝ) ^ A := by
  rw [dft_syracPMF_three_pow_mul_eq_projection]
  exact hdecay.apply hr heta

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.ConductorIndex
section
namespace Erdos1135

namespace Tao

theorem taoSection6_conductor_add_eq_tail_and_positive
    {n m k T j r : ℕ}
    (htail : k + 1 + T = n) (hconductor : j + r = T)
    (hhead : k + 1 ≤ m) (hfrequency : j < n - m) :
    r + j = T ∧ 1 ≤ r := by
  omega

theorem taoSection6_m_sub_k_le_conductor
    {n m k T j r : ℕ}
    (htail : k + 1 + T = n) (hconductor : j + r = T)
    (hhead : k + 1 ≤ m) (hfrequency : j < n - m) :
    m - k ≤ r := by
  omega

theorem taoSection6_head_add_frequency_add_conductor_eq
    {n k T j r : ℕ}
    (htail : k + 1 + T = n) (hconductor : j + r = T) :
    k + j + 1 + r = n := by
  omega

theorem taoSection6_n_le_twenty_mul_m_sub_k
    {n m k : ℕ} (hhead : k + 1 ≤ m)
    (hm : 9 * n ≤ 10 * m) (hk : 20 * k ≤ 17 * n) :
    n ≤ 20 * (m - k) := by
  omega

theorem taoSection6_conductor_index_bounds
    {n m k T j r : ℕ}
    (htail : k + 1 + T = n) (hconductor : j + r = T)
    (hhead : k + 1 ≤ m) (hfrequency : j < n - m)
    (hm : 9 * n ≤ 10 * m) (hk : 20 * k ≤ 17 * n) :
    r + j = T ∧
      1 ≤ r ∧
      m - k ≤ r ∧
      n ≤ 20 * (m - k) ∧
      n ≤ 20 * r := by
  have hadd_pos :=
    taoSection6_conductor_add_eq_tail_and_positive
      htail hconductor hhead hfrequency
  have hmkr :=
    taoSection6_m_sub_k_le_conductor
      htail hconductor hhead hfrequency
  have hnmk := taoSection6_n_le_twenty_mul_m_sub_k hhead hm hk
  omega

end Tao

end Erdos1135
end
