import Conjectures.EdgePublic.TothConditionalHistoryPath.Geometry

/- The path-switching argument adapts Usha411 in
   Conjectures.EdgePublic.TothQuantitativePrefixLaw, by ushuaia05,
   commit 46f2727af48528cbd27dba887d5f64981926c550 (Apache-2.0),
   and the earlier TothEarlyWindowSharpCovariance argument by overmanou.
   Here the path functional is arbitrary, the two edge words share one
   initial permutation, and the comparison is centered conditionally. -/

namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Finset Usha411

lemma good_fork {d l r k R ah n : ℕ} (hk : 1 ≤ k) (hR : 8 ≤ R)
    {z : X d l} {t : BoxInj d l r k} {e : Fin (n+n) → E d l} {m : ℕ} {w : Fin m → E d l}
    (hsep : PairSep d l R (n+n) e) (hg : GoodH d l r k R ah (n+n) z t e m w)
    {η q : ℝ} (hη : 0 ≤ η) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F) :
    let σ := net d l m w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let u := maskOf R ah e m w
    let h := n+n
    |unifK k (fun τ => realBoth η q F e (σ * liftPerm T hT τ) (segPerm σ T hT * τ)) -
      maskBoth k η q F u| ≤
      2 * maxUncut σ T + 2 * |cutMass σ T hT - η| +
      ((h:ℝ)+2) * Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) +
      (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
      (h : ℝ) * (ah : ℝ) / (V d l : ℝ) + 8 * (h : ℝ) ^ 2 / (k : ℝ) := by
  intro σ T hT u h
  obtain ⟨p,hp,hr⟩ := word_geometry hk hR hsep hg hη
  have hcol := fork_collision hk η q hq hq' F hf (u := u) (p := p) hp
  let dev (π : Equiv.Perm (Fin k)) := (univ : Finset (Fin k)).sup' ⟨⟨0,hk⟩,mem_univ _⟩
    (fun x => |(∑ y ∈ orbitOf π x, segWeight σ T hT y) -
    (lenK k π x : ℝ) * (cutMass σ T hT / (k : ℝ))|)
  have hd (π : Equiv.Perm (Fin k)) : 0 ≤ dev π := by
    exact (abs_nonneg _).trans (le_sup' (f := fun x =>
      |(∑ y ∈ orbitOf π x, segWeight σ T hT y) -
      (lenK k π x : ℝ) * (cutMass σ T hT / (k : ℝ))|) (mem_univ ⟨0,hk⟩))
  let s := segPerm σ T hT
  let ζ (τ : Equiv.Perm (Fin k)) := σ * liftPerm T hT τ
  let W := (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i))))
  let B := (h : ℝ) * (ah : ℝ) / (V d l : ℝ) + maxUncut σ T + W + |cutMass σ T hT - η|
  let err (a : Fin n → Fin h) (τ : Equiv.Perm (Fin k)) :=
    |rawSide F (e ∘ a) (ζ τ) - F (record η (u ∘ a) (p ∘ a) (s*τ))|
  have hSide (a : Fin n → Fin h) (ha : Function.Injective a) :
      unifK k (err a) ≤ B + ((n:ℝ)+1) * unifK k dev := by
    apply sides_avg hk (η := η) F hf s ζ e u p dev _ hd a ha
    intro L hL hlen τ j π
    refine (hr L hL hlen τ j).trans_eq ?_
    change (h:ℝ)*(ah:ℝ)/(V d l:ℝ) + maxUncut σ T + dev π + W + |cutMass σ T hT - η| = B + dev π
    unfold B
    ring
  have hleft := hSide (Fin.castAdd n) (Fin.castAdd_injective n n)
  have hright := hSide (Fin.natAdd n) (by
    intro i j hij
    exact Fin.ext (by simpa using congrArg Fin.val hij))
  let A (τ) := realBoth η q F e (ζ τ) (s*τ)
  let C (τ) := pairBoth η q F u p (s*τ)
  have hdiff (τ) :
      |A τ - C τ| ≤ 1/2 * (err (Fin.castAdd n) τ + err (Fin.natAdd n) τ) := by
    rw [one_div, ← div_eq_inv_mul]
    exact center_prod_loss _ _ _ _ _ (hf.1 _) (hf.1 _) (finite_bound hk η q hq hq' F hf n (s*τ))
  have h1 : |unifK k A - unifK k C| ≤ B + ((n:ℝ)+1) * unifK k dev := by
    rw [← unifK_sub]
    refine (abs_unifK_le _).trans ((unifK_mono hdiff).trans ?_)
    rw [unifK_smul, unifK_add]
    linarith only [hleft, hright]
  have he : unifK k C = unifK k (pairBoth η q F u p) :=
    unifK_mul_left k s (pairBoth η q F u p)
  rw [he] at h1
  refine (abs_sub_le _ (unifK k (pairBoth η q F u p)) _).trans
    ((add_le_add h1 hcol).trans ?_)
  have hv : unifK k dev ≤ Real.sqrt (∑ j : Fin k, (segWeight σ T hT j)^2) :=
    unifK_max_cycle_dev_le hk (segWeight σ T hT)
  have hmul : ((n:ℝ)+1)*unifK k dev ≤
      ((h:ℝ)+2) * Real.sqrt (∑ j : Fin k, (segWeight σ T hT j)^2) :=
    (mul_le_mul_of_nonneg_left hv (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by unfold h; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
        (Real.sqrt_nonneg _))
  unfold B W
  linarith only [hmul, maxUncut_nonneg σ T, abs_nonneg (cutMass σ T hT - η)]


end
end Path765
