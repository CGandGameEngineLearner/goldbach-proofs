import Conjectures.EdgePublic.TothConditionalHistoryPath.ForkCollision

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

lemma word_geometry {d l r k R a_h h : ℕ} (hk1 : 1 ≤ k) (hR : 8 ≤ R)
    {z : X d l} {t : BoxInj d l r k} {e : Fin h → E d l} {n : ℕ} {w : Fin n → E d l}
    (hsep : PairSep d l R h e) (hgood : GoodH d l r k R a_h h z t e n w)
    {η : ℝ} (hη : 0 ≤ η) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let mask : Fin h → Bool := fun i =>
      decide (isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w))
    ∃ p : Fin h → Fin k × Fin k,
      (∀ i j, mask i = true → mask j = true →
        (i ≠ j → (p i).1 ≠ (p j).1 ∧ (p i).2 ≠ (p j).2) ∧ (p i).1 ≠ (p j).2) ∧
      ∀ (L : List (Fin h)), L.Nodup → L.length ≤ h →
        ∀ (τ : Equiv.Perm (Fin k)) (q : ℕ),
        let π := (segPerm σ T hT * τ) *
          (L.map (fun i => if mask i then Equiv.swap (p i).1 (p i).2 else 1)).prod
        |ranks d l ((σ * liftPerm T hT τ) *
          (L.map (fun i => step d l (e i))).reverse.prod) q -
           η * ranksK k π q| ≤
          (h:ℝ) * (a_h:ℝ) / (V d l:ℝ) +
          maxUncut σ T +
          (univ : Finset (Fin k)).sup' ⟨⟨0,hk1⟩,mem_univ _⟩
            (fun x => |(∑ y ∈ orbitOf π x, segWeight σ T hT y) -
              (lenK k π x : ℝ) * (cutMass σ T hT / (k : ℝ))|) +
          (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
          |cutMass σ T hT - η| := by
  intro σ T hT mask
  have arcs (i : Fin h) (hi : mask i = true) :=
    hgood.2.2.2.1 i ((hgood.1 i).mpr (of_decide_eq_true hi))
  have sep := hgood.2.2.2.2
  have choosePair (i : Fin h) : ∃ p : Fin k × Fin k, mask i = true →
      (e i).1 ∈ inArc σ T hT p.1 ∧ edgeEnd2 (e i) ∈ inArc σ T hT p.2 := by
    by_cases hi : mask i = true
    · obtain ⟨a,ha⟩ := (arcs i hi).1
      obtain ⟨b,hb⟩ := (arcs i hi).2.1
      exact ⟨(a,b),fun _ => ⟨ha,hb⟩⟩
    · exact ⟨(⟨0,hk1⟩,⟨0,hk1⟩),fun h' => (hi h').elim⟩
  choose p hp using choosePair
  have pair : ∀ i j, mask i = true → mask j = true →
      (i ≠ j → (p i).1 ≠ (p j).1 ∧ (p i).2 ≠ (p j).2) ∧ (p i).1 ≠ (p j).2 := by
    intro i j hi hj
    obtain ⟨ai,bi⟩ := hp i hi
    obtain ⟨aj,bj⟩ := hp j hj
    constructor
    · intro hij
      constructor
      · intro eij
        rw [← eij] at aj
        exact sep i j hij _ ⟨Or.inl ai,Or.inl aj⟩
      · intro eij
        rw [← eij] at bj
        exact sep i j hij _ ⟨Or.inr bi,Or.inr bj⟩
    · intro eij
      rw [← eij] at bj
      by_cases hij : i = j
      · subst j
        exact (arcs i hi).2.2 _ ⟨ai,bj⟩
      · exact sep i j hij _ ⟨Or.inl ai,Or.inr bj⟩
  refine ⟨p,pair,?_⟩
  intro L hl hlen τ q π
  have h₁ := geom_prefix hR hsep hgood L hl hlen τ q
  have h₂ := geom_segments hk1 σ T hT e mask p hp pair hη L hl τ q
  have htri := abs_sub_le (ranks d l ((σ * liftPerm T hT τ) *
     (L.map (fun i => step d l (e i))).reverse.prod) q)
     (ranks d l ((σ * liftPerm T hT τ) *
       ((L.filter mask).map (fun i => step d l (e i))).prod) q)
     (η * ranksK k π q)
  refine htri.trans ((add_le_add h₁ h₂).trans_eq ?_)
  simp only [add_assoc]
  rfl

lemma sides_avg {d l h k n : ℕ} (hk : 1 ≤ k) {η B : ℝ}
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F) (s : Equiv.Perm (Fin k))
    (ζ : Equiv.Perm (Fin k) → Equiv.Perm (X d l))
    (e : Fin h → E d l) (u : Fin h → Bool) (p : Fin h → Fin k × Fin k)
    (dev : Equiv.Perm (Fin k) → ℝ)
    (hr : ∀ (L : List (Fin h)), L.Nodup → L.length ≤ h →
        ∀ (τ : Equiv.Perm (Fin k)) (q : ℕ),
        let π := (s * τ) * (L.map (fun i => if u i then Equiv.swap (p i).1 (p i).2 else 1)).prod
        |ranks d l (ζ τ * (L.map (fun i => step d l (e i))).reverse.prod) q -
           η * ranksK k π q| ≤ B + dev π)
    (hd : ∀ π, 0 ≤ dev π)
    (a : Fin n → Fin h) (ha : Function.Injective a) :
    unifK k (fun τ => |rawSide F (e ∘ a) (ζ τ) - F (record η (u ∘ a) (p ∘ a) (s*τ))|) ≤
      B + ((n:ℝ)+1) * unifK k dev := by
  let R (j : Fin (n+1)) := (((List.finRange n).take j.val).map
    (fun i => if (u ∘ a) i then Equiv.swap ((p ∘ a) i).1 ((p ∘ a) i).2 else 1)).prod
  have hh : n ≤ h := by simpa using Fintype.card_le_of_injective a ha
  let bd (τ : Equiv.Perm (Fin k)) := B + ∑ j : Fin (n+1), dev (s * τ * R j)
  have hp (τ : Equiv.Perm (Fin k)) :
      |rawSide F (e ∘ a) (ζ τ) - F (record η (u ∘ a) (p ∘ a) (s*τ))| ≤ bd τ := by
    have hpj (j : Fin (n+1)) (q : ℕ) :
        |ranks d l (ζ τ * (((List.finRange n).take j.val).map
          (fun i => step d l ((e ∘ a) i))).reverse.prod) q -
           readK k η (s * τ * R j) q| ≤ bd τ := by
      let L := ((List.finRange n).take j.val).map a
      have hn : L.Nodup :=
        ((List.nodup_finRange n).sublist (List.take_sublist _ _)).map ha
      have hl : L.length ≤ h := by simp [L]; omega
      have ht := hr L hn hl τ q
      simp only [L, List.map_map, Function.comp_def] at ht
      exact ht.trans (add_le_add le_rfl
        (single_le_sum (f := fun j => dev (s * τ * R j)) (fun j _ => hd _) (mem_univ j)))
    exact hf.2.2 (n+1) _ _ (bd τ) ((abs_nonneg _).trans (hpj 0 0)) hpj
  refine (unifK_mono hp).trans_eq ?_
  unfold bd
  rw [unifK_add, unifK_const, unifK_sum]
  have hdev (j : Fin (n+1)) : unifK k (fun τ => dev (s * τ * R j)) = unifK k dev := by
    rw [unifK_mul_left k s (fun π => dev (π * R j)), unifK_mul_right k (R j) dev]
  simp only [hdev, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

lemma center_prod_loss (x y v w c : ℝ) (hv : |v| ≤ 1) (hy : |y| ≤ 1) (hc : |c| ≤ 1) :
    |center x c * center y c - center v c * center w c| ≤ (|x-v|+|y-w|)/2 := by
  have heq : center x c * center y c - center v c * center w c =
      ((x-v)*center y c+center v c*(y-w))/2 := by unfold center; ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (by norm_num)
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (center_bound hy hc))
    (mul_le_of_le_one_left (abs_nonneg _) (center_bound hv hc))

def realBoth {d l h k : ℕ} (η q : ℝ) (F : List (ℕ → ℝ) → ℝ)
    (e : Fin (h+h) → E d l) (σ : Equiv.Perm (X d l)) (π : Equiv.Perm (Fin k)) :=
  center (rawSide F (e ∘ Fin.castAdd h) σ) (finitePath k η q F h π) *
  center (rawSide F (e ∘ Fin.natAdd h) σ) (finitePath k η q F h π)

lemma realBoth_bound {d l h k : ℕ} (hk : 1 ≤ k)
    (η q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F)
    (e : Fin (h+h) → E d l) (σ : Equiv.Perm (X d l)) (π : Equiv.Perm (Fin k)) :
    |realBoth η q F e σ π| ≤ 1 := by
  have hc (e : Fin h → E d l) : |center (rawSide F e σ) (finitePath k η q F h π)| ≤ 1 :=
    center_bound (hf.1 _) (finite_bound hk η q hq hq' F hf h π)
  rw [realBoth, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc _)).trans (hc _)


end
end Path765
