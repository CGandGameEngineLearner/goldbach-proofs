import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band32A

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section MinorFixedCode. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorFixedCode

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorEdgeSplit FiveCycle.MinorProjective FiveCycle.MinorDifference

open FiveCycle.MinorOneCode FiveCycle.MinorPairPrice

open FiveCycle.MinorPositive FiveCycle.MinorLine FiveCycle.MinorFrame
open FiveCycle.MinorDirection FiveCycle.MinorUniqueEdge

open FiveCycle.MinorEdgeSpacing

set_option maxHeartbeats 850000 in
noncomputable def hits (d : Data) (t : Point) (x : Site d) (i : ↥d.I) (p : ℕ)
    (w : Choice d) :=
  (links d t).filter fun e => source d.r e = x ∧ primeAt d e i = p ∧ showAt d e i w

variable {d : Data} {t : Point} {e e' : Edge d} {x : Site d} {i : ↥d.I}
    {p : ℕ} {w : Choice d}

set_option maxHeartbeats 850000 in
theorem mem : e ∈ hits d t x i p w ↔
    e ∈ links d t ∧ source d.r e = x ∧ primeAt d e i = p ∧ showAt d e i w := Finset.mem_filter

set_option maxHeartbeats 850000 in
theorem same_index {j : ↥d.I} (h : primeAt d e i = primeAt d e' j) : i = j := by
  apply Subtype.ext
  by_contra hn
  exact Finset.disjoint_left.mp (BandFamily.disjoint d.hf (le_trans (by decide) d.hg)
    i.property j.property hn) (d.r e.1.1.1 i).property
    (show primeAt d e i ∈ d.P j.val from h.symm ▸ (d.r e'.1.1.1 j).property)

set_option maxHeartbeats 850000 in
theorem separate (h : e ∈ hits d t x i p w) (h' : e' ∈ hits d t x i p w)
    (hq : e.1.2.1.1 = e'.1.2.1.1) (ha : e.1.1.1 = e'.1.1.1) (hne : e ≠ e') :
    (p:ℝ) ≤ 4*|dir d t e - dir d t e'| := by
  obtain ⟨he,hx,hp,hs⟩ := mem.mp h
  obtain ⟨he',hx',hp',hs'⟩ := mem.mp h'
  exact space_bound he he' hp hs hp' hs' (hx.trans hx'.symm) hq ha hne

set_option maxHeartbeats 850000 in
theorem card (hp : 0 < p) (E : Finset (Edge d)) (hE : E ⊆ hits d t x i p w)
    (q : MinorArray.Pick d.I (width d.b+1)) (a : ℕ)
    (hf : ∀ e ∈ E, e.1.2.1.1 = q ∧ e.1.1.1 = a) :
    (E.card:ℝ) ≤ 8*(↑(2^d.y:ℕ):ℝ)/p+1 := by
  refine MinorSeparated.bound E (dir d t) _ _ (by positivity) (by positivity) ?_ ?_
  · intro e he
    have hl := (mem.mp (hE he)).1
    have hm := (MinorEdgeWeights.mem.mp hl).1
    have ht := (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).1
    have hw := (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2
    have h : |e.1.2.2| ≤ (↑(2^d.y:ℕ):ℤ) := abs_le.mpr (Finset.mem_Icc.mp hw)
    have hh : 1 < height d t e.2.2 := (MinorEdgeSpacing.short (MinorEdgeWeights.mem.mp hl).2.2).1
    rw [dir,abs_div,abs_of_pos (zero_lt_one.trans hh)]
    exact (div_le_self (abs_nonneg _) hh.le).trans (by exact_mod_cast h)
  · intro e he e' he' hn
    exact separate (hE he) (hE he') ((hf _ he).1.trans (hf _ he').1.symm)
      ((hf _ he).2.trans (hf _ he').2.symm) hn

end FiveCycle.MinorFixedCode
end

/- Upstream section MinorHigherWeight. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorHigherWeight

open MinorCase (Data)
open MinorMidpoint (Point)
open MinorNetwork (Edge)
open MinorEdgeWeights (links)
open MinorTarget (width)
open MinorOneCode (higher primeAt prob)

theorem primeAt_injective (d : Data) (e : Edge d) : Function.Injective (primeAt d e) := by
  intro i j he
  apply Subtype.ext
  by_contra hn
  exact Finset.disjoint_left.mp (BandFamily.disjoint d.hf (le_trans (by decide) d.hg)
    i.property j.property hn) (d.r e.1.1.1 i).property
    (show primeAt d e i ∈ d.P j.val from he.symm ▸ (d.r e.1.1.1 j).property)

theorem prob_higher (d : Data) (e : Edge d) (i : ↥d.I) :
    prob (higher d e i) =
      ∏ j ∈ (Finset.univ : Finset ↥d.I).filter (fun j => i < j), 1/((primeAt d e j:ℝ)+1) := by
  rw [prob, higher, Finset.prod_image (primeAt_injective d e).injOn]

theorem bound {d : Data} {t : Point} {e : Edge d} (he : e ∈ links d t) (i : ↥d.I) :
    MinorGraph.rate d.i e.1.2.1 * prob (higher d e i) ≤
      (1/(↑(width d.b+1:ℕ):ℝ)^8000)*
        ∏ j ∈ (Finset.univ : Finset ↥d.I).filter (fun j => i < j),
          (1/((d.r e.1.1.1 j).val:ℝ))/MarkHarmonic.mass (d.P j.val) := by
  let R : ℝ := 1/(↑(width d.b+1:ℕ):ℝ)^8000
  let V := MinorProb.V d.I d.P
  let T := (Finset.univ : Finset ↥d.I).filter (fun j => i < j)
  let a (j : ↥d.I) : ℝ := 1/(primeAt d e j:ℝ)
  let v (j : ↥d.I) : ℝ := MarkHarmonic.mass (d.P j.val)
  have ha (j : ↥d.I) : 0 ≤ a j := by dsimp only [a]; positivity
  have hv (j : ↥d.I) : 1 ≤ v j := (d.hf.size j.val j.property).1
  have hV : 0 ≤ V := zero_le_one.trans (MinorVertex.one_le d.hf)
  have hVprod : (∏ j ∈ T, v j) ≤ V := by
    dsimp only [V, MinorProb.V]
    rw [← Finset.prod_coe_sort d.I (fun j : ℕ => MarkHarmonic.mass (d.P j))]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ T)
      (fun j _ => zero_le_one.trans (hv j)) (fun j _ _ => hv j)
  have hR : 0 ≤ R := div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)
  have hp : 0 ≤ prob (higher d e i) := Finset.prod_nonneg fun _ _ => by positivity
  have hprob : prob (higher d e i) ≤ ∏ j ∈ T, a j := by
    rw [prob_higher]
    apply Finset.prod_le_prod₀
    · intro j _
      positivity
    · intro j _
      exact one_div_le_one_div_of_le (by exact_mod_cast (MinorTag.is_prime d.hf (d.r e.1.1.1) j).pos)
        (le_add_of_nonneg_right zero_le_one)
  change MinorGraph.rate d.i e.1.2.1 * prob (higher d e i) ≤ R*(∏ j ∈ T, a j/v j)
  calc
    _ ≤ (R/V)*prob (higher d e i) :=
      mul_le_mul_of_nonneg_right (MinorIncomingWeight.rate_bound he) hp
    _ = R*(prob (higher d e i)/V) := by rw [div_mul_eq_mul_div, mul_div_assoc]
    _ ≤ R*((∏ j ∈ T, a j)/V) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprob hV) hR
    _ ≤ R*((∏ j ∈ T, a j)/(∏ j ∈ T, v j)) := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ?_ ?_ hVprod) hR
      · exact Finset.prod_nonneg fun j _ => ha j
      · exact Finset.prod_pos fun j _ => zero_lt_one.trans_le (hv j)
    _ = _ := congrArg (R * ·) (Finset.prod_div_distrib (s:=T) a v).symm

end FiveCycle.MinorHigherWeight
end

/- Upstream section MinorFixIndex. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorFixIndex

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorEdgeSplit FiveCycle.MinorProjective FiveCycle.MinorDifference

open FiveCycle.MinorOneCode FiveCycle.MinorPairPrice

open FiveCycle.MinorPositive FiveCycle.MinorLine FiveCycle.MinorFrame
open FiveCycle.MinorDirection FiveCycle.MinorUniqueEdge

open FiveCycle.MinorEdgeSpacing

open FiveCycle.MinorFixedCode

set_option maxHeartbeats 850000 in
def Cost (d : Data) (t : Point) (k : Edge d → ℝ) (R : ℝ) :=
  ∀ x ∈ space d t, ∀ (i : ↥d.I) (p : ℕ) (w : Choice d), (hits d t x i p w).Nonempty →
    (∑ e ∈ hits d t x i p w, k e*prob (higher d e i)) ≤ R

set_option maxHeartbeats 850000 in
theorem marked {d : Data} {t : Point} {k : Edge d → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hc : Cost d t k R) : Marked d t k R := by
  rintro ⟨x,p⟩ hx w
  let S := ((marks d t).filter (fun z => key d z = (x,p))).filter fun z => showAt d z.1 z.2 w
  rw [← Finset.sum_filter]
  change (∑ z ∈ S, feeAt d k z) ≤ R
  have hm (z : Mark d) : z ∈ S ↔ z.1 ∈ hits d t x z.2 p w := by
    simp only [S,marks,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true,key,
      Prod.mk.injEq,MinorFixedCode.mem,and_assoc]
  by_cases hs : S.Nonempty
  · obtain ⟨⟨a,i⟩,ha⟩ := hs
    have ha' : a ∈ hits d t x i p w := (hm _).mp ha
    have hi (z) (hz : z ∈ S) : z.2 = i :=
      same_index (((MinorFixedCode.mem.mp ((hm z).mp hz)).2.2.1).trans
        (MinorFixedCode.mem.mp ha').2.2.1.symm)
    have h1 : x ∈ space d t := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    refine le_trans (le_of_eq ?_) (hc x h1 i p w ⟨_,ha'⟩)
    refine Finset.sum_bij' (fun z _ => z.1) (fun e _ => (e,i)) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      exact hi z hz ▸ (hm z).mp hz
    · exact fun e he => (hm (e,i)).mpr he
    · exact fun z hz => Prod.ext rfl (hi z hz).symm
    · exact fun _ _ => rfl
    · intro z hz
      rw [feeAt,hi z hz]
  rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.sum_empty]
  exact hR

end FiveCycle.MinorFixIndex
end

/- Upstream section MinorTagSplit. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorTagSplit

open TagChoice (Tags product)
open MinorMenu (high)
open MinorTrial (low lowerSet)
open PairTags (tags)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ}

theorem product_split (f : Tags I P) (i : ↥I) :
    product f = (f i).val * high i f * low i f := by
  let S := (Finset.univ : Finset ↥I).erase i
  have hh : S.filter (fun j => i.val < j.val) =
      (Finset.univ : Finset ↥I).filter (fun j => i.val < j.val) := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun hj => hj.2, fun hj => ⟨fun he => hj.ne (congrArg Subtype.val he.symm), hj⟩⟩
  have hl : S.filter (fun j => ¬ i.val < j.val) =
      (Finset.univ : Finset ↥I).filter (fun j => j.val < i.val) := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨hne, hnot⟩
      have hne' : j.val ≠ i.val := fun he => hne (Subtype.ext he)
      omega
    · intro hj
      exact ⟨fun he => hj.ne (congrArg Subtype.val he), not_lt_of_ge hj.le⟩
  calc
    _ = (f i).val * (∏ j ∈ S, (f j).val) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    _ = (f i).val * (high i f * low i f) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => i.val < j.val)
        (fun j => (f j).val), hh, hl, high, low]
    _ = _ := (mul_assoc _ _ _).symm

theorem high_eq (i : ↥I) (f g : Tags I P) (h : ∀ j : ↥I, i < j → f j = g j) :
    high i f = high i g := by
  exact Finset.prod_congr rfl fun j hj =>
    congrArg Subtype.val (h j (Finset.mem_filter.mp hj).2)

theorem tag_eq {y a p : ℕ} (r : ℕ → Tags I P) (i : ↥I) (f : Tags I P)
    (hr : ∀ b ∈ tags I P y, product (r b) = b)
    (ha : a ∈ tags I P y) (hp : (r a i).val = p)
    (hf : ∀ j : ↥I, i < j → r a j = f j) :
    a = p * high i f * low i (r a) := calc
    _ = product (r a) := (hr a ha).symm
    _ = _ := by rw [product_split (r a) i, hp, high_eq i (r a) f hf]

theorem card_le {y : ℕ} (r : ℕ → Tags I P) (i : ↥I) (p : ℕ) (f : Tags I P)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) :
    ((tags I P y).filter (fun a => (r a i).val = p ∧
      ∀ j : ↥I, i < j → r a j = f j)).card ≤ (lowerSet I P i).card := by
  refine Finset.card_le_card_of_injOn (fun a => low i (r a)) ?_ ?_
  · intro a _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (r a))
  · intro a ha b hb h
    obtain ⟨ha, hpa, hfa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hpb, hfb⟩ := Finset.mem_filter.mp hb
    calc
      a = p * high i f * low i (r a) := tag_eq r i f hr ha hpa hfa
      _ = p * high i f * low i (r b) := congrArg (fun n => p * high i f * n) h
      _ = b := (tag_eq r i f hr hb hpb hfb).symm

end FiveCycle.MinorTagSplit
end

/- Upstream section MinorSpacingPrice. -/
section
namespace FiveCycle.MinorSpacingPrice

theorem bound {b p Y C : ℕ} (hb : 2^28 ≤ b) (hp : b^900 < p) (hY : p < 2*Y)
    (hC : C^20 ≤ p) :
    (5*(b:ℝ)^192/Y)*(C:ℝ)*(8*(Y:ℝ)/p+1) ≤ 210/(b:ℝ)^258 := by
  have hb₁ : 1 ≤ b := (by decide : 1 ≤ 2^28).trans hb
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hb₁)
  have hp₀ : 0 < p := (Nat.zero_le _).trans_lt hp
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp₀
  have hY' : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hCP : C*b^450 ≤ p := by
    by_cases h : C ≤ b^450
    · calc
        _ ≤ b^450*b^450 := Nat.mul_le_mul_right _ h
        _ = b^900 := (pow_add b 450 450).symm
        _ ≤ p := hp.le
    · have hbC : b^450 ≤ C := le_of_not_ge h
      have hC₁ : 1 ≤ C := (one_le_pow₀ hb₁).trans hbC
      calc
        _ ≤ C*C := Nat.mul_le_mul_left _ hbC
        _ = C^2 := (pow_two C).symm
        _ ≤ C^20 := pow_le_pow_right₀ hC₁ (by decide)
        _ ≤ p := hC
  have hratio : (C:ℝ)/p ≤ 1/(b:ℝ)^450 := by
    apply (div_le_div_iff₀ hp' (pow_pos hb' _)).mpr
    rw [one_mul]
    exact_mod_cast hCP
  have hone : (1:ℝ) ≤ 2*(Y:ℝ)/p := by
    apply (le_div_iff₀ hp').mpr
    rw [one_mul]
    exact_mod_cast hY.le
  have hcount : 8*(Y:ℝ)/p+1 ≤ 10*(Y:ℝ)/p := calc
    _ ≤ 8*(Y:ℝ)/p+2*(Y:ℝ)/p := add_le_add_right hone _
    _ = _ := by ring
  have hcancel : (b:ℝ)^192*(1/(b:ℝ)^450) = 1/(b:ℝ)^258 := by
    rw [show (b:ℝ)^450 = (b:ℝ)^192*(b:ℝ)^258 from pow_add _ 192 258,
      ← mul_div_assoc, mul_div_mul_left _ _ (pow_pos hb' _).ne']
  calc
    _ ≤ (5*(b:ℝ)^192/Y)*(C:ℝ)*(10*(Y:ℝ)/p) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = ((5*(b:ℝ)^192/Y)*(Y:ℝ))*(10*((C:ℝ)/p)) := by ring
    _ = 50*(b:ℝ)^192*((C:ℝ)/p) := by rw [div_mul_cancel₀ _ hY'.ne']; ring
    _ ≤ 50*(b:ℝ)^192*(1/(b:ℝ)^450) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 50/(b:ℝ)^258 := by rw [mul_assoc, hcancel, mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)

end FiveCycle.MinorSpacingPrice
end

/- Upstream section MinorHigherMarginal. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorHigherMarginal

open TagChoice (Tags)
open MinorArray (Arr)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ}

def matchAbove (i : ↥I) (g : Tags I P) (X : Arr I P 1) : Prop :=
  ∀ j : ↥I, i < j → g j = X 0 j

theorem marginal {J b : ℕ} (hf : BandFamily.Family J b I P) (i : ↥I) (g : Tags I P) :
    (∏ j ∈ (Finset.univ : Finset ↥I).filter (fun j => i < j),
      (1/((g j).val:ℝ))/MarkHarmonic.mass (P j.val)) =
    ∑ X : Arr I P 1, if matchAbove i g X then MinorProb.prob X else 0 := by
  let w (j : ↥I) (p : ↥(P j.val)) : ℝ :=
    (1/(p.val:ℝ))/MarkHarmonic.mass (P j.val)
  let S (j : ↥I) : Finset ↥(P j.val) := if i < j then {g j} else Finset.univ
  have hw (j : ↥I) : (∑ p : ↥(P j.val), w j p) = 1 := by
    have hm := (hf.size j.val j.property).1
    dsimp only [w]
    rw [← Finset.sum_div, Finset.sum_coe_sort (P j.val) (fun p : ℕ => 1/(p:ℝ))]
    exact div_self (ne_of_gt (zero_lt_one.trans_le hm))
  have hS (f : Tags I P) :
      f ∈ Fintype.piFinset S ↔ matchAbove i g (fun _ => f) := by
    rw [Fintype.mem_piFinset]
    constructor
    · intro h j hj
      exact (by simpa only [S, if_pos hj, Finset.mem_singleton] using h j : f j = g j).symm
    · intro h j
      by_cases hj : i < j
      · simp only [S, if_pos hj, Finset.mem_singleton]
        exact (h j hj).symm
      · simp only [S, if_neg hj, Finset.mem_univ]
  change (∏ j ∈ Finset.univ.filter (fun j : ↥I => i < j), w j (g j)) = _
  calc
    _ = ∏ j : ↥I, (∑ p ∈ S j, w j p) := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : i < j
      · simp only [S, if_pos hj, Finset.sum_singleton]
      · simp only [S, if_neg hj, hw]
    _ = ∑ f ∈ Fintype.piFinset S, ∏ j, w j (f j) := Finset.prod_univ_sum _ _
    _ = ∑ f ∈ Fintype.piFinset S, MinorProb.prob (m:=1) (fun _ => f) := by
      apply Finset.sum_congr rfl
      intro f _
      exact MinorIncomingWeight.prob_one_product f
    _ = ∑ X : Arr I P 1, if matchAbove i g X then MinorProb.prob X else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun f _ => (fun _ => f : Arr I P 1)) ?_ ?_ ?_ ?_
      · intro f h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS f).mp h⟩
      · intro f _ f' _ he
        exact congrFun he 0
      · intro X hX
        have he : (fun _ => X 0 : Arr I P 1) = X := by
          funext j
          have hj : j = 0 := Subsingleton.elim _ _
          rw [hj]
        refine ⟨X 0, (hS _).mpr ?_, he⟩
        rw [he]
        exact (Finset.mem_filter.mp hX).2
      · intro f _
        rfl

end FiveCycle.MinorHigherMarginal
end

/- Upstream section MinorRoughFill. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorRoughFill

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorEdgeSplit FiveCycle.MinorProjective FiveCycle.MinorDifference

open FiveCycle.MinorOneCode FiveCycle.MinorPairPrice

open FiveCycle.MinorPositive FiveCycle.MinorLine FiveCycle.MinorFrame
open FiveCycle.MinorDirection FiveCycle.MinorUniqueEdge

open FiveCycle.MinorEdgeSpacing

open FiveCycle.MinorFixedCode

open FiveCycle.MinorHigherMarginal
open FiveCycle.MinorArray (Arr Pick)
open FiveCycle.PairTags (tags)
open FiveCycle.MinorTrial (lowerSet)
open FiveCycle.MinorFixIndex
variable {d : Data} {t : Point} {x : Site d} {i : ↥d.I} {p : ℕ} {w : Choice d}

set_option maxHeartbeats 850000 in
theorem by_fibers {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β) (f : α → β)
    (R : ℝ) (h : ∀ a ∈ A, f a ∈ B)
    (hg : ∀ b ∈ B, ((A.filter fun a => f a = b).card:ℝ) ≤ R) :
    (A.card:ℝ) ≤ B.card * R := by
  have hmap : Set.MapsTo f A B := fun a ha => h a ha
  calc
    _ = ∑ _a ∈ A, (1:ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    _ = _ := (Finset.sum_fiberwise_of_maps_to hmap (fun _ => (1:ℝ))).symm
    _ ≤ ∑ _b ∈ B, R := by
      apply Finset.sum_le_sum
      intro b hb
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact hg b hb
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

set_option maxHeartbeats 850000 in
noncomputable def fill (E : Finset (Edge d)) (i : ↥d.I) (X : Arr d.I d.P 1) :=
  E.filter fun e => matchAbove i (d.r e.1.1.1) X

set_option maxHeartbeats 850000 in
theorem count (hp : 0 < p) (X : Arr d.I d.P 1) :
    ((fill (hits d t x i p w) i X).card:ℝ) ≤
    ((↑(width d.b+1:ℕ):ℝ)^8000*(lowerSet d.I d.P i).card)*(8*(↑(2^d.y:ℕ):ℝ)/p+1) := by
  let A := fill (hits d t x i p w) i X
  let T := (tags d.I d.P d.y).filter (fun a => (d.r a i).val = p ∧
    ∀ j : ↥d.I, i < j → d.r a j = X 0 j)
  let B := (Finset.univ : Finset (Pick d.I (width d.b+1))) ×ˢ T
  let f := fun e : Edge d => (e.1.2.1.1,e.1.1.1)
  refine le_trans (by_fibers A B f (8*(↑(2^d.y:ℕ):ℝ)/p+1) ?_ ?_) ?_
  · intro e he
    obtain ⟨he,hh⟩ := Finset.mem_filter.mp he
    obtain ⟨hl,_,heq,_⟩ := MinorFixedCode.mem.mp he
    have hm := (MinorEdgeWeights.mem.mp hl).1
    have hg := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).1).1
    have ha := (Finset.mem_product.mp (Finset.mem_filter.mp hg).1).1
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨ha,heq,hh⟩⟩
  · rintro ⟨q,a⟩ _
    apply MinorFixedCode.card (t:=t) (x:=x) (i:=i) (w:=w) hp _ _ q a
    · intro e he
      exact Prod.mk.inj (Finset.mem_filter.mp he).2
    · exact fun _ he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold B Pick
    rw [Finset.card_product,Finset.card_univ,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,d.hf.card,Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (MinorTagSplit.card_le d.r i p (X 0) d.sec))
      (pow_nonneg (Nat.cast_nonneg _) _)

set_option maxHeartbeats 850000 in
theorem bound (h : (hits d t x i p w).Nonempty) (X : Arr d.I d.P 1) :
    (5*(d.b:ℝ)^192/↑(2^d.y:ℕ))*(1/(↑(width d.b+1:ℕ):ℝ)^8000)*
      ((fill (hits d t x i p w) i X).card:ℝ) ≤ 210/(d.b:ℝ)^258 := by
  obtain ⟨e,he⟩ := h
  obtain ⟨hl,_,hp,_⟩ := MinorFixedCode.mem.mp he
  obtain ⟨hpr,hb,hy⟩ := new_prime hl hp
  have hm : p ∈ d.P i.val := hp ▸ (d.r e.1.1.1 i).property
  have hb' : 0 < d.b := lt_of_lt_of_le (by decide) d.hb
  have hc : (lowerSet d.I d.P i).card^20 ≤ p :=
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (pow_pos hb' 8000)) 20).trans (d.trial i p hm)
  refine le_trans (mul_le_mul_of_nonneg_left (count (t:=t) (x:=x) (w:=w) (i:=i) hpr.pos X)
    (mul_nonneg (by positivity) (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)))) ?_
  rw [← mul_assoc,← mul_assoc, mul_assoc (5*(d.b:ℝ)^192/↑(2^d.y:ℕ)) _ ((↑(width d.b+1:ℕ):ℝ)^8000),
    div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))),mul_one]
  exact MinorSpacingPrice.bound d.hb hb hy hc

end FiveCycle.MinorRoughFill
end

/- Upstream section MinorMarkedProbe. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorMarkedProbe

open MinorCase (Data)
open MinorMidpoint (Point Site)
open MinorNetwork (Edge)
open MinorEdgeWeights (links)
open MinorLabel (source)
open MinorArray (Arr fill total)
open MinorMenu (high trial)
open MinorTrial (low lowerSet)
open TagChoice (Tags product)
open PairTags (tags)

variable {d : Data} {t : Point} {e e' : Edge d}

def probe (d : Data) (e : Edge d) (i : ↥d.I) : ℕ :=
  total e.1.2.1.2 * low i (d.r e.1.1.1)

private theorem edge_data (he : e ∈ links d t) :
    e.1.1.1 ∈ tags d.I d.P d.y ∧ e.1.1.2 ∈ tags d.I d.P d.y ∧
      e.1.1.1.Coprime e.1.1.2 ∧ MinorPad.accept (d.r e.1.1.1) (d.r e.1.1.2) e.1.2.1 := by
  obtain ⟨hmem, hshape⟩ := Finset.mem_filter.mp (MinorEdgeWeights.mem.mp he).1
  have hgood := (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).1
  obtain ⟨hpair, hc⟩ := Finset.mem_filter.mp hgood
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpair
  exact ⟨ha, hb, hc, hshape.2.1⟩

theorem mem_trial (e : Edge d) (i : ↥d.I) :
    probe d e i ∈ trial (source d.r e).1 i := by
  refine Finset.mem_image.mpr ⟨(e.1.2.1.1, low i (d.r e.1.1.1)), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · have hdrop : MinorMenu.drop (source d.r e).1 e.1.2.1.1 = e.1.2.1.2 := by
      funext j k
      exact MinorArray.fill_apply_succAbove _ _ _ k j
    change total (MinorMenu.drop (source d.r e).1 e.1.2.1.1) * low i (d.r e.1.1.1) = _
    rw [hdrop, probe]

theorem source_total (he : e ∈ links d t) :
    total (source d.r e).1 = total e.1.2.1.2 * e.1.1.2 := by
  change total (fill e.1.2.1.1 e.1.2.1.2 (d.r e.1.1.2)) = _
  rw [MinorArray.total_fill, d.sec _ (edge_data he).2.1]

private theorem coprime_filler {J b m : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (hf : BandFamily.Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (X : Arr I P m) (f : Tags I P) (hn : ∀ i j, X j i ≠ f i) :
    (product f).Coprime (total X) := by
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro j
  exact (MinorTag.coprime_iff hf hg f (X j)).mpr (fun i => (hn i j).symm)

theorem coprime_source (he : e ∈ links d t) :
    (product (d.r e.1.1.1)).Coprime (total (source d.r e).1) := by
  obtain ⟨ha, hc, hcop, hacc⟩ := edge_data he
  have hg : 1 ≤ BandGrid.g 8000 d.b := (by decide : 1 ≤ 244).trans d.hg
  rw [source_total he, Nat.coprime_mul_iff_right]
  exact ⟨coprime_filler d.hf hg _ _ hacc.2.1, by rwa [d.sec _ ha]⟩

theorem p_not_dvd (he : e ∈ links d t) (i : ↥d.I) :
    ¬ (d.r e.1.1.1 i).val ∣ total (source d.r e).1 := by
  intro h
  have hp := MinorTag.is_prime d.hf (d.r e.1.1.1) i
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_, hp,
    Finset.dvd_prod_of_mem (fun j => (d.r e.1.1.1 j).val) (Finset.mem_univ i), h⟩)
    (coprime_source he)

theorem gcd_probe (he : e ∈ links d t) (i : ↥d.I) :
    (probe d e i).gcd (total (source d.r e).1) = total e.1.2.1.2 := by
  have hlow : low i (d.r e.1.1.1) ∣ product (d.r e.1.1.1) :=
    Finset.prod_dvd_prod_of_subset _ _ (fun j => (d.r e.1.1.1 j).val) (Finset.filter_subset _ _)
  have hc : (low i (d.r e.1.1.1)).Coprime e.1.1.2 := by
    have h := (edge_data he)
    have hc' : (product (d.r e.1.1.1)).Coprime e.1.1.2 := by
      rw [d.sec _ h.1]
      exact h.2.2.1
    exact hc'.coprime_dvd_left hlow
  rw [probe, source_total he, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]

theorem same_filler_total (he : e ∈ links d t) (he' : e' ∈ links d t)
    {i : ↥d.I} (hs : source d.r e = source d.r e') (hp : probe d e i = probe d e' i) :
    total e.1.2.1.2 = total e'.1.2.1.2 := by
  rw [← gcd_probe he i, ← gcd_probe he' i, hp, hs]

theorem same_pick (he : e ∈ links d t) (he' : e' ∈ links d t)
    {i : ↥d.I} (hs : source d.r e = source d.r e')
    (hp : probe d e i = probe d e' i) :
    e.1.2.1.1 = e'.1.2.1.1 := by
  have ht := same_filler_total he he' hs hp
  have hg : 1 ≤ BandGrid.g 8000 d.b := (by decide : 1 ≤ 244).trans d.hg
  have hc := coprime_filler d.hf hg e.1.2.1.2 (d.r e.1.1.2) (edge_data he).2.2.2.2.2
  funext k
  by_contra hne
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
  have hslot : d.r e.1.1.2 k = e'.1.2.1.2 j k := by
    have h := congrArg (fun x : Site d => x.1 (e.1.2.1.1 k) k) hs
    change fill e.1.2.1.1 e.1.2.1.2 (d.r e.1.1.2) (e.1.2.1.1 k) k =
      fill e'.1.2.1.1 e'.1.2.1.2 (d.r e'.1.1.2) (e.1.2.1.1 k) k at h
    rwa [MinorArray.fill_apply_same, ← hj, MinorArray.fill_apply_succAbove] at h
  have hd : (d.r e.1.1.2 k).val ∣ total e.1.2.1.2 := by
    rw [ht, hslot]
    exact (Finset.dvd_prod_of_mem (fun l => (e'.1.2.1.2 j l).val) (Finset.mem_univ k)).trans
      (Finset.dvd_prod_of_mem (fun x => product (e'.1.2.1.2 x)) (Finset.mem_univ j))
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_, MinorTag.is_prime d.hf (d.r e.1.1.2) k,
    Finset.dvd_prod_of_mem (fun l => (d.r e.1.1.2 l).val) (Finset.mem_univ k), hd⟩) hc

theorem same_tag (he : e ∈ links d t) (he' : e' ∈ links d t) {i : ↥d.I}
    (hs : source d.r e = source d.r e') (hprobe : probe d e i = probe d e' i)
    (hp : (d.r e.1.1.1 i).val = (d.r e'.1.1.1 i).val)
    (hhigh : ∀ j : ↥d.I, i < j → d.r e.1.1.1 j = d.r e'.1.1.1 j) :
    e.1.1.1 = e'.1.1.1 := by
  have ht := same_filler_total he he' hs hprobe
  have hlow : low i (d.r e.1.1.1) = low i (d.r e'.1.1.1) := by
    apply Nat.eq_of_mul_eq_mul_left (MinorPieces.size d.hf e.1.2.1.2).1
    unfold probe at hprobe
    rwa [← ht] at hprobe
  rw [← d.sec _ (edge_data he).1, ← d.sec _ (edge_data he').1,
    MinorTagSplit.product_split _ i, MinorTagSplit.product_split _ i,
    hp, hlow, MinorTagSplit.high_eq i _ _ hhigh]

theorem det_eq (he : e ∈ links d t) (i : ↥d.I)
    (ht : e.1.2.2 = (e.1.1.2:ℤ) - e.1.1.1) :
    MinorLine.det e.2.1 e.2.2 = (total (source d.r e).1:ℤ) -
      ((d.r e.1.1.1 i).val:ℤ) * high i (d.r e.1.1.1) * probe d e i := by
  have hd := (Finset.mem_filter.mp (MinorEdgeWeights.mem.mp he).1).2.2.2
  have hf : (total (source d.r e).1:ℤ) = (total e.1.2.1.2:ℤ) * e.1.1.2 := by
    exact_mod_cast source_total he
  have ha : (e.1.1.1:ℤ) =
      ((d.r e.1.1.1 i).val:ℤ) * high i (d.r e.1.1.1) * low i (d.r e.1.1.1) := by
    exact_mod_cast (d.sec _ (edge_data he).1).symm.trans (MinorTagSplit.product_split _ i)
  rw [hd, ht, hf, probe, Nat.cast_mul, ha]
  ring

theorem sharp_injective (he : e ∈ links d t) (he' : e' ∈ links d t) {i : ↥d.I}
    (hs : source d.r e = source d.r e') (hprobe : probe d e i = probe d e' i)
    (hp : (d.r e.1.1.1 i).val = (d.r e'.1.1.1 i).val)
    (hhigh : ∀ j : ↥d.I, i < j → d.r e.1.1.1 j = d.r e'.1.1.1 j)
    (ht : e.1.2.2 = (e.1.1.2:ℤ) - e.1.1.1)
    (ht' : e'.1.2.2 = (e'.1.1.2:ℤ) - e'.1.1.1) : e = e' := by
  have hq := same_pick he he' hs hprobe
  have ha := same_tag he he' hs hprobe hp hhigh
  have hc := (MinorUniqueEdge.recover he he' hs hq).2
  exact MinorUniqueEdge.unique he he' hs hq ha (by rw [ht, ht', ha, hc])

end FiveCycle.MinorMarkedProbe
end

/- Upstream section MinorExactCount. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorExactCount

open MinorCase (Data)
open MinorMidpoint (Point Site Choice)
open MinorNetwork (Edge)
open MinorEdgeWeights (links)
open MinorFixedCode (hits)
open MinorLabel (source)
open MinorArray (Arr)
open MinorHigherMarginal (matchAbove)
open MinorMarkedProbe (probe)
open MinorMenu (high trial)
open MinorRoughFill (fill)

noncomputable def exactHits (d : Data) (t : Point) (x : Site d) (i : ↥d.I) (p : ℕ)
    (w : Choice d) : Finset (Edge d) :=
  (hits d t x i p w).filter fun e => e.1.2.2 = (e.1.1.2:ℤ) - e.1.1.1

variable {d : Data} {t : Point} {x : Site d} {i : ↥d.I} {p : ℕ} {w : Choice d}

theorem mem {X : Arr d.I d.P 1} {e : Edge d}
    (he : e ∈ fill (exactHits d t x i p w) i X) :
    e ∈ links d t ∧ source d.r e = x ∧ (d.r e.1.1.1 i).val = p ∧
      matchAbove i (d.r e.1.1.1) X ∧ e.1.2.2 = (e.1.1.2:ℤ) - e.1.1.1 := by
  obtain ⟨he, hf⟩ := Finset.mem_filter.mp he
  obtain ⟨hh, ht⟩ := Finset.mem_filter.mp he
  obtain ⟨hl, hx, hp, _⟩ := MinorFixedCode.mem.mp hh
  exact ⟨hl, hx, hp, hf, ht⟩

theorem probe_inj (X : Arr d.I d.P 1) :
    Set.InjOn (fun e => probe d e i) (fill (exactHits d t x i p w) i X) := by
  intro e he e' he' h
  obtain ⟨hl, hx, hp, hf, ht⟩ := mem he
  obtain ⟨hl', hx', hp', hf', ht'⟩ := mem he'
  exact MinorMarkedProbe.sharp_injective hl hl' (hx.trans hx'.symm) h (hp.trans hp'.symm)
    (fun j hj => (hf j hj).trans (hf' j hj).symm) ht ht'

theorem count (X : Arr d.I d.P 1) (f : MinorFilter.Probe)
    (h : ∀ e ∈ fill (exactHits d t x i p w) i X,
      ∀ e' ∈ fill (exactHits d t x i p w) i X,
      probe d e i < probe d e' i →
      f ((probe d e' i - probe d e i) * high i (X 0)) (2^BandGrid.lo 8000 d.b i.val)) :
    ((fill (exactHits d t x i p w) i X).card:ℝ) ≤
      1 + ∑ a ∈ (MinorMenu.data 8000 d.b d.y x.1).pairs i,
        if f (MinorFilter.shift (MinorMenu.data 8000 d.b d.y x.1) i X a)
          ((MinorMenu.data 8000 d.b d.y x.1).scale i) then (1:ℝ) else 0 := by
  let E := fill (exactHits d t x i p w) i X
  let A := MinorMenu.data 8000 d.b d.y x.1
  let G := (A.pairs i).filter fun a => f (MinorFilter.shift A i X a) (A.scale i)
  change (E.card:ℝ) ≤ 1 + ∑ a ∈ A.pairs i,
    if f (MinorFilter.shift A i X a) (A.scale i) then (1:ℝ) else 0
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (E.card:ℝ) ≤ 1 + (G.card:ℝ)
  have hinj : Set.InjOn (fun e => probe d e i) E := probe_inj X
  have hnat : E.card ≤ 1 + G.card := by
    by_cases hE : E.Nonempty
    · let B := E.image fun e => probe d e i
      have hB : B.Nonempty := hE.image _
      obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image B id hB
      obtain ⟨e₀, he₀, h₀⟩ := Finset.mem_image.mp hr
      have hcard : (E.erase e₀).card ≤ G.card := by
        refine Finset.card_le_card_of_injOn (fun e => (probe d e₀ i, probe d e i)) ?_ ?_
        · intro e he
          obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
          have hle : probe d e₀ i ≤ probe d e i := by
            rw [h₀]
            exact hmin _ (Finset.mem_image_of_mem _ he)
          have hlt := lt_of_le_of_ne hle (fun hq => hne (hinj he₀ he hq).symm)
          have htrial₀ : probe d e₀ i ∈ trial x.1 i := by
            rw [← (mem he₀).2.1]
            exact MinorMarkedProbe.mem_trial e₀ i
          have htrial : probe d e i ∈ trial x.1 i := by
            rw [← (mem he).2.1]
            exact MinorMarkedProbe.mem_trial e i
          refine Finset.mem_filter.mpr ⟨?_, h e₀ he₀ e he hlt⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htrial₀, htrial⟩, hlt⟩
        · intro e he e' he' hpair
          exact hinj (Finset.mem_erase.mp he).2 (Finset.mem_erase.mp he').2
            (congrArg Prod.snd hpair)
      rw [← Finset.card_erase_add_one he₀]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty]
      omega
  exact_mod_cast hnat

end FiveCycle.MinorExactCount
end

/- Upstream section MinorProbeDifference. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorProbeDifference

open FiveCycle.MinorLine
variable {z v w : Vec} {p F : ℕ} {a b : ℤ}

set_option maxHeartbeats 850000 in
theorem quotient (hp : p.Prime) (hf : ¬ p ∣ F) (hd : (p:ℤ) ∣ det v w)
    (hv : det z v = (F:ℤ)-p*a) (hw : det z w = (F:ℤ)-p*b) :
    ∃ u : Vec, det z u = b-a ∧ v.1-w.1 = (p:ℤ)*u.1 ∧ v.2-w.2 = (p:ℤ)*u.2 := by
  have step (f : Vec → ℤ) (h : f z * det v w = f v * det z w - f w * det z v) :
      (p:ℤ) ∣ f v - f w := by
    have h1 : (p:ℤ) ∣ (F:ℤ)*(f v-f w) := by
      obtain ⟨m,hm⟩ := hd
      rw [hm,hv,hw] at h
      refine ⟨f z*m + f v*b - f w*a,?_⟩
      linear_combination -h
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at h1
    rw [Int.natCast_dvd]
    exact (hp.dvd_mul.mp h1).resolve_left hf
  obtain ⟨l,hl⟩ := step Prod.fst (by unfold det; ring)
  obtain ⟨r,hr⟩ := step Prod.snd (by unfold det; ring)
  refine ⟨(l,r),?_,hl,hr⟩
  apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  simp only [det] at hv hw ⊢
  linear_combination hv - hw - z.1*hr + z.2*hl

set_option maxHeartbeats 850000 in
theorem witness {s k : ℤ} {j B : ℕ} {u c : ℤ} (he : u*k-s*c = 1)
    (hj : 0 < j) (hs : (j:ℤ) < dot s k z) (hB : B ≤ p) (hp : p.Prime) (hf : ¬ p ∣ F)
    (hd : (p:ℤ) ∣ det v w) (hv : det z v = (F:ℤ)-p*a) (hw : det z w = (F:ℤ)-p*b)
    (hsub : b-a = (j:ℤ)) (hsmall : |dot s k v-dot s k w| ≤ dot s k z) :
    Bad z s k j 1 B := by
  obtain ⟨q,hq,hx,hy⟩ := quotient hp hf hd hv hw
  rw [hsub] at hq
  refine ⟨dot s k q,?_,?_,?_,?_⟩
  · intro hn
    have hdvd : dot s k z ∣ (j:ℤ) := by
      refine ⟨-dot u c q,?_⟩
      unfold dot at *
      unfold det at hq
      linear_combination -hq + (z.1*q.2-z.2*q.1)*(-he) + (u*z.1+c*z.2)*hn
    exact hs.not_ge (Int.le_of_dvd (by exact_mod_cast hj) hdvd)
  · have hh : dot s k v-dot s k w = p*dot s k q := by
      unfold dot
      linear_combination s*hx+k*hy
    rw [hh,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at hsmall
    rw [Nat.cast_one,one_mul]
    exact (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hB) (abs_nonneg _)).trans hsmall
  · use q.1
    rw [← hq]
    unfold det dot
    ring
  · use q.2
    rw [← hq]
    unfold det dot
    ring

end FiveCycle.MinorProbeDifference
end

/- Upstream section MinorExactPair. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorExactPair

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorEdgeSplit FiveCycle.MinorProjective FiveCycle.MinorDifference

open FiveCycle.MinorOneCode FiveCycle.MinorPairPrice

open FiveCycle.MinorPositive FiveCycle.MinorLine FiveCycle.MinorFrame
open FiveCycle.MinorDirection FiveCycle.MinorUniqueEdge

open FiveCycle.MinorEdgeSpacing

open FiveCycle.MinorFixedCode

open FiveCycle.MinorHigherMarginal
open FiveCycle.MinorArray (Arr Pick)
open FiveCycle.PairTags (tags)
open FiveCycle.MinorTrial (lowerSet)
open FiveCycle.MinorFixIndex
variable {d : Data} {t : Point} {x : Site d} {i : ↥d.I} {p : ℕ} {w : Choice d}

open FiveCycle.MinorMarkedProbe (probe mem_trial)
open FiveCycle.MinorExactCount (exactHits)
open FiveCycle.MinorRoughFill (fill)
open FiveCycle.MinorMenu (high)
open FiveCycle.MinorMarkedGrid (s k)

set_option maxHeartbeats 850000 in
def filterAt (d : Data) (t : Point) (x : Site d) : MinorFilter.Probe :=
  fun j B => MinorLine.Bad x.2 (s d) (k t) j 1 B

set_option maxHeartbeats 850000 in
private theorem formula {X : Arr d.I d.P 1} {e : Edge d}
    (he : e ∈ fill (exactHits d t x i p w) i X) :
    det x.2 e.2.2 = (MinorArray.total x.1:ℤ)-p*((high i (X 0):ℤ)*probe d e i) := by
  obtain ⟨hl,hx,hp,hh,ht⟩ := MinorExactCount.mem he
  have hz : e.2.1 = x.2 := congrArg Prod.snd hx
  have h := MinorMarkedProbe.det_eq hl i ht
  rw [hz,hx,hp,MinorTagSplit.high_eq i _ (X 0) hh,mul_assoc] at h
  exact h

set_option maxHeartbeats 850000 in
theorem test (ht : t ∈ grid (res d)) (hx : x ∈ space d t) (X : Arr d.I d.P 1)
    (e : Edge d) (he : e ∈ fill (exactHits d t x i p w) i X)
    (e' : Edge d) (he' : e' ∈ fill (exactHits d t x i p w) i X)
    (hlt : probe d e i < probe d e' i) :
    filterAt d t x ((probe d e' i - probe d e i) * high i (X 0)) (2^BandGrid.lo 8000 d.b i.val) := by
  obtain ⟨hl,hxe,hp,hs⟩ := MinorFixedCode.mem.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  obtain ⟨hl',hxe',hp',hs'⟩ := MinorFixedCode.mem.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).1
  have hpr := (new_prime hl hp).1
  have hv := (MinorEdgeWeights.mem.mp hl).2.2
  have hw := (MinorEdgeWeights.mem.mp hl').2.2
  have hd := (MinorProjective.eq_iff hpr (prim hv) (prim hw)).mp (code_eq hl hp hs hp' hs')
  have hf := no_dvd hl hp
  rw [hxe] at hf
  have hB : 2^BandGrid.lo 8000 d.b i.val ≤ p := by
    rw [← hp]
    exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp
      (d.hf.band _ i.property (d.r e.1.1.1 i).property)).1).1.le
  have hb := mem_trial e i
  have hb' := mem_trial e' i
  rw [hxe] at hb
  rw [hxe'] at hb'
  have hj := (MinorAngleTest.legal d x).snd i X (probe d e i,probe d e' i)
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,hb'⟩,hlt⟩)
  obtain ⟨u,c,hu⟩ := MinorMarkedGrid.completion d t
  refine MinorProbeDifference.witness hu hj.1
    (lt_of_le_of_lt (Int.ofNat_le.mpr hj.2) (MinorMarkedGrid.lower ht hx)) hB hpr hf hd
      (formula he) (formula he') ?_ (MinorMarkedGrid.small hx hv hw)
  rw [Nat.cast_mul,Nat.cast_sub hlt.le]
  ring

end FiveCycle.MinorExactPair
end

/- Upstream section MinorSharpFill. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorSharpFill

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorEdgeSplit FiveCycle.MinorProjective FiveCycle.MinorDifference

open FiveCycle.MinorOneCode FiveCycle.MinorPairPrice

open FiveCycle.MinorPositive FiveCycle.MinorLine FiveCycle.MinorFrame
open FiveCycle.MinorDirection FiveCycle.MinorUniqueEdge

open FiveCycle.MinorEdgeSpacing

open FiveCycle.MinorFixedCode

open FiveCycle.MinorHigherMarginal
open FiveCycle.MinorArray (Arr Pick)
open FiveCycle.PairTags (tags)
open FiveCycle.MinorTrial (lowerSet)
open FiveCycle.MinorFixIndex
variable {d : Data} {t : Point} {x : Site d} {i : ↥d.I} {p : ℕ} {w : Choice d}

open FiveCycle.MinorMarkedProbe (probe mem_trial)
open FiveCycle.MinorExactCount (exactHits)
open FiveCycle.MinorRoughFill (fill)
open FiveCycle.MinorMenu (high)
open FiveCycle.MinorMarkedGrid (s k)

open FiveCycle.MinorExactPair (filterAt)

set_option maxHeartbeats 850000 in
theorem average (E : Finset (Edge d)) (hE : E ⊆ links d t) (i : ↥d.I) :
    (∑ e ∈ E, MinorGraph.rate d.i e.1.2.1*prob (higher d e i)) ≤
    (1/(↑(width d.b+1:ℕ):ℝ)^8000)*∑ X : Arr d.I d.P 1,
      MinorProb.prob X*((fill E i X).card:ℝ) := by
  let r := 1/(↑(width d.b+1:ℕ):ℝ)^8000
  let g (e : Edge d) (X : Arr d.I d.P 1) :=
    if matchAbove i (d.r e.1.1.1) X then MinorProb.prob X else 0
  have hpoint (e) (he : e ∈ E) :
      MinorGraph.rate d.i e.1.2.1*prob (higher d e i) ≤
      r*∑ X : Arr d.I d.P 1, g e X := by
    unfold g
    rw [← marginal d.hf i (d.r e.1.1.1)]
    exact MinorHigherWeight.bound (hE he) i
  refine (Finset.sum_le_sum hpoint).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply congrArg (r * ·)
  refine Finset.sum_congr rfl fun X _ => ?_
  unfold g
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rfl

set_option maxHeartbeats 850000 in
theorem mass (ht : t ∈ grid (res d)) (hx : x ∈ space d t)
    (i : ↥d.I) (p : ℕ) (w : Choice d) :
    (∑ X : Arr d.I d.P 1, MinorProb.prob X*
      ((fill (exactHits d t x i p w) i X).card:ℝ)) ≤ 2 := by
  let A := MinorMenu.data 8000 d.b d.y x.1
  let f := filterAt d t x
  let g (X : Arr d.I d.P 1) := ∑ a ∈ A.pairs i,
    if f (MinorFilter.shift A i X a) (A.scale i) then (1:ℝ) else 0
  have hpass : pass d t x := (Finset.mem_filter.mp hx).2
  have hu : MinorFilter.OK A f := hpass.2
  calc
    _ ≤ ∑ X : Arr d.I d.P 1, MinorProb.prob X * (1+g X) := by
      refine Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ ?_
      · exact MinorExactCount.count X f (MinorExactPair.test ht hx X)
      · have hh := zero_lt_one.trans_le (MinorVertex.one_le d.hf)
        unfold MinorProb.prob
        positivity
    _ = 1 + MinorFilter.omegaSum A i f := by
      simp only [mul_add,mul_one,Finset.sum_add_distrib,MinorProb.mass d.hf 1]
      rfl
    _ ≤ 2 := by linarith only [hu.2 i]

set_option maxHeartbeats 850000 in
theorem sharp_bound (ht : t ∈ grid (res d)) :
    Marked d t (sharp d) (2/(↑(width d.b+1:ℕ):ℝ)^8000) := by
  have hr : 0 ≤ (1/(↑(width d.b+1:ℕ):ℝ)^8000) :=
    div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)
  refine marked (div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) ?_
  intro x hx i p w _
  have heq : (∑ e ∈ hits d t x i p w, sharp d e * prob (higher d e i)) =
      ∑ e ∈ exactHits d t x i p w, MinorGraph.rate d.i e.1.2.1 * prob (higher d e i) := by
    unfold exactHits
    conv_rhs => rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by
      unfold sharp
      by_cases h : e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1 <;> simp [h]
  rw [heq]
  refine (average (t:=t) _ (fun _ he =>
    (MinorFixedCode.mem.mp (Finset.mem_filter.mp he).1).1) i).trans ?_
  refine (mul_le_mul_of_nonneg_left (mass ht hx i p w) hr).trans_eq ?_
  rw [div_mul_eq_mul_div,one_mul]

end FiveCycle.MinorSharpFill
end

/- Upstream section MinorAverageFill. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorAverageFill

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorEdgeSplit FiveCycle.MinorProjective FiveCycle.MinorDifference

open FiveCycle.MinorOneCode FiveCycle.MinorPairPrice

open FiveCycle.MinorPositive FiveCycle.MinorLine FiveCycle.MinorFrame
open FiveCycle.MinorDirection FiveCycle.MinorUniqueEdge

open FiveCycle.MinorEdgeSpacing

open FiveCycle.MinorFixedCode

open FiveCycle.MinorHigherMarginal
open FiveCycle.MinorArray (Arr Pick)
open FiveCycle.PairTags (tags)
open FiveCycle.MinorTrial (lowerSet)
open FiveCycle.MinorFixIndex
variable {d : Data} {t : Point} {x : Site d} {i : ↥d.I} {p : ℕ} {w : Choice d}

open FiveCycle.MinorRoughFill

set_option maxHeartbeats 850000 in
theorem average {c R : ℝ} (hc : 0 ≤ c) (E : Finset (Edge d)) (hE : E ⊆ links d t)
    (i : ↥d.I) (h : ∀ X : Arr d.I d.P 1, c*(1/(↑(width d.b+1:ℕ):ℝ)^8000)*
      ((fill E i X).card:ℝ) ≤ R) :
    (∑ e ∈ E, MinorGraph.rate d.i e.1.2.1*c*prob (higher d e i)) ≤ R := by
  let r := c*(1/(↑(width d.b+1:ℕ):ℝ)^8000)
  let g (e : Edge d) (X : Arr d.I d.P 1) :=
    if matchAbove i (d.r e.1.1.1) X then MinorProb.prob X else 0
  have hpoint (e) (he : e ∈ E) :
      MinorGraph.rate d.i e.1.2.1*c*prob (higher d e i) ≤
      ∑ X : Arr d.I d.P 1, r*g e X := by
    rw [← Finset.mul_sum]
    unfold r g
    rw [← marginal d.hf i (d.r e.1.1.1),mul_comm _ c,mul_assoc c,mul_assoc c]
    exact mul_le_mul_of_nonneg_left (MinorHigherWeight.bound (hE he) i) hc
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ X : Arr d.I d.P 1, R*MinorProb.prob X := by
      refine Finset.sum_le_sum fun X _ => ?_
      have hn : 0 ≤ MinorProb.prob X := by
        have hh := zero_lt_one.trans_le (MinorVertex.one_le d.hf)
        unfold MinorProb.prob
        positivity
      have heq : (∑ e ∈ E, g e X) = ((fill E i X).card:ℝ)*MinorProb.prob X := by
        change (∑ e ∈ E, if matchAbove i (d.r e.1.1.1) X then MinorProb.prob X else 0) = _
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        rfl
      rw [← Finset.mul_sum,heq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h X) hn
    _ = _ := by rw [← Finset.mul_sum,MinorProb.mass d.hf 1,mul_one]

set_option maxHeartbeats 850000 in
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem rough_bound (d : Data) (t : Point) :
    Marked d t (rough d) (210/(d.b:ℝ)^258) := by
  refine marked (d := d) (t := t) (k := rough d) (R := 210/(d.b:ℝ)^258) (by positivity) ?_
  intro x _ i p w h
  unfold rough
  exact average (d := d) (t := t) (c := 5*(d.b:ℝ)^192/↑(2^d.y:ℕ))
    (R := 210/(d.b:ℝ)^258) (by positivity) (hits d t x i p w)
    (fun _ he => (MinorFixedCode.mem.mp he).1) i
    (fun X => MinorRoughFill.bound (d := d) (t := t) (x := x) (i := i) (p := p) (w := w) h X)

end FiveCycle.MinorAverageFill
end

/- Upstream section MinorRowsClosure. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorRowsClosure

open MinorCase MinorMidpoint MinorPositiveClosure MinorTwoForms

set_option maxHeartbeats 850000 in
theorem counts {d : Data} {t : Point} (ht : t ∈ grid (res d)) : Counts d t :=
  ⟨MinorPlain.sharp_bound d t,MinorPlain.rough_bound d t,
    MinorSharpFill.sharp_bound ht,MinorAverageFill.rough_bound d t⟩

set_option maxHeartbeats 850000 in
theorem rows (d : Data) : Rows d :=
  MinorPositiveClosure.rows fun _ ht => counts ht

end FiveCycle.MinorRowsClosure
end

/- Upstream section GramFinish. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramFinish

open MinorCase MinorMidpoint MinorNetwork MinorOrbit GramAssembly

set_option maxHeartbeats 850000 in
theorem constant (d : Data) : (4:ℝ)^8000*2^15 ≤ (d.b:ℝ)^7 := by
  have h := d.hg
  unfold BandGrid.g at h
  have hl : 16015 ≤ Nat.log 2 d.b := by omega
  have hb : 1 ≤ d.b := le_trans (by decide) d.hb
  have hp : 2^16015 ≤ d.b :=
    (Nat.pow_le_pow_right (by decide) hl).trans (Nat.pow_log_le_self _ (by omega))
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add]
  exact_mod_cast hp.trans (Nat.le_self_pow (by decide : 7 ≠ 0) d.b)

set_option maxHeartbeats 850000 in
theorem cancel {X Y C F G : ℝ} (hx : 0 < X) (hy : 0 < Y) (hf : 0 ≤ F) (hg : 0 ≤ G)
    (hc : C * 2^15 ≤ X^7) :
    C*(2^15*Y^2/X^63)*(1/Y*F)*(1/Y*G)*X^56 ≤ F*G := by
  calc
    _ = (C*2^15/X^7)*(F*G) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hf hg) ((div_le_one (pow_pos hx _)).mpr hc)

set_option maxHeartbeats 850000 in
theorem gram (d : Data) : MinorTwoForms.Gram d := by
  intro t ht f g hf hg
  have hn (u : MinorActualDegree.Family d) : 0 ≤ size (graph d t) u :=
    Finset.sum_nonneg fun _ _ => MinorDifference.squared _
  have hb : 0 < (d.b:ℝ) := by
    exact_mod_cast (show 0 < d.b from (by decide : 0 < 2^28).trans_le d.hb)
  exact (mul_le_mul_of_nonneg_right (clean_bound ht hf hg) (pow_nonneg hb.le 56)).trans
    (cancel hb (by positivity : 0 < (↑(2^d.y:ℕ):ℝ)) (hn f) (hn g) (constant d))

end FiveCycle.GramFinish
end
