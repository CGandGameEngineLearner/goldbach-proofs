import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band30
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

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


/- Upstream section MinorDegree. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorDegree

open scoped ComplexConjugate
open FiveCycle.MinorOrbit FiveCycle.MinorSwapMean
variable {P : Finset ℕ}

open FiveCycle.MinorDifference FiveCycle.MinorInfluence
variable {D E : ℕ} {S T : Finset ℕ} {f : World P → ℂ}

set_option maxHeartbeats 850000 in
private theorem qzero (p : ℕ) : Q p (0 : World P → ℂ) = 0 := by
  change (0:World P → ℂ) - ave {p} (fun _ => 0) = 0
  rw [constant]
  exact sub_zero _

set_option maxHeartbeats 850000 in
theorem zero (D : ℕ) (S : Finset ℕ) : Degree (P:=P) D S 0 := by
  induction D generalizing S with
  | zero => exact fun p _ => qzero p
  | succ D ih =>
    intro p _
    rw [qzero]
    exact ih _

set_option maxHeartbeats 850000 in
theorem diff (h : Degree D S f) (q : ℕ) : Degree D S (Q q f) := by
  induction D generalizing S f with
  | zero =>
    intro p hp
    rw [commute,h p hp,qzero]
  | succ D ih =>
    intro p hp
    rw [commute]
    exact ih (h p hp)

set_option maxHeartbeats 850000 in
theorem restrict (h : Degree D S f) (hs : T ⊆ S) : Degree D T f := by
  induction D generalizing S T f with
  | zero => exact fun p hp => h p (hs hp)
  | succ D ih => exact fun p hp => ih (h p (hs hp)) (Finset.erase_subset_erase _ hs)

set_option maxHeartbeats 850000 in
theorem raise (h : Degree D S f) : Degree (D+1) S f := by
  intro p _
  exact restrict (diff h p) (Finset.erase_subset _ _)

set_option maxHeartbeats 850000 in
theorem enlarge (h : Degree D S f) (hle : D ≤ E) : Degree E S f := by
  induction hle with
  | refl => exact h
  | step _ ih => exact raise ih

set_option maxHeartbeats 850000 in
theorem insert_one (h : Degree D S f) (q : ℕ) : Degree (D+1) (insert q S) f := by
  induction D generalizing S f with
  | zero =>
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h'
    · exact restrict (diff h _) (by intro i hi; simp at hi; tauto)
    · rw [h p h']
      exact zero _ _
  | succ D ih =>
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h'
    · exact restrict (diff h _) (by intro i hi; simp at hi; tauto)
    · exact restrict (ih (h p h')) (by intro i hi; simp at hi ⊢; tauto)

set_option maxHeartbeats 850000 in
theorem extend (h : Degree D S f) (T : Finset ℕ) : Degree (D+T.card) (T ∪ S) f := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | @insert q T hq ih =>
    rw [Finset.card_insert_of_notMem hq,← add_assoc,Finset.insert_union]
    exact insert_one ih q

set_option maxHeartbeats 850000 in
theorem add_set (h : Degree D S f) (T : Finset ℕ) :
    Degree (D+(T \ S).card) T f := by
  exact restrict (extend h (T \ S)) (by intro i hi; simp [hi])

set_option maxHeartbeats 850000 in
theorem finite {ι : Type} (I : Finset ι) (g : ι → World P → ℂ)
    (h : ∀ i ∈ I, Degree D S (g i)) : Degree D S (∑ i ∈ I, g i) := by
  have he (p) : Q p (∑ i ∈ I, g i) = ∑ i ∈ I, Q p (g i) := by
    rw [Q,MinorSwapMean.sum,← Finset.sum_sub_distrib]
    rfl
  induction D generalizing S g with
  | zero =>
    intro p hp
    rw [he]
    exact Finset.sum_eq_zero fun i hi => h i hi p hp
  | succ D ih =>
    intro p hp
    rw [he]
    exact ih _ (fun i hi => h i hi p hp) (fun r => by
      rw [Q,MinorSwapMean.sum,← Finset.sum_sub_distrib]; rfl)

set_option maxHeartbeats 850000 in
theorem multiply (h : Degree D S f) (g : World P → ℂ)
    (hg : ∀ p ∈ S, ∀ w v, g (splice {p} w v) = g w) :
    Degree D S (fun w => g w*f w) := by
  have eq (u : World P → ℂ) (p) (hp : p ∈ S) : Q p (fun w => g w*u w) = fun w => g w*(Q p u w) := by
    funext w
    simp only [Q,Pi.sub_apply,ave,hg p hp,← Finset.mul_sum,mul_sub,mul_div_assoc]
  induction D generalizing S f with
  | zero =>
    intro p hp
    rw [eq f p hp,h p hp]
    funext w
    simp
  | succ D ih =>
    intro p hp
    rw [eq f p hp]
    refine ih (h p hp) (fun r hr => hg r (Finset.mem_of_mem_erase hr)) ?_
    exact fun u r hr => eq u r (Finset.mem_of_mem_erase hr)

end FiveCycle.MinorDegree
end

/- Upstream section MinorVectorDegree. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorVectorDegree

open scoped ComplexConjugate
open FiveCycle.MinorOrbit FiveCycle.MinorSwapMean
variable {P : Finset ℕ}

open FiveCycle.MinorDifference FiveCycle.MinorInfluence FiveCycle.MinorDegree
variable {α β : Type} {S : Finset ℕ} {f : World P → ℂ}

set_option maxHeartbeats 850000 in
theorem base (hf : ∀ p ∈ S, ∀ w v, f (splice {p} w v) = f w) : Degree 0 S f := by
  intro p hp
  have h : ave {p} f = f := by
    funext w
    exact (show ave {p} f w = ave {p} (fun _ => f w) w by
      simp only [ave,hf p hp]).trans (congrFun (constant _ _) w)
  rw [Q,h,sub_self]

variable (A : Network α β (World P)) (L : α → Finset ℕ)

set_option maxHeartbeats 850000 in
def Stable := ∀ x, ∀ p ∈ L x, ∀ w v, A.live x (splice {p} w v) ↔ A.live x w
set_option maxHeartbeats 850000 in
def Budget (J : ℕ) := ∀ e ∈ arrows A, (L (A.s e) \ L (A.t e)).card ≤ J

set_option maxHeartbeats 850000 in
theorem step {j J : ℕ} (hs : Stable A L) (hb : Budget A L J)
    (h : ∀ x ∈ A.X, Degree (J*j) (L x) (vec A j x)) (x) (hx : x ∈ A.X) :
    Degree (J*(j+1)) (L x) (vec A (j+1) x) := by
  let g (e : β) (w : World P) := if A.live x w then
    if A.s e = x then A.k e else 0 else 0
  have he : vec A (j+1) x = ∑ e ∈ arrows A, fun w => g e w * vec A j (A.t e) w := by
    funext w
    rw [MinorOrbit.step A j hx,Finset.sum_apply]
    by_cases hl : A.live x w <;> simp [g,hl,ite_mul]
  rw [he,Nat.mul_succ]
  refine MinorDegree.finite _ _ fun e hmem => ?_
  by_cases heq : A.s e = x
  · have ht : A.t e ∈ A.X := (Finset.mem_filter.mp hmem).2.2
    have hle := hb e hmem
    rw [heq] at hle
    exact multiply (enlarge (add_set (h _ ht) (L x)) (Nat.add_le_add_left hle _)) (g e)
      (fun p hp w v => by simp only [g,hs x p hp w v])
  · have eq : (fun w => g e w * vec A j (A.t e) w) = 0 := by
      funext w
      simp [g,heq]
    rw [eq]
    exact MinorDegree.zero _ _

set_option maxHeartbeats 850000 in
theorem degree {J : ℕ} (hs : Stable A L) (hb : Budget A L J) (j : ℕ) :
    ∀ x ∈ A.X, Degree (J*j) (L x) (vec A j x) := by
  induction j with
  | zero =>
    intro x _
    rw [Nat.mul_zero]
    exact base (fun p hp w v => by simp only [MinorOrbit.first,hs x p hp w v])
  | succ j ih => exact MinorVectorDegree.step A L hs hb ih

set_option maxHeartbeats 850000 in
theorem influence {J : ℕ} (hs : Stable A L) (hb : Budget A L J) (j : ℕ) :
    (∑ x ∈ A.X, cost (L x) (vec A j x)) ≤ (↑(J*j:ℕ):ℝ)*size A (vec A j) := by
  rw [size,Finset.mul_sum]
  exact Finset.sum_le_sum fun x hx => bound (degree A L hs hb j x hx)

end FiveCycle.MinorVectorDegree
end

/- Upstream section MinorFreshSlotsCore. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorFreshSlotsCore

open MinorArray (Arr Pick)
open MinorInitialSupport (slots slot)
open TagChoice (Tags product)
open BandFamily (Family)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m J b : ℕ}

def fresh (f : Tags I P) : Finset ℕ := Finset.univ.image fun i : ↥I => (f i).val

private theorem mem_slots {X : Arr I P m} {p : ℕ} :
    p ∈ slots X ↔ ∃ (j : Fin m) (i : ↥I), p = (X j i).val := by
  constructor
  · intro hp
    obtain ⟨⟨j, i⟩, _, h⟩ := Finset.mem_image.mp hp
    exact ⟨j, i, h.symm⟩
  · rintro ⟨j, i, rfl⟩
    exact Finset.mem_image_of_mem (slot X) (Finset.mem_univ (j,i))

theorem mem_fresh {f : Tags I P} {p : ℕ} :
    p ∈ fresh f ↔ ∃ i : ↥I, p = (f i).val := by
  simp only [fresh, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

theorem fill (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P) :
    slots (MinorArray.fill q X f) = slots X ∪ fresh f := by
  ext p
  simp only [Finset.mem_union, mem_slots, mem_fresh]
  constructor
  · rintro ⟨j, i, h⟩
    by_cases he : j = q i
    · subst j
      rw [MinorArray.fill_apply_same] at h
      exact Or.inr ⟨i, h⟩
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq he
      rw [← hk, MinorArray.fill_apply_succAbove] at h
      exact Or.inl ⟨k, i, h⟩
  · rintro (⟨j, i, h⟩ | ⟨i, h⟩)
    · refine ⟨(q i).succAbove j, i, ?_⟩
      rwa [MinorArray.fill_apply_succAbove]
    · refine ⟨q i, i, ?_⟩
      rwa [MinorArray.fill_apply_same]

theorem fresh_card_le (f : Tags I P) : (fresh f).card ≤ I.card := by
  exact Finset.card_image_le.trans_eq (by simp)

theorem sdiff_subset (q : Pick I (m+1)) (X : Arr I P m) (f g : Tags I P) :
    slots (MinorArray.fill q X f) \ slots (MinorArray.fill q X g) ⊆ fresh f := by
  rw [fill, fill]
  intro p hp
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hp
  exact (Finset.mem_union.mp h₁).resolve_left (fun h => h₂ (Finset.mem_union_left _ h))

private theorem same_band (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (f g : Tags I P) {i j : ↥I} (he : (f i).val = (g j).val) : i = j := by
  apply Subtype.ext
  by_contra hne
  exact Finset.disjoint_left.mp (BandFamily.disjoint hf hg i.property j.property hne)
    (f i).property (he.symm ▸ (g j).property)

theorem sdiff (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (q : Pick I (m+1)) (X : Arr I P m) (f g : Tags I P)
    (hc : (product f).Coprime (product g)) (hn : ∀ i j, X j i ≠ f i) :
    slots (MinorArray.fill q X f) \ slots (MinorArray.fill q X g) = fresh f := by
  refine Finset.Subset.antisymm (sdiff_subset q X f g) ?_
  rw [fill, fill]
  intro p hp
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hp, ?_⟩
  obtain ⟨i, hpi⟩ := mem_fresh.mp hp
  intro hp'
  rcases Finset.mem_union.mp hp' with hX | hg'
  · obtain ⟨j, k, hpk⟩ := mem_slots.mp hX
    have he := hpk.symm.trans hpi
    have hl := same_band hf hg (X j) f he
    subst k
    exact hn i j (Subtype.ext he)
  · obtain ⟨k, hpk⟩ := mem_fresh.mp hg'
    have he := hpi.symm.trans hpk
    have hl := same_band hf hg f g he
    subst k
    exact (MinorTag.coprime_iff hf hg f g).mp hc i (Subtype.ext he)

theorem fresh_prod (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b) (f : Tags I P) :
    (∏ p ∈ fresh f, p) = product f := by
  change (∏ p ∈ Finset.univ.image (fun i : ↥I => (f i).val), p) = ∏ i : ↥I, (f i).val
  rw [Finset.prod_image (fun _ _ _ _ h => same_band hf hg f f h)]

theorem weight (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b) (f : Tags I P) :
    (∏ p ∈ fresh f, 1/((p:ℝ)+1)) ≤ 1/(product f:ℝ) := by
  calc
    _ ≤ ∏ p ∈ fresh f, 1/(p:ℝ) := by
      refine Finset.prod_le_prod₀ (fun p _ => div_nonneg zero_le_one (by positivity)) ?_
      intro p hp
      obtain ⟨i, rfl⟩ := mem_fresh.mp hp
      exact one_div_le_one_div_of_le (by exact_mod_cast (MinorTag.is_prime hf f i).pos)
        (le_add_of_nonneg_right zero_le_one)
    _ = _ := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, fresh_prod hf hg f]

end FiveCycle.MinorFreshSlotsCore
end

/- Upstream section MinorFreshSlots. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorFreshSlots

open MinorInitialSupport (slots)
open MinorFreshSlotsCore (fresh)
open MinorLabel (Arrow source target arrows)
open MinorLine (Vec)
open TagChoice (Tags product)
open BandFamily (Family)
open PairTags (tags)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m J b Y i y : ℕ}
variable {r : ℕ → Tags I P} {C : Finset Vec} {e : Arrow I P m}

theorem card_le (r : ℕ → Tags I P) (e : Arrow I P m) :
    (slots (target r e).1 \ slots (source r e).1).card ≤ I.card :=
  (Finset.card_le_card (MinorFreshSlotsCore.sdiff_subset e.1.2.1.1 e.1.2.1.2
    (r e.1.1.1) (r e.1.1.2))).trans (MinorFreshSlotsCore.fresh_card_le _)

private theorem arrow_data (he : e ∈ arrows r (tags I P y) Y i C) :
    e.1.1.1 ∈ tags I P y ∧ e.1.1.2 ∈ tags I P y ∧ e.1.1.1.Coprime e.1.1.2 ∧
      MinorPad.accept (r e.1.1.1) (r e.1.1.2) e.1.2.1 := by
  obtain ⟨hmem, hshape⟩ := Finset.mem_filter.mp he
  have hgood := (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).1
  obtain ⟨hpair, hc⟩ := Finset.mem_filter.mp hgood
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpair
  exact ⟨ha, hb, hc, hshape.2.1⟩

theorem differences (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) (he : e ∈ arrows r (tags I P y) Y i C) :
    slots (target r e).1 \ slots (source r e).1 = fresh (r e.1.1.1) ∧
      slots (source r e).1 \ slots (target r e).1 = fresh (r e.1.1.2) := by
  obtain ⟨ha, hb, hc, hacc⟩ := arrow_data he
  have hcop : (product (r e.1.1.1)).Coprime (product (r e.1.1.2)) := by rw [hr _ ha, hr _ hb]; exact hc
  obtain ⟨_, hnew₁, hnew₂⟩ := hacc
  exact ⟨MinorFreshSlotsCore.sdiff hf hg _ _ _ _ hcop hnew₁,
    MinorFreshSlotsCore.sdiff hf hg _ _ _ _ hcop.symm hnew₂⟩

private theorem tag_ge (hf : Family J b I P) {a : ℕ} (ha : a ∈ tags I P y) : 2^y ≤ a := by
  obtain ⟨f, hmem, rfl⟩ := Finset.mem_image.mp ha
  have hpos : 0 < product f := Finset.prod_pos fun i _ => (MinorTag.is_prime hf f i).pos
  rw [← (Finset.mem_filter.mp hmem).2]
  exact Nat.pow_log_le_self _ hpos.ne'

theorem weights (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) (he : e ∈ arrows r (tags I P y) Y i C) :
    (∏ p ∈ slots (target r e).1 \ slots (source r e).1, 1/((p:ℝ)+1)) ≤
        1/(↑(2^y:ℕ):ℝ) ∧
      (∏ p ∈ slots (source r e).1 \ slots (target r e).1, 1/((p:ℝ)+1)) ≤
        1/(↑(2^y:ℕ):ℝ) := by
  obtain ⟨ha, hb, _⟩ := arrow_data he
  obtain ⟨h₁, h₂⟩ := differences hf hg hr he
  have htag (a : ℕ) (ha' : a ∈ tags I P y) :
      (∏ p ∈ fresh (r a), 1/((p:ℝ)+1)) ≤ 1/(↑(2^y:ℕ):ℝ) := by
    refine (MinorFreshSlotsCore.weight hf hg _).trans ?_
    rw [hr _ ha']
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast tag_ge hf ha')
  rw [h₁, h₂]
  exact ⟨htag _ ha, htag _ hb⟩

end FiveCycle.MinorFreshSlots
end

/- Upstream section MinorActualDegree. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorActualDegree

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

set_option maxHeartbeats 850000 in
abbrev Family (d : Data) := Site d → Choice d → ℂ
set_option maxHeartbeats 850000 in
def rest (d : Data) (a : Site d) := pool d.I d.P \ slots a.1

set_option maxHeartbeats 850000 in
def Good (d : Data) (t : Point) (f : Family d) :=
  (∀ a ∈ space d t, ∀ w, f a w ≠ 0 → observed a w) ∧
  (∑ a ∈ space d t, MinorInfluence.cost (rest d a) (f a)) ≤
    (8000*(d.b:ℝ))*MinorOrbit.size (graph d t) f

set_option maxHeartbeats 850000 in
theorem stable (d : Data) (t : Point) : Stable (graph d t) (rest d) := by
  intro a p hp w v
  change observed a (splice {p} w v) ↔ observed a w
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have hn : (index a.1 i j).val ≠ p := by
    intro h
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_image.mpr
      ⟨(j,i),Finset.mem_univ _,h⟩)
  simp only [splice,Finset.mem_singleton,if_neg hn]

set_option maxHeartbeats 850000 in
theorem budget (d : Data) (t : Point) : Budget (graph d t) (rest d) 8000 := by
  intro e _
  refine le_trans (Finset.card_le_card ?_) ((MinorFreshSlots.card_le d.r e).trans_eq d.hf.card)
  change ((pool d.I d.P \ slots (source d.r e).1) \ (pool d.I d.P \ slots (target d.r e).1)) ⊆ _
  intro p hp
  simp only [Finset.mem_sdiff] at hp ⊢
  tauto

set_option maxHeartbeats 850000 in
theorem good (d : Data) (t : Point) {j : ℕ} (hj : j ≤ l d+1) :
    Good d t (vec (graph d t) j) := by
  constructor
  · intro a _ w hw
    by_contra hn
    exact hw (inactive (graph d t) (x:=a) (w:=w) hn j)
  have h := influence (graph d t) (rest d) (stable d t) (budget d t) j
  have h0 : 2^14 ≤ d.b := le_trans (by decide) d.hb
  have h1 := (MinorPower.sizes h0).2.2.2.2.2.1
  have h2 := (MinorCase.len d).2
  have hj' : j ≤ d.b := by omega
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 8000 hj')
    (MinorDecay.nonneg _ _))

end FiveCycle.MinorActualDegree
end

/- Upstream section MinorArrowReverse. -/
section
open scoped Classical

namespace FiveCycle.MinorArrowReverse

open MinorLabel (Arrow source target shape arrows)
open MinorLine (Vec det)
open MinorArray (Arr total)
open TagChoice (Tags)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m Y i : ℕ}
variable {r : ℕ → Tags I P} {A : Finset ℕ} {C : Finset Vec} {e : Arrow I P m}

def rev (e : Arrow I P m) : Arrow I P m :=
  (((e.1.1.2,e.1.1.1),e.1.2.1,-e.1.2.2),e.2.2,e.2.1)

@[simp] theorem rev_rev (e : Arrow I P m) : rev (rev e) = e := by
  rcases e with ⟨⟨⟨a,c⟩,D,t⟩,x,y⟩
  simp [rev]

@[simp] theorem source_rev (r : ℕ → Tags I P) (e : Arrow I P m) :
    source r (rev e) = target r e := rfl

@[simp] theorem target_rev (r : ℕ → Tags I P) (e : Arrow I P m) :
    target r (rev e) = source r e := rfl

private theorem arrow_mem (h : e ∈ arrows r A Y i C) :
    rev e ∈ arrows r A Y i C := by
  obtain ⟨hp, hshape⟩ := Finset.mem_filter.mp h
  obtain ⟨hlabel, hxy⟩ := Finset.mem_product.mp hp
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  obtain ⟨hgood, hdt⟩ := Finset.mem_product.mp hlabel
  obtain ⟨_, hwindow⟩ := Finset.mem_product.mp hdt
  obtain ⟨hpair, hcop⟩ := Finset.mem_filter.mp hgood
  obtain ⟨ha, hc⟩ := Finset.mem_product.mp hpair
  have hgood' : (e.1.1.2,e.1.1.1) ∈ PairOverlap.good A :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, ha⟩, hcop.symm⟩
  have hwindow' : -e.1.2.2 ∈ MinorKernel.window Y := by
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hwindow
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨hlog, hacc, hdet⟩ := hshape
  obtain ⟨hu, hnew₁, hnew₂⟩ := hacc
  have hdet' : det e.2.2 e.2.1 = (total e.1.2.1.2:ℤ)*(-e.1.2.2) := by
    unfold det at hdet ⊢
    linear_combination -hdet
  have hshape' : shape r i (rev e) := ⟨hlog, ⟨hu, hnew₂, hnew₁⟩, hdet'⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨hgood', Finset.mem_product.mpr ⟨Finset.mem_univ _, hwindow'⟩⟩,
      Finset.mem_product.mpr ⟨hy, hx⟩⟩, hshape'⟩

theorem mem_arrows : rev e ∈ arrows r A Y i C ↔ e ∈ arrows r A Y i C :=
  ⟨fun h => by simpa only [rev_rev] using arrow_mem h, arrow_mem⟩

theorem use_rev (X : Finset (Arr I P (m+1) × Vec)) :
    rev e ∈ MinorWord.usable X (arrows r A Y i C) (source r) (target r) ↔
      e ∈ MinorWord.usable X (arrows r A Y i C) (source r) (target r) := by
  simp only [MinorWord.usable, Finset.mem_filter, mem_arrows, source_rev, target_rev]
  exact and_congr_right fun _ => and_comm

end FiveCycle.MinorArrowReverse
end

/- Upstream section MinorEdgeWeights. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorEdgeWeights

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

set_option maxHeartbeats 850000 in
noncomputable def links (d : Data) (t : Point) := MinorOrbit.arrows (graph d t)

set_option maxHeartbeats 850000 in
noncomputable def sharp (d : Data) (e : Edge d) : ℝ :=
  MinorGraph.rate d.i e.1.2.1 * (if e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1 then 1 else 0)
set_option maxHeartbeats 850000 in
noncomputable def rough (d : Data) (e : Edge d) : ℝ :=
  MinorGraph.rate d.i e.1.2.1 * (5*(d.b:ℝ)^192/↑(2^d.y:ℕ))

variable {d : Data} {t : Point} {e : Edge d}

set_option maxHeartbeats 850000 in
theorem mem : e ∈ links d t ↔ e ∈ edges d ∧ source d.r e ∈ space d t ∧ target d.r e ∈ space d t :=
  MinorDatum.use_iff

set_option maxHeartbeats 850000 in
theorem reverse : rev e ∈ links d t ↔ e ∈ links d t :=
  use_rev (r:=d.r) (A:=PairTags.tags d.I d.P d.y) (Y:=2^d.y) (i:=d.i)
    (C:=MinorPlace.clip (Z d)) (space d t)

set_option maxHeartbeats 850000 in
theorem exact_rev (d : Data) (e : Edge d) : sharp d (rev e) = sharp d e := by
  have he : -e.1.2.2 = (e.1.1.1:ℤ)-e.1.1.2 ↔ e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1 := by omega
  simp only [sharp,rev,he]

set_option maxHeartbeats 850000 in
theorem rough_rev (d : Data) (e : Edge d) : rough d (rev e) = rough d e := rfl

set_option maxHeartbeats 850000 in
private theorem rate (d : Data) (e : Edge d) : 0 ≤ MinorGraph.rate d.i e.1.2.1 := by
  have h := zero_lt_one.trans_le (MinorVertex.one_le d.hf)
  unfold MinorGraph.rate
  positivity

set_option maxHeartbeats 850000 in
theorem nonneg (d : Data) (e : Edge d) : 0 ≤ sharp d e ∧ 0 ≤ rough d e := by
  refine ⟨mul_nonneg (rate d e) ?_,mul_nonneg (rate d e) (by positivity)⟩
  split <;> norm_num

set_option maxHeartbeats 850000 in
theorem major (he : e ∈ links d t) :
    ‖(graph d t).k e‖ ≤ sharp d e + rough d e := by
  have hf := (mem.mp he).1
  obtain ⟨hlabel,_⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
  obtain ⟨hp,hd⟩ := Finset.mem_product.mp hlabel
  have hw := (Finset.mem_product.mp hd).2
  obtain ⟨ha,hc⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  have ha' := PairTags.bounds d.hf d.hg _ _ ha
  have hc' := PairTags.bounds d.hf d.hg _ _ hc
  have h := MinorKernel.bound (by have := d.hb; omega : 1 ≤ d.b) (by positivity)
    (MinorKernel.modulus d.box) ⟨ha'.2.1,ha'.2.2.1⟩ ⟨hc'.2.1,hc'.2.2.1⟩ hw
  change ‖factor d.b (2^d.y) d.i e‖ ≤ _
  rw [factor,norm_mul,Complex.norm_real,Real.norm_of_nonneg (rate d e),sharp,rough,← mul_add]
  exact mul_le_mul_of_nonneg_left h (rate d e)

end FiveCycle.MinorEdgeWeights
end

/- Upstream section MinorUniqueEdgeGeometry. -/
section
namespace FiveCycle.MinorUniqueEdgeGeometry

open MinorLine (Vec det)
open MinorCompanion (tau)
open MinorFrame (primitive)

theorem decompose {z w : Vec} (hw : det z w = 1) (v : Vec) :
    v = (det v w*z.1+det z v*w.1, det v w*z.2+det z v*w.2) := by
  apply Prod.ext
  · dsimp only [det] at hw ⊢
    linear_combination -v.1*hw
  · dsimp only [det] at hw ⊢
    linear_combination -v.2*hw

theorem same_det {z x y : Vec} (hz : primitive z) (h : det z x = det z y) :
    ∃ k : ℤ, y = (x.1+k*z.1, x.2+k*z.2) := by
  obtain ⟨w, hw, _⟩ := MinorCompanion.exists_companion z hz
  have hx := decompose hw x
  have hy := decompose hw y
  rw [← h] at hy
  refine ⟨det y w-det x w, Prod.ext ?_ ?_⟩
  · have he₁ := congrArg Prod.fst hx
    have he₂ := congrArg Prod.fst hy
    dsimp only at he₁ he₂ ⊢
    linear_combination he₂-he₁
  · have he₁ := congrArg Prod.snd hx
    have he₂ := congrArg Prod.snd hy
    dsimp only at he₁ he₂ ⊢
    linear_combination he₂-he₁

theorem short_unique {z x y : Vec} {σ r : ℝ} (hz : primitive z)
    (hzL : 1 < σ*tau z r) (hxL : 1 < σ*tau x r) (hxU : σ*tau x r ≤ 2)
    (hyL : 1 < σ*tau y r) (hyU : σ*tau y r ≤ 2)
    (h : det z x = det z y) : x = y := by
  obtain ⟨k, hk⟩ := same_det hz h
  have he : σ*tau y r - σ*tau x r = (k:ℝ)*(σ*tau z r) := by
    rw [hk]
    simp only [tau, Int.cast_add, Int.cast_mul]
    ring
  have hz₀ : 0 ≤ σ*tau z r := (zero_lt_one.trans hzL).le
  have hk₀ : k = 0 := by
    rcases lt_trichotomy k 0 with hneg | hzero | hpos
    · have hkn : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have hm := mul_le_mul_of_nonneg_right hkn hz₀
      exfalso
      linarith only [hm, he, hyL, hxU, hzL]
    · exact hzero
    · have hkp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hm := mul_le_mul_of_nonneg_right hkp hz₀
      exfalso
      linarith only [hm, he, hxL, hyU, hzL]
  simpa only [hk₀, zero_mul, add_zero] using hk.symm

end FiveCycle.MinorUniqueEdgeGeometry
end

/- Upstream section MinorUniqueEdge. -/
section
open scoped Classical

namespace FiveCycle.MinorUniqueEdge

open MinorCase (Data)
open MinorNetwork (Edge)
open MinorEdgeWeights (links)
open MinorMidpoint (Point Site res center space)
open MinorLabel (source target)
open MinorArray (total fill)
open MinorCompanion (tau)
open MinorLine (det)

variable {d : Data} {θ : Point} {e e' : Edge d}

private theorem source_tag (he : e ∈ links d θ) :
    e.1.1.2 ∈ PairTags.tags d.I d.P d.y := by
  have h := (MinorEdgeWeights.mem.mp he).1
  have hl := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
  have hgood := (Finset.mem_product.mp hl).1
  exact (Finset.mem_product.mp (Finset.mem_filter.mp hgood).1).2

theorem recover (he : e ∈ links d θ) (he' : e' ∈ links d θ)
    (h : source d.r e = source d.r e') (hD : e.1.2.1.1 = e'.1.2.1.1) :
    e.1.2.1 = e'.1.2.1 ∧ e.1.1.2 = e'.1.1.2 := by
  have hfill := congrArg Prod.fst h
  change fill e.1.2.1.1 e.1.2.1.2 (d.r e.1.1.2) =
    fill e'.1.2.1.1 e'.1.2.1.2 (d.r e'.1.1.2) at hfill
  rw [← hD] at hfill
  have hp : (e.1.2.1.2,d.r e.1.1.2) = (e'.1.2.1.2,d.r e'.1.1.2) :=
    (MinorArray.fill_bijective e.1.2.1.1).1 hfill
  have ht := congrArg TagChoice.product (congrArg Prod.snd hp)
  exact ⟨Prod.ext hD (congrArg Prod.fst hp),
    (d.sec _ (source_tag he)).symm.trans (ht.trans (d.sec _ (source_tag he')))⟩

theorem short {x : Site d} (hx : x ∈ space d θ) :
    1 < center (res d) θ.2.1*tau x.2 (center (res d) θ.2.2) ∧
      center (res d) θ.2.1*tau x.2 (center (res d) θ.2.2) ≤ 2 := by
  have hp : MinorMidpoint.pass d θ x := (Finset.mem_filter.mp hx).2
  exact ⟨hp.1.2.2.1, hp.1.2.2.2.1⟩

private theorem primitive_of_space {x : Site d} (hx : x ∈ space d θ) :
    MinorFrame.primitive x.2 := by
  have hb : x ∈ MinorTemplate.base d.I d.P (MinorTarget.width d.b+1) (MinorCase.Z d) :=
    (Finset.mem_filter.mp hx).1
  exact (Finset.mem_filter.mp hb).2.2

theorem target_position (he : e ∈ links d θ) (he' : e' ∈ links d θ)
    (h : source d.r e = source d.r e') (hDraw : e.1.2.1 = e'.1.2.1)
    (ht : e.1.2.2 = e'.1.2.2) : e.2.2 = e'.2.2 := by
  obtain ⟨heM, hs, hx⟩ := MinorEdgeWeights.mem.mp he
  obtain ⟨heM', _, hy⟩ := MinorEdgeWeights.mem.mp he'
  have hsrc : e.2.1 = e'.2.1 := congrArg Prod.snd h
  have hdet : det e.2.1 e.2.2 = (total e.1.2.1.2:ℤ)*e.1.2.2 :=
    (Finset.mem_filter.mp heM).2.2.2
  have hdet' : det e'.2.1 e'.2.2 = (total e'.1.2.1.2:ℤ)*e'.1.2.2 :=
    (Finset.mem_filter.mp heM').2.2.2
  have hd : det e.2.1 e.2.2 = det e.2.1 e'.2.2 := by
    rw [hdet, hsrc, hdet', hDraw, ht]
  exact MinorUniqueEdgeGeometry.short_unique (primitive_of_space hs)
    (short hs).1 (short hx).1 (short hx).2 (short hy).1 (short hy).2 hd

theorem unique (he : e ∈ links d θ) (he' : e' ∈ links d θ)
    (h : source d.r e = source d.r e') (hD : e.1.2.1.1 = e'.1.2.1.1)
    (ha : e.1.1.1 = e'.1.1.1) (ht : e.1.2.2 = e'.1.2.2) : e = e' := by
  obtain ⟨hDraw, hc⟩ := recover he he' h hD
  exact Prod.ext (Prod.ext (Prod.ext ha hc) (Prod.ext hDraw ht))
    (Prod.ext (congrArg Prod.snd h) (target_position he he' h hDraw ht))

end FiveCycle.MinorUniqueEdge
end

/- Upstream section MinorPairPrice. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorPairPrice

open scoped ComplexConjugate
open FiveCycle.MinorOrbit FiveCycle.MinorSwapMean
variable {P : Finset ℕ}

variable {ι : Type} (E : Finset ι) (k : ι → ℝ) (f g : ι → World P → ℂ)
set_option maxHeartbeats 850000 in
noncomputable def weight := ∑ e ∈ E, k e * sqNorm (f e)
set_option maxHeartbeats 850000 in
noncomputable def fee := ∑ e ∈ E, k e * ‖pair (f e) (g e)‖

set_option maxHeartbeats 850000 in
theorem nonneg (hk : ∀ e ∈ E, 0 ≤ k e) : 0 ≤ weight E k f :=
  Finset.sum_nonneg fun e he => mul_nonneg (hk e he) (MinorDifference.squared _)

set_option maxHeartbeats 850000 in
theorem cs (hk : ∀ e ∈ E, 0 ≤ k e) : fee E k f g ^ 2 ≤ weight E k f * weight E k g := by
  let X (e) := Real.sqrt (k e * sqNorm (f e))
  let Y (e) := Real.sqrt (k e * sqNorm (g e))
  have hl : fee E k f g ≤ ∑ e ∈ E, X e * Y e := by
    refine Finset.sum_le_sum fun e he => ?_
    unfold X Y
    rw [← Real.sqrt_mul (mul_nonneg (hk e he) (MinorDifference.squared _))]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,mul_mul_mul_comm (k e) _ (k e),← sq]
    exact mul_le_mul_of_nonneg_left (MinorDifference.cs _ _) (sq_nonneg _)
  have hpos : 0 ≤ fee E k f g :=
    Finset.sum_nonneg fun e he => mul_nonneg (hk e he) (norm_nonneg _)
  refine (pow_le_pow_left₀ hpos hl 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq E X Y).trans_eq ?_)
  exact congrArg₂ (· * ·) (Finset.sum_congr rfl fun e he =>
    Real.sq_sqrt (mul_nonneg (hk e he) (MinorDifference.squared _)))
    (Finset.sum_congr rfl fun e he => Real.sq_sqrt (mul_nonneg (hk e he) (MinorDifference.squared _)))

variable {b u v F G : ℝ}

set_option maxHeartbeats 850000 in
theorem left (hk : ∀ e ∈ E, 0 ≤ k e) (hf : weight E k f * (u*v) ≤ F)
    (hg : weight E k g ≤ G*v) (hu : 0 ≤ u) (hv : 0 < v) :
    fee E k f g ^ 2 * u ≤ F*G := by
  have hG : 0 ≤ G := nonneg_of_mul_nonneg_left ((nonneg E k g hk).trans hg) hv
  refine ((mul_le_mul_of_nonneg_right (cs E k f g hk) hu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (nonneg E k f hk)) hu)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hf hG)

set_option maxHeartbeats 850000 in
theorem right (hk : ∀ e ∈ E, 0 ≤ k e) (hf : weight E k f ≤ F*v)
    (hg : weight E k g * (u*v) ≤ G) (hu : 0 ≤ u) (hv : 0 < v) :
    fee E k f g ^ 2 * u ≤ F*G := by
  have hF : 0 ≤ F := nonneg_of_mul_nonneg_left ((nonneg E k f hk).trans hf) hv
  refine ((mul_le_mul_of_nonneg_right (cs E k f g hk) hu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (nonneg E k g hk)) hu)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hg hF)

set_option maxHeartbeats 850000 in
theorem tri {a c u v : ℝ} (hu : 0 ≤ u) (ha : a^2*u ≤ v) (hb : b^2*u ≤ v)
    (hc : c^2*u ≤ v) : (a+b+c)^2*u ≤ 9*v := by
  have hh : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
    linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  linarith only [mul_le_mul_of_nonneg_right hh hu,ha,hb,hc]

end FiveCycle.MinorPairPrice
end

/- Upstream section MinorSix. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorSix

open scoped ComplexConjugate
open FiveCycle.MinorOrbit FiveCycle.MinorSwapMean
variable {P : Finset ℕ}

open FiveCycle.MinorPairPrice
variable {ι : Type} {E : Finset ι} {k l : ι → ℝ} {a b c d : ι → World P → ℂ}

set_option maxHeartbeats 850000 in
def Limits (E : Finset ι) (k : ι → ℝ) (u v F : ℝ) (a b : ι → World P → ℂ) :=
  weight E k a ≤ F*v ∧ weight E k b * (u*v) ≤ F

set_option maxHeartbeats 850000 in
noncomputable def price (E : Finset ι) (k : ι → ℝ) (a b c d : ι → World P → ℂ) :=
  fee E k b c + fee E k a d + fee E k b d

variable {u v F G : ℝ}

set_option maxHeartbeats 850000 in
theorem triple (hk : ∀ e ∈ E, 0 ≤ k e) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hf : Limits E k u v F a b) (hg : Limits E k u v G c d) :
    price E k a b c d ^ 2 * u ≤ 9*(F*G) := by
  have hu' := zero_lt_one.trans_le hu
  have hv' := zero_lt_one.trans_le hv
  have h : weight E k d ≤ G :=
    (le_mul_of_one_le_right (nonneg E k d hk) (one_le_mul_of_one_le_of_one_le hu hv)).trans hg.2
  have h' := h.trans (le_mul_of_one_le_right ((nonneg E k d hk).trans h) hv)
  exact tri hu'.le (left E k b c hk hf.2 hg.1 hu'.le hv')
    (right E k a d hk hf.1 hg.2 hu'.le hv') (left E k b d hk hf.2 h' hu'.le hv')

set_option maxHeartbeats 850000 in
noncomputable def rem (E : Finset ι) (K : ι → ℂ) (a b c d : ι → World P → ℂ) :=
  ∑ e ∈ E, K e * (pair (b e) (c e) + pair (a e) (d e) + pair (b e) (d e))

variable {K : ι → ℂ}
set_option maxHeartbeats 850000 in
theorem major (hk : ∀ e ∈ E, ‖K e‖ ≤ k e + l e) :
    ‖rem E K a b c d‖ ≤ price E k a b c d + price E l a b c d := by
  refine (norm_sum_le _ _).trans ?_
  simp only [price,fee,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  rw [norm_mul]
  have h := (norm_add_le (pair (b e) (c e) + pair (a e) (d e)) (pair (b e) (d e))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  exact (mul_le_mul (hk e he) h (norm_nonneg _) ((norm_nonneg _).trans (hk e he))).trans_eq
    (by ring)

set_option maxHeartbeats 850000 in
theorem bound {r : ℝ} (hr : 2 ≤ r) (hk : ∀ e ∈ E, 0 ≤ k e) (hl : ∀ e ∈ E, 0 ≤ l e)
    (hK : ∀ e ∈ E, ‖K e‖ ≤ k e + l e)
    (hf : Limits E k (r^62) 1 F a b) (hg : Limits E k (r^62) 1 G c d)
    (hf' : Limits E l (r^62) (r^193) F a b) (hg' : Limits E l (r^62) (r^193) G c d) :
    ‖rem E K a b c d‖^2*r^56 ≤ F*G := by
  have h1 : 1 ≤ r := by linarith
  have x := triple hk (one_le_pow₀ h1) le_rfl hf hg
  have y := triple hl (one_le_pow₀ h1) (one_le_pow₀ h1) hf' hg'
  have h0 : 0 ≤ r := zero_le_one.trans h1
  have h6 : 36*r^56 ≤ r^62 := by
    rw [show 62=6+56 by decide,pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact le_trans (by norm_num : (36:ℝ) ≤ 2^6) (pow_le_pow_left₀ (by norm_num) hr _)
  have hh := pow_le_pow_left₀ (norm_nonneg _) (major (a:=a) (b:=b) (c:=c) (d:=d) hK) 2
  have hs : ‖rem E K a b c d‖^2 ≤ 2*(price E k a b c d^2+price E l a b c d^2) := by
    linarith only [hh,sq_nonneg (price E k a b c d - price E l a b c d)]
  linarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg h0 62),
    mul_le_mul_of_nonneg_left h6 (sq_nonneg ‖rem E K a b c d‖),x,y]

end FiveCycle.MinorSix
end

/- Upstream section MinorGated. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorGated

open scoped ComplexConjugate
open FiveCycle.MinorOrbit FiveCycle.MinorSwapMean
variable {P : Finset ℕ}

variable (I J : World P → Prop) (S T : Finset ℕ) (f g : World P → ℂ)

set_option maxHeartbeats 850000 in
noncomputable def part (w : World P) := if I w ∧ J w then ave S f w else 0
set_option maxHeartbeats 850000 in
noncomputable def tail (w : World P) := if I w ∧ J w then (f - ave S f) w else 0

set_option maxHeartbeats 850000 in
theorem hold (hf : ∀ w, f w ≠ 0 → I w)
    (hi : ∀ w v, I (splice S w v) ↔ I w) :
    ∀ w, ave S f w ≠ 0 → I w := by
  intro w hw
  by_contra hn
  apply hw
  have hz (v : World P) : f (splice S w v) = 0 := by
    by_contra hv
    exact hn ((hi w v).mp (hf _ hv))
  simp [ave,hz]

set_option maxHeartbeats 850000 in
theorem remove (hf : ∀ w, f w ≠ 0 → I w) (hg : ∀ w, g w ≠ 0 → J w) :
    pair (fun w => if I w ∧ J w then f w else 0)
      (fun w => if J w ∧ I w then g w else 0) = pair f g := by
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hi : I w
  · by_cases hj : J w
    · simp [hi,hj]
    · simp [hj,show g w = 0 from Classical.byContradiction fun hn => hj (hg w hn)]
  simp [hi,show f w = 0 from Classical.byContradiction fun hn => hi (hf w hn)]

set_option maxHeartbeats 850000 in
theorem together :
    part I J S f + tail I J S f = fun w => if I w ∧ J w then f w else 0 := by
  funext w
  by_cases h : I w ∧ J w
  · simp only [part,tail,Pi.add_apply,Pi.sub_apply,if_pos h]
    abel
  · simp only [part,tail,Pi.add_apply,if_neg h,add_zero]

set_option maxHeartbeats 850000 in
theorem split (hf : ∀ w, f w ≠ 0 → I w) (hg : ∀ w, g w ≠ 0 → J w)
    (hi : ∀ w v, I (splice S w v) ↔ I w) (hj : ∀ w v, J (splice T w v) ↔ J w) :
    pair f g = pair (ave T f) (ave S g) +
      (pair (tail I J S f) (part J I T g) + pair (part I J S f) (tail J I T g) +
       pair (tail I J S f) (tail J I T g)) := by
  have e1 : pair (part I J S f + tail I J S f) (part J I T g + tail J I T g) =
      pair f g := by rw [together,together,remove I J f g hf hg]
  have e2 : pair (part I J S f) (part J I T g) = pair (ave T f) (ave S g) :=
    (remove I J _ _ (hold I S f hf hi) (hold J T g hg hj)).trans (swap S T f g)
  rw [← e1,← e2]
  simp only [pair,Pi.add_apply,map_add,add_mul,mul_add,Finset.sum_add_distrib]
  abel

end FiveCycle.MinorGated
end

/- Upstream section MinorEdgeSplit. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorEdgeSplit

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

set_option maxHeartbeats 850000 in
noncomputable def incoming (d : Data) (e : Edge d) := fresh (d.r e.1.1.1)
set_option maxHeartbeats 850000 in
noncomputable def firstPart (d : Data) (f : Family d) (e : Edge d) :=
  part (observed (source d.r e)) (observed (target d.r e))
    (incoming d e) (f (source d.r e))
set_option maxHeartbeats 850000 in
noncomputable def restPart (d : Data) (f : Family d) (e : Edge d) :=
  tail (observed (source d.r e)) (observed (target d.r e))
    (incoming d e) (f (source d.r e))
set_option maxHeartbeats 850000 in
noncomputable def own (d : Data) (f : Family d) (e : Edge d) :=
  ave (incoming d (rev e)) (f (source d.r e))
set_option maxHeartbeats 850000 in
noncomputable def clean (d : Data) (t : Point) (f g : Family d) : ℂ :=
  ∑ e ∈ links d t, (graph d t).k e * pair (own d f e) (own d g (rev e))
set_option maxHeartbeats 850000 in
noncomputable def marked (d : Data) (t : Point) (f g : Family d) : ℂ :=
  MinorSix.rem (links d t) (graph d t).k (firstPart d f) (restPart d f)
    (firstPart d g ∘ rev) (restPart d g ∘ rev)

variable {d : Data} {t : Point} {e : Edge d} {f g : Family d}

set_option maxHeartbeats 850000 in
theorem diff (he : e ∈ links d t) : incoming d e =
    slots (target d.r e).1 \ slots (source d.r e).1 :=
  (MinorFreshSlots.differences d.hf (le_trans (by decide) d.hg) d.sec (mem.mp he).1).1.symm

set_option maxHeartbeats 850000 in
theorem preserve (he : e ∈ links d t) (w v : Choice d) :
    observed (source d.r e) (splice (incoming d e) w v) ↔ observed (source d.r e) w := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have hp : (index (source d.r e).1 i j).val ∉ incoming d e := by
    rw [diff he]
    exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr
      ⟨(j,i),Finset.mem_univ _,rfl⟩)
  simp only [splice,if_neg hp]

set_option maxHeartbeats 850000 in
theorem identity (hf : Good d t f) (hg : Good d t g) :
    bilinear (graph d t) f g = clean d t f g + marked d t f g := by
  unfold bilinear clean marked MinorSix.rem
  change (∑ e ∈ links d t, (graph d t).k e * pair (f (source d.r e)) (g (target d.r e))) = _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨_,hs,ht⟩ := mem.mp he
  rw [← mul_add]
  apply congrArg ((graph d t).k e * ·)
  simp only [Function.comp_apply,own,rev_rev]
  exact MinorGated.split _ _ _ _ _ _ (hf.1 _ hs) (hg.1 _ ht)
    (preserve he) (preserve (reverse.mpr he))

end FiveCycle.MinorEdgeSplit
end

/- Upstream section MinorMarkTelescoping. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorMarkTelescoping

open MinorSwapMean (World ave)
open MinorDifference (Q)
open MinorOrbit (sqNorm)

private theorem telescope_on {α : Type*} [LinearOrder α] {P : Finset ℕ}
    (K : Finset α) (a : α → ℕ) (f : World P → ℂ) :
    f - ave (K.image a) f =
      ∑ i ∈ K, ave ((K.filter (fun j => i < j)).image a) (Q (a i) f) := by
  induction K using Finset.induction_on_min with
  | empty => simp [MinorSwapMean.empty]
  | insert i K hmin ih =>
    have hi : i ∉ K := fun h => (lt_irrefl i) (hmin i h)
    have htop : (insert i K).filter (fun j => i < j) = K := by
      rw [Finset.filter_insert, if_neg (lt_irrefl i)]
      exact Finset.filter_eq_self.mpr hmin
    have htail (k : α) (hk : k ∈ K) :
        (insert i K).filter (fun j => k < j) = K.filter (fun j => k < j) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge (hmin k hk).le)]
    have hsum :
        (∑ k ∈ K, ave (((insert i K).filter (fun j => k < j)).image a) (Q (a k) f)) =
          ∑ k ∈ K, ave ((K.filter (fun j => k < j)).image a) (Q (a k) f) :=
      Finset.sum_congr rfl fun k hk => by rw [htail k hk]
    rw [Finset.image_insert, Finset.sum_insert hi, htop, hsum, ← ih, Q, MinorSwapMean.sub,
      MinorSwapMean.compose]
    rw [Finset.union_comm (K.image a) {a i}, Finset.singleton_union]
    abel

theorem telescoping {P : Finset ℕ} (I : Finset ℕ) (a : ↥I → ℕ) (f : World P → ℂ) :
    f - ave (Finset.univ.image a) f =
      ∑ i : ↥I, ave (((Finset.univ : Finset ↥I).filter (fun j => i < j)).image a) (Q (a i) f) :=
  telescope_on Finset.univ a f

theorem bound {P : Finset ℕ} (I : Finset ℕ) (a : ↥I → ℕ) (f : World P → ℂ)
    (L : World P → Prop) :
    sqNorm (fun w => if L w then (f - ave (Finset.univ.image a) f) w else 0) ≤
      (I.card:ℝ)*∑ i : ↥I,
        sqNorm (fun w => if L w then
          ave (((Finset.univ : Finset ↥I).filter (fun j => i < j)).image a) (Q (a i) f) w
          else 0) := by
  let F (i : ↥I) (w : World P) :=
    if L w then ave (((Finset.univ : Finset ↥I).filter (fun j => i < j)).image a) (Q (a i) f) w
    else 0
  have hp (w : World P) : (if L w then (f - ave (Finset.univ.image a) f) w else 0) =
      ∑ i : ↥I, F i w := by
    rw [telescoping I a f]
    by_cases hw : L w
    · simp only [F, if_pos hw, Finset.sum_apply]
    · simp only [F, if_neg hw, Finset.sum_const_zero]
  calc
    _ = ∑ w : World P, ‖∑ i : ↥I, F i w‖^2 := by simp only [sqNorm, hp]
    _ ≤ ∑ w : World P, (I.card:ℝ)*(∑ i : ↥I, ‖F i w‖^2) := by
      refine Finset.sum_le_sum fun w _ => ?_
      simpa only [Finset.card_univ, Fintype.card_coe] using
        ArcCauchy.single (Finset.univ : Finset ↥I) (fun i => F i w)
    _ = _ := by
      simp only [sqNorm, ← Finset.mul_sum]
      rw [Finset.sum_comm]

end FiveCycle.MinorMarkTelescoping
end

/- Upstream section MinorOwnMean. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace FiveCycle.MinorOwnMean

open MinorSwapMean (World splice ave)
open MinorOrbit (pair sqNorm)

variable {P S : Finset ℕ}

theorem apply_eq (hS : S ⊆ P) (ω₀ : World P) (f : World P → ℂ)
    (hf : ∀ w, f w ≠ 0 → ∀ p : ↥P, p.val ∈ S → w p = ω₀ p) (w : World P) :
    ave S f w = (↑(∏ p ∈ S, 1/((p:ℝ)+1)):ℂ)*f (splice S w ω₀) := by
  let good (v : World P) := ∀ p : ↥P, p.val ∈ S → v p = ω₀ p
  let C := (Finset.univ : Finset (World P)).filter good
  have hterm (v : World P) :
      f (splice S w v) = if good v then f (splice S w ω₀) else 0 := by
    by_cases hv : good v
    · have he : splice S w v = splice S w ω₀ := by
        funext p
        by_cases hp : p.val ∈ S
        · simpa only [splice, if_pos hp] using hv p hp
        · simp only [splice, if_neg hp]
      rw [he, if_pos hv]
    · rw [if_neg hv]
      by_contra hn
      apply hv
      intro p hp
      simpa only [splice, if_pos hp] using hf (splice S w v) hn p hp
  have hsum : (∑ v, f (splice S w v)) = (C.card:ℂ)*f (splice S w ω₀) := by
    calc
      _ = ∑ v ∈ C, f (splice S w ω₀) := by
        dsimp only [C]
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun v _ => hterm v
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcount : (C.card:ℂ)/(Fintype.card (World P):ℂ) =
      (↑(∏ p ∈ S, 1/((p:ℝ)+1)):ℂ) := by
    have h := congrArg (fun x : ℝ => (x:ℂ)) (MinorCylinder.fraction P S hS ω₀)
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Finset.card_univ] using h
  rw [ave, hsum, ← hcount, div_mul_eq_mul_div]

theorem on_support (hS : S ⊆ P) (ω₀ : World P) (f : World P → ℂ)
    (hf : ∀ w, f w ≠ 0 → ∀ p : ↥P, p.val ∈ S → w p = ω₀ p)
    {w : World P} (hw : f w ≠ 0) :
    ave S f w = (↑(∏ p ∈ S, 1/((p:ℝ)+1)):ℂ)*f w := by
  have he : splice S w ω₀ = w := by
    funext p
    by_cases hp : p.val ∈ S
    · simpa only [splice, if_pos hp] using (hf w hw p hp).symm
    · simp only [splice, if_neg hp]
  rw [apply_eq hS ω₀ f hf, he]

theorem pair_eq (hS : S ⊆ P) (ω₀ : World P) (f : World P → ℂ)
    (hf : ∀ w, f w ≠ 0 → ∀ p : ↥P, p.val ∈ S → w p = ω₀ p) :
    pair (ave S f) f = (↑((∏ p ∈ S, 1/((p:ℝ)+1))*sqNorm f):ℂ) := by
  rw [Complex.ofReal_mul, ← MinorDifference.pair_self]
  simp only [pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : f w = 0
  · simp only [hw, mul_zero]
  · rw [on_support hS ω₀ f hf hw, map_mul, Complex.conj_ofReal, mul_assoc]

theorem sqNorm_eq (hS : S ⊆ P) (ω₀ : World P) (f : World P → ℂ)
    (hf : ∀ w, f w ≠ 0 → ∀ p : ↥P, p.val ∈ S → w p = ω₀ p) :
    sqNorm (ave S f) = (∏ p ∈ S, 1/((p:ℝ)+1))*sqNorm f := by
  apply Complex.ofReal_injective
  rw [← MinorDifference.pair_self, ← MinorSwapMean.self S (ave S f) f,
    MinorSwapMean.compose, Finset.union_self, pair_eq hS ω₀ f hf]

theorem bound (hS : S ⊆ P) (ω₀ : World P) (f : World P → ℂ)
    (hf : ∀ w, f w ≠ 0 → ∀ p : ↥P, p.val ∈ S → w p = ω₀ p) :
    sqNorm (ave S f) ≤ (∏ p ∈ S, 1/((p:ℝ)+1))*sqNorm f :=
  (sqNorm_eq hS ω₀ f hf).le

end FiveCycle.MinorOwnMean
end

/- Upstream section MinorGateMean. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorGateMean

open MinorSwapMean (World splice ave)
open MinorOrbit (pair sqNorm)

variable {P S : Finset ℕ}

theorem bound (hS : S ⊆ P) (ω₀ : World P) (f : World P → ℂ) (I L : World P → Prop)
    (hI : ∀ w, I w → (∀ p : ↥P, p.val ∈ S → w p = ω₀ p) ∧ L w)
    (hL : ∀ w v, L (splice S w v) ↔ L w) :
    sqNorm (fun w => if I w then ave S f w else 0) ≤
      (∏ p ∈ S, 1/((p:ℝ)+1))*sqNorm (fun w => if L w then f w else 0) := by
  let H (w : World P) := if I w then ave S f w else 0
  let F (w : World P) := if L w then f w else 0
  have hH (w : World P) (hw : H w ≠ 0) : ∀ p : ↥P, p.val ∈ S → w p = ω₀ p := by
    by_cases hi : I w
    · exact (hI w hi).1
    · exact (hw (if_neg hi)).elim
  have hrestore (w : World P) (hw : L w) : ave S F w = ave S f w := by
    apply congrArg (fun z : ℂ => z / (Fintype.card (World P):ℂ))
    refine Finset.sum_congr rfl fun v _ => ?_
    exact if_pos ((hL w v).mpr hw)
  have hpair : pair H (ave S F) = (sqNorm H:ℂ) := by
    rw [← MinorDifference.pair_self]
    unfold pair
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : I w
    · rw [hrestore w (hI w hw).2]
      simp only [H, if_pos hw]
    · simp only [H, if_neg hw, map_zero, zero_mul]
  have hc := MinorDifference.cs (ave S H) F
  rw [MinorSwapMean.self, hpair, Complex.norm_real, Real.norm_of_nonneg (MinorDifference.squared H),
    MinorOwnMean.sqNorm_eq hS ω₀ H hH] at hc
  change sqNorm H ≤ (∏ p ∈ S, 1/((p:ℝ)+1))*sqNorm F
  by_cases hh : 0 < sqNorm H
  · apply le_of_mul_le_mul_right _ hh
    rw [← pow_two, mul_right_comm _ (sqNorm F) (sqNorm H)]
    exact hc
  · have hzero : sqNorm H = 0 :=
      le_antisymm (le_of_not_gt hh) (MinorDifference.squared H)
    rw [hzero]
    exact mul_nonneg (Finset.prod_nonneg fun p _ => by positivity) (MinorDifference.squared F)

end FiveCycle.MinorGateMean
end

/- Upstream section MinorOneCode. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorOneCode

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorEdgeSplit FiveCycle.MinorProjective FiveCycle.MinorDifference

set_option maxHeartbeats 850000 in
noncomputable def patternAt (d : Data) (x : Site d) : Choice d := fun p => code p.val x.2

set_option maxHeartbeats 850000 in
def primeAt (d : Data) (e : Edge d) (i : ↥d.I) := (d.r e.1.1.1 i).val
set_option maxHeartbeats 850000 in
def higher (d : Data) (e : Edge d) (i : ↥d.I) :=
  ((Finset.univ : Finset ↥d.I).filter (fun j => i < j)).image (primeAt d e)
set_option maxHeartbeats 850000 in
def showAt (d : Data) (e : Edge d) (i : ↥d.I) (w : Choice d) :=
  ∀ p : ↥(pool d.I d.P), p.val = primeAt d e i → w p = patternAt d (target d.r e) p

set_option maxHeartbeats 850000 in
noncomputable def prob (S : Finset ℕ) : ℝ := ∏ p ∈ S, 1/((p:ℝ)+1)

variable {d : Data} {t : Point} {e : Edge d} {x : Site d} {w : Choice d}

set_option maxHeartbeats 850000 in
theorem slots_sub (d : Data) (x : Site d) : slots x.1 ⊆ pool d.I d.P := by
  rw [← support_singleton x]
  exact MinorAgreement.sub _

set_option maxHeartbeats 850000 in
theorem code_on (hw : observed x w) (p : ↥(pool d.I d.P)) (hp : p.val ∈ slots x.1) :
    w p = patternAt d x p := by
  obtain ⟨⟨j,i⟩,_,he⟩ := Finset.mem_image.mp hp
  have h : p = index x.1 i j := Subtype.ext he.symm
  rw [h]
  exact hw i j

set_option maxHeartbeats 850000 in
theorem in_rest (he : e ∈ links d t) (i : ↥d.I) :
    primeAt d e i ∈ rest d (source d.r e) := by
  have hh : primeAt d e i ∈ incoming d e :=
    Finset.mem_image_of_mem (primeAt d e) (Finset.mem_univ i)
  rw [MinorEdgeSplit.diff he] at hh
  exact Finset.mem_sdiff.mpr ⟨slots_sub d _ (Finset.mem_sdiff.mp hh).1,(Finset.mem_sdiff.mp hh).2⟩

set_option maxHeartbeats 850000 in
theorem after_sub (d : Data) (e : Edge d) (i : ↥d.I) :
    higher d e i ⊆ incoming d e :=
  Finset.image_subset_image (Finset.filter_subset _ _)

set_option maxHeartbeats 850000 in
theorem excluded (d : Data) (e : Edge d) (i : ↥d.I) : primeAt d e i ∉ higher d e i := by
  intro h
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
  have hi : i.val ≠ j.val := fun he => (Finset.mem_filter.mp hj).2.ne (Subtype.ext he)
  exact Finset.disjoint_left.mp (BandFamily.disjoint d.hf (le_trans (by decide) d.hg)
    i.property j.property hi) (d.r e.1.1.1 i).property
    (show primeAt d e i ∈ d.P j.val by rw [← he]; exact (d.r e.1.1.1 j).property)

set_option maxHeartbeats 850000 in
theorem stable (d : Data) (e : Edge d) (i : ↥d.I) (w v : Choice d) :
    showAt d e i (splice (higher d e i) w v) ↔ showAt d e i w := by
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have hh : p.val ∉ higher d e i := hp.symm ▸ excluded d e i
  simp only [splice,if_neg hh]

end FiveCycle.MinorOneCode
end

/- Upstream section MinorPlainInjection. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorPlainInjection

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorEdgeSplit FiveCycle.MinorProjective FiveCycle.MinorDifference

open FiveCycle.MinorOneCode FiveCycle.MinorPairPrice

open FiveCycle.MinorArray

set_option maxHeartbeats 850000 in
abbrev DrawTag (d : Data) := Pick d.I (width d.b+1) × Arr d.I d.P 1

set_option maxHeartbeats 850000 in
noncomputable def chance (d : Data) (x : DrawTag d) :=
  (1/(↑(width d.b+1:ℕ):ℝ)^8000)*MinorProb.prob x.2
set_option maxHeartbeats 850000 in
def record (d : Data) (e : Edge d) : DrawTag d := (e.1.2.1.1, fun _ => d.r e.1.1.1)

set_option maxHeartbeats 850000 in
theorem total (d : Data) : (∑ x : DrawTag d, chance d x) = 1 := by
  simp only [chance,Fintype.sum_prod_type,← Finset.mul_sum,MinorProb.mass d.hf,
    mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Pick,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,d.hf.card,Nat.cast_pow]
  exact div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))

set_option maxHeartbeats 850000 in
theorem nonneg (d : Data) (x : DrawTag d) : 0 ≤ chance d x := by
  have hh := zero_lt_one.trans_le (MinorVertex.one_le d.hf)
  unfold chance
  refine mul_nonneg (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)) ?_
  unfold MinorProb.prob
  positivity

variable {d : Data} {t : Point} {e e' : Edge d}

set_option maxHeartbeats 850000 in
theorem same (he : e ∈ links d t) (he' : e' ∈ links d t)
    (hr : record d e = record d e') : e.1.1.1 = e'.1.1.1 := by
  have ha (z) (hz : z ∈ links d t) : TagChoice.product (d.r z.1.1.1) = z.1.1.1 := by
    have hg := (Finset.mem_product.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp (mem.mp hz).1).1).1).1
    exact d.sec _ (Finset.mem_product.mp (Finset.mem_filter.mp hg).1).1
  rw [← ha _ he,← ha _ he']
  exact congrArg TagChoice.product (congrFun (congrArg Prod.snd hr) 0)

set_option maxHeartbeats 850000 in
theorem injective (he : e ∈ links d t) (he' : e' ∈ links d t)
    (h : source d.r e = source d.r e') (hr : record d e = record d e')
    (ht : e.1.2.2 = e'.1.2.2) : e = e' := by
  exact MinorUniqueEdge.unique he he' h (congrArg (fun z : DrawTag d => z.1) hr) (same he he' hr) ht

set_option maxHeartbeats 850000 in
theorem sharp_injective (he : e ∈ links d t) (he' : e' ∈ links d t)
    (h : source d.r e = source d.r e') (hr : record d e = record d e')
    (hz : e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1) (hz' : e'.1.2.2 = (e'.1.1.2:ℤ)-e'.1.1.1) :
    e = e' := by
  have hc := (MinorUniqueEdge.recover he he' h (congrArg (fun z : DrawTag d => z.1) hr)).2
  exact injective he he' h hr (by rw [hz,hz',hc,same he he' hr])

end FiveCycle.MinorPlainInjection
end

/- Upstream section MinorCondition. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorCondition

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorEdgeSplit FiveCycle.MinorProjective FiveCycle.MinorDifference

open FiveCycle.MinorOneCode FiveCycle.MinorPairPrice

variable {d : Data} {t : Point} {e : Edge d}

set_option maxHeartbeats 850000 in
theorem sub_in (he : e ∈ links d t) : incoming d e ⊆ pool d.I d.P := by
  rw [MinorEdgeSplit.diff he]
  exact Finset.Subset.trans Finset.sdiff_subset (slots_sub d _)

set_option maxHeartbeats 850000 in
theorem code_in (he : e ∈ links d t) {w : Choice d} (hw : observed (target d.r e) w)
    (p : ↥(pool d.I d.P)) (hp : p.val ∈ incoming d e) :
    w p = patternAt d (target d.r e) p := by
  rw [MinorEdgeSplit.diff he] at hp
  exact code_on (d:=d) hw p (Finset.mem_sdiff.mp hp).1

set_option maxHeartbeats 850000 in
def activePair (d : Data) (e : Edge d) (w : Choice d) :=
  observed (source d.r e) w ∧ observed (target d.r e) w

set_option maxHeartbeats 850000 in
theorem first (he : e ∈ links d t) (f : Family d) :
    sqNorm (firstPart d f e) ≤ prob (incoming d e)*sqNorm (f (source d.r e)) := by
  have h := MinorGateMean.bound (sub_in he) (patternAt d (target d.r e))
    (f (source d.r e)) (activePair d e) (fun _ => True)
    (fun _ hw => ⟨code_in he hw.2,trivial⟩) (fun _ _ => Iff.rfl)
  simp only [if_true] at h
  have eq : firstPart d f e = fun w => if activePair d e w then
      ave (incoming d e) (f (source d.r e)) w else 0 := by
    funext w
    by_cases ha : observed (source d.r e) w ∧ observed (target d.r e) w <;>
      simp only [firstPart,part,activePair,ha,if_false]
  rw [eq]
  exact h

set_option maxHeartbeats 850000 in
theorem single (he : e ∈ links d t) (i : ↥d.I) (f : Choice d → ℂ) :
    sqNorm (fun w => if activePair d e w then ave (higher d e i) f w else 0) ≤
      prob (higher d e i)*sqNorm (fun w => if showAt d e i w then f w else 0) := by
  have hs := after_sub d e i
  refine MinorGateMean.bound (hs.trans (sub_in he)) (patternAt d (target d.r e))
    f _ _ ?_ (MinorOneCode.stable d e i)
  intro w hw
  refine ⟨fun p hp => code_in he hw.2 p (hs hp),fun p hp => code_in he hw.2 p ?_⟩
  rw [hp]
  exact Finset.mem_image_of_mem (primeAt d e) (Finset.mem_univ i)

set_option maxHeartbeats 850000 in
theorem tail_bound (he : e ∈ links d t) (f : Family d) :
    sqNorm (restPart d f e) ≤ (8000:ℝ)*∑ i : ↥d.I,
      prob (higher d e i)*sqNorm (fun w => if showAt d e i w then
        Q (primeAt d e i) (f (source d.r e)) w else 0) := by
  have h := MinorMarkTelescoping.bound d.I (primeAt d e) (f (source d.r e)) (activePair d e)
  rw [d.hf.card,Nat.cast_ofNat] at h
  have eq : restPart d f e = fun w => if activePair d e w then
      (f (source d.r e) - ave (incoming d e) (f (source d.r e))) w else 0 := by
    funext w
    by_cases ha : observed (source d.r e) w ∧ observed (target d.r e) w <;>
      simp only [restPart,tail,activePair,ha,if_false]
  rw [eq]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Finset.sum_le_sum fun i _ => single he i _

end FiveCycle.MinorCondition
end
