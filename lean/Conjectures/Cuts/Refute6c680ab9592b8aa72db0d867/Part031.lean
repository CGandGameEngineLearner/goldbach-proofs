import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part030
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
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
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

/- Adapted from BPSW.MinorDegree in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorDegree

open scoped ComplexConjugate
open BPSW.MinorOrbit BPSW.MinorSwapMean
variable {P : Finset ℕ}

open BPSW.MinorDifference BPSW.MinorInfluence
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

end BPSW.MinorDegree
end

/- Adapted from BPSW.MinorVectorDegree in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorVectorDegree

open scoped ComplexConjugate
open BPSW.MinorOrbit BPSW.MinorSwapMean
variable {P : Finset ℕ}

open BPSW.MinorDifference BPSW.MinorInfluence BPSW.MinorDegree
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

end BPSW.MinorVectorDegree
end

/- Adapted from BPSW.MinorFreshSlotsCore in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorFreshSlotsCore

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

end BPSW.MinorFreshSlotsCore
end

/- Adapted from BPSW.MinorFreshSlots in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorFreshSlots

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

end BPSW.MinorFreshSlots
end

/- Adapted from BPSW.MinorActualDegree in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorActualDegree

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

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

end BPSW.MinorActualDegree
end

/- Adapted from BPSW.MinorArrowReverse in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical

namespace BPSW.MinorArrowReverse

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

end BPSW.MinorArrowReverse
end

/- Adapted from BPSW.MinorEdgeWeights in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorEdgeWeights

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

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

end BPSW.MinorEdgeWeights
end

/- Adapted from BPSW.MinorUniqueEdgeGeometry in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MinorUniqueEdgeGeometry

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

end BPSW.MinorUniqueEdgeGeometry
end

/- Adapted from BPSW.MinorUniqueEdge in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical

namespace BPSW.MinorUniqueEdge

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

private theorem short {x : Site d} (hx : x ∈ space d θ) :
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

end BPSW.MinorUniqueEdge
end

/- Adapted from BPSW.MinorPairPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorPairPrice

open scoped ComplexConjugate
open BPSW.MinorOrbit BPSW.MinorSwapMean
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

end BPSW.MinorPairPrice
end

/- Adapted from BPSW.MinorSix in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorSix

open scoped ComplexConjugate
open BPSW.MinorOrbit BPSW.MinorSwapMean
variable {P : Finset ℕ}

open BPSW.MinorPairPrice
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

end BPSW.MinorSix
end

/- Adapted from BPSW.MinorGated in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorGated

open scoped ComplexConjugate
open BPSW.MinorOrbit BPSW.MinorSwapMean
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

end BPSW.MinorGated
end

/- Adapted from BPSW.MinorEdgeSplit in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorEdgeSplit

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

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

end BPSW.MinorEdgeSplit
end

/- Adapted from BPSW.MinorMarkTelescoping in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorMarkTelescoping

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

end BPSW.MinorMarkTelescoping
end

/- Adapted from BPSW.MinorOwnMean in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.MinorOwnMean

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

end BPSW.MinorOwnMean
end

/- Adapted from BPSW.MinorGateMean in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorGateMean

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

end BPSW.MinorGateMean
end

/- Adapted from BPSW.MinorOneCode in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorOneCode

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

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

end BPSW.MinorOneCode
end

/- Adapted from BPSW.MinorPlainInjection in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorPlainInjection

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorArray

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

end BPSW.MinorPlainInjection
end

/- Adapted from BPSW.MinorCondition in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorCondition

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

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

end BPSW.MinorCondition
end

/- Adapted from BPSW.MinorFibers in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorFibers

variable {α β Ω : Type} [Fintype Ω] {A : Finset α} {X : Finset β}
    {p : α → β} {c : α → ℝ} {C : ℝ}
open BPSW.MinorOrbit

set_option maxHeartbeats 850000 in
theorem weighted (hp : ∀ a ∈ A, p a ∈ X)
    (hc : ∀ x ∈ X, (∑ a ∈ A.filter (fun a => p a = x), c a) ≤ C)
    (g : β → ℝ) (hg : ∀ x ∈ X, 0 ≤ g x) :
    (∑ a ∈ A, c a*g (p a)) ≤ C*∑ x ∈ X, g x := by
  rw [← Finset.sum_fiberwise_of_maps_to hp, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hc x hx) (hg x hx))
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]

set_option maxHeartbeats 850000 in
theorem gated (hp : ∀ a ∈ A, p a ∈ X)
    (H : α → Ω → Prop)
    (hc : ∀ x ∈ X, ∀ w, (∑ a ∈ A.filter (fun a => p a = x),
      if H a w then c a else 0) ≤ C)
    (g : β → Ω → ℂ) :
    (∑ a ∈ A, c a * sqNorm (fun w => if H a w then g (p a) w else 0)) ≤
      C*∑ x ∈ X, sqNorm (g x) := by
  simp only [sqNorm,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s:=X)]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.mul_sum _ _ C]
  refine le_trans (le_of_eq ?_) (weighted hp (fun x hx => hc x hx w)
    (fun x => ‖g x w‖^2) (fun _ _ => sq_nonneg _))
  exact Finset.sum_congr rfl fun a _ => by by_cases h : H a w <;> simp [h]

end BPSW.MinorFibers
end

/- Adapted from BPSW.MinorPositive in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorPositive

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

variable {d : Data} {t : Point} {k : Edge d → ℝ} {C R : ℝ}

set_option maxHeartbeats 850000 in
def Plain (d : Data) (t : Point) (k : Edge d → ℝ) (C : ℝ) :=
  ∀ x ∈ space d t, (∑ e ∈ (links d t).filter (fun e => source d.r e = x),
    k e * prob (incoming d e)) ≤ C

set_option maxHeartbeats 850000 in
abbrev Key (d : Data) := Site d × ℕ
set_option maxHeartbeats 850000 in
abbrev Mark (d : Data) := Edge d × ↥d.I

set_option maxHeartbeats 850000 in
noncomputable def keys (d : Data) (t : Point) : Finset (Key d) :=
  (space d t ×ˢ pool d.I d.P).filter fun z => z.2 ∈ rest d z.1
set_option maxHeartbeats 850000 in
noncomputable def marks (d : Data) (t : Point) : Finset (Mark d) :=
  links d t ×ˢ Finset.univ
set_option maxHeartbeats 850000 in
def key (d : Data) (z : Mark d) : Key d := (source d.r z.1, primeAt d z.1 z.2)
set_option maxHeartbeats 850000 in
noncomputable def feeAt (d : Data) (k : Edge d → ℝ) (z : Mark d) :=
  k z.1 * prob (higher d z.1 z.2)
set_option maxHeartbeats 850000 in
def Marked (d : Data) (t : Point) (k : Edge d → ℝ) (R : ℝ) :=
  ∀ y ∈ keys d t, ∀ w : Choice d, (∑ z ∈ (marks d t).filter (fun z => key d z = y),
    if showAt d z.1 z.2 w then feeAt d k z else 0) ≤ R

set_option maxHeartbeats 850000 in
theorem key_mem (z : Mark d) (hz : z ∈ marks d t) : key d z ∈ keys d t := by
  have he := (Finset.mem_product.mp hz).1
  have hp := in_rest he z.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(mem.mp he).2.1,
    (Finset.mem_sdiff.mp hp).1⟩,hp⟩

set_option maxHeartbeats 850000 in
theorem first_weight (hk : ∀ e ∈ links d t, 0 ≤ k e) (hc : Plain d t k C) (f : Family d) :
    weight (links d t) k (firstPart d f) ≤ C * MinorOrbit.size (graph d t) f := by
  have h := MinorFibers.weighted (p:=source d.r) (A:=links d t) (X:=space d t)
    (c:=fun e => k e * prob (incoming d e)) (fun _ he => (mem.mp he).2.1)
    (C:=C) (fun x hx => by
      refine le_trans (le_of_eq ?_) (hc x hx)
      exact Finset.sum_congr (by ext a; simp only [Finset.mem_filter]) fun _ _ => rfl)
    (fun x => sqNorm (f x)) (fun _ _ => squared _)
  refine le_trans (Finset.sum_le_sum fun e he => ?_) h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (MinorCondition.first he f) (hk e he)

set_option maxHeartbeats 850000 in
private theorem sum_keys (d : Data) (t : Point) (f : Family d) :
    (∑ y ∈ keys d t, sqNorm (Q y.2 (f y.1))) =
      ∑ x ∈ space d t, MinorInfluence.cost (rest d x) (f x) := by
  rw [keys,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : (pool d.I d.P).filter (fun p => p ∈ rest d x) = rest d x := by
    ext p
    simp only [rest,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [← Finset.sum_filter,hs]
  rfl

set_option maxHeartbeats 850000 in
theorem tail_weight (hk : ∀ e ∈ links d t, 0 ≤ k e) (hr : Marked d t k R)
    (hR : 0 ≤ R) {f : Family d} (hf : Good d t f) :
    weight (links d t) k (restPart d f) ≤ 8000*R*((8000*(d.b:ℝ))*MinorOrbit.size (graph d t) f) := by
  have h := MinorFibers.gated (p:=key d) (A:=marks d t) (X:=keys d t)
    (c:=feeAt d k) key_mem (fun z w => showAt d z.1 z.2 w) (C:=R) (fun x hx w => by
      refine le_trans (le_of_eq ?_) (hr x hx w)
      exact Finset.sum_congr (by ext a; simp only [Finset.mem_filter]) fun _ _ => rfl)
    (fun y => Q y.2 (f y.1))
  rw [sum_keys,marks,Finset.sum_product] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 8000 by positivity)).trans ?_)
  · rw [MinorPairPrice.weight,Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    refine (mul_le_mul_of_nonneg_left (MinorCondition.tail_bound he f) (hk e he)).trans_eq ?_
    rw [mul_left_comm,Finset.mul_sum _ _ (k e)]
    simp only [key,feeAt,mul_assoc]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hf.2 (by positivity)

end BPSW.MinorPositive
end

/- Adapted from BPSW.MinorTwoForms in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorTwoForms

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorSix BPSW.MinorPairPrice BPSW.MinorEdgeSplit

variable {d : Data} {t : Point} {k : Edge d → ℝ} {u v F : ℝ} {a b : Edge d → Choice d → ℂ}

set_option maxHeartbeats 850000 in
theorem reverse_weight (hk : ∀ e, k (rev e) = k e) :
    weight (links d t) k (a ∘ rev) = weight (links d t) k a := by
  refine Finset.sum_bij' (fun e _ => rev e) (fun e _ => rev e)
    (fun _ h => reverse.mpr h) (fun _ h => reverse.mpr h)
    (fun _ _ => rev_rev _) (fun _ _ => rev_rev _) ?_
  intro e _
  simp only [Function.comp_apply,hk]

set_option maxHeartbeats 850000 in
theorem reverse_limits (hk : ∀ e, k (rev e) = k e)
    (h : Limits (links d t) k u v F a b) :
    Limits (links d t) k u v F (a ∘ rev) (b ∘ rev) := by
  rw [Limits,reverse_weight hk,reverse_weight hk]
  exact h

set_option maxHeartbeats 850000 in
def OneSide (d : Data) (t : Point) (f : Family d) :=
  Limits (links d t) (sharp d) ((d.b:ℝ)^62) 1
    (MinorOrbit.size (graph d t) f) (firstPart d f) (restPart d f) ∧
  Limits (links d t) (rough d) ((d.b:ℝ)^62) ((d.b:ℝ)^193)
    (MinorOrbit.size (graph d t) f) (firstPart d f) (restPart d f)

set_option maxHeartbeats 850000 in
def Gram (d : Data) :=
  ∀ t ∈ grid (res d), ∀ f g, Good d t f → Good d t g →
    ‖clean d t f g‖^2 * (d.b:ℝ)^56 ≤
      MinorOrbit.size (graph d t) f * MinorOrbit.size (graph d t) g

set_option maxHeartbeats 850000 in
def Rows (d : Data) :=
  ∀ t ∈ grid (res d), ∀ f, Good d t f → OneSide d t f

set_option maxHeartbeats 850000 in
theorem residual {f g : Family d} (hf : OneSide d t f) (hg : OneSide d t g) :
    ‖marked d t f g‖^2*(d.b:ℝ)^56 ≤
      MinorOrbit.size (graph d t) f * MinorOrbit.size (graph d t) g := by
  have hb : 2 ≤ d.b := le_trans (by decide) d.hb
  exact MinorSix.bound (by exact_mod_cast hb : (2:ℝ) ≤ d.b)
    (fun e _ => (MinorEdgeWeights.nonneg d e).1)
    (fun e _ => (MinorEdgeWeights.nonneg d e).2)
    (fun _ he => MinorEdgeWeights.major he)
    hf.1 (reverse_limits (exact_rev d) hg.1) hf.2 (reverse_limits (rough_rev d) hg.2)

set_option maxHeartbeats 850000 in
theorem step (hr : Rows d) (hg : Gram d) : Step d := by
  intro t ht j hj
  have h1 := good d t (show j+1 ≤ l d+1 from hj)
  have h2 := good d t (show j ≤ l d+1 by omega)
  exact ⟨_,_,MinorEdgeSplit.identity h1 h2,hg t ht _ _ h1 h2,
    residual (hr t ht _ h1) (hr t ht _ h2)⟩

set_option maxHeartbeats 850000 in
theorem not_correct_ss (hr : ∀ d, Rows d) (hg : ∀ d, Gram d) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  MinorNetwork.not_correct_ss fun d => step (hr d) (hg d)

end BPSW.MinorTwoForms
end

/- Adapted from BPSW.MinorResidualPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MinorResidualPrice

set_option maxRecDepth 8192 in
theorem low {b M : ℕ} (hb : 2^28 ≤ b) (hm : b < M^100)
    {A B F : ℝ} (hF : 0 ≤ F) (hA : A ≤ 1*F)
    (hB : B ≤ 8000*(2/(M:ℝ)^8000)*((8000*(b:ℝ))*F)) :
    A ≤ F*1 ∧ B*((b:ℝ)^62*1) ≤ F := by
  have hb' : (2:ℝ)^28 ≤ b := by exact_mod_cast hb
  have hb₁ : (1:ℝ) ≤ b := (by norm_num : (1:ℝ) ≤ (2:ℝ)^28).trans hb'
  have hconst : (128000000:ℝ) ≤ b := (by norm_num : (128000000:ℝ) ≤ (2:ℝ)^28).trans hb'
  have hM : 0 < M := Nat.pos_of_ne_zero (fun h => by subst M; simp at hm)
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hpow : (b:ℝ)^80 ≤ (M:ℝ)^8000 := calc
    _ ≤ ((M:ℝ)^100)^80 := pow_le_pow_left₀ (Nat.cast_nonneg b) (by exact_mod_cast hm.le) _
    _ = _ := (pow_mul (M:ℝ) 100 80).symm
  have hnum : 128000000*(b:ℝ)^63 ≤ (M:ℝ)^8000 := calc
    _ ≤ (b:ℝ)*(b:ℝ)^63 := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (b:ℝ)^64 := (pow_succ' (b:ℝ) 63).symm
    _ ≤ (b:ℝ)^80 := pow_le_pow_right₀ hb₁ (by decide)
    _ ≤ _ := hpow
  have hratio : 128000000*(b:ℝ)^63/(M:ℝ)^8000 ≤ 1 :=
    (div_le_iff₀ (pow_pos hM' _)).mpr (by simpa only [one_mul] using hnum)
  refine ⟨by simpa only [one_mul, mul_one] using hA, ?_⟩
  calc
    _ ≤ (8000*(2/(M:ℝ)^8000)*((8000*(b:ℝ))*F))*((b:ℝ)^62*1) :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    _ = (128000000*(b:ℝ)^63/(M:ℝ)^8000)*F := by
      rw [pow_succ' (b:ℝ) 62]
      ring
    _ ≤ 1*F := mul_le_mul_of_nonneg_right hratio hF
    _ = _ := one_mul F

set_option maxRecDepth 8192 in
theorem high {b : ℕ} (hb : 2^28 ≤ b)
    {A B F : ℝ} (hF : 0 ≤ F) (hA : A ≤ (15*(b:ℝ)^192)*F)
    (hB : B ≤ 8000*(210/(b:ℝ)^258)*((8000*(b:ℝ))*F)) :
    A ≤ F*(b:ℝ)^193 ∧ B*((b:ℝ)^62*(b:ℝ)^193) ≤ F := by
  have hb' : (2:ℝ)^28 ≤ b := by exact_mod_cast hb
  have hb₀ : (0:ℝ) < b := (by positivity : (0:ℝ) < (2:ℝ)^28).trans_le hb'
  have hb₁₅ : (15:ℝ) ≤ b := (by norm_num : (15:ℝ) ≤ (2:ℝ)^28).trans hb'
  have hconst : (13440000000:ℝ) ≤ (b:ℝ)^2 := calc
    _ ≤ ((2:ℝ)^28)^2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hb' _
  have hnum : 13440000000*(b:ℝ)^256 ≤ (b:ℝ)^258 := calc
    _ ≤ (b:ℝ)^2*(b:ℝ)^256 := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = _ := (pow_add (b:ℝ) 2 256).symm
  have hratio : 13440000000*(b:ℝ)^256/(b:ℝ)^258 ≤ 1 :=
    (div_le_iff₀ (pow_pos hb₀ _)).mpr (by simpa only [one_mul] using hnum)
  constructor
  · calc
      _ ≤ (15*(b:ℝ)^192)*F := hA
      _ ≤ ((b:ℝ)*(b:ℝ)^192)*F := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb₁₅ (by positivity)) hF
      _ = _ := by rw [← pow_succ', mul_comm]
  · calc
      _ ≤ (8000*(210/(b:ℝ)^258)*((8000*(b:ℝ))*F))*((b:ℝ)^62*(b:ℝ)^193) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
      _ = (13440000000*(b:ℝ)^256/(b:ℝ)^258)*F := by
        rw [← pow_add (b:ℝ) 62 193, pow_succ' (b:ℝ) 255]
        ring
      _ ≤ 1*F := mul_le_mul_of_nonneg_right hratio hF
      _ = _ := one_mul F

end BPSW.MinorResidualPrice
end

/- Adapted from BPSW.MinorPositiveClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorPositiveClosure

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPositive BPSW.MinorTwoForms

set_option maxHeartbeats 850000 in
structure Counts (d : Data) (t : Point) : Prop where
  base0 : Plain d t (sharp d) 1
  base1 : Plain d t (rough d) (15*(d.b:ℝ)^192)
  mark0 : Marked d t (sharp d) (2/(↑(width d.b+1:ℕ):ℝ)^8000)
  mark1 : Marked d t (rough d) (210/(d.b:ℝ)^258)

set_option maxHeartbeats 850000 in
theorem rows {d : Data} (h : ∀ t ∈ grid (res d), Counts d t) : Rows d := by
  intro t ht f hf
  have hk (e) (_ : e ∈ links d t) := (MinorEdgeWeights.nonneg d e).1
  have hl (e) (_ : e ∈ links d t) := (MinorEdgeWeights.nonneg d e).2
  have hm : d.b < (width d.b+1)^100 := by
    rw [MinorCase.size]
    exact (MinorPower.sizes (le_trans (by decide) d.hb : 2^14 ≤ d.b)).2.2.1
  have hs := MinorDecay.nonneg (graph d t) f
  have hc := h t ht
  exact ⟨MinorResidualPrice.low d.hb hm hs (first_weight hk hc.base0 f)
    (tail_weight hk hc.mark0 (div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) hf),
    MinorResidualPrice.high d.hb hs (first_weight hl hc.base1 f)
    (tail_weight hl hc.mark1 (div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) hf)⟩

set_option maxHeartbeats 850000 in
theorem not_correct_ss (hr : ∀ d t, t ∈ grid (res d) → Counts d t)
    (hg : ∀ d, Gram d) : ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  MinorTwoForms.not_correct_ss (fun d => rows (hr d)) hg

end BPSW.MinorPositiveClosure
end

/- Adapted from BPSW.MinorIncomingWeight in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorIncomingWeight

open MinorCase (Data)
open MinorMidpoint (Point)
open MinorNetwork (Edge)
open MinorEdgeWeights (links)
open MinorTarget (width)
open MinorArray (total)
open TagChoice (Tags product)

theorem prob_one {I : Finset ℕ} {P : ℕ → Finset ℕ} (f : Tags I P) :
    MinorProb.prob (m:=1) (fun _ => f) = 1/(MinorProb.V I P*(product f:ℝ)) := by
  simp only [MinorProb.prob, pow_one, total, Fin.prod_univ_one]

theorem prob_one_product {I : Finset ℕ} {P : ℕ → Finset ℕ} (f : Tags I P) :
    (∏ j : ↥I, (1/((f j).val:ℝ))/MarkHarmonic.mass (P j.val)) =
      MinorProb.prob (m:=1) (fun _ => f) := by
  rw [prob_one, Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one,
    ← Nat.cast_prod, Finset.prod_coe_sort I (fun j : ℕ => MarkHarmonic.mass (P j))]
  change (1/(product f:ℝ))/MinorProb.V I P = _
  rw [div_div, mul_comm (product f:ℝ)]

theorem rate_bound {d : Data} {t : Point} {e : Edge d} (he : e ∈ links d t) :
    MinorGraph.rate d.i e.1.2.1 ≤
      (1/(↑(width d.b+1:ℕ):ℝ)^8000)/MinorProb.V d.I d.P := by
  have hlog : Nat.log 2 (total e.1.2.1.2) = d.i :=
    (Finset.mem_filter.mp (MinorEdgeWeights.mem.mp he).1).2.1
  have hΔ := (MinorPieces.size d.hf e.1.2.1.2).1
  have hnat : 2^d.i ≤ total e.1.2.1.2 := by
    rw [← hlog]
    exact Nat.pow_log_le_self _ hΔ.ne'
  have hreal : (↑(2^d.i:ℕ):ℝ)/(total e.1.2.1.2:ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast hΔ)).mpr
    simpa only [one_mul] using (show (↑(2^d.i:ℕ):ℝ) ≤ total e.1.2.1.2 by exact_mod_cast hnat)
  have hV : 0 ≤ MinorProb.V d.I d.P := zero_le_one.trans (MinorVertex.one_le d.hf)
  calc
    _ = (↑(2^d.i:ℕ):ℝ)/(total e.1.2.1.2:ℝ) *
        ((1/(↑(width d.b+1:ℕ):ℝ)^8000)/MinorProb.V d.I d.P) := by
      rw [MinorGraph.rate, d.hf.card, div_div, div_mul_div_comm, mul_one, mul_assoc]
    _ ≤ 1*((1/(↑(width d.b+1:ℕ):ℝ)^8000)/MinorProb.V d.I d.P) :=
      mul_le_mul_of_nonneg_right hreal (div_nonneg (by positivity) hV)
    _ = _ := one_mul _

theorem bound {d : Data} {t : Point} {e : Edge d} (he : e ∈ links d t) :
    MinorGraph.rate d.i e.1.2.1 * MinorOneCode.prob (MinorEdgeSplit.incoming d e) ≤
      (1/(↑(width d.b+1:ℕ):ℝ)^8000)*MinorProb.prob (m:=1) (fun _ => d.r e.1.1.1) := by
  let f := d.r e.1.1.1
  let R : ℝ := 1/(↑(width d.b+1:ℕ):ℝ)^8000
  let V := MinorProb.V d.I d.P
  let p := MinorOneCode.prob (MinorEdgeSplit.incoming d e)
  have hp : 0 ≤ p := Finset.prod_nonneg fun _ _ => by positivity
  have hv : 0 ≤ V := zero_le_one.trans (MinorVertex.one_le d.hf)
  have hg : 1 ≤ BandGrid.g 8000 d.b := (by decide : 1 ≤ 244).trans d.hg
  have hprob : p ≤ 1/(product f:ℝ) := MinorFreshSlotsCore.weight d.hf hg f
  change MinorGraph.rate d.i e.1.2.1 * p ≤ R*MinorProb.prob (m:=1) (fun _ => f)
  calc
    _ ≤ (R/V)*p := mul_le_mul_of_nonneg_right (rate_bound he) hp
    _ ≤ (R/V)*(1/(product f:ℝ)) := mul_le_mul_of_nonneg_left hprob
      (div_nonneg (by unfold R; positivity) hv)
    _ = _ := by
      rw [prob_one, div_mul_div_comm R V 1 (product f:ℝ),
        ← mul_div_assoc R 1 (V*(product f:ℝ))]

end BPSW.MinorIncomingWeight
end

/- Adapted from BPSW.MinorPlain in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorPlain

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPlainInjection BPSW.MinorPositive
variable {d : Data} {t : Point}

set_option maxHeartbeats 850000 in
private theorem inject {α β : Type} (A : Finset α) (B : Finset β)
    (j : α → β) (f : α → ℝ) (g : β → ℝ) (hn : ∀ b ∈ B, 0 ≤ g b)
    (hj : ∀ a ∈ A, j a ∈ B) (hi : Set.InjOn j A) (h : ∀ a ∈ A, f a ≤ g (j a)) :
    ∑ a ∈ A, f a ≤ ∑ b ∈ B, g b := by
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_image hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.mpr hj) (fun a ha _ => hn a ha)

set_option maxHeartbeats 850000 in
theorem sharp_bound (d : Data) (t : Point) : Plain d t (sharp d) 1 := by
  intro x _
  let A := (links d t).filter (fun e => source d.r e = x)
  let B := A.filter (fun e => e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1)
  have heq : (∑ e ∈ A, sharp d e * prob (incoming d e)) =
      ∑ e ∈ B, MinorGraph.rate d.i e.1.2.1 * prob (incoming d e) := by
    unfold B
    conv_rhs => rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by
      unfold sharp
      by_cases h : e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1 <;> simp [h]
  rw [heq,← MinorPlainInjection.total d]
  refine inject _ _ (record d) _ _ (fun y _ => MinorPlainInjection.nonneg d y)
    (fun _ _ => Finset.mem_univ _) ?_ (fun _ he =>
      MinorIncomingWeight.bound (t:=t) (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
  intro a ha b hb hab
  obtain ⟨ha,hza⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hzb⟩ := Finset.mem_filter.mp hb
  obtain ⟨ha,hsa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hsb⟩ := Finset.mem_filter.mp hb
  exact sharp_injective ha hb (hsa.trans hsb.symm) hab hza hzb

set_option maxHeartbeats 850000 in
theorem rough_bound (d : Data) (t : Point) :
    Plain d t (rough d) (15*(d.b:ℝ)^192) := by
  intro x _
  let Y := 2^d.y
  have hy : 0 < Y := by unfold Y; positivity
  let r : ℝ := 5*(d.b:ℝ)^192/(Y:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  let A := (links d t).filter (fun e => source d.r e = x)
  let B : Finset (DrawTag d × ℤ) := Finset.univ ×ˢ MinorKernel.window Y
  let J (e : Edge d) := (record d e,e.1.2.2)
  let g (z : DrawTag d × ℤ) := chance d z.1 * r
  have sub (e) (he : e ∈ A) : J e ∈ B := by
    have h := (mem.mp (Finset.mem_filter.mp he).1).1
    have ht := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2⟩
  have hi : Set.InjOn J A := by
    intro a ha b hb hab
    obtain ⟨ha,hs⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hs'⟩ := Finset.mem_filter.mp hb
    exact MinorPlainInjection.injective ha hb (hs.trans hs'.symm)
      (congrArg Prod.fst hab) (congrArg (fun z : DrawTag d × ℤ => z.2) hab)
  refine le_trans (inject A B J _ g (fun _ _ =>
    mul_nonneg (MinorPlainInjection.nonneg _ _) hr) sub hi ?_) ?_
  · intro e he
    rw [rough,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (MinorIncomingWeight.bound (d:=d) (t:=t) (e:=e)
      (Finset.mem_filter.mp he).1) hr
  · have hcard : (MinorKernel.window Y).card ≤ 3*Y := by
      rw [MinorKernel.window,Int.card_Icc]
      omega
    unfold B g
    rw [Finset.sum_product,Finset.sum_comm]
    simp only [← Finset.sum_mul,MinorPlainInjection.total,one_mul,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard :
      ((MinorKernel.window Y).card:ℝ) ≤ 3*Y) hr).trans_eq ?_
    unfold r
    field_simp
    ring

end BPSW.MinorPlain
end

/- Adapted from BPSW.MinorDirection in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorDirection

open BPSW.MinorLine BPSW.MinorFrame BPSW.MinorCompanion

variable {z v w : Vec} {D p : ℕ} {t u : ℤ}

set_option maxHeartbeats 850000 in
theorem multiple (hz : primitive z) (hv : det z v = (D:ℤ)*t) (hw : det z w = (D:ℤ)*u) :
    ∃ m : ℤ, det v w = (D:ℤ)*m := by
  obtain ⟨a,ha,_⟩ := exists_companion z hz
  refine ⟨det v a*u-det w a*t,?_⟩
  unfold det at *
  linear_combination (v.1*a.2-v.2*a.1)*hw - (w.1*a.2-w.2*a.1)*hv - (v.1*w.2-v.2*w.1)*ha

set_option maxHeartbeats 850000 in
noncomputable def L (s r : ℝ) (x : Vec) := s*tau x r
variable {s r : ℝ}

set_option maxHeartbeats 850000 in
theorem cross (hD : 0 < D) (hv : det z v = (D:ℤ)*t) (hw : det z w = (D:ℤ)*u)
    {m : ℤ} (hm : det v w = (D:ℤ)*m) (s r : ℝ) :
    L s r z*m = L s r v*u-L s r w*t := by
  have he (i : Vec → ℤ) (h : i z*det v w = i v*det z w-i w*det z v) :
      (i z:ℝ)*m = (i v:ℝ)*u-(i w:ℝ)*t := by
    have h' : i z*m = i v*u-i w*t := by
      apply mul_left_cancel₀ (by positivity : (D:ℤ) ≠ 0)
      rw [hm,hv,hw] at h
      linear_combination h
    exact_mod_cast h'
  have h1 := he Prod.fst (by simp only [det]; ring)
  have h2 := he Prod.snd (by simp only [det]; ring)
  simp only [L,tau]
  linear_combination s*h1+s*r*h2

set_option maxHeartbeats 850000 in
theorem separation (hz : primitive z) (hv : det z v = (D:ℤ)*t) (hw : det z w = (D:ℤ)*u)
    (hp : p.Prime) (hn : ¬p ∣ D) (hd : (p:ℤ) ∣ det v w) (hne : det v w ≠ 0)
    (h1 : 1 < L s r z) (h2 : 1 < L s r v) (h3 : 1 < L s r w)
    (h4 : L s r v ≤ 2) (h5 : L s r w ≤ 2) :
    (p:ℝ) ≤ 4*|(t:ℝ)/L s r v-(u:ℝ)/L s r w| := by
  have hD : 0 < D := Nat.pos_of_ne_zero (fun hh => hn (hh.symm ▸ dvd_zero p))
  obtain ⟨m,hm⟩ := multiple hz hv hw
  have hmp : p ∣ m.natAbs := by
    rw [hm,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hd
    exact (hp.dvd_mul.mp hd).resolve_left hn
  have hm0 : m ≠ 0 := fun he => hne (by rw [hm,he,mul_zero])
  have hp' : (p:ℝ) ≤ |(m:ℝ)| := by
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) hmp
    have hh : (p:ℤ) ≤ |m| := by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr h)
    exact_mod_cast hh
  have h0 := zero_lt_one.trans h1
  have hv' := zero_lt_one.trans h2
  have hw' := zero_lt_one.trans h3
  have hh : L s r v * L s r w * ((t:ℝ)/L s r v-(u:ℝ)/L s r w) = -(L s r z*m) := by
    rw [cross hD hv hw hm]
    field_simp
    ring
  have he := congrArg abs hh
  rw [abs_mul,abs_of_pos (mul_pos hv' hw'),abs_neg,abs_mul,abs_of_pos h0] at he
  refine hp'.trans ((le_mul_of_one_le_left (abs_nonneg _) h1.le).trans ?_)
  rw [← he]
  have h4' : L s r v * L s r w ≤ 4 :=
    (mul_le_mul h4 h5 hw'.le (by norm_num)).trans_eq (by norm_num)
  exact mul_le_mul_of_nonneg_right h4' (abs_nonneg _)

end BPSW.MinorDirection
end

/- Adapted from BPSW.MinorSeparated in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical

namespace BPSW.MinorSeparated

private theorem interval_count (T : Finset ℝ) (p B : ℝ) (hp : 0 < p) :
    ∀ A : ℝ, A ≤ B →
      (∀ x ∈ T, A ≤ x ∧ x ≤ B) →
      (∀ x ∈ T, ∀ y ∈ T, x < y → p ≤ 4*(y-x)) →
      (T.card:ℝ)*p ≤ 4*(B-A)+p := by
  induction T using Finset.induction_on_min with
  | empty =>
    intro A hAB _ _
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    linarith only [hAB, hp]
  | insert i T hmin ih =>
    intro A hAB hbox hsep
    have hi : i ∈ insert i T := Finset.mem_insert_self _ _
    have hni : i ∉ T := fun h => (lt_irrefl i) (hmin i h)
    rw [Finset.card_insert_of_notMem hni, Nat.cast_add, Nat.cast_one]
    by_cases hT : T.Nonempty
    · have hnext (x : ℝ) (hx : x ∈ T) : i+p/4 ≤ x ∧ x ≤ B := by
        have hx' : x ∈ insert i T := Finset.mem_insert.mpr (Or.inr hx)
        have hgap := hsep i hi x hx' (hmin x hx)
        exact ⟨by linarith only [hgap], (hbox x hx').2⟩
      obtain ⟨x, hx⟩ := hT
      have hiB : i+p/4 ≤ B := (hnext x hx).1.trans (hnext x hx).2
      have htail := ih (i+p/4) hiB hnext
        (fun x hx y hy hxy => hsep x (Finset.mem_insert.mpr (Or.inr hx))
          y (Finset.mem_insert.mpr (Or.inr hy)) hxy)
      linarith only [htail, (hbox i hi).1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty, Nat.cast_zero, zero_add, one_mul]
      linarith only [hAB]

theorem bound {α : Type*} (S : Finset α) (f : α → ℝ) (Y p : ℝ)
    (hY : 0 ≤ Y) (hp : 0 < p) (hbox : ∀ x ∈ S, |f x| ≤ Y)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → p ≤ 4*|f x-f y|) :
    (S.card:ℝ) ≤ 8*Y/p+1 := by
  have hinj : Set.InjOn f (S : Set α) := by
    intro x hx y hy hxy
    by_contra hn
    have hh := hsep x hx y hy hn
    rw [hxy, sub_self, abs_zero, mul_zero] at hh
    exact hp.not_ge hh
  have hbox' (x : ℝ) (hx : x ∈ S.image f) : -Y ≤ x ∧ x ≤ Y := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact abs_le.mp (hbox u hu)
  have hsep' (x : ℝ) (hx : x ∈ S.image f) (y : ℝ) (hy : y ∈ S.image f) (hxy : x < y) :
      p ≤ 4*(y-x) := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have hh := hsep u hu v hv (fun hn => hxy.ne (congrArg f hn))
    rw [abs_of_nonpos (sub_nonpos.mpr hxy.le), neg_sub] at hh
    exact hh
  have hc := interval_count (S.image f) p Y hp (-Y) (by linarith only [hY]) hbox' hsep'
  rw [Finset.card_image_of_injOn hinj] at hc
  rw [show 8*Y/p+1 = (8*Y+p)/p by rw [add_div, div_self hp.ne']]
  exact (le_div_iff₀ hp).mpr (by linarith only [hc])

end BPSW.MinorSeparated
end

/- Adapted from BPSW.MinorEdgeSpacing in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorEdgeSpacing

open BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPositive BPSW.MinorLine BPSW.MinorFrame
open BPSW.MinorDirection BPSW.MinorUniqueEdge

set_option maxHeartbeats 850000 in
noncomputable def scaleY (d : Data) (t : Point) := center (res d) t.2.1
set_option maxHeartbeats 850000 in
noncomputable def angle (d : Data) (t : Point) := center (res d) t.2.2
set_option maxHeartbeats 850000 in
noncomputable def height (d : Data) (t : Point) := L (scaleY d t) (angle d t)
set_option maxHeartbeats 850000 in
noncomputable def dir (d : Data) (t : Point) (e : Edge d) :=
  (e.1.2.2:ℝ)/height d t e.2.2

variable {d : Data} {t : Point} {e e' : Edge d} {x : Site d} {i : ↥d.I}
    {p : ℕ} {w : Choice d}

set_option maxHeartbeats 850000 in
theorem short (hx : x ∈ space d t) : 1 < height d t x.2 ∧ height d t x.2 ≤ 2 := by
  have h : pass d t x := (Finset.mem_filter.mp hx).2
  exact ⟨h.1.2.2.1,h.1.2.2.2.1⟩

set_option maxHeartbeats 850000 in
theorem prim (hx : x ∈ space d t) : primitive x.2 := by
  have h : x ∈ MinorTemplate.base d.I d.P (width d.b+1) (Z d) := (Finset.mem_filter.mp hx).1
  exact (Finset.mem_filter.mp h).2.2

set_option maxHeartbeats 850000 in
theorem new_prime (he : e ∈ links d t) (hp : primeAt d e i = p) :
    p.Prime ∧ d.b^900 < p ∧ p < 2*2^d.y := by
  subst p
  have h := (mem.mp he).1
  have hg := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1).1
  have ha := (Finset.mem_product.mp (Finset.mem_filter.mp hg).1).1
  have hl := PairTags.bounds d.hf d.hg _ _ ha
  have hdiv : primeAt d e i ∣ e.1.1.1 :=
    by
      rw [← d.sec _ ha]
      exact Finset.dvd_prod_of_mem (fun j : ↥d.I => (d.r e.1.1.1 j).val) (Finset.mem_univ i)
  have hh := d.prime _ i.property _ (d.r e.1.1.1 i).property
  exact ⟨hh.1,hh.2,(Nat.le_of_dvd hl.1 hdiv).trans_lt hl.2.2.1⟩

set_option maxHeartbeats 850000 in
theorem no_dvd (he : e ∈ links d t) (hp : primeAt d e i = p) :
    ¬p ∣ MinorArray.total (source d.r e).1 := by
  have hn := (Finset.mem_sdiff.mp (in_rest he i)).2
  rw [hp] at hn
  have h := (mem.mp he).2.1
  have hx : source d.r e ∈ MinorTemplate.base d.I d.P (width d.b+1) (Z d) :=
    (Finset.mem_filter.mp h).1
  have hu := (Finset.mem_filter.mp hx).2.1
  rw [← MinorInitialSupport.prod d.hf (le_trans (by decide) d.hg) _ hu]
  intro hd
  obtain ⟨q,hq,hpq⟩ := ((new_prime he hp).1.prime.dvd_finsetProd_iff (fun q => q)).mp hd
  have hq' : q.Prime := by
    obtain ⟨⟨j,k⟩,_,rfl⟩ := Finset.mem_image.mp hq
    exact MinorTag.is_prime d.hf _ k
  exact hn (((Nat.dvd_prime hq').mp hpq).resolve_left (new_prime he hp).1.ne_one ▸ hq)

set_option maxHeartbeats 850000 in
theorem code_eq (he : e ∈ links d t) (hp : primeAt d e i = p) (hs : showAt d e i w)
    {j : ↥d.I} (hp' : primeAt d e' j = p) (hs' : showAt d e' j w) :
    code p e.2.2 = code p e'.2.2 := by
  have hh := (Finset.mem_sdiff.mp (in_rest he i)).1
  rw [hp] at hh
  exact (hs ⟨p,hh⟩ hp.symm).symm.trans (hs' ⟨p,hh⟩ hp'.symm)

set_option maxHeartbeats 850000 in
theorem label (he : e ∈ links d t) :
    det e.2.1 e.2.2 = (MinorArray.total e.1.2.1.2:ℤ)*e.1.2.2 :=
  (Finset.mem_filter.mp (mem.mp he).1).2.2.2

set_option maxHeartbeats 850000 in
theorem space_bound (he : e ∈ links d t) (he' : e' ∈ links d t)
    (hp : primeAt d e i = p) (hs : showAt d e i w)
    {j : ↥d.I} (hp' : primeAt d e' j = p) (hs' : showAt d e' j w)
    (hx : source d.r e = source d.r e') (hq : e.1.2.1.1 = e'.1.2.1.1)
    (ha : e.1.1.1 = e'.1.1.1) (hne : e ≠ e') :
    (p:ℝ) ≤ 4*|dir d t e - dir d t e'| := by
  obtain ⟨hD,_⟩ := recover he he' hx hq
  have hz : e.2.1 = e'.2.1 := congrArg Prod.snd hx
  have hv := (mem.mp he).2.2
  have hw := (mem.mp he').2.2
  have hpp := (new_prime he hp).1
  have hnd : ¬p ∣ MinorArray.total e.1.2.1.2 := by
    intro h
    apply no_dvd he hp
    rw [source,MinorArray.total_fill]
    exact dvd_mul_of_dvd_left h _
  have hd : (p:ℤ) ∣ det e.2.2 e'.2.2 :=
    (MinorProjective.eq_iff hpp (prim hv) (prim hw)).mp (code_eq he hp hs hp' hs')
  have hl : det e.2.1 e'.2.2 = (MinorArray.total e.1.2.1.2:ℤ)*e'.1.2.2 := by
    rw [hz,hD,label he']
  obtain ⟨h1,h2⟩ := short hv
  obtain ⟨h3,h4⟩ := short hw
  have hn : det e.2.2 e'.2.2 ≠ 0 := by
    intro h
    have hsame : e.2.2 = e'.2.2 := MinorUniqueEdgeGeometry.short_unique
      (prim hv) h1 h1 h2 h3 h4 (by change det e.2.2 e.2.2 = det e.2.2 e'.2.2; rw [h]; unfold det; ring)
    have heq : e.1.2.2 = e'.1.2.2 := by
      apply mul_left_cancel₀ (show (MinorArray.total e.1.2.1.2:ℤ) ≠ 0 from
        Nat.cast_ne_zero.mpr (fun h0 => hnd (by rw [h0]; exact dvd_zero _)))
      rw [← label he,← hl,hsame]
    exact hne (MinorUniqueEdge.unique he he' hx hq ha heq)
  exact separation (prim (mem.mp he).2.1) (label he) hl hpp hnd hd hn
    (short (mem.mp he).2.1).1 h1 h3 h2 h4

end BPSW.MinorEdgeSpacing
end

/- Adapted from BPSW.MinorMarkedGrid in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorMarkedGrid

open BPSW.MinorPower BPSW.MinorCase BPSW.MinorMidpoint BPSW.MinorModel BPSW.MinorTarget
open BPSW.MinorLabel BPSW.MinorNormal BPSW.MinorEnvironment BPSW.MinorOrbit
open BPSW.MinorNetwork BPSW.MinorInitialSupport BPSW.MinorSwapMean
open BPSW.MinorInfluence BPSW.MinorVectorDegree BPSW.MinorFreshSlotsCore

open BPSW.MinorActualDegree BPSW.MinorArrowReverse

open BPSW.MinorEdgeWeights BPSW.MinorGated

open BPSW.MinorEdgeSplit BPSW.MinorProjective BPSW.MinorDifference

open BPSW.MinorOneCode BPSW.MinorPairPrice

open BPSW.MinorPositive BPSW.MinorLine BPSW.MinorFrame
open BPSW.MinorDirection BPSW.MinorUniqueEdge

open BPSW.MinorEdgeSpacing

variable {d : Data} {t : Point} {x y z : Site d}

set_option maxHeartbeats 850000 in
def s (d : Data) : ℕ := 2*res d
set_option maxHeartbeats 850000 in
def k (t : Point) : ℕ := 2*t.2.2+1

set_option maxHeartbeats 850000 in
theorem completion (d : Data) (t : Point) :
    ∃ u c : ℤ, u*(k t:ℤ)-(s d:ℤ)*c = 1 := by
  apply (MinorBezout.coprime_iff _ _).mp
  have hh : Nat.Coprime 2 (k t) := Nat.coprime_two_left.mpr ⟨_,rfl⟩
  exact Nat.coprime_mul_iff_left.mpr ⟨hh,hh.pow_left _⟩

set_option maxHeartbeats 850000 in
theorem lower (ht : t ∈ grid (res d)) (hx : x ∈ space d t) :
    (↑(2^n d.b:ℕ):ℤ) < dot (s d) (k t) x.2 := by
  have hs : 0 < s d := Nat.mul_pos (by decide) (MinorCenter.pos d)
  have hy := (MinorAxis.edge (MinorCenter.pos d) _).mp
    (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1
  rw [← MinorCenter.center_eq (MinorCenter.pos d)] at hy
  have hl := MinorCenter.lower (zero_lt_one.trans hy.1).le hy.2 (MinorUniqueEdge.short hx).1
  have hh : ((2^n d.b:ℕ):ℝ) < (dot (s d) (k t) x.2:ℝ) := by
    rw [MinorCenter.dot_eq _ hs]
    have h1 : ((2^n d.b:ℕ):ℝ) < res d := by exact_mod_cast MinorRes.threshold d
    have h2 : 2*(res d:ℝ) ≤ s d := by unfold s; push_cast; exact le_rfl
    change 1/2 ≤ tau x.2 ((k t:ℝ)/(s d:ℝ)) at hl
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (s d))]
  exact_mod_cast hh

set_option maxHeartbeats 850000 in
theorem small (hx : x ∈ space d t) (hy : y ∈ space d t) (hz : z ∈ space d t) :
    |dot (s d) (k t) y.2-dot (s d) (k t) z.2| ≤ dot (s d) (k t) x.2 := by
  have hs : 0 < s d := Nat.mul_pos (by decide) (MinorCenter.pos d)
  have ha : 0 < scaleY d t := by
    unfold scaleY center
    have hr := MinorCenter.pos d
    positivity
  have hm : |height d t y.2-height d t z.2| ≤ height d t x.2 := by
    obtain ⟨h1,h2⟩ := MinorEdgeSpacing.short hy
    obtain ⟨h3,h4⟩ := MinorEdgeSpacing.short hz
    have h5 := (MinorEdgeSpacing.short hx).1
    exact abs_le.mpr ⟨by linarith only [h5,h1,h4],by linarith only [h5,h3,h2]⟩
  unfold height L at hm
  rw [← mul_sub,abs_mul,abs_of_pos ha] at hm
  have hh := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hm ha)
    (Nat.cast_nonneg (s d) (α:=ℝ))

  have h : |(dot (s d) (k t) y.2:ℝ)-(dot (s d) (k t) z.2:ℝ)| ≤
      (dot (s d) (k t) x.2:ℝ) := by
    rw [MinorCenter.dot_eq _ hs,MinorCenter.dot_eq _ hs,MinorCenter.dot_eq _ hs]
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hh
  exact_mod_cast h

end BPSW.MinorMarkedGrid
end

/- Adapted from BPSW.GramShortReturn in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical

namespace BPSW.GramShortReturn

theorem boxes (ξ : ℤ) {G F : ℕ} (hG : 0 < G) (hF : 0 < F) :
    ∃ d : ℕ, 0 < d ∧ d ≤ F ∧ ∃ a : ℤ, (F:ℤ) * |(d:ℤ)*ξ-a*G| ≤ G := by
  let r (n : ℕ) := ((n:ℤ)*ξ) % (G:ℤ)
  let q (n : ℕ) := ((n:ℤ)*ξ) / (G:ℤ)
  let c (n : ℕ) := ((F:ℤ)*r n) / (G:ℤ)
  have hG' : 0 < (G:ℤ) := by exact_mod_cast hG
  have hF' : 0 < (F:ℤ) := by exact_mod_cast hF
  have hr (n : ℕ) : 0 ≤ r n ∧ r n < (G:ℤ) :=
    ⟨Int.emod_nonneg _ hG'.ne', Int.emod_lt_of_pos _ hG'⟩
  have hmaps : Set.MapsTo c (Finset.range (F+1)) (Finset.Ico (0:ℤ) (F:ℤ)) := by
    intro n _
    exact Finset.mem_Ico.mpr
      ⟨Int.ediv_nonneg (mul_nonneg hF'.le (hr n).1) hG'.le,
        Int.ediv_lt_of_lt_mul hG' (mul_lt_mul_of_pos_left (hr n).2 hF')⟩
  have hcard : (Finset.Ico (0:ℤ) (F:ℤ)).card < (Finset.range (F+1)).card := by
    simp [Int.card_Ico]
  obtain ⟨x, hx, y, hy, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have bracket (n : ℕ) :
      c n*(G:ℤ) ≤ (F:ℤ)*r n ∧ (F:ℤ)*r n < (c n+1)*(G:ℤ) := by
    let v := (F:ℤ)*r n
    have hsum : v % (G:ℤ) + c n*(G:ℤ) = v := Int.emod_add_ediv_mul v G
    have hlo := Int.emod_nonneg v hG'.ne'
    have hhi := Int.emod_lt_of_pos v hG'
    change c n*(G:ℤ) ≤ v ∧ v < (c n+1)*(G:ℤ)
    constructor <;> nlinarith only [hsum, hlo, hhi]
  have bound (x y : ℕ) (hxy : x < y) (hy : y < F+1) (he : c x = c y) :
      ∃ d : ℕ, 0 < d ∧ d ≤ F ∧ ∃ a : ℤ, (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G := by
    refine ⟨y-x, Nat.sub_pos_of_lt hxy, by omega, q y-q x, ?_⟩
    have hxq : r x + q x*(G:ℤ) = x*ξ := Int.emod_add_ediv_mul _ _
    have hyq : r y + q y*(G:ℤ) = y*ξ := Int.emod_add_ediv_mul _ _
    have hd : ((↑(y-x):ℤ)*ξ - (q y-q x)*G) = r y-r x := by
      rw [Nat.cast_sub hxy.le]
      linear_combination hxq - hyq
    obtain ⟨hx₁, hx₂⟩ := bracket x
    obtain ⟨hy₁, hy₂⟩ := bracket y
    rw [← he] at hy₁ hy₂
    rw [hd, ← abs_of_nonneg hF'.le, ← abs_mul]
    apply abs_le.mpr
    constructor <;> nlinarith only [hx₁, hx₂, hy₁, hy₂]
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact bound x y hxy (Finset.mem_range.mp hy) he
  · exact bound y x hyx (Finset.mem_range.mp hx) he.symm

theorem separated {ξ : ℤ} {G F d : ℕ} {a : ℤ} (hd : 0 < d)
    (hdF : d ≤ F) (ha : (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G)
    (hmin : ∀ n : ℕ, 0 < n → n < d → ∀ b : ℤ, (G:ℤ) < (F:ℤ)*|(n:ℤ)*ξ-b*G|)
    (h k : ℤ) (hh : h ≠ 0) (hsize : 2*|h| ≤ (d:ℤ)) :
    (G:ℤ) ≤ 2*(d:ℤ)*|h*ξ-k*G| := by
  let r := (d:ℤ)*ξ-a*G
  let s := h*ξ-k*G
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hdF' : (d:ℤ) ≤ F := by exact_mod_cast hdF
  have hlim : 2 * |h| * |r| ≤ G :=
    (mul_le_mul_of_nonneg_right (hsize.trans hdF') (abs_nonneg r)).trans ha
  change (G:ℤ) ≤ 2*(d:ℤ)*|s|
  by_contra! hbad
  have heq : (d:ℤ)*s-h*r = (G:ℤ)*(h*a-(d:ℤ)*k) := by
    dsimp [r, s]
    ring
  have hsmall : |(d:ℤ)*s-h*r| < (G:ℤ) := by
    calc
      _ ≤ |(d:ℤ)*s|+|h*r| := abs_sub _ _
      _ = (d:ℤ)*|s| + |h| * |r| := by rw [abs_mul, abs_mul, abs_of_nonneg hd'.le]
      _ < _ := by nlinarith only [hlim, hbad]
  have hdvd : (G:ℤ) ∣ (d:ℤ)*s-h*r := ⟨_, heq⟩
  have hnabs : ((d:ℤ)*s-h*r).natAbs < G := by
    exact_mod_cast (show (↑(((d:ℤ)*s-h*r).natAbs):ℤ) < (G:ℤ) by
      rwa [Int.natCast_natAbs])
  have hz : (d:ℤ)*s-h*r = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa only [Int.natAbs_natCast] using hnabs)
  have heq' : (d:ℤ)*|s| = |h| * |r| := by
    have h := congrArg abs (sub_eq_zero.mp hz)
    rwa [abs_mul, abs_mul, abs_of_nonneg hd'.le] at h
  have habs : |h| ≤ (d:ℤ) := by linarith only [abs_nonneg h, hsize]
  have his : (F:ℤ)*|s| ≤ G := by
    apply (Int.mul_le_mul_left hd').mp
    calc
      (d:ℤ)*((F:ℤ)*|s|) = (F:ℤ)*((d:ℤ)*|s|) := by ring
      _ = |h| * ((F:ℤ)*|r|) := by rw [heq']; ring
      _ ≤ |h| * G := mul_le_mul_of_nonneg_left ha (abs_nonneg h)
      _ ≤ (d:ℤ)*G := mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg _)
  have hh₁ : 0 < h.natAbs := Int.natAbs_pos.mpr hh
  have hh₂ : h.natAbs < d := by
    have hh' : (0:ℤ) < |h| := abs_pos.mpr hh
    have hz' : |h| < (d:ℤ) := by linarith only [hh', hsize]
    rw [← Int.natCast_natAbs] at hz'
    exact_mod_cast hz'
  by_cases hh' : 0 ≤ h
  · have hc : (h.natAbs:ℤ) = h := by rw [Int.natCast_natAbs, abs_of_nonneg hh']
    exact (not_le_of_gt (hmin _ hh₁ hh₂ k)) (by simpa only [hc, s] using his)
  · have hc : (h.natAbs:ℤ) = -h := by
      rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hh')]
    have hs : (h.natAbs:ℤ)*ξ-(-k)*G = -s := by rw [hc]; dsimp [s]; ring
    exact (not_le_of_gt (hmin _ hh₁ hh₂ (-k))) (by simpa only [hs, abs_neg] using his)

theorem exists_min (ξ : ℤ) {G F : ℕ} (hG : 0 < G) (hF : 0 < F) :
    ∃ d : ℕ, 0 < d ∧ d ≤ F ∧
      (∃ a : ℤ, (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G) ∧
      (∀ n : ℕ, 0 < n → n < d → ∀ a : ℤ, (G:ℤ) < (F:ℤ)*|(n:ℤ)*ξ-a*G|) ∧
      (∀ h k : ℤ, h ≠ 0 → 2*|h| ≤ (d:ℤ) → (G:ℤ) ≤ 2*(d:ℤ)*|h*ξ-k*G|) := by
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ a : ℤ, (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G := by
    obtain ⟨d, hd, _, ha⟩ := boxes ξ hG hF
    exact ⟨d, hd, ha⟩
  let d := Nat.find hex
  obtain ⟨hd, ha⟩ := Nat.find_spec hex
  have hle : d ≤ F := by
    obtain ⟨e, he, hel, ha'⟩ := boxes ξ hG hF
    exact (Nat.find_min' (m:=e) hex ⟨he, ha'⟩).trans hel
  have hmin (n : ℕ) (hn : 0 < n) (hlt : n < d) (a : ℤ) :
      (G:ℤ) < (F:ℤ)*|(n:ℤ)*ξ-a*G| := by
    refine lt_of_not_ge fun h => ?_
    exact Nat.find_min hex hlt ⟨hn, a, h⟩
  obtain ⟨a, ha⟩ := ha
  exact ⟨d, hd, hle, ⟨a, ha⟩, hmin, separated hd hle ha hmin⟩

end BPSW.GramShortReturn
end

/- Adapted from BPSW.GramMinorArc in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.GramMinorArc

theorem center_coprime {ξ a : ℤ} {G F d : ℕ} (hd : 0 < d)
    (ha : (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G)
    (hmin : ∀ n : ℕ, 0 < n → n < d → ∀ b : ℤ, (G:ℤ) < (F:ℤ)*|(n:ℤ)*ξ-b*G|) :
    ((a % (d:ℤ)).toNat).Coprime d := by
  let c := (a % (d:ℤ)).toNat
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hc : (c:ℤ) = a % (d:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hd'.ne')
  by_contra hn
  let g := c.gcd d
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hg : 1 < g := by
    have hne : g ≠ 1 := hn
    omega
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have hgc : g ∣ c := Nat.gcd_dvd_left _ _
  have hga : (g:ℤ) ∣ a := by
    rw [← Int.emod_add_ediv_mul a (d:ℤ), ← hc]
    exact dvd_add (by exact_mod_cast hgc) (dvd_mul_of_dvd_right (by exact_mod_cast hgd) _)
  obtain ⟨b, hb⟩ := hga
  let n := d/g
  have hn₀ : 0 < n := Nat.div_pos (Nat.le_of_dvd hd hgd) hgpos
  have hnd : n < d := Nat.div_lt_self hd hg
  have hgn : (g:ℤ)*(n:ℤ) = d := by exact_mod_cast Nat.mul_div_cancel' hgd
  have hs : (g:ℤ)*((n:ℤ)*ξ-b*G) = (d:ℤ)*ξ-a*G := by
    rw [hb, ← hgn]
    ring
  have hgn₀ : (0:ℤ) ≤ g := Nat.cast_nonneg _
  have hgn₁ : (1:ℤ) ≤ g := by exact_mod_cast hgpos
  let A := (F:ℤ)*|(n:ℤ)*ξ-b*G|
  have hnA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hAG : A ≤ (G:ℤ) := calc
    _ ≤ (g:ℤ)*A := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hgn₁ hnA
    _ = (F:ℤ)*|(g:ℤ)*((n:ℤ)*ξ-b*G)| := by
      rw [abs_mul, abs_of_nonneg hgn₀]
      unfold A
      ring
    _ ≤ _ := by rwa [hs]
  exact (not_le_of_gt (hmin n hn₀ hnd b)) hAG

theorem small_return_mem {G Q Y d : ℕ} (hG : 0 < G) (hQ : 0 < Q) (hQY : Q ≤ Y)
    (hd : 0 < d) (hdQ : d ≤ Q) (hdG : d ∣ G) (ξ : ZMod G) (a : ℤ)
    (ha : (↑(Y/Q:ℕ):ℤ)*|(d:ℤ)*(ξ.val:ℤ)-a*G| ≤ G)
    (hcop : ((a % (d:ℤ)).toNat).Coprime d) :
    ξ ∈ ArcNodes.major Q Q Y G := by
  letI : NeZero G := ⟨hG.ne'⟩
  let F := Y/Q
  let c := (a % (d:ℤ)).toNat
  let r := (ξ.val:ℤ)-a*(↑(G/d:ℕ):ℤ)
  have hF : 0 < F := Nat.div_pos hQY hQ
  have hY : 0 < Y := hQ.trans_le hQY
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hc : (c:ℤ) = a % (d:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hd'.ne')
  have hcd : c < d := by
    have h := Int.emod_lt_of_pos a hd'
    rw [← hc] at h
    exact_mod_cast h
  have hdiv : (d:ℤ)*(↑(G/d:ℕ):ℤ) = G := by exact_mod_cast Nat.mul_div_cancel' hdG
  have hYF : Y ≤ 2*Q*F := calc
    _ = Y % Q + Q*F := (Nat.mod_add_div _ _).symm
    _ ≤ Q*F + Q*F := Nat.add_le_add_right
      ((Nat.mod_lt _ hQ).le.trans (Nat.le_mul_of_pos_right _ hF)) _
    _ = _ := by ring
  have hr : (d:ℤ)*r = (d:ℤ)*(ξ.val:ℤ)-a*G := by
    unfold r
    linear_combination -a*hdiv
  have hF' : 0 ≤ (F:ℤ) := Nat.cast_nonneg _
  have hFd : (F:ℤ)*|r| ≤ (G:ℤ) := calc
    _ ≤ (F:ℤ)*((d:ℤ)*|r|) := by
      apply mul_le_mul_of_nonneg_left _ hF'
      have h : (1:ℤ) ≤ d := by exact_mod_cast hd
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg r)
    _ = (F:ℤ)*|(d:ℤ)*r| := by rw [abs_mul, abs_of_nonneg hd'.le]
    _ ≤ _ := by rwa [hr]
  have hrY : |r| * (Y:ℤ) ≤ 2*(G:ℤ)*Q := calc
    _ ≤ |r| * (2*(Q:ℤ)*F) := mul_le_mul_of_nonneg_left (by exact_mod_cast hYF) (abs_nonneg r)
    _ = (2*(Q:ℤ))*((F:ℤ)*|r|) := by ring
    _ ≤ (2*(Q:ℤ))*(G:ℤ) := mul_le_mul_of_nonneg_left hFd (mul_nonneg (by decide) (Nat.cast_nonneg _))
    _ = _ := by ring
  have hrNat : r.natAbs*Y ≤ 2*G*Q := by
    have h : (r.natAbs:ℤ)*(Y:ℤ) ≤ 2*(G:ℤ)*Q := by rwa [Int.natCast_natAbs]
    exact_mod_cast h
  have hrWidth : |r| ≤ (ArcNodes.width G Q Y:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.le_div_iff_mul_le hY).mpr hrNat
  have hcq : (c:ℤ)+a/(d:ℤ)*(d:ℤ) = a := by
    rw [hc]
    exact Int.emod_add_ediv_mul _ _
  have hcZ : (↑(G/d*c:ℕ):ℤ) + (a/(d:ℤ))*(G:ℤ) = a*(↑(G/d:ℕ):ℤ) := by
    rw [Nat.cast_mul]
    linear_combination (↑(G/d:ℕ):ℤ)*hcq - (a/(d:ℤ))*hdiv
  have hcG : (↑(G/d*c:ℕ):ZMod G) = (a:ZMod G)*(↑(G/d:ℕ):ZMod G) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero]
      using congrArg (fun z : ℤ => (z:ZMod G)) hcZ
  refine ArcNodes.mem_major.mpr ⟨d,c,r,hd,hdQ,hcd,hcop,hrWidth,?_⟩
  have hrG : (r:ZMod G) = ξ - (a:ZMod G)*(↑(G/d:ℕ):ZMod G) := by
    simp only [r, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcG, hrG]
  ring

theorem bound {G Q Y : ℕ} (hQ : 0 < Q) (hQY : Q ≤ Y) (hG : 0 < G)
    (hfac : Q.factorial ∣ G) (ξ : ZMod G) (hξ : ξ ∉ ArcNodes.major Q Q Y G) :
    ∃ d : ℕ, Q < d ∧ d ≤ Y/Q ∧ ∀ h k : ℤ, h ≠ 0 → 2*|h| ≤ (d:ℤ) →
      (G:ℤ) ≤ 2*(d:ℤ)*|h*(ξ.val:ℤ)-k*G| := by
  obtain ⟨d, hd, hdF, ⟨a, ha⟩, hmin, hsep⟩ :=
    GramShortReturn.exists_min (ξ.val:ℤ) hG (Nat.div_pos hQY hQ)
  refine ⟨d, ?_, hdF, hsep⟩
  by_contra! hdQ
  exact hξ (small_return_mem hG hQ hQY hd hdQ ((Nat.dvd_factorial hd hdQ).trans hfac)
    ξ a ha (center_coprime hd ha hmin))

end BPSW.GramMinorArc
end

/- Adapted from BPSW.GramShortVector in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramShortVector

open MinorCase (Data)
open MinorMidpoint (Point Site grid res space)
open MinorMarkedGrid (s k)
open MinorLine (Vec dot det)
open MinorFrame (primitive)
open MinorTarget (width)
open MinorArray (Pick total)
open MinorMenu (drop)

def L (d : Data) : ℕ := 2^((d.y+4)/5)
def D (d : Data) : ℕ := 2^((7*d.y+9)/10)

variable {d : Data} {t : Point} {x : Site d}

theorem lower_return (ht : t ∈ grid (res d)) (hx : x ∈ space d t)
    (q : Pick d.I (width d.b+1)) (w : Vec) (hw : det x.2 w = 1)
    {j : ℕ} (hj : 0 < j) (hL : j ≤ L d) (a : ℤ) :
    let S := dot (s d) (k t) x.2
    let T := (total (drop x.1 q):ℤ)*dot (s d) (k t) w
    S < (D d:ℤ)*|(j:ℤ)*T-a*S| := by
  dsimp only
  have hq : (q,j) ∈ (MinorMenu.data 8000 d.b d.y x.1).picks :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hj,hL⟩⟩
  have hlegal := (MinorAngleTest.legal d x).fst (q,j) hq
  change 0 < j*total (drop x.1 q) ∧ j*total (drop x.1 q) ≤ 2^MinorPower.n d.b at hlegal
  have hlt : (↑(j*total (drop x.1 q):ℕ):ℤ) < dot (s d) (k t) x.2 :=
    lt_of_le_of_lt (by exact_mod_cast hlegal.2) (MinorMarkedGrid.lower ht hx)
  obtain ⟨u,c,huc⟩ := MinorMarkedGrid.completion d t
  have hpass : MinorAngular.check 8000 d.b d.y (s d) (k t) x.1 x.2 :=
    (Finset.mem_filter.mp hx).2.2
  have hreject : ¬ MinorLine.Bad x.2 (s d) (k t) (j*total (drop x.1 q)) 1 (D d) :=
    hpass.1 (q,j) hq
  by_contra! hgood
  apply hreject
  apply (MinorLine.linear huc hw hlegal.1 hlt 1 (D d)).mpr
  exact ⟨a, by simpa only [Nat.cast_mul, Nat.cast_one, one_mul, mul_assoc] using hgood⟩

theorem exists_short (ht : t ∈ grid (res d)) (hx : x ∈ space d t)
    (q : Pick d.I (width d.b+1)) (w : Vec) (hw : det x.2 w = 1) :
    let Δ := total (drop x.1 q)
    let S := dot (s d) (k t) x.2
    let T := (Δ:ℤ)*dot (s d) (k t) w
    ∃ v : Vec, primitive v ∧ |v.2| ≤ (L d:ℤ) ∧
      S < (D d:ℤ)*(S*v.1+T*v.2) ∧ (L d:ℤ)*(S*v.1+T*v.2) ≤ S := by
  let S := dot (s d) (k t) x.2
  let T := (total (drop x.1 q):ℤ)*dot (s d) (k t) w
  change ∃ v : Vec, primitive v ∧ |v.2| ≤ (L d:ℤ) ∧
    S < (D d:ℤ)*(S*v.1+T*v.2) ∧ (L d:ℤ)*(S*v.1+T*v.2) ≤ S
  have hS : 0 < S := lt_of_le_of_lt (Nat.cast_nonneg _) (MinorMarkedGrid.lower ht hx)
  have hGS : (S.toNat:ℤ) = S := Int.toNat_of_nonneg hS.le
  have hG : 0 < S.toNat := by exact_mod_cast (show (0:ℤ) < S.toNat by rwa [hGS])
  have hL : 0 < L d := pow_pos (by decide : 0 < (2:ℕ)) _
  obtain ⟨j, hj, hjL, ⟨a, ha⟩, hmin, _⟩ :=
    GramShortReturn.exists_min T hG hL
  have hcop := GramMinorArc.center_coprime hj ha hmin
  let c := (a % (j:ℤ)).toNat
  have hJ : 0 < (j:ℤ) := by exact_mod_cast hj
  have hc : (c:ℤ) = a % (j:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hJ.ne')
  have hcg : Int.gcd (a % (j:ℤ)) (j:ℤ) = 1 := by
    rw [← hc]
    exact hcop
  have hap : a.natAbs.Coprime j := by
    rw [Int.gcd_emod] at hcg
    simpa only [Int.gcd_def, Int.natAbs_natCast] using hcg
  let r := (j:ℤ)*T-a*S
  have hrL : (L d:ℤ)*|r| ≤ S := by
    rwa [hGS] at ha
  have hrD : S < (D d:ℤ)*|r| := lower_return ht hx q w hw hj hjL a
  have hv₂ : |(j:ℤ)| ≤ (L d:ℤ) := by
    rw [abs_of_nonneg hJ.le]
    exact_mod_cast hjL
  by_cases hr : 0 ≤ r
  · refine ⟨(-a,(j:ℤ)), ?_, hv₂, ?_⟩
    · simpa only [primitive, Int.natAbs_neg, Int.natAbs_natCast] using hap
    · have he : S*(-a)+T*(j:ℤ) = r := by unfold r; ring
      rw [abs_of_nonneg hr] at hrL hrD
      exact ⟨by simpa only [he] using hrD, by simpa only [he] using hrL⟩
  · refine ⟨(a,-(j:ℤ)), ?_, by simpa only [abs_neg] using hv₂, ?_⟩
    · simpa only [primitive, Int.natAbs_neg, Int.natAbs_natCast] using hap
    · have he : S*a+T*(-(j:ℤ)) = -r := by unfold r; ring
      rw [abs_of_neg (lt_of_not_ge hr)] at hrL hrD
      exact ⟨by simpa only [he] using hrD, by simpa only [he] using hrL⟩

end BPSW.GramShortVector
end

/- Adapted from BPSW.GramGridSize in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.GramGridSize

open MinorCase (Data l)
open GramShortVector (L D)

private theorem b_large (d : Data) : 1 ≤ d.b := (by decide : 1 ≤ (2:ℕ)^28).trans d.hb

theorem parameters (d : Data) :
    l d+1 ≤ d.b ∧ d.y ≤ d.b ∧ 20 ≤ d.y ∧ L d * D d ≤ 2^d.y ∧
      d.b^65 ≤ L d ∧ d.b^64 ≤ 2^d.y := by
  obtain ⟨_, _, _, _, _, hn, _, _, _⟩ :=
    MinorPower.sizes ((by decide : (2:ℕ)^14 ≤ 2^28).trans d.hb)
  have hq : l d+1 ≤ d.b := by
    have hc := (MinorCase.len d).2
    omega
  have hyb : d.y ≤ d.b :=
    (Nat.le_of_add_right_le d.box.yhigh).trans
      ((Nat.le_self_pow (by decide : 4 ≠ 0) d.v).trans d.box.vlow)
  have hy20 : 20 ≤ d.y := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    exact (by decide : (2:ℕ)^20 ≤ 2^28).trans
      (d.hb.trans ((Nat.le_self_pow (by decide : 4500 ≠ 0) d.b).trans d.hY))
  have hLD : L d * D d ≤ 2^d.y := by
    rw [L, D, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hL : d.b^65 ≤ L d := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    calc
      _ = d.b^325 := by rw [← pow_mul]
      _ ≤ d.b^4500 := Nat.pow_le_pow_right (b_large d) (by decide)
      _ ≤ 2^d.y := d.hY
      _ ≤ 2^(((d.y+4)/5)*5) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_mul, L]
  exact ⟨hq, hyb, hy20, hLD, hL, (Nat.pow_le_pow_right (b_large d) (by decide : 64 ≤ 4500)).trans d.hY⟩

theorem log_bound (d : Data) {m : ℕ} (hlo : d.b^64 < m) (hhi : m ≤ 2^d.y/d.b^64) :
    1 + Real.log (m:ℝ) ≤ 2*(d.b:ℝ) := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt hlo
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hM : (m:ℝ) ≤ (2:ℝ)^d.y := by
    exact_mod_cast hhi.trans (Nat.div_le_self (2^d.y) (d.b^64))
  have h := Real.log_le_log hmR hM
  rw [Real.log_pow] at h
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
    norm_num at h ⊢
    exact h
  have hylog : (d.y:ℝ)*Real.log 2 ≤ d.y := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d.y)
  have hyb : (d.y:ℝ) ≤ d.b := by exact_mod_cast (parameters d).2.1
  have hb : (1:ℝ) ≤ d.b := by exact_mod_cast b_large d
  linarith only [h, hylog, hyb, hb]

theorem minor_arc (d : Data) (ξ : ZMod (ArcTask.modulus d.b))
    (hξ : ξ ∉ MinorKernel.U d.b (2^d.y)) :
    ∃ m : ℕ, d.b^64 < m ∧ m ≤ 2^d.y/d.b^64 ∧
      ∀ h k : ℤ, h ≠ 0 → 2*|h| ≤ (m:ℤ) →
        (ArcTask.modulus d.b:ℤ) ≤ 2*(m:ℤ)*|h*(ξ.val:ℤ)-k*(ArcTask.modulus d.b:ℤ)| := by
  have hQ : 0 < d.b^64 := pow_pos (Nat.succ_le_iff.mp (b_large d)) _
  have hQY := (parameters d).2.2.2.2.2
  have hG : 0 < ArcTask.modulus d.b := Nat.pos_of_ne_zero (NeZero.ne _)
  have hfac : (d.b^64).factorial ∣ ArcTask.modulus d.b := by
    unfold ArcTask.modulus
    exact dvd_mul_left _ _
  exact GramMinorArc.bound hQ hQY hG hfac ξ hξ

end BPSW.GramGridSize
end

/- Adapted from BPSW.GramPhysicalAxis in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical

namespace BPSW.GramPhysicalAxis

open MinorCase (Data)
open MinorMidpoint (Point Site grid res space)
open MinorMarkedGrid (s k)
open MinorLine (Vec det dot)
open MinorArray (Pick total)
open MinorTarget (width)
open MinorEdgeSpacing (height scaleY)
open GramBasis (num point)
open GramStrip (Base Axis)
open GramShortVector (L D)

private theorem axis_from_basis {b : Base} {z : Vec} (hz : z ∈ b.E)
    {w v r : Vec} (hw : det z w = 1) (hr : det v r = 1) :
    ∃ a : Axis b, a.W = point z w v.1 ((b.Δ:ℤ)*v.2) ∧ num b.Δ z a.W = v.2 := by
  let W := point z w v.1 ((b.Δ:ℤ)*v.2)
  let V := point z w r.1 ((b.Δ:ℤ)*r.2)
  have he : det W V = (b.Δ:ℤ) := calc
    _ = (b.Δ:ℤ)*det z w*det v r := by simp only [W, V, point, det]; ring
    _ = _ := by rw [hw, hr, mul_one, mul_one]
  have hdiv (x : Vec) (hx : x ∈ GramStrip.cols b) := (GramStrip.mem.mp hx).2.2 z hz
  let a : Axis b :=
    ⟨W,V,he,fun x hx => GramBasis.in_lattice (hdiv x hx) w v,
      fun x hx => GramBasis.in_lattice (hdiv x hx) w r⟩
  have hnum : det z W = (b.Δ:ℤ)*v.2 := calc
    _ = (b.Δ:ℤ)*v.2*det z w := by simp only [W, point, det]; ring
    _ = _ := by rw [hw, mul_one]
  refine ⟨a,rfl,?_⟩
  change num b.Δ z W = v.2
  rw [num, hnum, Int.mul_ediv_cancel_left _ (by exact_mod_cast b.hΔ.ne')]

private theorem height_eq (d : Data) (t : Point) (z : Vec) :
    height d t z = scaleY d t * ((dot (s d) (k t) z:ℝ)/(s d:ℝ)) := by
  have hs : 0 < s d := Nat.mul_pos (by decide) (MinorCenter.pos d)
  have hs' : 0 < (s d:ℝ) := by exact_mod_cast hs
  change scaleY d t * MinorMidpoint.tau z ((k t:ℝ)/(s d:ℝ)) = _
  rw [MinorCenter.dot_eq _ hs, mul_div_cancel_left₀ _ hs'.ne']

theorem exists_axis {d : Data} {t : Point} {x : Site d}
    (ht : t ∈ grid (res d)) (hx : x ∈ space d t)
    (q : Pick d.I (width d.b+1)) (b : Base)
    (hΔ : b.Δ = total (MinorMenu.drop x.1 q)) (hY : b.Y = 2^d.y)
    (hH : b.H = height d t) (hxe : x.2 ∈ b.E) :
    ∃ (a : Axis b) (α : ℝ), 0 < α ∧ α ≤ 1 ∧ (d.b:ℝ)^65 ≤ b.Y*α ∧
      α*(d.b:ℝ)^65 ≤ 1 ∧ b.H a.W = α*b.H x.2 ∧ |(num b.Δ x.2 a.W:ℝ)| ≤ b.Y*α := by
  obtain ⟨w, hw, _⟩ := MinorCompanion.exists_companion x.2 (MinorEdgeSpacing.prim hx)
  obtain ⟨v, hv, hv₂, hvlo, hvhi⟩ := GramShortVector.exists_short ht hx q w hw
  obtain ⟨r, hr, _⟩ := MinorCompanion.exists_companion v hv
  obtain ⟨a, haW, hanum⟩ := axis_from_basis hxe hw hr
  let S := dot (s d) (k t) x.2
  let T := (b.Δ:ℤ)*dot (s d) (k t) w
  let U := S*v.1+T*v.2
  let α := (U:ℝ)/(S:ℝ)
  have hs : 0 < S := (Nat.cast_nonneg _).trans_lt (MinorMarkedGrid.lower ht hx)
  have hs' : 0 < (S:ℝ) := by exact_mod_cast hs
  have hlo : (S:ℝ) < (D d:ℝ)*(U:ℝ) := by
    exact_mod_cast (show S < (D d:ℤ)*U by simpa only [U, S, T, hΔ] using hvlo)
  have hhi : (L d:ℝ)*(U:ℝ) ≤ S := by
    exact_mod_cast (show (L d:ℤ)*U ≤ S by simpa only [U, S, T, hΔ] using hvhi)
  have hαD : (1:ℝ) < (D d:ℝ)*α := by
    dsimp only [α]
    rw [← mul_div_assoc, lt_div_iff₀ hs', one_mul]
    exact hlo
  have hαL : (L d:ℝ)*α ≤ 1 := by
    dsimp only [α]
    rw [← mul_div_assoc, div_le_iff₀ hs', one_mul]
    exact hhi
  have ha : 0 < α := by
    by_contra! hn
    exact (not_le_of_gt hαD) ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn).trans zero_le_one)
  have hL₁ : (1:ℝ) ≤ L d := by
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) : 1 ≤ L d)
  have ha₁ : α ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hL₁ ha.le
    rw [one_mul] at hh
    exact hh.trans hαL
  obtain ⟨_, _, _, hLD, hL, _⟩ := GramGridSize.parameters d
  have hLD' : (L d:ℝ)*(D d:ℝ) ≤ b.Y := by rw [hY]; exact_mod_cast hLD
  have hL' : (d.b:ℝ)^65 ≤ L d := by exact_mod_cast hL
  have hLY : (L d:ℝ) ≤ b.Y*α := calc
    _ = (L d:ℝ)*1 := (mul_one _).symm
    _ ≤ (L d:ℝ)*((D d:ℝ)*α) := mul_le_mul_of_nonneg_left hαD.le (Nat.cast_nonneg _)
    _ = ((L d:ℝ)*(D d:ℝ))*α := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hLD' ha.le
  refine ⟨a,α,ha,ha₁,hL'.trans hLY,?_,?_,?_⟩
  · rw [mul_comm α]
    exact (mul_le_mul_of_nonneg_right hL' ha.le).trans hαL
  · have hdot : dot (s d) (k t) a.W = U := by
      rw [haW]
      simp only [dot, point, U, S, T]
      ring
    rw [hH, height_eq, height_eq, hdot]
    change scaleY d t * ((U:ℝ)/(s d:ℝ)) = α * (scaleY d t * ((S:ℝ)/(s d:ℝ)))
    dsimp only [α]
    have hp : 0 < s d := Nat.mul_pos (by decide) (MinorCenter.pos d)
    have hp' : 0 < (s d:ℝ) := by exact_mod_cast hp
    field_simp [hs'.ne', hp'.ne']
  · rw [hanum]
    exact (by exact_mod_cast hv₂ : |(v.2:ℝ)| ≤ (L d:ℝ)).trans hLY

end BPSW.GramPhysicalAxis
end

