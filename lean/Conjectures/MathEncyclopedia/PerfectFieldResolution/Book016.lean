import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book003
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book005
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book009
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book013
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book015

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.RingTheory.LogValuation.AssociatedGraded
section
/-!
# Associated graded ring of a valuation

Here `v : LogValuation A Γ` need not be faithful.

* `v.AssociatedGraded`: associated graded ring, an integral domain.
* `v.grading : Grading Γ v.AssociatedGraded`.
* `v.principalSymbol x : v.AssociatedGraded`: multiplicative symbol.
* `v.initialForm d x : v.AssociatedGraded`: initial form at a given degree (zero if not exactly that degree).
* `v.gradedAddLift`, `v.gradedLift`: universal properties.
* `Algebra k v.AssociatedGraded` given `[v.Trivial k]`.

We construct the ring as a quotient of a Rees subring. The construction details are hidden
outside this module.
-/

noncomputable section

namespace OAI.RingTheory.LogValuation

variable {A Γ : Type*} [CommRing A] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (v : LogValuation A Γ) {x y : A} {d e : Γ}

open AddMonoidAlgebra

/-! ## Rees ring construction -/

private theorem singleBound (hx : v x ≤ d) (e : Γ) : v ((single d x).coeff e) ≤ e := by
  rw [coeff_single, Finsupp.single_apply]
  split
  · rename_i h; exact h ▸ hx
  · rw [v.map_zero]; exact bot_le

private def rees : Subring (AddMonoidAlgebra A Γ) := {
  carrier := {p | ∀ d, v (p.coeff d) ≤ d}
  zero_mem' := by intro; simp
, add_mem' hp hq d := v.map_add_le (hp d) (hq d)
  neg_mem' {p} hp d := by simpa using hp d
  one_mem' := v.singleBound (d := 0) v.map_one.le
  mul_mem' {p q} hp hq d := by
    rw [coeff_mul_apply_right, Finsupp.sum]
    refine v.map_sum_le fun e _ => ?_
    rw [v.map_mul]
    refine (add_le_add (hp _) (hq e)).trans ?_
    rw [← WithBot.coe_add, neg_add_cancel_right]
}

private def strict : Ideal v.rees := {
  carrier := {p | ∀ d, v (p.val.coeff d) < d}
  zero_mem' d := by simp
, add_mem' hp hq d := v.map_add_lt (hp d) (hq d)
  smul_mem' p q hq d := by
    change v ((p.val * q.val).coeff d) < d
    rw [coeff_mul_apply_right, Finsupp.sum]
    refine v.map_sum_lt WithBot.coe_ne_bot fun e _ => ?_
    rw [v.map_mul]
    refine (add_le_add_left (p.property _) _).trans_lt ?_
    refine (WithBot.add_lt_add_left WithBot.coe_ne_bot (hq e)).trans_le ?_
    rw [← WithBot.coe_add, neg_add_cancel_right]
}

/-- Associated graded ring. -/
def AssociatedGraded := v.rees ⧸ v.strict


instance : CommRing v.AssociatedGraded := inferInstanceAs (CommRing (v.rees ⧸ v.strict))

private def gradedQuotient : v.rees →+* v.AssociatedGraded := Ideal.Quotient.mk v.strict

private theorem gradedQuotient_surj : Function.Surjective v.gradedQuotient := Ideal.Quotient.mk_surjective

private theorem gradedQuotient_zero (p : v.rees) :
    v.gradedQuotient p = 0 ↔ ∀ d, v (p.val.coeff d) < d := by
  exact Ideal.Quotient.eq_zero_iff_mem (I := v.strict)

/-! ## Initial forms -/

/-- Initial form at degree `d`, zero unless `v x = d`. -/
def initialForm (d : Γ) (x : A) : v.AssociatedGraded :=
  if h : v x ≤ d then v.gradedQuotient ⟨single d x, v.singleBound h⟩ else 0

private theorem initialForm_eq (hx : v x ≤ d) :
    v.initialForm d x = v.gradedQuotient ⟨single d x, v.singleBound hx⟩ := by
  rw [initialForm, dite_eq_left hx]

@[simp] theorem initialForm_eq_zero : v.initialForm d x = 0 ↔ v x ≠ d := by
  by_cases hx : v x ≤ d
  · rw [v.initialForm_eq hx, v.gradedQuotient_zero]
    change (∀ e, v ((single d x).coeff e) < e) ↔ _
    constructor
    · intro h
      exact (show v x < d by simpa using h d).ne
    · intro hn e
      rw [coeff_single, Finsupp.single_apply]
      by_cases h : d = e
      · subst e; simpa using lt_of_le_of_ne hx hn
      · simp [h]
  · rw [initialForm, dite_eq_right hx]
    exact iff_of_true rfl (fun h => hx h.le)

theorem initialForm_ne_zero : v.initialForm d x ≠ 0 ↔ v x = d := v.initialForm_eq_zero.not.trans not_not

theorem initialForm_eq_zero_of_lt (hx : v x < d) : v.initialForm d x = 0 := v.initialForm_eq_zero.mpr hx.ne

@[simp] theorem initialForm_zero (d : Γ) : v.initialForm d 0 = 0 := by simp

@[simp] theorem initialForm_one : v.initialForm 0 1 = 1 := by
  rw [v.initialForm_eq v.map_one.le]
  exact map_one v.gradedQuotient

theorem initialForm_add (hx : v x ≤ d) (hy : v y ≤ d) :
    v.initialForm d (x + y) = v.initialForm d x + v.initialForm d y := by
  rw [v.initialForm_eq (v.map_add_le hx hy), v.initialForm_eq hx, v.initialForm_eq hy, ← map_add]
  exact congrArg _ (Subtype.ext (single_add ..))

private theorem mulBound (hx : v x ≤ d) (hy : v y ≤ e) : v (x * y) ≤ ↑(d + e) := by
  rw [v.map_mul, WithBot.coe_add]
  exact add_le_add hx hy

theorem initialForm_mul (hx : v x ≤ d) (hy : v y ≤ e) :
    v.initialForm (d + e) (x * y) = v.initialForm d x * v.initialForm e y := by
  rw [v.initialForm_eq (v.mulBound hx hy), v.initialForm_eq hx, v.initialForm_eq hy, ← map_mul]
  exact congrArg _ (Subtype.ext (single_mul_single ..).symm)

private theorem gradedQuotient_sum (p : v.rees) :
    v.gradedQuotient p = ∑ d ∈ p.val.coeff.support, v.initialForm d (p.val.coeff d) := by
  let f (d) : v.rees := ⟨single d (p.val.coeff d), v.singleBound (p.property d)⟩
  have h : (∑ d ∈ p.val.coeff.support, f d) = p := by
    ext : 1
    rw [AddSubmonoidClass.coe_finsetSum]
    exact sum_coeff_single _
  refine (congrArg v.gradedQuotient h.symm).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ => (v.initialForm_eq (p.property d)).symm

/-- Induction on elements of the associated graded. -/

theorem graded_induction {motive : v.AssociatedGraded → Prop} (z : v.AssociatedGraded)
    (initialForm : ∀ (d : Γ) x, v x ≤ d → motive (v.initialForm d x))
    (add : ∀ z t, motive z → motive t → motive (z + t)) : motive z := by
  obtain ⟨p, rfl⟩ := v.gradedQuotient_surj z
  rw [v.gradedQuotient_sum]
  have hz : motive 0 := by simpa using initialForm 0 0 (by simp)
  exact Finset.sum_induction _ _ add hz fun d _ => initialForm _ _ (p.property d)

/-! ## Universal property -/

section
variable {M : Type*} [AddCommGroup M] (f : Γ → A → M)
  (hlt : ∀ ⦃d : Γ⦄ ⦃x⦄, v x < d → f d x = 0)
  (hadd : ∀ ⦃d : Γ⦄ ⦃x y⦄, v x ≤ d → v y ≤ d → f d (x + y) = f d x + f d y)

private def onRees : v.rees →+ M where
  toFun p := p.val.coeff.sum f
  map_zero' := by simp
  map_add' p q := by
    change (p.val.coeff + q.val.coeff).sum f = _
    have hz (d) : f d 0 = 0 := hlt (by simp)
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_add _ (fun d _ => hz d)]
    rw [Finsupp.sum_of_support_subset p.val.coeff
      (Finset.subset_union_left (s₂ := q.val.coeff.support)) _ (fun d _ => hz d)]
    rw [Finsupp.sum_of_support_subset q.val.coeff
      (Finset.subset_union_right (s₁ := p.val.coeff.support)) _ (fun d _ => hz d)]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => hadd (p.property d) (q.property d)

/-- Lift an additive map out of `v.AssociatedGraded` from its values on initial forms. -/
def gradedAddLift : v.AssociatedGraded →+ M :=
  v.gradedQuotient.toAddMonoidHom.liftOfSurjective v.gradedQuotient_surj
    ⟨v.onRees f hlt hadd, by
      intro p hp
      change p.val.coeff.sum f = 0
      exact Finset.sum_eq_zero fun d _ => hlt ((v.gradedQuotient_zero p).mp hp d)⟩

theorem gradedAddLift_initialForm (hx : v x ≤ d) :
    v.gradedAddLift f hlt hadd (v.initialForm d x) = f d x := by
  rw [v.initialForm_eq hx]
  have h (p) : v.gradedAddLift f hlt hadd (v.gradedQuotient p) = v.onRees f hlt hadd p := by
    unfold gradedAddLift
    exact AddMonoidHom.liftOfRightInverse_comp_apply ..
  rw [h]
  change (single d x).coeff.sum f = _
  rw [coeff_single, Finsupp.sum_single_index (hlt (by simp))]

end

section
variable {R : Type*} [CommRing R] (f : Γ → A → R)
  (hlt : ∀ ⦃d : Γ⦄ ⦃x⦄, v x < d → f d x = 0)
  (hadd : ∀ ⦃d : Γ⦄ ⦃x y⦄, v x ≤ d → v y ≤ d → f d (x + y) = f d x + f d y)
  (hone : f 0 1 = 1)
  (hmul : ∀ ⦃d e : Γ⦄ ⦃x y⦄, v x ≤ d → v y ≤ e → f (d + e) (x * y) = f d x * f e y)

/-- Lift a ring homomorphism out of `v.AssociatedGraded` from its values on initial forms. -/
def gradedLift : v.AssociatedGraded →+* R where
  toFun := v.gradedAddLift f hlt hadd
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    rw [← v.initialForm_one, v.gradedAddLift_initialForm _ _ _ v.map_one.le, hone]
  map_mul' z t := by
    induction z using v.graded_induction with
    | initialForm d x hx =>
      induction t using v.graded_induction with
      | initialForm e y hy =>
        rw [v.gradedAddLift_initialForm _ _ _ hx, v.gradedAddLift_initialForm _ _ _ hy,
          ← v.initialForm_mul hx hy,
          v.gradedAddLift_initialForm _ _ _ (v.mulBound hx hy), hmul hx hy]
      | add _ _ i j => rw [mul_add, map_add, map_add, mul_add, i, j]
    | add _ _ i j => rw [add_mul, map_add, map_add, add_mul, i, j]

theorem gradedLift_initialForm (hx : v x ≤ d) :
    v.gradedLift f hlt hadd hone hmul (v.initialForm d x) = f d x :=
  v.gradedAddLift_initialForm f hlt hadd hx

end

/-! ## Grading -/

private def coaction : v.AssociatedGraded →+* AddMonoidAlgebra v.AssociatedGraded Γ :=
  v.gradedLift (fun d x => single d (v.initialForm d x))
    (fun _ _ hx => by rw [v.initialForm_eq_zero_of_lt hx, single_zero])
    (fun _ _ _ hx hy => by rw [v.initialForm_add hx hy, single_add])
    (by rw [v.initialForm_one, one_def])
    (fun _ _ _ _ hx hy => by rw [v.initialForm_mul hx hy, single_mul_single])

private theorem coaction_initialForm (hx : v x ≤ d) :
    v.coaction (v.initialForm d x) = single d (v.initialForm d x) := by
  rw [coaction, gradedLift_initialForm _ _ _ _ _ _ hx]

/-- Grading on the associated graded ring. -/
def grading : Grading Γ v.AssociatedGraded where
  coaction := v.coaction
  homogeneous_induction P hom add z := by
    induction z using v.graded_induction with
    | initialForm d x hx => exact hom d _ (v.coaction_initialForm hx)
    | add _ _ i j => exact add _ _ i j

@[simp] theorem hasDegree_initialForm (d : Γ) (x : A) : v.grading.HasDegree d (v.initialForm d x) := by
  by_cases h : v x = d
  · exact ⟨v.coaction_initialForm h.le⟩
  · rw [v.initialForm_eq_zero.mpr h]
    exact v.grading.hasDegree_zero _

theorem exists_initialForm {z : v.AssociatedGraded} (hz : v.grading.HasDegree d z) :
    ∃ x, v x ≤ d ∧ v.initialForm d x = z := by
  rw [← hz.proj_eq]
  clear hz
  induction z using v.graded_induction with
  | initialForm e x hx =>
    obtain rfl | h := eq_or_ne e d
    · exact ⟨x, hx, (v.hasDegree_initialForm _ x).proj_eq.symm⟩
    · rw [(v.hasDegree_initialForm _ x).proj_eq_zero h]
      exact ⟨0, by simp, v.initialForm_zero _⟩
  | add _ _ ih jh =>
    obtain ⟨x, hx, h⟩ := ih
    obtain ⟨y, hy, j⟩ := jh
    exact ⟨x + y, v.map_add_le hx hy, by rw [v.initialForm_add hx hy, h, j, map_add]⟩

/-! ## Calculations -/

@[simp] theorem initialForm_neg (d : Γ) (x : A) : v.initialForm d (-x) = -v.initialForm d x := by
  by_cases h : v x = d
  · rw [eq_neg_iff_add_eq_zero, ← v.initialForm_add (by simpa using h.le) h.le]
    simp
  · have h' : v (-x) ≠ d := by simpa using h
    rw [v.initialForm_eq_zero.mpr h', v.initialForm_eq_zero.mpr h, neg_zero]

theorem initialForm_sub (hx : v x ≤ d) (hy : v y ≤ d) :
    v.initialForm d (x - y) = v.initialForm d x - v.initialForm d y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, v.initialForm_add hx (by simpa using hy), v.initialForm_neg]

theorem initialForm_eq_initialForm (hx : v x ≤ d) (hy : v y ≤ d) :
    v.initialForm d x = v.initialForm d y ↔ v (x - y) < d := by
  rw [← sub_eq_zero, ← v.initialForm_sub hx hy, v.initialForm_eq_zero]
  exact ⟨lt_of_le_of_ne (v.map_sub_le hx hy), ne_of_lt⟩

theorem initialForm_sum {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, v (f i) ≤ d) :
    v.initialForm d (∑ i ∈ s, f i) = ∑ i ∈ s, v.initialForm d (f i) := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
    have hs : ∀ j ∈ s, v (f j) ≤ d := fun j hj => h j (by simp [hj])
    rw [Finset.sum_cons, Finset.sum_cons, v.initialForm_add (h i (by simp)) (v.map_sum_le hs), ih hs]

theorem initialForm_sum_ne_zero {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, v (f i) ≤ d) :
    ∑ i ∈ s, v.initialForm d (f i) ≠ 0 ↔ v (∑ i ∈ s, f i) = d := by
  rw [← v.initialForm_sum h, v.initialForm_ne_zero]

theorem initialForm_prod {ι : Type*} {s : Finset ι} {f : ι → A} {w : ι → Γ}
    (h : ∀ i ∈ s, v (f i) ≤ w i) :
    v.initialForm (∑ i ∈ s, w i) (∏ i ∈ s, f i) = ∏ i ∈ s, v.initialForm (w i) (f i) := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
    have hs : ∀ j ∈ s, v (f j) ≤ w j := fun j hj => h j (by simp [hj])
    rw [Finset.sum_cons, Finset.prod_cons, Finset.prod_cons, v.initialForm_mul (h i (by simp)) _, ih hs]
    rw [v.map_prod, WithBot.coe_sum]
    exact Finset.sum_le_sum hs

theorem initialForm_pow (hx : v x ≤ d) (n : ℕ) :
    v.initialForm (n • d) (x ^ n) = v.initialForm d x ^ n := by
  simpa using v.initialForm_prod (s := Finset.range n) (f := fun _ => x) (w := fun _ => d)
    (fun _ _ => hx)

/-! ## Symbol -/

/-- The initial form at degree `v.value x`, zero if `v x = ⊥`. -/
def principalSymbol : A →*₀ v.AssociatedGraded where
  toFun x := v.initialForm (v.value x) x
  map_zero' := v.initialForm_zero _
  map_one' := by rw [v.value_one, v.initialForm_one]
  map_mul' x y := by
    rw [← v.initialForm_mul (v.le_value x) (v.le_value y)]
    by_cases h : v (x * y) = ⊥
    · exact (v.initialForm_eq_zero.mpr (by rw [h]; exact Ne.symm WithBot.coe_ne_bot)).trans
        (v.initialForm_eq_zero.mpr (by rw [h]; exact Ne.symm WithBot.coe_ne_bot)).symm
    · rw [v.map_mul, WithBot.add_eq_bot, not_or] at h
      rw [v.value_mul_of_ne_bot h.1 h.2]

@[simp] theorem initialForm_value (x : A) : v.initialForm (v.value x) x = v.principalSymbol x := by rfl

theorem initialForm_eq_principalSymbol (h : v x = d) : v.initialForm d x = v.principalSymbol x := by
  rw [← v.value_eq h, v.initialForm_value]

theorem initialForm_eq_if (d : Γ) (x : A) :
    v.initialForm d x = if v x = d then v.principalSymbol x else 0 := by
  split
  · exact v.initialForm_eq_principalSymbol ‹_›
  · exact v.initialForm_eq_zero.mpr ‹_›

@[simp] theorem principalSymbol_eq_zero : v.principalSymbol x = 0 ↔ v x = ⊥ := by
  rw [← v.initialForm_value, v.initialForm_eq_zero]
  constructor
  · intro h
    by_contra hn
    exact h (v.eq_value_of_ne_bot hn)
  · intro h he
    exact WithBot.coe_ne_bot (he.symm.trans h)

theorem principalSymbol_ne_zero [v.Faithful] (hx : x ≠ 0) : v.principalSymbol x ≠ 0 :=
  v.principalSymbol_eq_zero.not.mpr (v.ne_bot hx)

@[simp] theorem hasDegree_principalSymbol (x : A) :
    v.grading.HasDegree (v.value x) (v.principalSymbol x) := by
  rw [← v.initialForm_value]; exact v.hasDegree_initialForm _ _

@[simp] theorem isHomogeneous_principalSymbol (x : A) :
    v.grading.IsHomogeneous (v.principalSymbol x) :=
  (v.hasDegree_principalSymbol x).isHomogeneous

theorem exists_principalSymbol_of_ne_zero {z : v.AssociatedGraded}
    (hz : v.grading.HasDegree d z) (hne : z ≠ 0) :
    ∃ x, v x = d ∧ v.principalSymbol x = z := by
  obtain ⟨x, _, rfl⟩ := v.exists_initialForm hz
  have hx := v.initialForm_ne_zero.mp hne
  exact ⟨x, hx, (v.initialForm_eq_principalSymbol hx).symm⟩

theorem exists_principalSymbol {z : v.AssociatedGraded} (hz : v.grading.IsHomogeneous z) :
    ∃ x, v.principalSymbol x = z := by
  by_cases h : z = 0
  · exact ⟨0, by rw [map_zero, h]⟩
  obtain ⟨_, hd⟩ := hz
  obtain ⟨x, _, hx⟩ := v.exists_principalSymbol_of_ne_zero hd h
  exact ⟨x, hx⟩

/-- Symbol induction. -/

theorem principalSymbol_induction {motive : v.AssociatedGraded → Prop} (z : v.AssociatedGraded)
    (principalSymbol : ∀ x, motive (v.principalSymbol x))
    (add : ∀ z t, motive z → motive t → motive (z + t)) : motive z := by
  refine v.grading.induction z ?_ add
  intro _ x hx
  obtain ⟨x, rfl⟩ := v.exists_principalSymbol hx.isHomogeneous
  exact principalSymbol x

instance : IsDomain v.AssociatedGraded := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  constructor
  · refine v.grading.noZeroDivisors ?_
    intro z t hz ht
    obtain ⟨x, rfl⟩ := v.exists_principalSymbol hz
    obtain ⟨y, rfl⟩ := v.exists_principalSymbol ht
    rw [← map_mul]
    simp only [Ne, v.principalSymbol_eq_zero, v.map_mul, WithBot.add_eq_bot, not_or]
    exact fun hx hy => ⟨hx, hy⟩
  · exact ⟨1, 0, by rw [← v.initialForm_one]; exact v.initialForm_ne_zero.mpr v.map_one⟩

@[simp] theorem principalSymbol_neg (x : A) : v.principalSymbol (-x) = -v.principalSymbol x := by
  rw [← v.initialForm_value, v.value_neg, v.initialForm_neg, v.initialForm_value]

theorem val_eq_of_principalSymbol_eq (h : v.principalSymbol x = v.principalSymbol y) : v x = v y := by
  by_cases hx : v.principalSymbol x = 0
  · rw [v.principalSymbol_eq_zero.mp hx, v.principalSymbol_eq_zero.mp (h.symm.trans hx)]
  · have hy : v.principalSymbol y ≠ 0 := h ▸ hx
    have he := (v.hasDegree_principalSymbol x).unique (h.symm ▸ v.hasDegree_principalSymbol y) hx
    rw [v.eq_value_of_ne_bot (v.principalSymbol_eq_zero.not.mp hx),
      v.eq_value_of_ne_bot (v.principalSymbol_eq_zero.not.mp hy), he]

theorem principalSymbol_eq_of_sub_lt (h : v (x - y) < v x) : v.principalSymbol x = v.principalSymbol y := by
  have h' : v y = v x := v.map_eq_of_sub_lt (by rwa [v.map_sub_swap])
  have hx := v.eq_value_of_ne_bot (bot_lt_of_lt h).ne'
  have hy := h'.trans hx
  rw [← v.initialForm_eq_principalSymbol hx, ← v.initialForm_eq_principalSymbol hy,
    v.initialForm_eq_initialForm hx.le hy.le]
  exact h.trans_eq hx

theorem principalSymbol_eq_principalSymbol (hx : v x ≠ ⊥) :
    v.principalSymbol x = v.principalSymbol y ↔ v (x - y) < v x := by
  refine ⟨fun h => ?_, v.principalSymbol_eq_of_sub_lt⟩
  have hx := v.eq_value_of_ne_bot hx
  have hy := (v.val_eq_of_principalSymbol_eq h).symm.trans hx
  rw [← v.initialForm_eq_principalSymbol hx, ← v.initialForm_eq_principalSymbol hy,
    v.initialForm_eq_initialForm hx.le hy.le] at h
  exact h.trans_eq hx.symm

section
variable {K : Type*} [Field K] (w : LogValuation K Γ)

/-- Nonzero homogeneous elements are units for a valued field. -/
theorem isUnit_of_isHomogeneous {z : w.AssociatedGraded} (hz : w.grading.IsHomogeneous z)
    (hne : z ≠ 0) : IsUnit z := by
  obtain ⟨x, rfl⟩ := w.exists_principalSymbol hz
  have hx : x ≠ 0 := by simpa using hne
  exact (isUnit_iff_ne_zero.mpr hx).map w.principalSymbol

end

/-! ## Characteristic -/

theorem initialForm_natCast (n : ℕ) : v.initialForm 0 (n : A) = n := by
  suffices v (n : A) ≤ 0 ∧ v.initialForm 0 (n : A) = n from this.2
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact ⟨v.map_add_le ih.1 v.map_one.le,
      by rw [v.initialForm_add ih.1 v.map_one.le, ih.2, v.initialForm_one]⟩

instance (p : ℕ) [CharP A p] [Fact p.Prime] : CharP v.AssociatedGraded p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  rw [← v.initialForm_natCast, CharP.cast_eq_zero, v.initialForm_zero]

/-! ## Base field algebra -/

/-- A wrapper to keep the algebra map abstract under instance reduction. -/
def gradedCast (x : A) : v.AssociatedGraded := v.initialForm 0 x

theorem gradedCast_eq (x : A) : v.gradedCast x = v.initialForm 0 x := by rfl

variable {k : Type*} [Field k] [Algebra k A] [v.Trivial k]

instance (priority := 800) : Algebra k v.AssociatedGraded :=
  RingHom.toAlgebra
    { toFun := fun c => v.gradedCast (algebraMap _ _ c)
      map_one' := by rw [map_one, gradedCast_eq, v.initialForm_one]
      map_zero' := by rw [map_zero, gradedCast_eq, v.initialForm_zero]
      map_add' := fun c c' => by
        simp only [gradedCast_eq, map_add]
        exact v.initialForm_add (v.trivial_le _) (v.trivial_le _)
      map_mul' := fun c c' => by
        simp only [gradedCast_eq, map_mul]
        rw [← v.initialForm_mul (v.trivial_le c) (v.trivial_le c'), add_zero] }

@[simp] theorem initialForm_algebraMap (c : k) :
    v.initialForm 0 (algebraMap k A c) = algebraMap k v.AssociatedGraded c := by rfl

@[simp] theorem principalSymbol_algebraMap (c : k) :
    v.principalSymbol (algebraMap k A c) = algebraMap k v.AssociatedGraded c := by
  rw [← v.initialForm_value, v.value_algebraMap, v.initialForm_algebraMap]

theorem principalSymbol_smul (c : k) (x : A) : v.principalSymbol (c • x) = c • v.principalSymbol x := by
  rw [Algebra.smul_def, map_mul, principalSymbol_algebraMap, Algebra.smul_def]

theorem initialForm_smul (d : Γ) (c : k) (x : A) : v.initialForm d (c • x) = c • v.initialForm d x := by
  by_cases h : c = 0
  · simp [h]
  rw [v.initialForm_eq_if, v.initialForm_eq_if, v.map_smul h]
  split
  · exact v.principalSymbol_smul c x
  · rw [smul_zero]

instance : v.grading.DegreeZeroScalars k where
  hasDegree c := by rw [← v.initialForm_algebraMap]; exact v.hasDegree_initialForm ..

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.AssociatedGraded


-- >>> OAI.RingTheory.LogValuation.Chain
section
/-!
# Length of an increasing chain of log valuations

Suppose each successive increase is witnessed on an element whose value never
changes again. Such elements are algebraically independent over the base field.
The proof adjoins them in order, using the Gauss formula for the polynomial
algebra at each step. This gives a lower bound on the transcendence degree
even after mapping the ring to another algebra, provided the last valuation
vanishes on the kernel of the map.
-/

namespace OAI.RingTheory.LogValuation

universe u v

open Polynomial

variable {K S : Type u} [Field K] [CommRing S] [Algebra K S]
variable {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private lemma horner {R : Type u} [Semiring R] {motive : R[X] → Prop} (p : R[X])
    (zero : motive 0) (step : ∀ P a, motive P → motive (X * P + C a)) : motive p := by
  induction p using (InvImage.wf degree wellFounded_lt).induction with
  | h p ih =>
    by_cases hp : p = 0
    · exact hp.symm ▸ zero
    rw [← p.X_mul_divX_add]
    exact step _ _ (ih _ (degree_divX_lt hp))

/-- Horner step: if the constant term has the same valuation at two points,
and the value of the variable increased strictly, then there can be no cancellation against
a multiple of the variable at the second point. -/
private lemma horner_gauss {v w : LogValuation S Γ} (h : v ≤ w) {x a : S}
    (hx : v x < w x) (ha : v a = w a) (b : S) :
    w (x * b + a) = max (w x + w b) (w a) := by
  rw [← w.map_mul]
  apply le_antisymm (w.map_add _ _)
  by_cases e : w (x * b) = w a
  · rw [e, max_self]
    by_cases hb : w b = ⊥
    · rw [← e, w.map_mul, hb, WithBot.add_bot]
      exact bot_le
    have hlt : v (x * b) < v a := by
      rw [ha, ← e, w.map_mul, v.map_mul]
      exact lt_of_le_of_lt (add_le_add le_rfl (h _)) (WithBot.add_lt_add_right hb hx)
    rw [← ha, ← v.map_add_eq_of_lt_right hlt]
    exact h _
  · exact (w.map_add_of_distinct_val e).ge

private lemma stable_polynomial {v w z : LogValuation S Γ} (hvw : v ≤ w) (hwz : w ≤ z)
    {x : S} (hx : v x < w x) (hxz : w x = z x)
    {R : Type u} [CommRing R] [Algebra K R] (f : R →ₐ[K] S)
    (h : ∀ a, v (f a) = z (f a) ∧ (z (f a) = ⊥ → a = 0))
    (p : R[X]) :
    w (aevalTower f x p) = z (aevalTower f x p) ∧ (z (aevalTower f x p) = ⊥ → p = 0) := by
  have hx' : v x < z x := hx.trans_eq hxz
  induction p using horner with
  | zero => simp
  | step p a ih =>
    have ha : v (f a) = w (f a) :=
      le_antisymm (hvw _) ((hwz _).trans (h a).1.ge)
    rw [map_add, map_mul, aevalTower_X, aevalTower_C, horner_gauss hvw hx ha,
      horner_gauss (hvw.trans hwz) hx' (h a).1, hxz, ih.1, ← ha, (h a).1]
    refine ⟨rfl, fun hbot => ?_⟩
    obtain ⟨hs, ha⟩ := max_eq_bot.mp hbot
    have hp := (WithBot.add_eq_bot.mp hs).resolve_left (ne_bot_of_gt hx')
    simp [ih.2 hp, (h a).2 ha]

private lemma field_stable {v z : LogValuation K Γ} (h : v ≤ z) (a : K) :
    v a = z a ∧ (z a = ⊥ → a = 0) := by
  refine ⟨?_, z.eq_bot_iff.mp⟩
  by_cases ha : a = 0
  · simp [ha]
  refine le_antisymm (h _) ((WithBot.add_le_add_iff_right (v.ne_bot (inv_ne_zero ha))).mp ?_)
  calc
    _ ≤ z a + z a⁻¹ := add_le_add le_rfl (h _)
    _ = _ := by rw [← z.map_mul, ← v.map_mul, mul_inv_cancel₀ ha, v.map_one, z.map_one]

/-- A chain with persistent witnesses of strict increase has length at most
the transcendence degree of `R` if the last valuation sends the kernel
of `ψ` to `⊥`. -/
theorem chain_length_le_trdeg {R : Type u} [CommRing R] [Algebra K R]
    (n : ℕ) (ν : ℕ → LogValuation S Γ)
    (hν : ∀ i < n, ν i ≤ ν (i + 1))
    (hstep : ∀ i < n, ∃ t, ν i t < ν (i + 1) t ∧ ν (i + 1) t = ν n t)
    (ψ : S →ₐ[K] R) (hψ : ∀ t, ψ t = 0 → ν n t = ⊥) :
    (n : Cardinal) ≤ Algebra.trdeg K R := by
  have hle (i : ℕ) (hi : i ≤ n) : ν i ≤ ν n := by
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (hν i hi).trans ih
  -- After i steps we have already accumulated i variables,
  -- stably through to the final valuation.
  have grow (i : ℕ) (hi : i ≤ n) :
      ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra K A)
        (f : A →ₐ[K] S), Algebra.trdeg K A = i ∧
        ∀ a, ν i (f a) = ν n (f a) ∧ (ν n (f a) = ⊥ → a = 0) := by
    induction i with
    | zero =>
      exact ⟨K, _, inferInstance, _, Algebra.ofId K S, by rw [trdeg_eq_zero, Nat.cast_zero],
        field_stable (LogValuation.comap_mono (algebraMap K S) (hle 0 hi))⟩
    | succ i ih =>
      obtain ⟨A, _, _, _, f, htd, hf⟩ := ih (by omega)
      obtain ⟨x, hx, hx'⟩ := hstep i hi
      refine ⟨A[X], _, inferInstance, _, aevalTower f x, ?_,
        stable_polynomial (hν i hi) (hle _ hi) hx hx' f hf⟩
      rw [← trdeg_add_eq K A, trdeg_of_isDomain, htd, Nat.cast_succ]
  obtain ⟨A, _, _, _, f, htd, hf⟩ := grow n le_rfl
  rw [← htd]
  exact trdeg_le_of_injective (ψ.comp f)
    ((injective_iff_map_eq_zero _).mpr fun a ha => (hf a).2 (hψ _ ha))

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.Chain


-- >>> OAI.RingTheory.LogValuation.Extension
section
/-!
# Extending valuations

* `exists_subring_with_center` supplies a valuation with a specified center.
* `ofSubring` represents a valuation ring as a log valuation
  surjecting onto its additive value group (with bottom element).
* `LogValuation.exists_extension` extends a log valuation, with divisible group,
  to an algebraic extension of fields (keeping the same target).
-/

section

open OAI.RingTheory

variable {K L Γ Δ : Type*}
  [Field K] [Field L]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

namespace OAI.RingTheory.LogValuation

section

open ValuationSubring

open IsLocalRing

/-- Existence of a valuation subring with prescribed center. -/
theorem exists_subring_with_center {A : Type*} [CommRing A] (f : A →+* K)
    (P : Ideal A) [P.IsPrime] (h : RingHom.ker f ≤ P) :
    ∃ S : ValuationSubring K, (∀ x, f x ∈ S) ∧ (∀ x, f x ∈ S.nonunits ↔ x ∈ P) := by
  have hu : ∀ y : P.primeCompl, IsUnit (f y) :=
    fun y => isUnit_iff_ne_zero.mpr fun hy => y.property (h (RingHom.mem_ker.mpr hy))
  let g : Localization.AtPrime P →+* K := IsLocalization.lift hu
  have hfg (x) : g (algebraMap A _ x) = f x := IsLocalization.lift_eq hu _
  obtain ⟨S, hg, hg'⟩ := exists_factor_valuationRing g
  let φ : Localization.AtPrime P →+* S := g.codRestrict S hg
  have hφ : IsLocalHom φ := hg'
  refine ⟨S, fun x => hfg x ▸ (hg _ : g _ ∈ S), fun x => ?_⟩
  rw [← hfg]
  change ((φ _ : S) : K) ∈ S.nonunits ↔ _
  rw [coe_mem_nonunits_iff, ← IsLocalization.AtPrime.to_map_mem_maximal_iff
        (Localization.AtPrime P) P x]
  simp [mem_maximalIdeal]

/-- Extension of a valuation ring to an arbitrary field extension. -/
theorem exists_subring_extension (R : ValuationSubring K) (f : K →+* L) :
    ∃ S : ValuationSubring L, S.comap f = R := by
  obtain ⟨S, h, h'⟩ := exists_subring_with_center (f.comp R.subtype) (maximalIdeal R)
    (by
      have h : Function.Injective (f.comp R.subtype) := f.injective.comp R.subtype_injective
      rw [RingHom.injective_iff_ker_eq_bot] at h
      rw [h]; exact bot_le)
  refine ⟨S, ValuationSubring.ext _ _ fun x => ⟨fun hx => ?_, fun hR => h ⟨x, hR⟩⟩⟩
  by_contra hxR
  have hinv := R.inv_mem_nonunits_iff.mpr (Or.inr hxR)
  obtain ⟨hx', hx''⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hinv
  have hf : f x⁻¹ ∈ S.nonunits := (h' _).mpr hx''
  rw [map_inv₀, inv_mem_nonunits_iff] at hf
  have heq := f.injective ((hf.resolve_right (not_not.mpr hx)).trans (map_zero f).symm)
  exact hxR (heq ▸ R.zero_mem)

/-- Log valuation associated to a valuation ring, surjecting onto the
value group (with bottom). -/
noncomputable def ofSubring (S : ValuationSubring K) :
    LogValuation K (Additive S.ValueGroupˣ) :=
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  LogValuation.ofValuation (S.valuation.map ⟨e.toMonoidWithZeroHom, OrderHomClass.monotone e⟩)

theorem ofSubring_surjective (S : ValuationSubring K) :
    Function.Surjective (ofSubring S) :=
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  e.toEquiv.surjective.comp S.valuation_surjective

theorem ofSubring_le_zero_iff (S : ValuationSubring K) (x : K) :
    ofSubring S x ≤ 0 ↔ x ∈ S := by
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  change e (S.valuation x) ≤ 1 ↔ _
  rw [← map_one e, map_le_map_iff, S.valuation_le_one_iff]

theorem ofSubring_lt_zero_iff (S : ValuationSubring K) (x : K) :
    ofSubring S x < 0 ↔ x ∈ S.nonunits := by
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  change e (S.valuation x) < 1 ↔ _
  rw [← map_one e, map_lt_map_iff]
  rfl

end

/-- If a finite sum drops in value, two terms tie at the maximum. -/
theorem exists_max_tie {A ι : Type*} [CommRing A] [LinearOrder ι]
    (v : LogValuation A Γ) {s : Finset ι} {f : ι → A}
    (h : ∃ k ∈ s, v (∑ i ∈ s, f i) < v (f k)) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ v (f i) = v (f j) ∧ ∀ k ∈ s, v (f k) ≤ v (f i) := by
  obtain ⟨k, hk, hlt⟩ := h
  obtain ⟨i, hi, hi'⟩ := s.exists_max_image (fun x => v (f x)) ⟨k, hk⟩
  have hni : ¬ ∀ j ∈ s, j ≠ i → v (f j) < v (f i) :=
    fun h => (hlt.trans_le (hi' k hk)).ne (v.map_sum_eq_of_lt hi h)
  push Not at hni
  obtain ⟨j, hj, hji, hj'⟩ := hni
  rcases lt_or_gt_of_ne hji with h | h
  · exact ⟨j, hj, i, hi, h, le_antisymm (hi' _ hj) hj', fun _ hk => (hi' _ hk).trans hj'⟩
  · exact ⟨i, hi, j, hj, h, le_antisymm hj' (hi' _ hj), hi'⟩

open Polynomial

variable [Algebra K L]

/-- A root's value is commensurable with base values, with denominator at
most the degree. -/
theorem exists_nsmul_value_of_root (w : LogValuation L Δ) {p : K[X]} (hp : p ≠ 0)
    {x : L} (hx : x ≠ 0) (h : aeval x p = 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ p.natDegree ∧
      ∃ y : K, y ≠ 0 ∧ n • w.value x = w.value (algebraMap K L y) := by
  rw [aeval_def, eval₂_eq_sum, sum_def] at h
  have hc {i} (hi : i ∈ p.support) : algebraMap K L (p.coeff i) ≠ 0 :=
    ((map_ne_zero_iff _ (RingHom.injective _)).mpr (mem_support_iff.mp hi))
  obtain ⟨i, hi, j, hj, hij, heq, -⟩ := w.exists_max_tie (s := p.support)
    (f := fun i => algebraMap K L (p.coeff i) * x ^ i) (by
      obtain ⟨k, hk⟩ := support_nonempty.mpr hp
      refine ⟨k, hk, ?_⟩
      rw [h, w.map_zero]
      exact bot_lt_iff_ne_bot.mpr (w.ne_bot (mul_ne_zero (hc hk) (pow_ne_zero _ hx))))
  have heq' := congrArg (·.unbotD 0) heq
  change w.value _ = w.value _ at heq'
  rw [w.value_mul (hc hi) (pow_ne_zero _ hx), w.value_mul (hc hj) (pow_ne_zero _ hx),
      w.value_pow, w.value_pow] at heq'
  refine ⟨j - i, Nat.sub_pos_of_lt hij, (Nat.sub_le ..).trans (le_natDegree_of_mem_supp _ hj),
          p.coeff i / p.coeff j, div_ne_zero (mem_support_iff.mp hi) (mem_support_iff.mp hj), ?_⟩
  rw [map_div₀, w.value_div (hc hi) (hc hj), sub_nsmul _ hij.le, ← sub_eq_add_neg,
      sub_eq_sub_iff_add_eq_add]
  rw [add_comm, ← heq']

/-- In an algebraic extension, base values contain some positive multiple
of each value. -/
theorem exists_nsmul_value_of_isAlgebraic (w : LogValuation L Δ)
    {x : L} (h : IsAlgebraic K x) :
    ∃ n : ℕ, 0 < n ∧ ∃ y : K, y ≠ 0 ∧ n • w.value x = w.value (algebraMap K L y) := by
  by_cases hx : x = 0
  · exact ⟨1, Nat.one_pos, 1, one_ne_zero, by simp [hx]⟩
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨n, hn, -, hy⟩ := w.exists_nsmul_value_of_root hp hx hp'
  exact ⟨n, hn, hy⟩

variable [Module ℚ Γ]

/-- Two valuations with the same valuation ring: if the first values
(`w`) fill their target up to torsion and the second target is divisible,
there is an ordered embedding taking one to the other. -/
theorem exists_embedding_of_span (w : LogValuation K Δ) (v : LogValuation K Γ)
    (hsame : ∀ x, w x ≤ 0 ↔ v x ≤ 0)
    (hspan : ∀ a : Δ, ∃ n : ℕ, 0 < n ∧ ∃ x : K, x ≠ 0 ∧ n • a = w.value x) :
    ∃ e : Δ →+o Γ, StrictMono e ∧ w.map e = v := by
  let R (a : Δ) (b : Γ) :=
    ∃ n : ℕ, 0 < n ∧ ∃ x : K, x ≠ 0 ∧ n • a = w.value x ∧ n • b = v.value x
  have sub {a b c d} : R a b → R c d → R (a - c) (b - d) := by
    rintro ⟨m, hm, x, hx, hxw, hxv⟩ ⟨n, hn, y, hy, hyw, hyv⟩
    have hx' := pow_ne_zero n hx
    have hy' := pow_ne_zero m hy
    refine ⟨m * n, mul_pos hm hn, x ^ n / y ^ m, div_ne_zero hx' hy', ?_, ?_⟩
    · rw [w.value_div hx' hy', w.value_pow, w.value_pow, ← hxw, ← hyw,
          nsmul_sub, smul_smul, smul_smul, mul_comm n m]
    · rw [v.value_div hx' hy', v.value_pow, v.value_pow, ← hxv, ← hyv,
          nsmul_sub, smul_smul, smul_smul, mul_comm n m]
  have le {a b c d} (hab : R a b) (hcd : R c d) : b ≤ d ↔ a ≤ c := by
    obtain ⟨n, hn, x, hx, hxw, hxv⟩ := sub hab hcd
    specialize hsame x
    rw [w.eq_value hx, v.eq_value hx, ← WithBot.coe_zero, ← WithBot.coe_zero,
        WithBot.coe_le_coe, WithBot.coe_le_coe, ← hxw, ← hxv] at hsame
    simpa only [nsmul_nonpos_iff hn.ne', sub_nonpos] using hsame.symm
  have uniq {a b c} (hab : R a b) (hac : R a c) : b = c :=
    le_antisymm ((le hab hac).mpr le_rfl) ((le hac hab).mpr le_rfl)
  have total (a) : ∃ b, R a b := by
    obtain ⟨n, hn, x, hx, hxw⟩ := hspan a
    exact ⟨(n : ℚ)⁻¹ • v.value x, n, hn, x, hx, hxw, by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]⟩
  choose f hf using total
  have hlt : StrictMono f := fun a b hab =>
    not_le.mp ((le (hf b) (hf a)).not.mpr (not_le.mpr hab))
  let e : Δ →+o Γ :=
    ⟨.ofMapSub f (fun x y => uniq (hf _) (sub (hf x) (hf y))), hlt.monotone⟩
  refine ⟨e, hlt, LogValuation.ext fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [map_apply, v.eq_value hx, w.eq_value hx, WithBot.map_coe, WithBot.coe_eq_coe]
  exact uniq (hf _) ⟨1, Nat.one_pos, x, hx, one_smul .., one_smul ..⟩

/-- Normalization of any extension valuation ring in an algebraic extension. -/
theorem exists_extension_of_ring (v : LogValuation K Γ) [Algebra.IsAlgebraic K L]
    (S : ValuationSubring L)
    (h : S.comap (algebraMap K L) = v.toValuation.valuationSubring) :
    ∃ w : LogValuation L Γ, w.comap (algebraMap K L) = v ∧
      w.toValuation.valuationSubring = S := by
  obtain ⟨e, he, heq⟩ := ((ofSubring S).comap (algebraMap K L)).exists_embedding_of_span v
    (fun x => by
      rw [comap_apply, (ofSubring_le_zero_iff S), ← ValuationSubring.mem_comap, h]
      rfl)
    (fun a => by
      obtain ⟨x, hx⟩ := ofSubring_surjective S a
      rw [← (ofSubring S).value_eq hx]
      exact (ofSubring S).exists_nsmul_value_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic (R := K) x))
  refine ⟨(ofSubring S).map e, heq, ValuationSubring.ext _ _ fun x => ?_⟩
  change ((ofSubring S).map e) x ≤ 0 ↔ _
  rw [← ofSubring_le_zero_iff S]
  simpa only [map_apply, WithBot.map_zero, map_zero, WithBot.coe_zero] using
    (he.withBot_map.le_iff_le (a := ofSubring S x) (b := 0))

/-- Extension with the same value target in an algebraic extension. -/
theorem exists_extension (v : LogValuation K Γ) (L : Type*) [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] :
    ∃ w : LogValuation L Γ, w.comap (algebraMap K L) = v := by
  obtain ⟨S, hS⟩ := exists_subring_extension v.toValuation.valuationSubring (algebraMap K L)
  obtain ⟨w, hw, -⟩ := v.exists_extension_of_ring S hS
  exact ⟨w, hw⟩

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.Extension

-- >>> OAI.RingTheory.LogValuation.Gauss
section
/-!
# Weighted Gauss valuations

For a log valuation `v`, `v.gauss g` is its Gauss extension to polynomials,
assigning weight `g` to the variable. `v.mvGauss g` does the same for
multivariate polynomials. More generally, `v.monoidGauss w` concerns an additive
monoid algebra (with `UniqueSums`) with weights given by an additive map.
Weights are group-valued; the coefficient-ring valuation need not be faithful.

For the univariate and multivariate versions we express the universal property:
this is the **greatest** valuation bounded by `v` on coefficients and by
the given weights on variables (`le_gauss_iff`, `le_mvGauss_iff`).

The `UniqueSums` strategy is analogous to Mathlib's
`Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors`.
-/

section

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A B k M Γ Δ : Type*}
  [CommRing A] [CommRing B] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  (v : LogValuation A Γ) {b : WithBot Γ}

section Monoid

open AddMonoidAlgebra

variable [AddCommMonoid M] (w : M →+ Γ)

namespace MonoidGauss

/-- Maximum of the weighted values of the coefficients, with empty maximum equal to bottom. -/
def weightedSup (p : AddMonoidAlgebra A M) : WithBot Γ :=
  p.coeff.support.sup fun i => v (p.coeff i) + ↑(w i)

variable {p : AddMonoidAlgebra A M}

theorem term_le (p : AddMonoidAlgebra A M) (i : M) :
    v (p.coeff i) + ↑(w i) ≤ weightedSup v w p := by
  by_cases h : i ∈ p.coeff.support
  · exact Finset.le_sup (f := fun i => v (p.coeff i) + ↑(w i)) h
  · simp [Finsupp.notMem_support_iff.mp h]

theorem exists_term_eq_weightedSup (hp : p ≠ 0) :
    ∃ i ∈ p.coeff.support, v (p.coeff i) + ↑(w i) = weightedSup v w p := by
  have hn := Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hp)
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup _ hn (fun i => v (p.coeff i) + ↑(w i))
  exact ⟨i, hi, h.symm⟩

theorem le_of_terms (h : ∀ i, v (p.coeff i) + ↑(w i) ≤ b) :
    weightedSup v w p ≤ b :=
  Finset.sup_le fun i _ => h i

theorem weightedSup_single (i : M) (x : A) :
    weightedSup v w (single i x) = v x + ↑(w i) := by
  classical
  apply le_antisymm
  · refine le_of_terms _ _ fun j => ?_
    rw [coeff_single, Finsupp.single_apply]
    split
    · subst j; exact le_rfl
    · simp
  · simpa using term_le v w (single i x) i

theorem weightedSup_zero : weightedSup v w 0 = ⊥ := by
  simp [weightedSup]

theorem map_sum_shift_le {ι : Type*} {f : ι → A} {s : Finset ι} {g : WithBot Γ}
    (h : ∀ i ∈ s, v (f i) + g ≤ b) : v (∑ i ∈ s, f i) + g ≤ b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (add_le_add_left (v.map_add _ _) _).trans ?_
    rw [← max_add_add_right]
    exact max_le (h _ (Finset.mem_insert_self ..))
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

theorem mul_term (p q : AddMonoidAlgebra A M) {i j t : M} (h : i + j = t) :
    v (p.coeff i * q.coeff j) + ↑(w t) =
      (v (p.coeff i) + ↑(w i)) + (v (q.coeff j) + ↑(w j)) := by
  rw [← h, v.map_mul, map_add, WithBot.coe_add, add_add_add_comm]

-- A coefficient witnessing multiplicativity: a degree with unique decomposition
-- into two degrees attaining the respective maxima.
theorem weightedSup_mul [UniqueSums M] (p q : AddMonoidAlgebra A M) :
    weightedSup v w (p * q) = weightedSup v w p + weightedSup v w q := by
  classical
  apply le_antisymm
  · refine le_of_terms _ _ fun t => ?_
    rw [coeff_mul]
    unfold Finsupp.sum
    refine map_sum_shift_le v fun i _ => map_sum_shift_le v fun j _ => ?_
    dsimp only
    split
    · next h =>
        rw [mul_term v w p q h]
        exact add_le_add (term_le ..) (term_le ..)
    · simp
  by_cases hb : weightedSup v w p + weightedSup v w q = ⊥
  · exact hb.le.trans bot_le
  obtain ⟨hp, hq⟩ := WithBot.add_ne_bot.mp hb
  let top (r : AddMonoidAlgebra A M) := r.coeff.support.filter
    fun i => v (r.coeff i) + ↑(w i) = weightedSup v w r
  have ne {r : AddMonoidAlgebra A M} (hr : weightedSup v w r ≠ ⊥) :
      (top r).Nonempty := by
    have hr' : r ≠ 0 := fun h => hr (h ▸ weightedSup_zero ..)
    obtain ⟨i, hi⟩ := exists_term_eq_weightedSup v w hr'
    exact ⟨i, Finset.mem_filter.mpr hi⟩
  obtain ⟨a, ha, b, hb', hu⟩ := UniqueSums.uniqueAdd_of_nonempty (ne hp) (ne hq)
  obtain ⟨haMem, haEq⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbMem, hbEq⟩ := Finset.mem_filter.mp hb'
  have he := mul_term v w p q (rfl : a + b = _)
  rw [haEq, hbEq] at he
  have hc : v ((p * q).coeff (a + b)) = v (p.coeff a * q.coeff b) := by
    simp only [coeff_mul, Finsupp.sum]
    rw [← Finset.sum_product']
    refine (v.map_sum_eq_of_lt (j := (a, b)) (Finset.mem_product.mpr ⟨haMem, hbMem⟩) ?_).trans ?_
    · rintro ⟨i, j⟩ hij hne
      dsimp only
      rw [ite_eq_left rfl]
      apply (WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot (a := w (a + b)))).mp
      rw [he]
      split
      · next h =>
          rw [mul_term v w p q h]
          rcases (term_le v w p i).lt_or_eq with hlt | hi
          · exact lt_of_le_of_lt (add_le_add_right (term_le v w q j) _)
              (WithBot.add_lt_add_right hq hlt)
          rw [hi]
          rcases (term_le v w q j).lt_or_eq with hlt | hj
          · exact WithBot.add_lt_add_left hp hlt
          obtain ⟨iMem, jMem⟩ := Finset.mem_product.mp hij
          obtain ⟨h₁, h₂⟩ := hu
            (Finset.mem_filter.mpr ⟨iMem, hi⟩) (Finset.mem_filter.mpr ⟨jMem, hj⟩) h
          exact (hne (Prod.ext h₁ h₂)).elim
      · rw [v.map_zero, WithBot.bot_add]
        exact bot_lt_iff_ne_bot.mpr hb
    · simp
  rw [← he, ← hc]
  exact term_le ..

end MonoidGauss

open MonoidGauss

variable [UniqueSums M] {p : AddMonoidAlgebra A M}

/-- Weighted Gauss valuation on an additive monoid algebra. -/
def monoidGauss : LogValuation (AddMonoidAlgebra A M) Γ where
  toFun := weightedSup v w
  map_zero' := weightedSup_zero ..
  map_one' := by rw [one_def, weightedSup_single]; simp
  map_add' p q := by
    refine le_of_terms _ _ fun i => ?_
    rw [coeff_add, Finsupp.add_apply]
    refine (add_le_add_left (v.map_add _ _) _).trans ?_
    rw [← max_add_add_right]
    exact max_le_max (term_le ..) (term_le ..)
  map_mul' := weightedSup_mul v w

theorem monoidGauss_apply (p : AddMonoidAlgebra A M) :
    v.monoidGauss w p = p.coeff.support.sup (fun i => v (p.coeff i) + ↑(w i)) := rfl

@[simp]
theorem monoidGauss_single (i : M) (x : A) :
    v.monoidGauss w (single i x) = v x + ↑(w i) :=
  weightedSup_single ..

theorem le_monoidGauss (p : AddMonoidAlgebra A M) (i : M) :
    v (p.coeff i) + ↑(w i) ≤ v.monoidGauss w p :=
  term_le ..

theorem monoidGauss_le_iff :
    v.monoidGauss w p ≤ b ↔ ∀ i, v (p.coeff i) + ↑(w i) ≤ b :=
  ⟨fun h i => (v.le_monoidGauss w p i).trans h, le_of_terms v w⟩

theorem exists_mem_eq_monoidGauss (hp : p ≠ 0) :
    ∃ i ∈ p.coeff.support, v (p.coeff i) + ↑(w i) = v.monoidGauss w p :=
  exists_term_eq_weightedSup v w hp

theorem exists_eq_monoidGauss (p : AddMonoidAlgebra A M) :
    ∃ i, v (p.coeff i) + ↑(w i) = v.monoidGauss w p := by
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  obtain ⟨i, _, h⟩ := v.exists_mem_eq_monoidGauss w hp
  exact ⟨i, h⟩

theorem monoidGauss_lt_iff :
    v.monoidGauss w p < b ↔ ∀ i, v (p.coeff i) + ↑(w i) < b := by
  refine ⟨fun h i => (v.le_monoidGauss w p i).trans_lt h, fun h => ?_⟩
  obtain ⟨i, hi⟩ := v.exists_eq_monoidGauss w p
  exact hi.symm.trans_lt (h i)

instance [v.Faithful] : (v.monoidGauss w).Faithful where
  eq_bot_iff' {p} := by
    refine ⟨fun h => ?_, by rintro rfl; simp⟩
    by_contra hp
    obtain ⟨i, hi, he⟩ := v.exists_mem_eq_monoidGauss w hp
    exact WithBot.add_ne_bot.mpr ⟨v.ne_bot (Finsupp.mem_support_iff.mp hi),
      WithBot.coe_ne_bot⟩ (he.trans h)

theorem map_monoidGauss' (f : Γ →+o Δ) (w' : M →+ Δ) (hw : ∀ i, f (w i) = w' i) :
    (v.monoidGauss w).map f = (v.map f).monoidGauss w' := by
  apply LogValuation.ext; intro p
  rw [map_apply]
  apply le_antisymm
  · obtain ⟨i, hi⟩ := v.exists_eq_monoidGauss w p
    rw [← hi, WithBot.map_add, WithBot.map_coe, hw, ← map_apply]
    exact le_monoidGauss ..
  · rw [monoidGauss_le_iff]
    intro i
    rw [map_apply, ← hw, ← WithBot.map_coe, ← WithBot.map_add]
    exact (OrderHomClass.monotone f).withBot_map (le_monoidGauss ..)

end Monoid

section Polynomial

open Polynomial

variable (g : Γ) {p : A[X]}

/-- Weighted Gauss valuation for univariate polynomials. -/
def gauss : LogValuation A[X] Γ :=
  (v.monoidGauss (multiplesHom Γ g)).comap (toFinsuppIso A).toRingHom

theorem gauss_apply (p : A[X]) :
    v.gauss g p = p.support.sup fun i => v (p.coeff i) + ↑(i • g) := rfl

@[simp]
theorem gauss_monomial (i : ℕ) (x : A) :
    v.gauss g (monomial i x) = v x + ↑(i • g) :=
  v.monoidGauss_single (multiplesHom Γ g) i x

@[simp]
theorem gauss_C (x : A) : v.gauss g (C x) = v x := by
  simpa using v.gauss_monomial g 0 x

@[simp]
theorem gauss_X : v.gauss g X = ↑g := by
  simpa only [← C_mul_X_pow_eq_monomial, map_one, one_mul, pow_one,
    one_smul, v.map_one, zero_add] using v.gauss_monomial g 1 1

@[simp]
theorem comap_gauss_C : (v.gauss g).comap C = v :=
  LogValuation.ext fun x => v.gauss_C g x

theorem le_gauss (p : A[X]) (i : ℕ) :
    v (p.coeff i) + ↑(i • g) ≤ v.gauss g p :=
  v.le_monoidGauss (multiplesHom Γ g) p.toFinsupp i

theorem gauss_le_iff :
    v.gauss g p ≤ b ↔ ∀ i : ℕ, v (p.coeff i) + ↑(i • g) ≤ b :=
  v.monoidGauss_le_iff (multiplesHom Γ g) (p := p.toFinsupp)

theorem gauss_lt_iff :
    v.gauss g p < b ↔ ∀ i : ℕ, v (p.coeff i) + ↑(i • g) < b :=
  v.monoidGauss_lt_iff (multiplesHom Γ g) (p := p.toFinsupp)

theorem exists_mem_eq_gauss (hp : p ≠ 0) :
    ∃ i ∈ p.support, v (p.coeff i) + ↑(i • g) = v.gauss g p :=
  v.exists_mem_eq_monoidGauss (multiplesHom Γ g) (p := p.toFinsupp) hp

theorem exists_eq_gauss (p : A[X]) :
    ∃ i : ℕ, v (p.coeff i) + ↑(i • g) = v.gauss g p :=
  v.exists_eq_monoidGauss (multiplesHom Γ g) p.toFinsupp

instance [v.Faithful] : (v.gauss g).Faithful :=
  (v.monoidGauss (multiplesHom Γ g)).faithful_comap _ (toFinsuppIso A).injective

instance [Algebra k A] [v.Trivial k] : (v.gauss g).Trivial k where
  eq_zero' x hx := by
    change v.gauss g (C (algebraMap k A x)) = 0
    rw [gauss_C, v.trivial hx]

/-- The Gauss valuation is greatest among extensions respecting given bounds. -/
theorem le_gauss_iff {w : LogValuation A[X] Γ} :
    w ≤ v.gauss g ↔ w.comap C ≤ v ∧ w X ≤ ↑g := by
  constructor
  · intro h
    exact ⟨fun x => (h (C x)).trans_eq (gauss_C ..), (h X).trans_eq (gauss_X ..)⟩
  · rintro ⟨hc, hx⟩ p
    conv_lhs => rw [← sum_monomial_eq p]
    rw [sum]
    refine w.map_sum_le fun i _ => le_trans ?_ (v.le_gauss g p i)
    rw [← C_mul_X_pow_eq_monomial, w.map_mul, w.map_pow, WithBot.coe_nsmul]
    exact add_le_add (hc _) (nsmul_le_nsmul_right hx _)

theorem gauss_mono {v w : LogValuation A Γ} {g h : Γ} (hvw : v ≤ w) (hgh : g ≤ h) :
    v.gauss g ≤ w.gauss h := by
  rw [le_gauss_iff, comap_gauss_C, gauss_X]
  exact ⟨hvw, WithBot.coe_le_coe.mpr hgh⟩

theorem map_gauss (f : Γ →+o Δ) : (v.gauss g).map f = (v.map f).gauss (f g) := by
  have h := v.map_monoidGauss' (multiplesHom Γ g) f (multiplesHom Δ (f g))
    (fun i => map_nsmul f i g)
  unfold gauss
  rw [← map_comap, h]

theorem gauss_map (f : B →+* A) (p : B[X]) :
    v.gauss g (p.map f) = (v.comap f).gauss g p := by
  apply le_antisymm
  · rw [gauss_le_iff]
    intro i
    rw [coeff_map]
    exact (v.comap f).le_gauss g p i
  · rw [gauss_le_iff]
    intro i
    rw [comap_apply, ← coeff_map]
    exact v.le_gauss g (p.map f) i

theorem aeval_le_gauss [Algebra A B] {w : LogValuation B Γ}
    (h : w.comap (algebraMap A B) ≤ v) {x : B} (hx : w x ≤ ↑g) (p : A[X]) :
    w (aeval x p) ≤ v.gauss g p := by
  have e : w.comap (aeval (R := A) x).toRingHom ≤ v.gauss g := by
    rw [le_gauss_iff]
    refine ⟨fun y => ?_, ?_⟩
    · simpa using h y
    · simpa using hx
  exact e p

end Polynomial

section MvPolynomial

open MvPolynomial

variable {σ : Type*} (g : σ → Γ) {p : MvPolynomial σ A}

/-- Weighted Gauss valuation for multivariate polynomials. -/
def mvGauss : LogValuation (MvPolynomial σ A) Γ :=
  v.monoidGauss (Finsupp.weight g)

theorem mvGauss_apply (p : MvPolynomial σ A) :
    v.mvGauss g p = p.support.sup fun i => v (p.coeff i) + ↑(Finsupp.weight g i) := rfl

@[simp]
theorem mvGauss_monomial (i : σ →₀ ℕ) (x : A) :
    v.mvGauss g (monomial i x) = v x + ↑(Finsupp.weight g i) :=
  v.monoidGauss_single (Finsupp.weight g) i x

@[simp]
theorem mvGauss_C (x : A) : v.mvGauss g (C x) = v x := by
  simpa using v.mvGauss_monomial g 0 x

@[simp]
theorem mvGauss_X (i : σ) : v.mvGauss g (X i) = ↑(g i) := by
  rw [X, mvGauss_monomial, Finsupp.weight_single, one_smul, v.map_one, zero_add]

@[simp]
theorem comap_mvGauss_C : (v.mvGauss g).comap C = v :=
  LogValuation.ext fun x => v.mvGauss_C g x

theorem le_mvGauss (p : MvPolynomial σ A) (i : σ →₀ ℕ) :
    v (p.coeff i) + ↑(Finsupp.weight g i) ≤ v.mvGauss g p :=
  v.le_monoidGauss (Finsupp.weight g) p i

theorem mvGauss_le_iff :
    v.mvGauss g p ≤ b ↔ ∀ i : σ →₀ ℕ, v (p.coeff i) + ↑(Finsupp.weight g i) ≤ b :=
  v.monoidGauss_le_iff (Finsupp.weight g) (p := p)

theorem mvGauss_lt_iff :
    v.mvGauss g p < b ↔ ∀ i : σ →₀ ℕ, v (p.coeff i) + ↑(Finsupp.weight g i) < b :=
  v.monoidGauss_lt_iff (Finsupp.weight g) (p := p)

theorem exists_mem_eq_mvGauss (hp : p ≠ 0) :
    ∃ i ∈ p.support, v (p.coeff i) + ↑(Finsupp.weight g i) = v.mvGauss g p :=
  v.exists_mem_eq_monoidGauss (Finsupp.weight g) (p := p) hp

theorem exists_eq_mvGauss (p : MvPolynomial σ A) :
    ∃ i : σ →₀ ℕ, v (p.coeff i) + ↑(Finsupp.weight g i) = v.mvGauss g p :=
  v.exists_eq_monoidGauss (Finsupp.weight g) p

instance [v.Faithful] : (v.mvGauss g).Faithful :=
  inferInstanceAs (v.monoidGauss (M := σ →₀ ℕ) (Finsupp.weight g)).Faithful

instance [Algebra k A] [v.Trivial k] : (v.mvGauss g).Trivial k where
  eq_zero' x hx := by
    change v.mvGauss g (C (algebraMap k A x)) = 0
    rw [mvGauss_C, v.trivial hx]

/-- The Gauss valuation is greatest among extensions respecting given bounds. -/
theorem le_mvGauss_iff {w : LogValuation (MvPolynomial σ A) Γ} :
    w ≤ v.mvGauss g ↔ w.comap C ≤ v ∧ ∀ i, w (X i) ≤ ↑(g i) := by
  constructor
  · intro h
    exact ⟨fun x => (h (C x)).trans_eq (mvGauss_C ..), fun i => (h (X i)).trans_eq (mvGauss_X ..)⟩
  · rintro ⟨hc, hx⟩ p
    conv_lhs => rw [as_sum p]
    refine w.map_sum_le fun i _ => le_trans ?_ (v.le_mvGauss g p i)
    rw [monomial_eq, w.map_mul]
    refine add_le_add (hc _) ?_
    rw [Finsupp.prod, w.map_prod, Finsupp.weight_apply, Finsupp.sum]
    generalize i.support = s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, w.map_pow,
        WithBot.coe_add, WithBot.coe_nsmul]
      exact add_le_add (nsmul_le_nsmul_right (hx j) _) ih

theorem mvGauss_mono {v w : LogValuation A Γ} {g h : σ → Γ} (hvw : v ≤ w) (hgh : g ≤ h) :
    v.mvGauss g ≤ w.mvGauss h := by
  rw [le_mvGauss_iff, comap_mvGauss_C]
  refine ⟨hvw, fun i => ?_⟩
  rw [mvGauss_X]
  exact WithBot.coe_le_coe.mpr (hgh i)

theorem map_mvGauss (f : Γ →+o Δ) : (v.mvGauss g).map f = (v.map f).mvGauss (f ∘ g) := by
  refine v.map_monoidGauss' (M := σ →₀ ℕ) (Finsupp.weight g) f
    (Finsupp.weight (f ∘ g)) fun i => ?_
  change f (Finsupp.weight g i) = Finsupp.weight (f ∘ g) i
  simp [Finsupp.weight_apply, Finsupp.sum]

theorem mvGauss_map (f : B →+* A) (p : MvPolynomial σ B) :
    v.mvGauss g (MvPolynomial.map f p) = (v.comap f).mvGauss g p := by
  apply le_antisymm
  · rw [mvGauss_le_iff]
    intro i
    rw [coeff_map]
    exact (v.comap f).le_mvGauss g p i
  · rw [mvGauss_le_iff]
    intro i
    rw [comap_apply, ← coeff_map]
    exact v.le_mvGauss g (MvPolynomial.map f p) i

theorem aeval_le_mvGauss [Algebra A B] {w : LogValuation B Γ}
    (h : w.comap (algebraMap A B) ≤ v) {x : σ → B}
    (hx : ∀ i, w (x i) ≤ ↑(g i)) (p : MvPolynomial σ A) :
    w (aeval x p) ≤ v.mvGauss g p := by
  have e : w.comap (aeval (R := A) x).toRingHom ≤ v.mvGauss g := by
    rw [le_mvGauss_iff]
    refine ⟨fun y => ?_, ?_⟩
    · simpa using h y
    · simpa using hx
  exact e p

end MvPolynomial

end

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.Gauss

-- >>> OAI.RingTheory.LogValuation.GradedIndependence
section
/-!
# Independence in associated graded rings

We relate linear independence of symbols with orthogonality, and lift independence
through coarsenings and back to the ring. This file requires no finite type assumptions.

* `LogValuation.map_sum_eq_sup`: orthogonality from linearly independent symbols
* `LogValuation.linearIndependent_principalSymbol_iff`: a converse
* `LogValuation.algebraicIndependent_of_principalSymbol`: lifting algebraic independence
* `LogValuation.algebraicIndependent_principalSymbol_map`: stability under coarsening
-/

section

open Function Set

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

variable {A Γ Δ ι : Type*} [CommRing A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

variable (v : LogValuation A Γ)

/-- Orthogonality in values whenever the symbols are termwise multiples of a
linearly independent family. The terms themselves need not be aligned. -/
lemma map_sum_eq_sup_of_linearIndependent
    {R : Type*} [Ring R] [Module R v.AssociatedGraded] {x : ι → v.AssociatedGraded}
    (hx : LinearIndependent R x) {y : ι → A} {s : Finset ι}
    (hy : ∀ i ∈ s, ∃ c : R, v.principalSymbol (y i) = c • x i) :
    v (∑ i ∈ s, y i) = s.sup (fun i => v (y i)) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  generalize h : s.sup (fun i => v (y i)) = d
  have hd : ∀ i ∈ s, v (y i) ≤ d := Finset.sup_le_iff.mp h.le
  induction d with
  | bot => exact bot_unique (v.map_sum_le hd)
  | coe g =>
    obtain ⟨j, hj, he⟩ := s.exists_mem_eq_sup hs (fun i => v (y i))
    have hjg : v (y j) = ↑g := he.symm.trans h
    have hc : ∀ i ∈ s, ∃ c : R, v.initialForm g (y i) = c • x i := by
      intro i hi
      rw [v.initialForm_eq_if]
      split
      · exact hy i hi
      · exact ⟨0, (zero_smul _ _).symm⟩
    choose! c hc using hc
    rw [← v.initialForm_sum_ne_zero hd, Finset.sum_congr rfl hc]
    intro hzero
    apply v.initialForm_ne_zero.mpr hjg
    rw [hc j hj, linearIndependent_iff'.mp hx s c hzero j hj, zero_smul]

lemma proj_principalSymbol (d : Γ) (x : A) :
    v.grading.proj d (v.principalSymbol x) = v.initialForm d x := by
  by_cases h : v.value x = d
  · rw [← h, (v.hasDegree_principalSymbol x).proj_eq, v.initialForm_value]
  · rw [(v.hasDegree_principalSymbol x).proj_eq_zero h]
    exact (v.initialForm_eq_zero.mpr (fun e => h (v.value_eq e))).symm

lemma principalSymbol_eq_zero_of_sum_eq_zero {s : Finset ι} {y : ι → A}
    (hv : v (∑ i ∈ s, y i) = s.sup (fun i => v (y i)))
    (hs : ∑ i ∈ s, v.principalSymbol (y i) = 0) :
    ∀ i ∈ s, v.principalSymbol (y i) = 0 := by
  generalize h : s.sup (fun i => v (y i)) = d at hv
  have hd : ∀ i ∈ s, v (y i) ≤ d := Finset.sup_le_iff.mp h.le
  induction d with
  | bot => exact fun i hi => v.principalSymbol_eq_zero.mpr (bot_unique (hd i hi))
  | coe g =>
    exfalso
    replace hs := congrArg (v.grading.proj g) hs
    simp only [map_sum, v.proj_principalSymbol, map_zero] at hs
    exact (v.initialForm_sum_ne_zero hd).mpr hv hs

variable {k : Type*} [Field k] [Algebra k A] [v.Trivial k] {x : ι → A}

lemma ne_bot_of_linearIndependent_principalSymbol (hx : LinearIndependent k (v.principalSymbol ∘ x)) (i : ι) :
    v (x i) ≠ ⊥ :=
  v.principalSymbol_eq_zero.not.mp (hx.ne_zero i)

lemma map_sum_eq_sup (hx : LinearIndependent k (v.principalSymbol ∘ x)) (s : Finset ι) (c : ι → k) :
    v (∑ i ∈ s, c i • x i) = s.sup (fun i => v (c i • x i)) :=
  v.map_sum_eq_sup_of_linearIndependent hx fun i _ => ⟨c i, v.principalSymbol_smul _ _⟩

lemma linearIndependent_principalSymbol_iff :
    LinearIndependent k (v.principalSymbol ∘ x) ↔ (∀ i, v (x i) ≠ ⊥) ∧
      ∀ (s : Finset ι) (c : ι → k),
        v (∑ i ∈ s, c i • x i) = s.sup (fun i => v (c i • x i)) := by
  refine ⟨fun hx => ⟨v.ne_bot_of_linearIndependent_principalSymbol hx, v.map_sum_eq_sup hx⟩, ?_⟩
  rintro ⟨hn, h⟩
  rw [linearIndependent_iff']
  intro s c hs i hi
  simp only [comp_apply, ← v.principalSymbol_smul] at hs
  have hz := v.principalSymbol_eq_zero.mp (v.principalSymbol_eq_zero_of_sum_eq_zero (h s c) hs i hi)
  by_contra hci
  exact hn i ((v.map_smul hci _).symm.trans hz)

lemma linearIndependent_of_principalSymbol (hx : LinearIndependent k (v.principalSymbol ∘ x)) :
    LinearIndependent k x := by
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h := v.map_sum_eq_sup hx s c
  rw [hs, v.map_zero] at h
  have hz : v (c i • x i) = ⊥ := bot_unique (Finset.sup_le_iff.mp h.ge i hi)
  by_contra hci
  exact v.ne_bot_of_linearIndependent_principalSymbol hx i ((v.map_smul hci _).symm.trans hz)

lemma linearIndependent_principalSymbol_coarser (w : LogValuation A Δ) [w.Trivial k]
    (h : ∀ a b, v a ≤ v b → w a ≤ w b)
    (hn : ∀ a, v a ≠ ⊥ → w a ≠ ⊥)
    (hx : LinearIndependent k (v.principalSymbol ∘ x)) :
    LinearIndependent k (w.principalSymbol ∘ x) := by
  rw [w.linearIndependent_principalSymbol_iff]
  refine ⟨fun i => hn _ (v.ne_bot_of_linearIndependent_principalSymbol hx i), fun s c => ?_⟩
  apply le_antisymm (w.map_sum_le (Finset.sup_le_iff.mp le_rfl))
  exact Finset.sup_le fun i hi => h _ _ (Finset.sup_le_iff.mp (v.map_sum_eq_sup hx s c).ge i hi)

lemma linearIndependent_principalSymbol_map (φ : Γ →+o Δ) (hx : LinearIndependent k (v.principalSymbol ∘ x)) :
    LinearIndependent k ((v.map φ).principalSymbol ∘ x) :=
  v.linearIndependent_principalSymbol_coarser _
    (fun _ _ h => (OrderHomClass.monotone φ).withBot_map h)
    (fun _ => WithBot.map_eq_bot_iff.not.mpr) hx

lemma algebraicIndependent_principalSymbol_iff :
    AlgebraicIndependent k (v.principalSymbol ∘ x) ↔
      LinearIndependent k (v.principalSymbol ∘ monomialProduct x) := by
  rw [algebraicIndependent_iff_linearIndependent_monomialProduct,
    show v.principalSymbol ∘ monomialProduct x = monomialProduct (v.principalSymbol ∘ x) from
      funext (map_monomialProduct _ _)]

lemma algebraicIndependent_of_principalSymbol (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    AlgebraicIndependent k x :=
  algebraicIndependent_iff_linearIndependent_monomialProduct.mpr
    (v.linearIndependent_of_principalSymbol (v.algebraicIndependent_principalSymbol_iff.mp hx))

lemma algebraicIndependent_principalSymbol_coarser (w : LogValuation A Δ) [w.Trivial k]
    (h : ∀ a b, v a ≤ v b → w a ≤ w b)
    (hn : ∀ a, v a ≠ ⊥ → w a ≠ ⊥)
    (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    AlgebraicIndependent k (w.principalSymbol ∘ x) := by
  rw [algebraicIndependent_principalSymbol_iff] at hx ⊢
  exact v.linearIndependent_principalSymbol_coarser w h hn hx

lemma algebraicIndependent_principalSymbol_map (φ : Γ →+o Δ)
    (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    AlgebraicIndependent k ((v.map φ).principalSymbol ∘ x) := by
  rw [algebraicIndependent_principalSymbol_iff] at hx ⊢
  exact v.linearIndependent_principalSymbol_map φ hx

lemma map_monomialProduct_eq_weight {g : ι → Γ} (h : ∀ i, v (x i) = ↑(g i)) (d : ι →₀ ℕ) :
    v (monomialProduct x d) = ↑(Finsupp.weight g d) := by
  rw [monomialProduct_def, v.map_prod, Finsupp.weight_apply, Finsupp.sum, WithBot.coe_sum]
  simp only [v.map_pow, h, WithBot.coe_nsmul]

lemma ne_bot_of_algebraicIndependent_principalSymbol
    (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) (i : ι) :
    v (x i) ≠ ⊥ :=
  v.ne_bot_of_linearIndependent_principalSymbol hx.linearIndependent i

open MvPolynomial

/-- With algebraically independent symbols, polynomial values are given by the Gauss rule. -/
lemma mv_aeval_eq_sup (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) (p : MvPolynomial ι k) :
    v (aeval x p) = p.support.sup (fun d => ↑(Finsupp.weight (v.value ∘ x) d)) := by
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [aeval_monomial, ← Algebra.smul_def]
  refine (v.map_sum_eq_sup (v.algebraicIndependent_principalSymbol_iff.mp hx)
    p.support (fun d => p.coeff d)).trans ?_
  refine Finset.sup_congr rfl fun d hd => ?_
  rw [v.map_smul (mem_support_iff.mp hd)]
  exact v.map_monomialProduct_eq_weight
    (fun i => v.eq_value_of_ne_bot (v.ne_bot_of_algebraicIndependent_principalSymbol hx i)) d

lemma algebraicIndependent_principalSymbol_of_mv_aeval {g : ι → Γ}
    (h : ∀ p : MvPolynomial ι k, v (aeval x p) =
      p.support.sup (fun d => ↑(Finsupp.weight g d))) :
    AlgebraicIndependent k (v.principalSymbol ∘ x) := by
  classical
  have hmon (d : ι →₀ ℕ) : v (monomialProduct x d) = ↑(Finsupp.weight g d) := by
    simpa only [aeval_monomial, map_one, one_mul, support_monomial, ite_eq_right one_ne_zero,
      Finset.sup_singleton, monomialProduct] using h (monomial d 1)
  rw [v.algebraicIndependent_principalSymbol_iff, v.linearIndependent_principalSymbol_iff]
  constructor
  · intro d
    rw [hmon]
    exact WithBot.coe_ne_bot
  intro s c
  apply le_antisymm (v.map_sum_le (Finset.sup_le_iff.mp le_rfl))
  rw [Finset.sup_le_iff]
  intro d hd
  by_cases hc : c d = 0
  · simp [hc]
  rw [v.map_smul hc, hmon]
  let p := ∑ i ∈ s, monomial i (c i)
  rw [show ∑ i ∈ s, c i • monomialProduct x i = aeval x p from by
    simp only [p, map_sum, aeval_monomial, ← Algebra.smul_def, monomialProduct]]
  rw [h]
  have : d ∈ p.support := by simpa [p, coeff_sum, coeff_monomial, hd] using hc
  exact Finset.le_sup (f := fun d => (Finsupp.weight g d : WithBot Γ)) this

variable (k) in
lemma algebraicIndependent_principalSymbol_of_linearIndependent
    (hx : LinearIndependent ℤ (v.value ∘ x)) :
    AlgebraicIndependent k (v.principalSymbol ∘ x) := by
  refine v.grading.algebraicIndependent k (fun i => v.hasDegree_principalSymbol _) ?_ hx
  intro i hi
  apply hx.ne_zero i
  simp [value, v.principalSymbol_eq_zero.mp hi]

variable (k) in
lemma algebraicIndependent_of_linearIndependent_value
    (hx : LinearIndependent ℤ (v.value ∘ x)) :
    AlgebraicIndependent k x :=
  v.algebraicIndependent_of_principalSymbol (v.algebraicIndependent_principalSymbol_of_linearIndependent k hx)

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.GradedIndependence


-- >>> OAI.RingTheory.LogValuation.AdaptedBasis
section
/-!
# Bases adapted to a valuation

In a finite-dimensional subspace over a trivially valued field, there are
at most as many distinct finite values as the dimension. For
a faithful valuation there is a basis whose principal symbols are linearly
independent. Thus forming the graded subspace preserves dimension.
-/

section

open Set Function

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

variable {A Γ k ι : Type*} [CommRing A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Field k] [Algebra k A]
  (v : LogValuation A Γ) [v.Trivial k] (U : Submodule k A)

variable (k) in
lemma linearIndependent_principalSymbol_of_injective {x : ι → A}
    (hne : ∀ i, v (x i) ≠ ⊥)
    (hinj : Injective (v ∘ x)) :
    LinearIndependent k (v.principalSymbol ∘ x) := by
  apply v.grading.linearIndependent_of_injective k (fun i => v.hasDegree_principalSymbol _)
    (fun i => v.principalSymbol_eq_zero.not.mpr (hne i))
  intro i j hij
  apply hinj
  change v.value (x i) = v.value (x j) at hij
  change v (x i) = v (x j)
  rw [v.eq_value_of_ne_bot (hne i), hij, ← v.eq_value_of_ne_bot (hne j)]

lemma encard_image_sdiff_bot_le :
    (v '' (U : Set A) \ {⊥}).encard ≤ enatRank k U := by
  let s := v '' (U : Set A) \ {⊥}
  have h (g : s) : ∃ a : U, v a = g.val := by
    rcases g.property.1 with ⟨a, ha, he⟩
    exact ⟨⟨a, ha⟩, he⟩
  choose x hx using h
  suffices LinearIndependent k x from LinearIndependent.card_le_enatRank this
  apply LinearIndependent.of_comp U.subtype
  apply v.linearIndependent_of_principalSymbol
  apply v.linearIndependent_principalSymbol_of_injective k
  · exact fun g => (hx g).symm ▸ show g.val ≠ ⊥ from g.property.2
  · exact fun i j hij => Subtype.ext (((hx i).symm.trans hij).trans (hx j))

lemma encard_image_le :
    (v '' (U : Set A)).encard ≤ enatRank k U + 1 := by
  rw [← encard_sdiff_singleton_add_one (mem_image_of_mem v (U.zero_mem)), v.map_zero]
  exact add_le_add_left (v.encard_image_sdiff_bot_le U) _

lemma finite_image [Module.Finite k U] :
    (v '' (U : Set A)).Finite :=
  encard_lt_top_iff.mp <| (v.encard_image_le U).trans_lt
    (ENat.add_lt_top.mpr ⟨enatRank_lt_top k U, by simp⟩)

/-- Associated graded of a subspace, embedded in the ambient associated graded. -/
noncomputable def gradedSubmodule : Submodule k v.AssociatedGraded :=
  Submodule.span k (v.principalSymbol '' (U : Set A))

variable {U}

lemma principalSymbol_mem_gradedSubmodule {a : A} (ha : a ∈ U) : v.principalSymbol a ∈ v.gradedSubmodule U :=
  Submodule.subset_span (mem_image_of_mem v.principalSymbol ha)

lemma gradedSubmodule_mono : Monotone (v.gradedSubmodule (k := k)) :=
  fun _ _ h => Submodule.span_mono (image_mono h)

lemma exists_initialForm_eq_proj {x : v.AssociatedGraded} (hx : x ∈ v.gradedSubmodule U) (d : Γ) :
    ∃ a ∈ U, v a ≤ ↑d ∧ v.initialForm d a = v.grading.proj d x := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨a, ha, rfl⟩
    rw [v.proj_principalSymbol]
    by_cases h : v a = ↑d
    · exact ⟨a, ha, h.le, rfl⟩
    · rw [v.initialForm_eq_zero.mpr h]
      exact ⟨0, U.zero_mem, by simp, by simp⟩
  | zero => exact ⟨0, U.zero_mem, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, had, he⟩ := hx
    obtain ⟨b, hb, hbd, hf⟩ := hy
    exact ⟨_, U.add_mem ha hb, v.map_add_le had hbd, by rw [v.initialForm_add had hbd, he, hf, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, had, he⟩ := hx
    refine ⟨_, U.smul_mem c ha, ?_, by rw [v.initialForm_smul, he, v.grading.proj_smul]⟩
    by_cases h : c = 0
    · simp [h]
    · rwa [v.map_smul h]

lemma exists_sub_lt_of_principalSymbol_mem {a : A}
    (ha : v.principalSymbol a ∈ v.gradedSubmodule U) (hne : v a ≠ ⊥) :
    ∃ b ∈ U, v (a - b) < v a := by
  obtain ⟨b, hb, hbd, he⟩ := v.exists_initialForm_eq_proj ha (v.value a)
  rw [v.proj_principalSymbol] at he
  have had := v.eq_value_of_ne_bot hne
  refine ⟨b, hb, ?_⟩
  rw [had]
  refine lt_of_le_of_ne (v.map_sub_le had.le hbd) ?_
  rw [← v.initialForm_eq_zero, v.initialForm_sub had.le hbd, he, sub_self]

lemma eq_of_gradedSubmodule_le {T : Submodule k A} [Module.Finite k T] [v.Faithful]
    (hUT : U ≤ T) (h : v.gradedSubmodule T ≤ v.gradedSubmodule U) :
    U = T := by
  refine le_antisymm hUT ?_
  by_contra hne
  have hfin : (v '' ((T : Set A) \ (U : Set A))).Finite :=
    (v.finite_image T).subset (image_mono sdiff_subset)
  obtain ⟨_, ⟨a, ⟨haT, haU⟩, rfl⟩, hmin⟩ :=
    hfin.exists_minimal ((sdiff_nonempty.mpr hne).image v)
  have hna : v a ≠ ⊥ := v.eq_bot_iff.not.mpr (fun he => haU (he.symm ▸ U.zero_mem))
  obtain ⟨b, hb, hlt⟩ := v.exists_sub_lt_of_principalSymbol_mem
    (h (v.principalSymbol_mem_gradedSubmodule haT)) hna
  apply hlt.not_ge
  apply hmin _ hlt.le
  refine mem_image_of_mem v ⟨T.sub_mem haT (hUT hb), ?_⟩
  exact fun hab => haU (sub_add_cancel a b ▸ U.add_mem hab hb)

variable (U)
lemma enatRank_gradedSubmodule_le : enatRank k (v.gradedSubmodule U) ≤ enatRank k U := by
  obtain ⟨s, hs, _, hspan, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty k v.principalSymbol) (empty_subset (U : Set A))
  refine (Submodule.enatRank_mono (Submodule.span_le.mpr hspan)).trans ?_
  rw [LinearIndepOn.enatRank_span hli]
  suffices LinearIndependent k (fun i : s => (⟨i.val, hs i.property⟩ : U)) from
    LinearIndependent.card_le_enatRank this
  exact .of_comp U.subtype (v.linearIndependent_of_principalSymbol hli.linearIndependent)

section

variable [v.Faithful] [Module.Finite k U]

lemma exists_adapted_extension {t : Set A} (ht : t ⊆ U)
    (hli : LinearIndepOn k v.principalSymbol t) :
    ∃ s : Set A, t ⊆ s ∧ Submodule.span k s = U ∧ LinearIndepOn k v.principalSymbol s := by
  obtain ⟨s, hs, hts, hspan, hl⟩ := exists_linearIndepOn_extension hli ht
  refine ⟨s, hts, v.eq_of_gradedSubmodule_le (Submodule.span_le.mpr hs) ?_, hl⟩
  exact (Submodule.span_le.mpr hspan).trans (Submodule.span_mono
    (image_mono Submodule.subset_span))

lemma exists_adapted_set :
    ∃ s : Set A, Submodule.span k s = U ∧ LinearIndepOn k v.principalSymbol s := by
  obtain ⟨s, _, h⟩ := v.exists_adapted_extension U (empty_subset _) (linearIndepOn_empty _ _)
  exact ⟨s, h⟩

lemma exists_adapted_basis :
    ∃ b : Module.Basis (Fin (Module.finrank k U)) k U,
      LinearIndependent k (fun i => v.principalSymbol (b i : A)) := by
  obtain ⟨s, h, hs⟩ := v.exists_adapted_set U
  replace h : Submodule.span k (range ((↑) : s → A)) = U := by rwa [Subtype.range_coe]
  subst U
  let b := Module.Basis.span (v.linearIndependent_of_principalSymbol hs.linearIndependent)
  have := ENat.card_lt_top.mp ((Module.Basis.card_eq_enatRank b).symm ▸
    enatRank_lt_top k (Submodule.span k (range ((↑) : s → A))))
  let := Fintype.ofFinite s
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  refine ⟨b.reindex e, ?_⟩
  simp only [Module.Basis.reindex_apply, b, Module.Basis.span_apply]
  exact hs.linearIndependent.comp e.symm e.symm.injective

lemma enatRank_gradedSubmodule_finite : enatRank k (v.gradedSubmodule U) = enatRank k U := by
  obtain ⟨s, rfl, hs⟩ := v.exists_adapted_set U
  apply le_antisymm (v.enatRank_gradedSubmodule_le _)
  exact (enatRank_span_le k s).trans (LinearIndepOn.enatRank_span hs ▸ Submodule.enatRank_mono
    (Submodule.span_mono (image_mono Submodule.subset_span)))

end

lemma enatRank_gradedSubmodule [v.Faithful] : enatRank k (v.gradedSubmodule U) = enatRank k U := by
  apply le_antisymm (v.enatRank_gradedSubmodule_le U)
  refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
  obtain ⟨x, hx⟩ := natCast_le_enatRank_iff.mp hn
  let T := Submodule.span k (range (U.subtype ∘ x))
  have : Module.Finite k T := Module.Finite.iff_fg.mpr (Submodule.fg_span (finite_range _))
  have hs : T ≤ U := Submodule.span_le.mpr (range_subset_iff.mpr fun i => (x i).property)
  refine le_trans ?_ (Submodule.enatRank_mono (v.gradedSubmodule_mono hs))
  rw [v.enatRank_gradedSubmodule_finite]
  simp only [T, (LinearIndependent.enatRank_span (hx.map' U.subtype (Submodule.ker_subtype U)))]
  simp

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.AdaptedBasis


-- >>> OAI.RingTheory.LogValuation.GradedMap
section
/-!
# Functoriality of the associated graded

For `f` a ring homomorphism and `h : ∀ x, w (f x) ≤ v x` there is
`v.gradedMap w f h : v.AssociatedGraded →+* w.AssociatedGraded`. It sends `v.initialForm d x` (when `v x ≤ d`)
to `w.initialForm d (f x)`. It is graded. It is injective iff equality holds in
`h`.

* `v.gradedAlgHom` is an algebra homomorphism over a trivially valued field.
* `v.gradedAlgebra w h` can be used locally as an instance (requires equality
  of valuations on the base). There is no global instance: for example,
  the self-algebra structure could not definitionally agree.
* `isLocalization_gradedAlgebra` identifies the graded ring after localization
  with the localization at the principal symbols of the denominators.
-/

noncomputable section

namespace OAI.RingTheory.LogValuation

variable {Γ A B C k : Type*}
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [CommRing A] [CommRing B] [CommRing C] [Field k]
  (v : LogValuation A Γ) (w : LogValuation B Γ)
  {x : A} {d : Γ}

/-! ## Extensionality -/

section
variable {M F : Type*} [AddCommGroup M] [FunLike F v.AssociatedGraded M]
  [AddMonoidHomClass F v.AssociatedGraded M] {a b : F}

theorem graded_ext
    (h : ∀ (d : Γ) x, v x ≤ d → a (v.initialForm d x) = b (v.initialForm d x)) : a = b := by
  apply DFunLike.ext
  intro z
  induction z using v.graded_induction with
  | initialForm d x hx => exact h d x hx
  | add _ _ i j => rw [map_add, map_add, i, j]

theorem graded_ext_principalSymbol (h : ∀ x, a (v.principalSymbol x) = b (v.principalSymbol x)) : a = b := by
  apply DFunLike.ext
  intro z
  induction z using v.principalSymbol_induction with
  | principalSymbol x => exact h x
  | add _ _ i j => rw [map_add, map_add, i, j]

end

/-! ## Functoriality -/

section
variable (f : A →+* B) (h : ∀ x, w (f x) ≤ v x)

/-- Map of associated graded rings induced by a bounded homomorphism. -/
def gradedMap : v.AssociatedGraded →+* w.AssociatedGraded :=
  v.gradedLift (fun d x => w.initialForm d (f x))
    (fun _ _ hx => w.initialForm_eq_zero_of_lt ((h _).trans_lt hx))
    (fun _ _ _ hx hy => by rw [map_add, w.initialForm_add ((h _).trans hx) ((h _).trans hy)])
    (by rw [map_one, w.initialForm_one])
    (fun _ _ _ _ hx hy => by rw [map_mul, w.initialForm_mul ((h _).trans hx) ((h _).trans hy)])

theorem gradedMap_initialForm (hx : v x ≤ d) :
    v.gradedMap w f h (v.initialForm d x) = w.initialForm d (f x) :=
  v.gradedLift_initialForm _ _ _ _ _ hx

theorem gradedMap_respects : v.grading.Respects w.grading (v.gradedMap w f h) := by
  intro d z hz
  obtain ⟨x, hx, rfl⟩ := v.exists_initialForm hz
  rw [gradedMap_initialForm _ _ _ _ hx]
  exact w.hasDegree_initialForm ..

theorem gradedMap_principalSymbol_initialForm (x : A) :
    v.gradedMap w f h (v.principalSymbol x) = w.initialForm (v.value x) (f x) := by
  rw [← v.initialForm_value, gradedMap_initialForm _ _ _ _ (v.le_value x)]

theorem gradedMap_initialForm_of_eq (hx : w (f x) = v x) (d : Γ) :
    v.gradedMap w f h (v.initialForm d x) = w.initialForm d (f x) := by
  by_cases hd : v x = d
  · exact v.gradedMap_initialForm w f h hd.le
  · rw [v.initialForm_eq_zero.mpr hd, map_zero, w.initialForm_eq_zero.mpr (hx.symm ▸ hd)]

theorem gradedMap_principalSymbol (hx : w (f x) = v x) :
    v.gradedMap w f h (v.principalSymbol x) = w.principalSymbol (f x) := by
  rw [v.gradedMap_principalSymbol_initialForm, ← w.initialForm_value]
  have he : v.value x = w.value (f x) := by rw [value, value, hx]
  rw [he]

theorem gradedMap_principalSymbol_of_lt (hx : w (f x) < v x) :
    v.gradedMap w f h (v.principalSymbol x) = 0 := by
  rw [v.gradedMap_principalSymbol_initialForm]
  exact w.initialForm_eq_zero_of_lt (hx.trans_le (v.le_value x))

theorem gradedMap_principalSymbol_eq_if (x : A) :
    v.gradedMap w f h (v.principalSymbol x) = if w (f x) = v x then w.principalSymbol (f x) else 0 := by
  split
  · exact v.gradedMap_principalSymbol w f h ‹_›
  · exact v.gradedMap_principalSymbol_of_lt w f h (lt_of_le_of_ne (h x) ‹_›)

@[simp] theorem gradedMap_id :
    v.gradedMap v (.id A) (fun _ => le_rfl) = .id _ :=
  v.graded_ext_principalSymbol fun _ => v.gradedMap_principalSymbol v _ _ rfl

theorem gradedMap_comp (u : LogValuation C Γ) (g : B →+* C) (i : ∀ y, u (g y) ≤ w y) :
    v.gradedMap u (g.comp f) (fun _ => (i _).trans (h _)) =
      (w.gradedMap u g i).comp (v.gradedMap w f h) := by
  refine v.graded_ext fun d x hx => ?_
  rw [RingHom.comp_apply, v.gradedMap_initialForm _ _ _ hx, v.gradedMap_initialForm _ _ _ hx,
    w.gradedMap_initialForm _ _ _ ((h _).trans hx), RingHom.comp_apply]

theorem gradedMap_injective_iff :
    Function.Injective (v.gradedMap w f h) ↔ ∀ x, w (f x) = v x := by
  constructor
  · intro hi x
    by_contra hx
    have hl := lt_of_le_of_ne (h x) hx
    have hz := (map_eq_zero_iff _ hi).mp (v.gradedMap_principalSymbol_of_lt w f h hl)
    exact (bot_lt_of_lt hl).ne' (v.principalSymbol_eq_zero.mp hz)
  · intro he
    refine (v.gradedMap_respects w f h).injective ?_
    intro z hz
    obtain ⟨x, rfl⟩ := v.exists_principalSymbol hz
    rw [v.gradedMap_principalSymbol w f h (he x), w.principalSymbol_eq_zero, v.principalSymbol_eq_zero, he]
    exact id

theorem gradedMap_injective (he : ∀ x, w (f x) = v x) :
    Function.Injective (v.gradedMap w f (fun _ => (he _).le)) :=
  (v.gradedMap_injective_iff w f _).mpr he

theorem gradedMap_surjective_iff :
    Function.Surjective (v.gradedMap w f h) ↔
      ∀ y, w y ≠ ⊥ → ∃ x, v x ≤ w y ∧ w (y - f x) < w y := by
  constructor
  · intro hs y hy
    rw [w.eq_value_of_ne_bot hy]
    obtain ⟨z, hz, he⟩ := (v.gradedMap_respects w f h).exists_of_surjective hs
      (w.hasDegree_initialForm (w.value y) y)
    obtain ⟨x, hx, rfl⟩ := v.exists_initialForm hz
    rw [v.gradedMap_initialForm w f h hx] at he
    exact ⟨x, hx, (w.initialForm_eq_initialForm (w.le_value y) ((h x).trans hx)).mp he.symm⟩
  · intro ha z
    induction z using w.principalSymbol_induction with
    | principalSymbol y =>
      by_cases hy : w y = ⊥
      · exact ⟨0, by rw [w.principalSymbol_eq_zero.mpr hy, map_zero]⟩
      obtain ⟨x, hx, hl⟩ := ha y hy
      rw [w.eq_value_of_ne_bot hy] at hx hl
      exact ⟨v.initialForm (w.value y) x, by
        rw [v.gradedMap_initialForm w f h hx, ← w.initialForm_value]
        exact ((w.initialForm_eq_initialForm (w.le_value y) ((h x).trans hx)).mpr hl).symm⟩
    | add u z i j =>
      obtain ⟨a, rfl⟩ := i
      obtain ⟨b, rfl⟩ := j
      exact ⟨a + b, map_add ..⟩

theorem gradedMap_surjective_iff_of_eq (he : ∀ x, w (f x) = v x) :
    Function.Surjective (v.gradedMap w f (fun _ => (he _).le)) ↔
      ∀ y, w y ≠ ⊥ → ∃ x, w (y - f x) < w y := by
  rw [gradedMap_surjective_iff]
  constructor
  · intro hs y hy
    obtain ⟨x, _, hx⟩ := hs y hy
    exact ⟨x, hx⟩
  · intro hs y hy
    obtain ⟨x, hx⟩ := hs y hy
    have h' : w (f x) = w y := w.map_eq_of_sub_lt (by rwa [w.map_sub_swap])
    exact ⟨x, ((he x).symm.trans h').le, hx⟩

theorem gradedMap_bijective_of_surjective (he : ∀ x, w (f x) = v x)
    (hs : Function.Surjective f) :
    Function.Bijective (v.gradedMap w f (fun _ => (he _).le)) := by
  refine ⟨v.gradedMap_injective w f he, (v.gradedMap_surjective_iff_of_eq w f he).mpr ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨x, by rw [sub_self, w.map_zero]; exact bot_lt_iff_ne_bot.mpr hy⟩

theorem gradedMap_algebraMap [Algebra k A] [Algebra k B] [v.Trivial k] [w.Trivial k]
    (hf : ∀ c, f (algebraMap k A c) = algebraMap k B c) (c : k) :
    v.gradedMap w f h (algebraMap _ _ c) = algebraMap _ _ c := by
  rw [← v.initialForm_algebraMap, gradedMap_initialForm _ _ _ _ (v.trivial_le c),
    hf, w.initialForm_algebraMap]

end

section
variable [Algebra k A] [Algebra k B] [v.Trivial k] [w.Trivial k]
  (f : A →ₐ[k] B) (h : ∀ x, w (f x) ≤ v x)

/-- Algebra map on associated graded rings. -/
def gradedAlgHom : v.AssociatedGraded →ₐ[k] w.AssociatedGraded where
  __ := v.gradedMap w f.toRingHom h
  commutes' := v.gradedMap_algebraMap w f.toRingHom h f.commutes

@[simp] theorem gradedAlgHom_apply (z : v.AssociatedGraded) :
    v.gradedAlgHom w f h z = v.gradedMap w f.toRingHom h z := rfl

end

/-! ## Local algebra structure -/

section
variable [Algebra A B] (h : ∀ x, w (algebraMap A B x) = v x)

/-- A convenience instance for valued extensions. Use `letI := v.gradedAlgebra w h`. -/
abbrev gradedAlgebra : Algebra v.AssociatedGraded w.AssociatedGraded :=
  (v.gradedMap w (algebraMap A B) (fun _ => (h _).le)).toAlgebra

theorem gradedAlgebra_algebraMap :
    letI := v.gradedAlgebra w h
    algebraMap v.AssociatedGraded w.AssociatedGraded = v.gradedMap w (algebraMap A B) (fun _ => (h _).le) :=
  rfl

theorem gradedAlgebra_algebraMap_principalSymbol (x : A) :
    letI := v.gradedAlgebra w h
    algebraMap v.AssociatedGraded w.AssociatedGraded (v.principalSymbol x) =
      w.principalSymbol (algebraMap A B x) :=
  v.gradedMap_principalSymbol w _ _ (h x)

theorem gradedAlgebra_algebraMap_initialForm (d : Γ) (x : A) :
    letI := v.gradedAlgebra w h
    algebraMap v.AssociatedGraded w.AssociatedGraded (v.initialForm d x) =
      w.initialForm d (algebraMap A B x) :=
  v.gradedMap_initialForm_of_eq w _ _ (h x) d

theorem gradedAlgebra_respects :
    letI := v.gradedAlgebra w h
    v.grading.Respects w.grading (algebraMap v.AssociatedGraded w.AssociatedGraded) :=
  v.gradedMap_respects w _ _

theorem gradedAlgebra_injective :
    letI := v.gradedAlgebra w h
    Function.Injective (algebraMap v.AssociatedGraded w.AssociatedGraded) :=
  v.gradedMap_injective w (algebraMap A B) h

theorem gradedAlgebra_faithfulSMul :
    letI := v.gradedAlgebra w h
    FaithfulSMul v.AssociatedGraded w.AssociatedGraded := by
  let := v.gradedAlgebra w h
  exact (faithfulSMul_iff_algebraMap_injective ..).mpr (v.gradedAlgebra_injective w h)

theorem gradedAlgebra_isScalarTower (k : Type*) [Field k]
    [Algebra k A] [Algebra k B] [IsScalarTower k A B] [v.Trivial k] [w.Trivial k] :
    letI := v.gradedAlgebra w h
    IsScalarTower k v.AssociatedGraded w.AssociatedGraded := by
  let := v.gradedAlgebra w h
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  rw [← w.principalSymbol_algebraMap, ← v.principalSymbol_algebraMap,
    v.gradedAlgebra_algebraMap_principalSymbol w h,
    ← IsScalarTower.algebraMap_apply]

theorem gradedAlgebra_tower (u : LogValuation C Γ)
    [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (i : ∀ y, u (algebraMap B C y) = w y) (j : ∀ x, u (algebraMap A C x) = v x) :
    letI := v.gradedAlgebra w h
    letI := w.gradedAlgebra u i
    letI := v.gradedAlgebra u j
    IsScalarTower v.AssociatedGraded w.AssociatedGraded u.AssociatedGraded := by
  let := v.gradedAlgebra w h
  let := w.gradedAlgebra u i
  let := v.gradedAlgebra u j
  refine IsScalarTower.of_algebraMap_eq' (v.graded_ext_principalSymbol fun x => ?_)
  rw [RingHom.comp_apply, v.gradedAlgebra_algebraMap_principalSymbol u j,
    v.gradedAlgebra_algebraMap_principalSymbol w h,
    w.gradedAlgebra_algebraMap_principalSymbol u i, ← IsScalarTower.algebraMap_apply]

end

/-! ## Localization at principal symbols -/

section

variable {Γ A B : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [CommRing A] [CommRing B] [Algebra A B]
  (v : LogValuation A Γ) (w : LogValuation B Γ)
  (h : ∀ x, w (algebraMap A B x) = v x)
  (S : Submonoid A) [IsLocalization S B]

/-- Localizing the original ring inverts the symbols of the denominators. -/
theorem isLocalization_gradedAlgebra :
    letI := v.gradedAlgebra w h
    IsLocalization (S.map v.principalSymbol) w.AssociatedGraded := by
  let := v.gradedAlgebra w h
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, x, hx, rfl⟩
    change IsUnit (algebraMap v.AssociatedGraded w.AssociatedGraded (v.principalSymbol x))
    rw [v.gradedAlgebra_algebraMap_principalSymbol w h]
    exact (IsLocalization.map_units B (⟨x, hx⟩ : S)).map w.principalSymbol
  · intro z
    induction z using w.principalSymbol_induction with
    | principalSymbol y =>
      obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj S y
      refine ⟨⟨v.principalSymbol x, ⟨v.principalSymbol s, s, s.property, rfl⟩⟩, ?_⟩
      change w.principalSymbol y * algebraMap v.AssociatedGraded w.AssociatedGraded (v.principalSymbol s) =
        algebraMap v.AssociatedGraded w.AssociatedGraded (v.principalSymbol x)
      rw [v.gradedAlgebra_algebraMap_principalSymbol w h, v.gradedAlgebra_algebraMap_principalSymbol w h,
        ← map_mul]
      exact congrArg w.principalSymbol hx
    | add _ _ i j =>
      obtain ⟨⟨a, s⟩, ha⟩ := i
      obtain ⟨⟨b, t⟩, hb⟩ := j
      refine ⟨⟨a * t + b * s, s * t⟩, ?_⟩
      dsimp only [Submonoid.coe_mul] at *
      rw [map_add, map_mul, map_mul, map_mul, add_mul, ← ha, ← hb,
        mul_assoc, mul_assoc, mul_comm ((algebraMap v.AssociatedGraded w.AssociatedGraded) s)
          ((algebraMap v.AssociatedGraded w.AssociatedGraded) t)]
  · intro x y hxy
    exact ⟨1, by rw [v.gradedAlgebra_injective w h hxy]⟩

end

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.GradedMap


-- >>> OAI.RingTheory.LogValuation.Localization
section
/-!
# Extending logarithmic valuations to a localization

* `v.extendLocalization S hS B` extends to any model `B` of `S⁻¹A` given `hS : ∀ x ∈ S, v x ≠ ⊥`.
* `v.extendFraction B` extends a faithful valuation to the fraction field.
* `localization_ext` and `fraction_ext`: extension uniqueness.

Wraps Mathlib's `Valuation.extendToLocalization`.
-/

section

namespace OAI.RingTheory.LogValuation

open scoped nonZeroDivisors

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {A k : Type*} [CommRing A] [Field k]

section
variable {S : Submonoid A} {B : Type*} [CommRing B] [Algebra A B]

theorem map_localization_mk' [IsLocalization S B] (v : LogValuation B Γ) (x : A) (y : S) :
    v (IsLocalization.mk' B x y) =
      v (algebraMap A B x) + ↑(-v.value (algebraMap A B y)) := by
  have h := v.ne_bot_of_isUnit (IsLocalization.map_units B y)
  apply (WithBot.add_right_inj h).mp
  rw [← v.map_mul, IsLocalization.mk'_spec, add_assoc,
    v.eq_value_of_ne_bot h, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]

variable (S)

/-- Uniqueness of extension to a localization. -/
theorem localization_ext [IsLocalization S B] {v w : LogValuation B Γ}
    (h : ∀ x, v (algebraMap A B x) = w (algebraMap A B x)) : v = w := by
  apply LogValuation.ext; intro b
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective S b
  change v (IsLocalization.mk' B x y) = w (IsLocalization.mk' B x y)
  rw [map_localization_mk', map_localization_mk']
  simp only [value, h]

variable (A)

/-- Uniqueness of extension to a fraction field. -/
theorem fraction_ext [IsFractionRing A B] {v w : LogValuation B Γ}
    (h : ∀ x, v (algebraMap A B x) = w (algebraMap A B x)) : v = w :=
  localization_ext A⁰ h

end

section
variable (v : LogValuation A Γ) (S : Submonoid A) (hS : ∀ x ∈ S, v x ≠ ⊥)
  (B : Type*) [CommRing B] [Algebra A B] [IsLocalization S B]

/-- The extension to a localization at elements with non-bottom value. -/
noncomputable def extendLocalization : LogValuation B Γ :=
  ofValuation (v.toValuation.extendToLocalization (S := S) (fun x hx => hS x hx) B)

@[simp]
theorem extendLocalization_algebraMap (x : A) :
    v.extendLocalization S hS B (algebraMap A B x) = v x :=
  v.toValuation.extendToLocalization_apply_map_apply (S := S) (fun x hx => hS x hx) B x

@[simp]
theorem comap_extendLocalization :
    (v.extendLocalization S hS B).comap (algebraMap A B) = v := by
  apply LogValuation.ext; intro x
  rw [comap_apply, extendLocalization_algebraMap]

@[simp]
theorem extendLocalization_value_algebraMap (x : A) :
    (v.extendLocalization S hS B).value (algebraMap A B x) = v.value x := by
  simp only [value, extendLocalization_algebraMap]

theorem extendLocalization_mk' (x : A) (y : S) :
    v.extendLocalization S hS B (IsLocalization.mk' B x y) =
      v x + ↑(-v.value y) := by
  rw [map_localization_mk', extendLocalization_algebraMap, extendLocalization_value_algebraMap]

instance [Algebra k A] [Algebra k B] [IsScalarTower k A B] [v.Trivial k] :
    (v.extendLocalization S hS B).Trivial k where
  eq_zero' c hc := by
    rw [IsScalarTower.algebraMap_apply k A B, extendLocalization_algebraMap, v.trivial hc]

instance [v.Faithful] : (v.extendLocalization S hS B).Faithful where
  eq_bot_iff' {b} := by
    refine ⟨?_, by rintro rfl; exact LogValuation.map_zero _⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective S b
    change v.extendLocalization S hS B (IsLocalization.mk' B x y) = ⊥ →
      IsLocalization.mk' B x y = 0
    rw [extendLocalization_mk', WithBot.add_eq_bot, or_iff_left WithBot.coe_ne_bot, v.eq_bot_iff]
    rintro rfl
    exact IsLocalization.mk'_zero _

end

section
variable (v : LogValuation A Γ) [v.Faithful]
  (B : Type*) [CommRing B] [Algebra A B] [IsFractionRing A B]

theorem ne_bot_of_nonZeroDivisors (x : A) (hx : x ∈ A⁰) : v x ≠ ⊥ := by
  have : Nontrivial A := by
    refine ⟨0, 1, fun h => (WithBot.coe_ne_bot (a := (0 : Γ))) ?_⟩
    rw [WithBot.coe_zero, ← v.map_one, ← h, v.map_zero]
  exact v.ne_bot (nonZeroDivisors.ne_zero hx)

/-- The extension to a fraction field. -/
noncomputable def extendFraction : LogValuation B Γ :=
  v.extendLocalization A⁰ v.ne_bot_of_nonZeroDivisors B

@[simp]
theorem extendFraction_algebraMap (x : A) :
    v.extendFraction B (algebraMap A B x) = v x :=
  v.extendLocalization_algebraMap _ _ _ _

@[simp]
theorem comap_extendFraction :
    (v.extendFraction B).comap (algebraMap A B) = v :=
  v.comap_extendLocalization _ _ _

@[simp]
theorem extendFraction_value_algebraMap (x : A) :
    (v.extendFraction B).value (algebraMap A B x) = v.value x :=
  v.extendLocalization_value_algebraMap _ _ _ _

instance [Algebra k A] [Algebra k B] [IsScalarTower k A B] [v.Trivial k] :
    (v.extendFraction B).Trivial k := by
  unfold extendFraction
  infer_instance

instance : (v.extendFraction B).Faithful := by
  unfold extendFraction
  infer_instance

end

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.Localization


-- >>> OAI.RingTheory.LogValuation.Norm
section
/-!
# Rank-one valuations

Pass between normed fields and real-valued logarithmic valuations.
`logNorm A` is defined more generally for rings with a multiplicative nonarchimedean norm.
-/

section

namespace OAI.RingTheory.LogValuation

noncomputable section

/-- Logarithm as an order isomorphism on nonnegative reals. -/
def logBot (x : ℝ) : WithBot ℝ :=
  if x = 0 then ⊥ else ↑(Real.log x)

/-- Exponential from negative infinity. -/
def expBot : WithBot ℝ → ℝ :=
  WithBot.recBotCoe 0 Real.exp

@[simp] theorem logBot_zero : logBot 0 = ⊥ := by simp [logBot]
theorem logBot_of_ne_zero {x : ℝ} (hx : x ≠ 0) : logBot x = Real.log x := ite_eq_right hx
@[simp] theorem logBot_one : logBot 1 = 0 := by simp [logBot]
@[simp] theorem expBot_bot : expBot ⊥ = 0 := rfl
@[simp] theorem expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl
@[simp] theorem expBot_zero : expBot 0 = 1 := Real.exp_zero

theorem expBot_strictMono : StrictMono expBot := by
  rintro (_ | x) (_ | y) h
  · exact (lt_irrefl _ h).elim
  · exact Real.exp_pos y
  · exact (not_lt.mpr bot_le h).elim
  · exact Real.exp_strictMono (WithBot.coe_lt_coe.mp h)

@[simp] theorem expBot_nonneg (x : WithBot ℝ) : 0 ≤ expBot x :=
  expBot_strictMono.monotone bot_le

@[simp] theorem expBot_le_expBot {x y} : expBot x ≤ expBot y ↔ x ≤ y :=
  expBot_strictMono.le_iff_le

@[simp] theorem expBot_lt_expBot {x y} : expBot x < expBot y ↔ x < y :=
  expBot_strictMono.lt_iff_lt

@[simp] theorem expBot_inj {x y} : expBot x = expBot y ↔ x = y :=
  expBot_strictMono.injective.eq_iff

@[simp] theorem expBot_logBot {x} (hx : 0 ≤ x) : expBot (logBot x) = x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rw [logBot_of_ne_zero hx.ne', expBot_coe, Real.exp_log hx]

@[simp] theorem logBot_expBot (x) : logBot (expBot x) = x :=
  expBot_inj.mp (expBot_logBot (expBot_nonneg x))

theorem expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  cases x <;> cases y <;> simp [← WithBot.coe_add, Real.exp_add]

theorem logBot_mul (x y : ℝ) : logBot (x * y) = logBot x + logBot y := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  rcases eq_or_ne y 0 with rfl|hy
  · simp
  rw [logBot_of_ne_zero (mul_ne_zero hx hy), logBot_of_ne_zero hx, logBot_of_ne_zero hy,
      Real.log_mul hx hy, WithBot.coe_add]

theorem logBot_le {x : ℝ} (hx : 0 ≤ x) {y} : logBot x ≤ y ↔ x ≤ expBot y := by
  rw [← expBot_le_expBot, expBot_logBot hx]

theorem le_logBot {x : ℝ} (hx : 0 ≤ x) {y} : y ≤ logBot x ↔ expBot y ≤ x := by
  rw [← expBot_le_expBot, expBot_logBot hx]

theorem logBot_lt {x : ℝ} (hx : 0 ≤ x) {y} : logBot x < y ↔ x < expBot y := by
  rw [← expBot_lt_expBot, expBot_logBot hx]

theorem lt_logBot {x : ℝ} (hx : 0 ≤ x) {y} : y < logBot x ↔ expBot y < x := by
  rw [← expBot_lt_expBot, expBot_logBot hx]

theorem logBot_eq {x : ℝ} (hx : 0 ≤ x) {y} : logBot x = y ↔ x = expBot y := by
  rw [← expBot_inj, expBot_logBot hx]

theorem eq_logBot {x : ℝ} (hx : 0 ≤ x) {y} : y = logBot x ↔ expBot y = x := by
  rw [← expBot_inj, expBot_logBot hx]

section Norm

variable (A : Type*) [SeminormedCommRing A] [NormOneClass A] [NormMulClass A]
  [IsUltrametricDist A]

/-- The log valuation corresponding to a multiplicative ultrametric norm. -/
def logNorm : LogValuation A ℝ where
  toFun x := logBot ‖x‖
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by simp [norm_mul, logBot_mul]
  map_add' x y := by
    rw [logBot_le (norm_nonneg _), expBot_strictMono.monotone.map_max,
      expBot_logBot (norm_nonneg _), expBot_logBot (norm_nonneg _)]
    exact IsUltrametricDist.norm_add_le_max _ _

variable {A}

theorem logNorm_apply (x : A) : logNorm A x = logBot ‖x‖ := rfl

@[simp] theorem expBot_logNorm (x : A) : expBot (logNorm A x) = ‖x‖ :=
  expBot_logBot (norm_nonneg _)

theorem logNorm_value (x : A) : (logNorm A).value x = Real.log ‖x‖ := by
  simp only [LogValuation.value, logNorm_apply, logBot]
  split_ifs <;> simp_all

theorem logNorm_le {x : A} {y} : logNorm A x ≤ y ↔ ‖x‖ ≤ expBot y :=
  logBot_le (norm_nonneg _)

theorem le_logNorm {x : A} {y} : y ≤ logNorm A x ↔ expBot y ≤ ‖x‖ :=
  le_logBot (norm_nonneg _)

theorem logNorm_lt {x : A} {y} : logNorm A x < y ↔ ‖x‖ < expBot y :=
  logBot_lt (norm_nonneg _)

theorem lt_logNorm {x : A} {y} : y < logNorm A x ↔ expBot y < ‖x‖ :=
  lt_logBot (norm_nonneg _)

theorem logNorm_eq {x : A} {y} : logNorm A x = y ↔ ‖x‖ = expBot y :=
  logBot_eq (norm_nonneg _)

theorem eq_logNorm {x : A} {y} : y = logNorm A x ↔ expBot y = ‖x‖ :=
  eq_logBot (norm_nonneg _)

end Norm

instance (A : Type*) [NormedCommRing A] [NormOneClass A] [NormMulClass A]
    [IsUltrametricDist A] : (logNorm A).Faithful where
  eq_bot_iff' := logNorm_eq.trans norm_eq_zero

theorem logNorm_of_ne_zero {A : Type*} [NormedCommRing A] [NormOneClass A] [NormMulClass A]
    [IsUltrametricDist A] {x : A} (h : x ≠ 0) : logNorm A x = ↑(Real.log ‖x‖) :=
  logBot_of_ne_zero (norm_ne_zero_iff.mpr h)

section Trivial

variable {k A : Type*} [Field k] [SeminormedCommRing A] [NormOneClass A] [NormMulClass A]
  [IsUltrametricDist A] [Algebra k A]

theorem logNorm_trivial_iff :
    (logNorm A).Trivial k ↔ ∀ c : k, c ≠ 0 → ‖algebraMap k A c‖ = 1 := by
  constructor
  · intro _ c hc
    simpa using logNorm_eq.mp ((logNorm A).trivial hc)
  · exact fun h => ⟨fun c hc => logNorm_eq.mpr (by simpa using h c hc)⟩

theorem norm_algebraMap_of_trivial [(logNorm A).Trivial k] {c : k} (hc : c ≠ 0) :
    ‖algebraMap k A c‖ = 1 :=
  logNorm_trivial_iff.mp inferInstance _ hc

end Trivial

section

variable {K : Type*} [Field K] (v : LogValuation K ℝ)

theorem isNonarchimedean_expBot : IsNonarchimedean (fun x => expBot (v x)) :=
  fun x y =>
    (expBot_strictMono.monotone (v.map_add x y)).trans_eq (expBot_strictMono.monotone.map_max)

/-- Exponentiate a log valuation. -/
def toAbsoluteValue : AbsoluteValue K ℝ := {
  toFun x := expBot (v x)
  map_mul' x y := by rw [v.map_mul, expBot_add]
  nonneg' _ := expBot_nonneg _
  eq_zero' x := (expBot_inj (y := ⊥)).trans v.eq_bot_iff
, add_le' x y := (v.isNonarchimedean_expBot x y).trans (max_le
    (le_add_of_nonneg_right (expBot_nonneg _))
    (le_add_of_nonneg_left (expBot_nonneg _)))
}

/-- Equip the field with the corresponding norm.
Also use `v.ultrametric` and `v.logNorm_eq_self`. -/
abbrev toNormedField : NormedField K := v.toAbsoluteValue.toNormedField

theorem toNormedField_norm (x : K) :
    letI := v.toNormedField
    ‖x‖ = expBot (v x) := rfl

theorem ultrametric :
    letI := v.toNormedField
    IsUltrametricDist K := by
  let := v.toNormedField
  refine ⟨fun x y z => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel x y z]
  exact v.isNonarchimedean_expBot ..

theorem logNorm_eq_self :
    letI := v.toNormedField
    letI := v.ultrametric
    logNorm K = v := by
  apply LogValuation.ext; intro x
  exact logBot_expBot _

end

end

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.Norm


-- >>> OAI.Analysis.Nonarchimedean.GaussCylinder.Reduction
section
/-!
# Reductions of a Gauss cylinder

At any positive radius, after clearing a unit denominator, every reduced element
is generated by the variable and degree-zero rescalings of base field elements.
At radius one this bounds the residue p-rank by the graded transcendence degree
of the base field plus one. At smaller radii the same description lets us bound
the relative displacement of two maps agreeing on the scales. In particular,
a potent arc fixing the scales remains potent when restricted to the base field.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.Dimension OAI.RingTheory.LogValuation

noncomputable section

namespace OAI.Analysis.Nonarchimedean.GaussCylinder

universe u

open IntermediateField

variable {K F : Type u} [NormedField K] [NormedField F] [NormedAlgebra K F]
  {τ : ℝ × ℕ → F} (h : GaussCylinder K τ)


include h

variable [IsUltrametricDist F]

/-! ## Reductions -/

variable [IsUltrametricDist K]

omit [IsUltrametricDist K] in
def variableBall : UnitBall F := ⟨τ (0, 1), h.norm_variable.le⟩

omit [IsUltrametricDist F] in
lemma scaled_le (d : ℝ) (a : K) :
    ‖(algebraMap K F) a * τ (-d, 0)‖ ≤ 1 ↔ (logNorm K) a ≤ d := by
  rw [norm_mul, norm_algebraMap', h.norm_monomial]
  change _ * Real.exp (-d) ≤ _ ↔ _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _), logNorm_le, expBot_coe]

/-- Normalize from log degree `d` to degree zero. We use zero outside the filtration. -/
def scaled (d : ℝ) (a : K) : UnitBall F :=
  if ha : (logNorm K) a ≤ d then ⟨_, (h.scaled_le d a).mpr ha⟩ else 0

lemma scaled_val {d : ℝ} {a : K} (ha : (logNorm K) a ≤ d) :
    (h.scaled d a : F) = (algebraMap K F) a * τ (-d, 0) := by
  simp [scaled, ha]

/-- Every element of any positive-radius reduction can be written, up to denominator, using
scaled elements and the variable. -/
lemma clear_denominators {r : ℝ} (hr : 0 < r) (S : Subring (Reduction r F))
    (hs : ∀ (d : ℝ) (a : K), (logNorm K) a ≤ d → Reduction.mk r (h.scaled d a) ∈ S)
    (hz : Reduction.mk r h.variableBall ∈ S)
    (x : Reduction r F) :
    ∃ q ∈ S, IsUnit q ∧ x * q ∈ S := by
  let T := Algebra.adjoin K (Set.range τ)
  -- All polynomial elements of norm at most one work without denominators.
  have poly (y : UnitBall F) (hy : (y : F) ∈ T) : Reduction.mk r y ∈ S := by
    obtain ⟨D, a, he⟩ := exists_sum_monomials h.monomial_zero h.monomial_add hy
    have bnd d (hd : d ∈ D) : (logNorm K) (a d) ≤ ↑(-d.1) := by
      rw [← h.scaled_le, neg_neg]
      have bound := h.orthogonal Function.injective_id D a d hd
      simp only [id_eq, he] at bound
      rw [h.monomial_eq_scale_mul_pow d, ← mul_assoc, norm_mul, norm_pow, h.norm_variable,
        one_pow, mul_one] at bound
      exact bound.trans y.norm_le
    have hy' : y = ∑ d ∈ D, h.scaled (-d.1) (a d) * h.variableBall ^ d.2 := by
      apply UnitBall.ext
      rw [UnitBall.coe_sum, ← he]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [UnitBall.coe_mul, UnitBall.coe_pow, h.scaled_val (bnd d hd), neg_neg,
        mul_assoc, h.monomial_eq_scale_mul_pow d]
      rfl
    rw [hy', map_sum]
    refine sum_mem fun d hd ↦ ?_
    rw [map_mul, map_pow]
    exact mul_mem (hs _ _ (bnd d hd)) (pow_mem hz _)

  induction x using Reduction.induction_on with
  | mk x =>
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (h.dense_adjoin x) _ (lt_min hr zero_lt_one)
    rw [dist_comm, dist_eq_norm, lt_min_iff] at hxy
    have hy' : ‖y‖ ≤ 1 := by
      simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max (y - x) x).trans
        (max_le hxy.2.le x.norm_le)
    let Y : UnitBall F := ⟨y, hy'⟩
    rw [← Reduction.mk_eq_mk_of_lt (show ‖Y - x‖ < r from hxy.1)]
    -- Rescale numerator and denominator so the denominator has norm exactly one.
    obtain ⟨a, ha, b, hb, he⟩ := mem_adjoin_iff_div.mp hy
    by_cases hb' : b = 0
    · have hY : Y = 0 := UnitBall.ext (by simpa [Y, hb'] using he)
      exact ⟨1, one_mem _, isUnit_one, by rw [hY, map_zero, zero_mul]; exact zero_mem _⟩
    have hp := norm_pos_iff.mpr hb'
    obtain ⟨d, hd⟩ := h.exists_scale (inv_pos.mpr hp)
    have hn : ‖b * τ (d, 0)‖ = 1 := by rw [norm_mul, hd, mul_inv_cancel₀ hp.ne']
    let B : UnitBall F := ⟨_, hn.le⟩
    have hm : τ (d, 0) ∈ T := Algebra.subset_adjoin (Set.mem_range_self _)
    refine ⟨_, poly B (mul_mem hb hm), (UnitBall.isUnit_iff.mpr hn).map _, ?_⟩
    rw [← map_mul]
    apply poly
    change y * (b * τ _) ∈ T
    rw [← mul_assoc, (eq_div_iff hb').mp he]
    exact mul_mem ha hm

/-- Send a symbol to the residue obtained by scaling. -/
def symbol : ((logNorm K)).AssociatedGraded →+* ResidueRing F :=
  ((logNorm K)).gradedLift (fun d a ↦ ResidueRing.mk (h.scaled d a))
    (fun d a ha ↦ by
      rw [ResidueRing.mk_eq_zero, UnitBall.norm_eq, h.scaled_val ha.le, norm_mul,
        norm_algebraMap', h.norm_monomial]
      change _ * Real.exp (-d) < 1
      rwa [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _), ← expBot_coe,
        ← logNorm_lt])
    (fun _ _ _ ha hb ↦ by
      rw [← map_add]
      apply congrArg
      exact UnitBall.ext (by rw [h.scaled_val (((logNorm K)).map_add_le ha hb), UnitBall.coe_add,
        h.scaled_val ha, h.scaled_val hb, map_add, add_mul]))
    (by
      rw [← map_one ResidueRing.mk]
      apply congrArg
      exact UnitBall.ext (by
        rw [h.scaled_val (by simp), UnitBall.coe_one, neg_zero, map_one, one_mul]
        exact h.monomial_zero))
    (fun d e a b ha hb ↦ by
      have hab : (logNorm K) (a * b) ≤ ↑(d + e) := by
        rw [((logNorm K)).map_mul]
        exact add_le_add ha hb
      rw [← map_mul]
      apply congrArg
      exact UnitBall.ext (by
        rw [h.scaled_val hab, UnitBall.coe_mul, h.scaled_val ha, h.scaled_val hb,
          map_mul, mul_mul_mul_comm ((algebraMap K F) a) (τ _), ← h.monomial_add, neg_add]
        simp))

lemma symbol_initialForm {d : ℝ} {a : K} (ha : (logNorm K) a ≤ d) :
    h.symbol (((logNorm K)).initialForm d a) = ResidueRing.mk (h.scaled d a) :=
  ((logNorm K)).gradedLift_initialForm _ _ _ _ _ ha

open Polynomial in
/-- If the graded transcendence degree is less than `n`, then no `n + 1`
residues in the cylinder are p-independent. -/
theorem not_isPIndependent_residue {k : Type u} [Field k] [Algebra k K] [(logNorm K).Trivial k]
    {p n : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hd : enatTrdeg k ((logNorm K)).AssociatedGraded < n) :
    ¬ ∃ a : Fin (n + 1) → ResidueRing F, IsPIndependent p a := by
  let φ := eval₂RingHom h.symbol (ResidueRing.mk h.variableBall)
  -- Use the k-algebra structure induced by φ.
  let : Algebra k (ResidueRing F) := (φ.comp (algebraMap k _)).toAlgebra
  let f : Polynomial ((logNorm K)).AssociatedGraded →ₐ[k] ResidueRing F := { φ with commutes' := fun _ ↦ rfl }
  have : IsFractionRing f.range (ResidueRing F) := by
    apply IsFractionRing.of_field
    intro x
    have hs (d : ℝ) (a : K) (ha : (logNorm K) a ≤ d) : ResidueRing.mk (h.scaled d a) ∈ f.range :=
      ⟨C (((logNorm K)).initialForm d a), (eval₂_C ..).trans (h.symbol_initialForm ha)⟩
    have hz : ResidueRing.mk h.variableBall ∈ f.range := ⟨X, eval₂_X ..⟩
    obtain ⟨q, hq, unit, hx⟩ := h.clear_denominators zero_lt_one f.range.toSubring hs hz x
    exact ⟨⟨_, hx⟩, ⟨_, hq⟩, (mul_div_cancel_right₀ x unit.ne_zero).symm⟩
  have lt : enatTrdeg k (ResidueRing F) < n + 1 := calc
    _ = enatTrdeg k f.range := enatTrdeg_of_isFractionRing ..
    _ ≤ enatTrdeg k (Polynomial ((logNorm K)).AssociatedGraded) := enatTrdeg_range_le _
    _ = enatTrdeg k ((logNorm K)).AssociatedGraded + 1 := by
      rw [← enatTrdeg_add_eq k ((logNorm K)).AssociatedGraded, enatTrdeg_polynomial]
    _ < _ := (ENat.add_lt_add_iff_right (by simp)).mpr hd
  rintro ⟨a, ha⟩
  apply lt.not_ge
  simpa using card_le_enatTrdeg (ha.algebraicIndependent k)

/-! ## Restricting the motion -/

/-- If contracting maps agree on the scales, their relative displacement is
bounded in terms of that on `K` and that on the variable. -/
theorem displacement_le {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [NormMulClass A]
    [NormOneClass A] {f g :ContractiveHom F A}
    (hs : ∀ d, f (τ (d, 0)) = g (τ (d, 0))) {c : ℝ}
    (hk : ∀ a, ‖f ((algebraMap K F) a) - g ((algebraMap K F) a)‖ ≤ c * ‖a‖) (hz : ‖f (τ (0, 1)) - g (τ (0, 1))‖ ≤ c)
    (x : F) : ‖f x - g x‖ ≤ c * ‖x‖ := by
  have hc := (norm_nonneg _).trans hz
  have mul (y : F) d :
      ‖f (y * τ (d, 0)) - g (y * τ (d, 0))‖ = ‖f y - g y‖ * ‖τ (d, 0)‖ := by
    rw [map_mul, map_mul, hs, ← sub_mul, norm_mul, g.norm_map]
  have ball (y : F) (hy : ‖y‖ ≤ 1) : ‖f y - g y‖ ≤ c := by
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    have pos := hc.trans_lt hr
    -- The reductions agree on generators, so agree everywhere by clearing denominators.
    let S := (Reduction.map r f).eqLocus (Reduction.map r g)
    have mem (w : UnitBall F) : Reduction.mk r w ∈ S ↔ ‖f w - g w‖ < r := by
      change Reduction.map r f _ = Reduction.map r g _ ↔ _
      rw [Reduction.map_mk, Reduction.map_mk]
      exact Reduction.mk_eq_mk pos
    have mem_scaled (d : ℝ) (a : K) (ha : (logNorm K) a ≤ d) : Reduction.mk r (h.scaled d a) ∈ S := by
      rw [mem, h.scaled_val ha, mul]
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hk a) (norm_nonneg _))
      rw [mul_assoc, ← norm_algebraMap' F a, ← norm_mul]
      exact (mul_le_of_le_one_right hc ((h.scaled_le ..).mpr ha)).trans_lt hr
    let w : UnitBall F := ⟨y, hy⟩
    obtain ⟨q, hq, unit, hw⟩ :=
      h.clear_denominators pos S mem_scaled ((mem _).mpr (hz.trans_lt hr)) (Reduction.mk r w)
    apply le_of_lt
    apply (mem w).mp
    change Reduction.map r f _ = Reduction.map r g _ at hq hw ⊢
    rw [map_mul, map_mul, hq] at hw
    exact (unit.map (Reduction.map r g)).mul_right_cancel hw
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨d, hd⟩ := h.exists_scale (inv_pos.mpr (norm_pos_iff.mpr hx))
  have one : ‖x * τ (d, 0)‖ = 1 := by
    rw [norm_mul, hd, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  rw [← div_le_iff₀ (norm_pos_iff.mpr hx), div_eq_mul_inv, ← hd, ← mul]
  exact ball _ one.le

/-- A potent arc restricts to a potent arc, if the scales are fixed. -/
theorem isPotentArc_comp {r : ℝ} {a : F →+* PowerSeries F} (ha : IsPotentArc r a)
    (hs : ∀ d, a (τ (d, 0)) = PowerSeries.C (τ (d, 0))) :
    IsPotentArc r (a.comp (algebraMap K F)) where
  radius_pos := ha.radius_pos
  constantCoeff_eq x := ha.constantCoeff_eq ((algebraMap K F) x)
  weight_le x n := (ha.weight_le ((algebraMap K F) x) n).trans_eq (norm_algebraMap' F x)
  weight_tendsto x := ha.weight_tendsto ((algebraMap K F) x)
  exists_displacement_gt c hc := by
    by_contra! contra
    let R : Radius := ⟨r, ha.radius_pos⟩
    let f :ContractiveHom F (Tate F R) :=
      ⟨Tate.lift a ha.weight_tendsto, fun x ↦ Tate.norm_le_iff.mpr (ha.weight_le x)⟩
    let g :ContractiveHom F (Tate F R) := ⟨MvTate.constantHom, fun x ↦ (MvTate.norm_constantHom x).le⟩
    have cf x n : Tate.coeff n (f x - g x) = if n = 0 then 0 else Tate.coeff n (f x) := by
      rw [map_sub]
      change PowerSeries.coeff n (a x) - PowerSeries.coeff n (PowerSeries.C x) = _
      rw [PowerSeries.coeff_C]
      split
      · subst n
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        exact sub_eq_zero.mpr (ha.constantCoeff_eq x)
      · exact sub_zero _
    have hz : ‖f (τ (0, 1)) - g (τ (0, 1))‖ < 1 := by
      apply Tate.norm_lt_iff.mpr
      intro n
      rw [cf]
      split
      · rw [norm_zero, zero_mul]; exact zero_lt_one
      · rw [← h.norm_variable]
        exact Tate.coeff_lt_of_field ha.radius_pos a ha.weight_le ha.weight_tendsto
          (h.monomial_ne_zero _) ‹_›
    let d := max c ‖f (τ (0, 1)) - g (τ (0, 1))‖
    have hd : 0 ≤ d := le_max_of_le_right (norm_nonneg _)
    obtain ⟨x, n, hn, hgt⟩ := ha.exists_displacement_gt d (max_lt hc hz)
    have he (y : K) : ‖f ((algebraMap K F) y) - g ((algebraMap K F) y)‖ ≤ d * ‖y‖ := by
      refine Tate.norm_le_iff.mpr fun i ↦ ?_
      rw [cf]
      split
      · rw [norm_zero, zero_mul]
        exact mul_nonneg hd (norm_nonneg _)
      · exact (contra y i ‹_›).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    have hx := Tate.norm_le_iff.mp
      (h.displacement_le (fun b ↦ Tate.toPowerSeries_injective (hs b)) he (le_max_right ..) x) n
    rw [cf, ite_eq_right hn] at hx
    exact hgt.not_ge hx

end OAI.Analysis.Nonarchimedean.GaussCylinder
end
-- <<< OAI.Analysis.Nonarchimedean.GaussCylinder.Reduction


-- >>> OAI.RingTheory.LogValuation.OrthogonalPMonomials
section
/-!
# Orthogonality of p-monomials for valuations

The condition `v.OrthogonalPMonomials p x` says that p-expansions respect the filtration.
Here we record basic functorialities.
-/

section

open OAI.RingTheory.Frobenius

namespace OAI.RingTheory.LogValuation

variable {ι : Type*} [Finite ι]
variable {A B Γ Δ : Type*} [CommRing A] [CommRing B]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

/-- Orthogonality of p-monomials: p-monomial sums have no cancellation in the
leading term. Typically used with `x` a p-basis or p-independent. -/
def OrthogonalPMonomials (v : LogValuation A Γ) (p : ℕ) (x : ι → A) : Prop :=
  ∀ (c : (ι → Fin p) → A) (e : ι → Fin p), v (c e ^ p * pMonomial x e) ≤ v (pSum p x c)

variable {p : ℕ} {v : LogValuation A Γ} {w : LogValuation B Γ} {x : ι → A}

namespace OrthogonalPMonomials

theorem coeff (h : v.OrthogonalPMonomials p x) (hx : IsPBasis p x) (r : A) (e : ι → Fin p) :
    v (hx.coeff r e ^ p * pMonomial x e) ≤ v r := by
  simpa only [hx.pSum_coeff] using h (hx.coeff r) e

theorem of_coeff (hx : IsPBasis p x)
    (h : ∀ r e, v (hx.coeff r e ^ p * pMonomial x e) ≤ v r) :
    v.OrthogonalPMonomials p x := by
  intro c e
  simpa only [hx.coeff_pSum] using h (pSum p x c) e

/-- Orthogonality computes the value of a p-expansion as a maximum. -/
theorem map_pSum_eq [Fintype (ι → Fin p)] (h : v.OrthogonalPMonomials p x) (c : (ι → Fin p) → A) :
    v (pSum p x c) = Finset.univ.sup (fun e => v (c e ^ p * pMonomial x e)) := by
  apply le_antisymm
  · rw [pSum_eq]
    apply v.map_sum_le
    exact fun e he => Finset.le_sup (f := fun e => v (c e ^ p * pMonomial x e)) he
  exact Finset.sup_le fun e _ => h c e

theorem independent [NeZero p] [IsFrobeniusExponent A p] [IsDomain A] [v.Faithful]
    (h : v.OrthogonalPMonomials p x) (hx : ∀ i, x i ≠ 0) : IsPIndependent p x := by
  rw [isPIndependent_iff]
  intro c hc
  ext e
  change c e = 0
  by_contra hce
  have hn : pMonomial x e ≠ 0 := by
    let := Fintype.ofFinite ι
    rw [pMonomial_eq]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)
  have hle := h c e
  rw [hc, v.map_zero, le_bot_iff, v.eq_bot_iff] at hle
  exact mul_ne_zero (pow_ne_zero _ hce) hn hle

protected theorem map (h : v.OrthogonalPMonomials p x) (f : Γ →+o Δ) : (v.map f).OrthogonalPMonomials p x :=
  fun c e => (OrderHomClass.monotone f).withBot_map (h c e)

theorem comap (f : A →+* B) (h : w.OrthogonalPMonomials p (fun i => f (x i))) :
    (w.comap f).OrthogonalPMonomials p x := by
  intro c e
  rw [comap_apply, comap_apply, map_mul, map_pow, map_pMonomial, map_pSum]
  exact h (fun e => f (c e)) e

/-- p-orthogonality is preserved extending coefficients by localization. -/
theorem localization (S : Submonoid A) [Algebra A B] [IsLocalization S B]
    (h : (w.comap (algebraMap A B)).OrthogonalPMonomials p x) :
    w.OrthogonalPMonomials p (fun i => algebraMap A B (x i)) := by
  intro c e
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite S c
  have hb' : ∀ i, ∃ a : A, algebraMap A B a = (algebraMap A B b • c) i := by
    intro i
    obtain ⟨a, ha⟩ := hb i
    exact ⟨a, ha.trans (Algebra.smul_def _ _)⟩
  choose d hd using hb'
  have H := h d e
  rw [comap_apply, comap_apply, map_pSum, funext hd, pSum_smul,
    map_mul, map_pow, map_pMonomial, hd, Pi.smul_apply, smul_eq_mul,
    mul_pow, mul_assoc, w.map_mul, w.map_mul ((algebraMap A B b) ^ p)] at H
  exact (WithBot.add_le_add_iff_left
    (w.ne_bot_of_isUnit ((IsLocalization.map_units B b).pow p))).mp H

end OrthogonalPMonomials

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.OrthogonalPMonomials

