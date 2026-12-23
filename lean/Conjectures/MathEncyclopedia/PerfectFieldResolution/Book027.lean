import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Hom.Monoid
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.Zorn
import Mathlib.RingTheory.HahnSeries.Summable
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book000
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book001
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book007
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book008
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book009
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book014
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book015
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book016
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book017
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book018
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book026

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.

private abbrev _OaiProj {T : Sort _} (_ : T) := T



-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Weight.Basic
section
/-!
# Degree grading by real weights

A real weight on a graded subalgebra determines the leading degree and
homogeneous components of each element. We extend these operations to the
fraction field by embedding it in a Hahn series field.

* `valuation` records the largest degree as a real value inside `ValueField`.
* `lead` gives the multiplicative leading part.
* `coeff d` projects linearly onto the component of weight `d`.

Every element of the subalgebra is a finite sum of homogeneous components.
The leading part and component maps extend to arbitrary rational functions,
whose Hahn expansions may have infinite support.
-/

open OAI.RingTheory

section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded

/-- Real degree grading, with coefficient extraction extended to the field. -/
structure Weight {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) where
  valuation : LogValuation K ValueField
  lead : K →*₀ K
  coeff : ValueField → K →ₗ[k] K
  value_real (f : K) : valuation.value f ∈ Set.range (algebraMap ℝ ValueField)
  valuation_trivial : valuation.Trivial k
  lead_algebraMap (a : k) : lead (algebraMap k K a) = algebraMap k K a
  coeff_value (f : K) : coeff (valuation.value f) f = lead f
  coeff_of_lt {f : K} {d : ValueField} : valuation f < ↑d → coeff d f = 0
  coeff_lead (d : ValueField) (f : K) :
    coeff d (lead f) = if valuation f = ↑d then lead f else 0
  coeff_lead_mul (d : ValueField) (f g : K) :
    coeff d (lead f * g) = lead f * coeff (d - valuation.value f) g
  coeff_mem {d : ValueField} {f : K} : f ∈ A → coeff d f ∈ A
  coeff_coeff (d e : ValueField) {f : K} (hf : f ∈ A) :
    coeff d (coeff e f) = if e = d then coeff e f else 0
  exists_sum_coeff {f : K} : f ∈ A → ∃ s : Finset ValueField, ∑ d ∈ s, coeff d f = f

namespace Weight

instance _oaiInst9 : _OaiProj (@valuation_trivial) := @valuation_trivial

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable (W : Weight A) {f g : K} {d : ValueField}

/-- A pure-degree (or zero) field element. -/
def Homogeneous (f : K) : Prop := W.lead f = f

/-! ### Leading terms -/

@[simp]
theorem lead_eq_zero : W.lead f = 0 ↔ f = 0 := map_eq_zero W.lead

theorem lead_ne_zero (hf : f ≠ 0) : W.lead f ≠ 0 := W.lead_eq_zero.not.mpr hf

theorem coeff_eq_lead (hf : W.valuation f = ↑d) : W.coeff d f = W.lead f :=
  W.valuation.value_eq hf ▸ W.coeff_value f

theorem coeff_of_le (hf : W.valuation f ≤ ↑d) :
    W.coeff d f = if W.valuation f = ↑d then W.lead f else 0 := by
  rcases hf.eq_or_lt with h | h
  · rw [ite_eq_left h, W.coeff_eq_lead h]
  · rw [ite_eq_right h.ne, W.coeff_of_lt h]

/-- If coefficient support is restricted to one degree, then this is the
value (unless zero) and the element is homogeneous. -/
theorem of_coeff_single {d : WithBot ValueField}
    (hf : ∀ e, W.coeff e f = if d = ↑e then f else 0) :
    W.Homogeneous f ∧ (f ≠ 0 → W.valuation f = d) := by
  by_cases h : f = 0
  · simp [h, Homogeneous]
  have hc := hf (W.valuation.value f)
  rw [W.coeff_value] at hc
  split at hc
  next he => exact ⟨hc, fun _ => (W.valuation.eq_value h).trans he.symm⟩
  next => exact (W.lead_ne_zero h hc).elim

theorem homogeneous_lead (f : K) : W.Homogeneous (W.lead f) :=
  (W.of_coeff_single (fun e => W.coeff_lead e f)).1

@[simp]
theorem lead_lead (f : K) : W.lead (W.lead f) = W.lead f := W.homogeneous_lead f

@[simp]
theorem valuation_lead (f : K) : W.valuation (W.lead f) = W.valuation f := by
  by_cases h : f = 0
  · simp [h]
  exact (W.of_coeff_single (fun e => W.coeff_lead e f)).2 (W.lead_ne_zero h)

@[simp]
theorem value_lead (f : K) : W.valuation.value (W.lead f) = W.valuation.value f := by
  simp only [LogValuation.value, W.valuation_lead]

theorem valuation_lt_of_coeff_eq_zero (h : W.valuation f ≤ ↑d) (h' : W.coeff d f = 0) :
    W.valuation f < ↑d := by
  refine h.lt_of_ne fun he => ?_
  rw [W.coeff_eq_lead he, W.lead_eq_zero] at h'
  simp [h'] at he

theorem sub_lead (h : f ≠ 0) : W.valuation (f - W.lead f) < W.valuation f := by
  rw [W.valuation.eq_value h]
  apply W.valuation_lt_of_coeff_eq_zero
  · apply W.valuation.map_sub_le (W.valuation.le_value f)
    rw [W.valuation_lead]; exact W.valuation.le_value f
  · rw [map_sub, W.coeff_value, W.coeff_lead, ite_eq_left (W.valuation.eq_value h), sub_self]

theorem lead_mem (h : f ∈ A) : W.lead f ∈ A :=
  W.coeff_value f ▸ W.coeff_mem h

theorem lead_sum {ι : Type*} (s : Finset ι) (x : ι → K)
    (h : ∀ i ∈ s, W.valuation (x i) ≤ W.valuation (∑ j ∈ s, x j)) :
    W.lead (∑ i ∈ s, x i) =
      ∑ i ∈ s, if W.valuation (x i) = W.valuation (∑ j ∈ s, x j) then W.lead (x i) else 0 := by
  rw [← W.coeff_value, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases (h i hi).eq_or_lt with he | hl
  · have hv : W.valuation.value (x i) = W.valuation.value (∑ j ∈ s, x j) := by
      unfold LogValuation.value
      rw [he]
    rw [← hv, W.coeff_value, ite_eq_left he]
  · rw [W.coeff_of_lt (hl.trans_le (W.valuation.le_value _)), ite_eq_right hl.ne]

theorem lead_mem_span_tight {s : Set K} (hf : f ∈ Submodule.span k s)
    (h : ∀ x ∈ s, W.valuation x ≤ W.valuation f) :
    W.lead f ∈ Submodule.span k (W.lead '' {x ∈ s | W.valuation x = W.valuation f}) := by
  by_cases hf0 : f = 0
  · simp [hf0]
  let M := Submodule.span k (W.lead '' {x ∈ s | W.valuation x = W.valuation f})
  have incl : Submodule.span k s ≤ M.comap (W.coeff (W.valuation.value f)) := by
    refine Submodule.span_le.mpr fun x hx => ?_
    change W.coeff _ x ∈ M
    rcases (h x hx).eq_or_lt with he | hl
    · rw [W.coeff_eq_lead (he.trans (W.valuation.eq_value hf0))]
      exact Submodule.subset_span ⟨x, ⟨hx, he⟩, rfl⟩
    · rw [W.coeff_of_lt (hl.trans_le (W.valuation.le_value _))]
      exact M.zero_mem
  rw [← W.coeff_value]
  exact incl hf

theorem lead_mem_span {s : Set K} (hf : f ∈ Submodule.span k s)
    (h : ∀ x ∈ s, W.valuation x ≤ W.valuation f) :
    W.lead f ∈ Submodule.span k (W.lead '' s) :=
  by
    refine Submodule.span_mono (Set.image_mono ?_) (W.lead_mem_span_tight hf h)
    intro x hx; exact hx.1

/-! ### Homogeneous elements -/

@[simp] theorem homogeneous_zero : W.Homogeneous 0 := map_zero W.lead

@[simp] theorem homogeneous_one : W.Homogeneous 1 := map_one W.lead

theorem homogeneous_algebraMap (a : k) : W.Homogeneous (algebraMap k K a) := W.lead_algebraMap a

private theorem coeff_coeff' (hf : f ∈ A) (d e : ValueField) :
    W.coeff e (W.coeff d f) =
      if (d : WithBot ValueField) = ↑e then W.coeff d f else 0 := by
  simp only [W.coeff_coeff _ _ hf, WithBot.coe_eq_coe]

theorem homogeneous_coeff (hf : f ∈ A) : W.Homogeneous (W.coeff d f) :=
  (W.of_coeff_single (W.coeff_coeff' hf d)).1

theorem valuation_coeff (hf : f ∈ A) (hd : W.coeff d f ≠ 0) : W.valuation (W.coeff d f) = ↑d :=
  (W.of_coeff_single (W.coeff_coeff' hf d)).2 hd

@[simp]
theorem lead_smul (a : k) (f : K) : W.lead (a • f) = a • W.lead f := by
  rw [Algebra.smul_def, map_mul, W.lead_algebraMap, Algebra.smul_def]

@[simp]
theorem lead_neg (f : K) : W.lead (-f) = -W.lead f := by
  simpa using W.lead_smul (-1) f

theorem homogeneous_prod {ι : Type*} {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, W.Homogeneous (f i)) : W.Homogeneous (∏ i ∈ s, f i) := by
  rw [Homogeneous, map_prod]
  exact Finset.prod_congr rfl h

namespace Homogeneous

variable {W}

theorem lead_eq (hf : W.Homogeneous f) : W.lead f = f := hf

theorem coeff (hf : W.Homogeneous f) (d : ValueField) :
    W.coeff d f = if W.valuation f = ↑d then f else 0 := by
  simpa only [hf.lead_eq] using W.coeff_lead d f

theorem coeff_mul (hf : W.Homogeneous f) (g : K) (d : ValueField) :
    W.coeff d (f * g) = f * W.coeff (d - W.valuation.value f) g := by
  simpa only [hf.lead_eq] using W.coeff_lead_mul d f g

theorem mul (hf : W.Homogeneous f) (hg : W.Homogeneous g) : W.Homogeneous (f * g) := by
  rw [Homogeneous, map_mul, hf.lead_eq, hg.lead_eq]

theorem inv (hf : W.Homogeneous f) : W.Homogeneous f⁻¹ := by
  rw [Homogeneous, map_inv₀, hf.lead_eq]

theorem div (hf : W.Homogeneous f) (hg : W.Homogeneous g) : W.Homogeneous (f / g) := by
  rw [Homogeneous, map_div₀, hf.lead_eq, hg.lead_eq]

theorem pow (hf : W.Homogeneous f) (n : ℕ) : W.Homogeneous (f ^ n) := by
  rw [Homogeneous, map_pow, hf.lead_eq]

theorem zpow (hf : W.Homogeneous f) (n : ℤ) : W.Homogeneous (f ^ n) := by
  rw [Homogeneous, map_zpow₀, hf.lead_eq]

theorem neg (hf : W.Homogeneous f) : W.Homogeneous (-f) := by
  rw [Homogeneous, W.lead_neg, hf.lead_eq]

theorem smul (hf : W.Homogeneous f) (a : k) : W.Homogeneous (a • f) := by
  rw [Homogeneous, W.lead_smul, hf.lead_eq]

end Homogeneous

end Weight

end OAI.AlgebraicGeometry.Resolution.Graded
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Weight.Basic


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Weight.HahnEmbedding
section
/-!
# Choosing a real weight

Given an `ℕ^J`-grading on a domain, choose a separating additive degree
`ℕ^J → ℝ`. The map to Hahn series that takes homogeneous elements to
the corresponding monomials extends to a field homomorphism. Read off
the weight data (valuation, leading part, coefficient projections) on
field elements from their series. On the graded ring all the series in
question are finite, and the notion of homogeneous element is unchanged.
-/

open OAI.RingTheory

noncomputable section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded

open HahnSeries

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {J : Type u} {A : Subalgebra k K} {P : (J → ℕ) → Submodule k K}

namespace Weight

open OrderDual

variable (J) in
/-- Choose a real weighting separating all the multidegrees. -/
theorem exists_separating_degree [Fintype J] :
    ∃ χ : (J → ℕ) →+ ValueField, Function.Injective χ ∧
      ∀ d, χ d ∈ Set.range (algebraMap ℝ ValueField) := by
  obtain ⟨e, he⟩ : ∃ e : (J → ℚ) →ₗ[ℚ] ℝ, Function.Injective e := by
    apply Module.Free.exists_linearMap_injective_of_lift_rank_lt
    rw [Real.rank_rat_real, Cardinal.lift_continuum, Cardinal.lift_uzero]
    exact (Module.rank_lt_aleph0 _ _).trans Cardinal.aleph0_lt_continuum
  let i : (J → ℕ) →+ (J → ℚ) :=
    { toFun := fun d j => d j
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  let χ := (algebraMap ℝ ValueField).toAddMonoidHom.comp (e.toAddMonoidHom.comp i)
  refine ⟨χ, ?_, fun d => ⟨e (i d), rfl⟩⟩
  intro a b h
  have hi : i a = i b := he ((algebraMap ℝ ValueField).injective h)
  exact funext fun j => Nat.cast_injective (congrFun hi j : (a j : ℚ) = b j)


theorem induction_piece (hP : IsGrading A P) {motive : K → Prop}
    {f : K} (hf : f ∈ A) (piece : ∀ d x, x ∈ P d → motive x)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive f :=
  Submodule.iSup_induction (motive := motive) (x := f) P (hP.iSup.ge hf) piece
    (piece 0 0 (P 0).zero_mem) add

/-- Recovery of an element of `A` by summing sufficiently many coefficients. -/
theorem sum_coeff {χ : (J → ℕ) →+ ValueField} (hP : IsGrading A P)
    (t : K →+ K⟦ValueFieldᵒᵈ⟧)
    (ht : ∀ d f, f ∈ P d → t f = single (toDual (χ d)) f)
    {f : K} (hf : f ∈ A) :
    ∃ s : Finset ValueField, ∑ d ∈ s, (t f).coeff (toDual d) = f := by
  suffices ∃ s₀ : Finset ValueField, ∀ s, s₀ ⊆ s → ∑ d ∈ s, (t f).coeff (toDual d) = f by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, hs s le_rfl⟩
  refine induction_piece hP (motive := fun f => ∃ s₀ : Finset ValueField, ∀ s, s₀ ⊆ s → ∑ d ∈ s, (t f).coeff (toDual d) = f) hf ?_ ?_
  · intro d f hf
    refine ⟨{χ d}, fun s hs => ?_⟩
    rw [ht d f hf]
    have hm := hs (Finset.mem_singleton_self _)
    simp [coeff_single, hm]
  · intro f g ihf ihg
    obtain ⟨s, hs⟩ := ihf
    obtain ⟨u, hu⟩ := ihg
    refine ⟨s ∪ u, fun v hv => ?_⟩
    simp only [map_add, coeff_add, Finset.sum_add_distrib,
      hs v (Finset.subset_union_left.trans hv), hu v (Finset.subset_union_right.trans hv)]

/-- Build an initial linear map by specifying it on each direct summand. -/
theorem exists_graded_linear_map (hP : IsGrading A P) (χ : (J → ℕ) →+ ValueField) :
    ∃ t : K →ₗ[k] K⟦ValueFieldᵒᵈ⟧, ∀ d f, f ∈ P d →
      t f = single (toDual (χ d)) f := by
  classical
  let σ : (Π₀ d, P d) →ₗ[k] K := DFinsupp.lsum ℕ (fun d => (P d).subtype)
  have hs : LinearMap.ker σ = ⊥ := by
    apply (LinearMap.ker_eq_bot (M := Π₀ d, P d) (M₂ := K)
      (τ₁₂ := RingHom.id k) (f := σ)).2
    exact hP.indep.dfinsupp_lsum_injective
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (V := Π₀ d, P d) (V' := K) (K := k) σ hs
  let τ (d) : (P d) →ₗ[k] K⟦ValueFieldᵒᵈ⟧ :=
    (single.linearMap (toDual (χ d))).comp (P d).subtype
  refine ⟨(DFinsupp.lsum ℕ τ).comp g, fun d f hf => ?_⟩
  have hgs := LinearMap.congr_fun hg (DFinsupp.single d ⟨f, hf⟩)
  dsimp only [LinearMap.comp_apply, σ, LinearMap.id_apply] at hgs
  rw [DFinsupp.lsum_single, Submodule.subtype_apply, Subtype.coe_mk] at hgs
  rw [LinearMap.comp_apply, hgs, DFinsupp.lsum_single]
  rfl

theorem scalar_piece (hP : IsGrading A P) (a : k) :
    algebraMap k K a ∈ P 0 := by
  simpa only [Algebra.smul_def, mul_one] using (P 0).smul_mem a hP.one

/-- Make the map multiplicative on `A`, and pass to the fraction field. -/
theorem exists_graded_embedding [IsFractionRing A K] (hP : IsGrading A P)
    (χ : (J → ℕ) →+ ValueField) :
    ∃ φ : K →ₐ[k] K⟦ValueFieldᵒᵈ⟧, ∀ d f, f ∈ P d →
      φ f = single (toDual (χ d)) f := by
  obtain ⟨t, ht⟩ := exists_graded_linear_map hP χ
  have hmul (f g : K) (hf : f ∈ A) (hg : g ∈ A) :
      t (f * g) = t f * t g := by
    refine induction_piece hP (motive := fun f => t (f * g) = t f * t g) hf ?_ ?_
    · intro d f hf
      refine induction_piece hP (motive := fun g => t (f * g) = t f * t g) hg ?_ ?_
      · intro e g hg
        rw [ht _ _ hf, ht _ _ hg,
          ht _ _ (hP.mul d e (Submodule.mul_mem_mul hf hg)),
          single_mul_single, map_add]
        rfl
      · intro _ _ ih₁ ih₂
        rw [mul_add, map_add, map_add, ih₁, ih₂, mul_add]
    · intro _ _ ih₁ ih₂
      rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul]
  let ι : A →+* K⟦ValueFieldᵒᵈ⟧ :=
    { (t.comp A.val.toLinearMap).toAddMonoidHom with
      map_one' := by
        change t 1 = _
        rw [ht _ _ hP.one, map_zero]
        rfl
      map_mul' := fun a b => hmul a b a.property b.property }
  have hi : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, hf⟩ he
    obtain ⟨s, hs⟩ := sum_coeff hP t.toAddMonoidHom ht hf
    change t.toAddMonoidHom f = 0 at he
    rw [he] at hs
    apply Subtype.ext
    simpa using hs.symm
  let i : K →+* K⟦ValueFieldᵒᵈ⟧ := IsFractionRing.lift hi
  have hi' (d f) (hf : f ∈ P d) :
      i f = single (toDual (χ d)) f :=
    (IsFractionRing.lift_algebraMap (K := K) hi
      ⟨f, hP.le _ hf⟩).trans (ht d f hf)
  have hscalar (a : k) :
      i (algebraMap k K a) = algebraMap k K⟦ValueFieldᵒᵈ⟧ a := by
    rw [hi' _ _ (scalar_piece hP a), map_zero, HahnSeries.algebraMap_apply]
    rfl
  exact ⟨{i with commutes' := hscalar}, hi'⟩

/-- A realization of the graded algebra in the Hahn series field of its fraction field.
The injective degree takes real values. Each homogeneous element maps to a single
term with that degree as exponent and the original element as coefficient. -/
structure HahnEmbedding (A : Subalgebra k K) (P : (J → ℕ) → Submodule k K) where
  graded : IsGrading A P
  degree : (J → ℕ) →+ ValueField
  degree_injective : Function.Injective degree
  degree_real : ∀ d, degree d ∈ Set.range (algebraMap ℝ ValueField)
  series : K →ₐ[k] K⟦ValueFieldᵒᵈ⟧
  series_of_mem (d f) : f ∈ P d → series f = single (toDual (degree d)) f

namespace HahnEmbedding

variable (M : HahnEmbedding A P)

def valuation : LogValuation K ValueField where
  toFun f := WithTop.ofDual (M.series f).orderTop
  map_zero' := by rw [map_zero, orderTop_zero]; rfl
  map_one' := by rw [map_one, orderTop_one]; rfl
  map_mul' f g := by rw [map_mul, orderTop_mul]; rfl
  map_add' f g := by
    rw [map_add]
    rcases le_total (M.series f).orderTop (M.series g).orderTop with h | h
    · apply le_max_of_le_left
      apply WithTop.ofDual_le_ofDual_iff.mpr
      exact (min_eq_left h).symm.le.trans min_orderTop_le_orderTop_add
    · apply le_max_of_le_right
      apply WithTop.ofDual_le_ofDual_iff.mpr
      exact (min_eq_right h).symm.le.trans min_orderTop_le_orderTop_add

def lead : K →*₀ K where
  toFun f := (M.series f).leadingCoeff
  map_zero' := by rw [map_zero, leadingCoeff_zero]
  map_one' := by rw [map_one, leadingCoeff_one]
  map_mul' f g := by rw [map_mul, leadingCoeff_mul]

def coeff (d : ValueField) : K →ₗ[k] K :=
  (HahnSeries.coeff.linearMap (toDual d)).comp M.series.toLinearMap

theorem lead_apply (f : K) : M.lead f = (M.series f).leadingCoeff := rfl

theorem coeff_apply (d : ValueField) (f : K) :
    M.coeff d f = (M.series f).coeff (toDual d) := rfl

theorem lead_piece {d} {f : K} (hf : f ∈ P d) : M.lead f = f := by
  rw [M.lead_apply, M.series_of_mem d f hf, leadingCoeff_of_single]

theorem coeff_value (f : K) : M.coeff (M.valuation.value f) f = M.lead f := by
  by_cases hf : f = 0
  · simp [hf]
  have h : M.valuation.value f = ofDual (M.series f).order := by
    apply M.valuation.value_eq
    change WithTop.ofDual _ = _
    rw [← order_eq_orderTop_of_ne_zero ((map_ne_zero M.series).mpr hf)]
    rfl
  rw [h, M.coeff_apply, M.lead_apply, leadingCoeff_eq]
  rfl

theorem coeff_lt {f : K} {d : ValueField} (h : M.valuation f < ↑d) : M.coeff d f = 0 := by
  apply coeff_eq_zero_of_lt_orderTop
  exact (WithTop.ofDual_lt_iff (α := ValueField) (x := ↑d) (y := (M.series f).orderTop)).mp h

/-- If a coefficient on `A` is nonzero, it lies in the unique piece
corresponding to that degree. -/
theorem coeff_piece {d : ValueField} {f : K} (hf : f ∈ A) (hd : M.coeff d f ≠ 0) :
    ∃ a, M.degree a = d ∧ M.coeff d f ∈ P a := by
  by_cases h : d ∈ Set.range M.degree
  · obtain ⟨a, rfl⟩ := h
    refine ⟨a, rfl, ?_⟩
    refine induction_piece M.graded (motive := fun f => M.coeff (M.degree a) f ∈ P a) hf ?_ ?_
    · intro b g hg
      rw [M.coeff_apply, M.series_of_mem b g hg, coeff_single]
      split
      next he =>
        have : a = b := M.degree_injective (toDual.injective he)
        exact this.symm ▸ hg
      next => exact (P a).zero_mem
    · intro _ _ ih₁ ih₂
      rw [map_add]
      exact (P a).add_mem ih₁ ih₂
  · exfalso
    apply hd
    refine induction_piece M.graded (motive := fun f => M.coeff d f = 0) hf ?_ ?_
    · intro b g hg
      rw [M.coeff_apply, M.series_of_mem b g hg, coeff_single]
      exact ite_eq_right (fun he => h ⟨b, toDual.injective he.symm⟩)
    · intro _ _ ih₁ ih₂
      rw [map_add, ih₁, ih₂, zero_add]

theorem leading_piece {f : K} (hf : f ∈ A) :
    ∃ d, M.degree d = M.valuation.value f ∧ M.lead f ∈ P d := by
  by_cases h : f = 0
  · exact ⟨0, by simp [h], by simp [h]⟩
  rw [← M.coeff_value]
  apply M.coeff_piece hf
  rw [M.coeff_value]
  exact (map_ne_zero M.lead).mpr h

theorem image_lead_of_mem {f : K} (hf : f ∈ A) :
    M.series (M.lead f) = single (toDual (M.valuation.value f)) (M.lead f) := by
  obtain ⟨d, hd, hm⟩ := M.leading_piece hf
  rw [M.series_of_mem d _ hm, hd]

theorem value_real_of_mem {f : K} (hf : f ∈ A) :
    M.valuation.value f ∈ Set.range (algebraMap ℝ ValueField) := by
  obtain ⟨d, hd, _⟩ := M.leading_piece hf
  exact hd ▸ M.degree_real d

theorem real_value_and_series_lead [IsFractionRing A K] (f : K) :
    M.valuation.value f ∈ Set.range (algebraMap ℝ ValueField) ∧
      M.series (M.lead f) = single (toDual (M.valuation.value f)) (M.lead f) := by
  by_cases hf : f = 0
  · have : f ∈ A := hf.symm ▸ A.zero_mem
    exact ⟨M.value_real_of_mem this, M.image_lead_of_mem this⟩
  obtain ⟨b, hb, hb0, hab⟩ : ∃ b ∈ A, b ≠ 0 ∧ f * b ∈ A := by
    obtain ⟨a, b, _, he⟩ := IsFractionRing.div_surjective A f
    change (a : K) / (b : K) = f at he
    have hb0 : (b : K) ≠ 0 := by
      intro h
      rw [h, div_zero] at he
      exact hf he.symm
    exact ⟨b, b.property, hb0, by rw [← (div_eq_iff hb0).mp he]; exact a.property⟩
  have hv := M.valuation.value_mul hf hb0
  constructor
  · obtain ⟨r, hr⟩ := M.value_real_of_mem hab
    obtain ⟨s, hs⟩ := M.value_real_of_mem hb
    exact ⟨r - s, by rw [map_sub, hr, hs, hv, add_sub_cancel_right]⟩
  · have hn : M.series (M.lead b) ≠ 0 :=
      (map_ne_zero _).mpr ((map_ne_zero _).mpr hb0)
    apply mul_right_cancel₀ hn
    rw [← map_mul, ← map_mul, M.image_lead_of_mem hab,
      map_mul M.lead, hv, M.image_lead_of_mem hb, single_mul_single]
    rfl

def weight [IsFractionRing A K] : Weight A where
  valuation := M.valuation
  lead := M.lead
  coeff := M.coeff
  value_real f := (M.real_value_and_series_lead f).1
  valuation_trivial := by
    constructor
    intro a ha
    change WithTop.ofDual (M.series _).orderTop = _
    rw [M.series_of_mem _ _ (scalar_piece M.graded a), orderTop_single (by exact (map_ne_zero _).mpr ha),
      map_zero]
    rfl
  lead_algebraMap a := M.lead_piece (scalar_piece M.graded a)
  coeff_value := M.coeff_value
  coeff_of_lt := M.coeff_lt
  coeff_lead d f := by
    by_cases h : f = 0
    · simp [h]
    rw [M.coeff_apply, (M.real_value_and_series_lead f).2, coeff_single, M.valuation.eq_value h]
    simp only [WithBot.coe_eq_coe, EmbeddingLike.apply_eq_iff_eq, eq_comm]
  coeff_lead_mul d f g := by
    rw [M.coeff_apply, map_mul M.series, (M.real_value_and_series_lead f).2, coeff_single_mul, M.coeff_apply]
    rfl
  coeff_mem := by
    intro d f hf
    by_cases h : M.coeff d f = 0
    · exact h.symm ▸ A.zero_mem
    obtain ⟨a, _, hm⟩ := M.coeff_piece hf h
    exact M.graded.le _ hm
  coeff_coeff d e f hf := by
    by_cases h : M.coeff e f = 0
    · simp [h]
    obtain ⟨a, ha, hm⟩ := M.coeff_piece hf h
    rw [M.coeff_apply d, M.series_of_mem _ _ hm, ha, coeff_single]
    simp only [EmbeddingLike.apply_eq_iff_eq, eq_comm]
  exists_sum_coeff := sum_coeff M.graded M.series.toLinearMap.toAddMonoidHom M.series_of_mem

end HahnEmbedding

end Weight

open Weight in
/-- Realize the multigrading by a weight that separates multidegrees.
The homogeneous elements are preserved exactly. -/
theorem Weight.exists_of_multigrading [Fintype J] [IsFractionRing A K]
    (hP : IsGrading A P) :
    ∃ W : Weight A, ∀ f, (∃ d, f ∈ P d) ↔ f ∈ A ∧ W.Homogeneous f := by
  obtain ⟨χ, hsep, hreal⟩ := exists_separating_degree J
  obtain ⟨φ, hφ⟩ := exists_graded_embedding hP χ
  let M : HahnEmbedding A P := ⟨hP, χ, hsep, hreal, φ, hφ⟩
  refine ⟨M.weight, fun f => ⟨?_, ?_⟩⟩
  · rintro ⟨d, hf⟩
    exact ⟨hP.le _ hf, M.lead_piece hf⟩
  · rintro ⟨hf, he⟩
    change M.lead f = f at he
    obtain ⟨d, _, hm⟩ := M.leading_piece hf
    exact ⟨d, he ▸ hm⟩

/-- Finite homogeneous generators, keeping designated generators. -/
theorem Weight.exists_homogeneous_generators [Algebra.FiniteType k A] (W : Weight A)
    (m : Finset K) (hm : ∀ f ∈ m, f ∈ A ∧ f ≠ 0 ∧ W.Homogeneous f) :
    ∃ s : Finset K, m ⊆ s ∧ 1 ∈ s ∧ (∀ f ∈ s, f ≠ 0 ∧ W.Homogeneous f) ∧
      Algebra.adjoin k (s : Set K) = A := by
  classical
  obtain ⟨u, hu⟩ : A.FG := A.fg_iff_finiteType.mpr inferInstance
  have hmem (f : u) : (f : K) ∈ A := by
    rw [← hu]
    exact Algebra.subset_adjoin f.property
  choose D hD using fun f : u => W.exists_sum_coeff (hmem f)
  let t (f : u) := ((D f).image (fun d => W.coeff d f)).erase 0
  let s := insert 1 (m ∪ Finset.univ.biUnion t)
  have hs : ∀ x ∈ s, x ∈ A ∧ x ≠ 0 ∧ W.Homogeneous x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hm x hx
    obtain ⟨f, _, hxf⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hne, hxf⟩ := Finset.mem_erase.mp hxf
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxf
    exact ⟨W.coeff_mem (hmem f), hne, W.homogeneous_coeff (hmem f)⟩
  refine ⟨s, ?_, Finset.mem_insert_self .., fun f h => (hs f h).2, le_antisymm ?_ ?_⟩
  · exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
  · exact Algebra.adjoin_le (fun _ h => (hs _ h).1)
  · refine hu.ge.trans (Algebra.adjoin_le ?_)
    intro f hf
    let y : u := ⟨f, hf⟩
    change (y : K) ∈ Algebra.adjoin k (s : Set K)
    rw [← hD y]
    apply sum_mem
    intro d hd
    by_cases h : W.coeff d y = 0
    · rw [h]; exact zero_mem _
    apply Algebra.subset_adjoin
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, ?_⟩
    exact Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩

end OAI.AlgebraicGeometry.Resolution.Graded
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Weight.HahnEmbedding

-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.PiecewiseLinear
section
/-!
# Rational piecewise linear formulas

A rational piecewise linear formula is built from prescribed `ValueField`-valued
functions by addition, rational scaling and maximum. The inductive predicate
`PiecewiseLinear s P f` says that such a formula in parameters `P` agrees with `f`
on `s`. The main closure properties include extension to a larger domain and
reduction to finitely many parameters.
-/

open OAI.RingTheory

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

open Set

variable {X : Type*}

/-- `PiecewiseLinear s P f`: on `s`, the function `f` is a rational piecewise linear expression in `P`.
No constant term is allowed, except zero (or parameters representing constants). -/
inductive PiecewiseLinear (s : Set X) (P : Set (X → ValueField)) : (X → ValueField) → Prop
  | zero : PiecewiseLinear s P (fun _ => 0)
  | param {p} : p ∈ P → PiecewiseLinear s P p
  | add {f g} : PiecewiseLinear s P f → PiecewiseLinear s P g → PiecewiseLinear s P (fun x => f x + g x)
  | max {f g} : PiecewiseLinear s P f → PiecewiseLinear s P g → PiecewiseLinear s P (fun x => max (f x) (g x))
  | smul {f} : PiecewiseLinear s P f → (q : ℚ) → PiecewiseLinear s P (fun x => q • f x)
  | congr {f g} : PiecewiseLinear s P f → EqOn f g s → PiecewiseLinear s P g

variable {s t : Set X} {P P' : Set (X → ValueField)} {f g : X → ValueField} {ι : Type*}

/-! ### Closure -/

theorem PiecewiseLinear.neg (hf : PiecewiseLinear s P f) : PiecewiseLinear s P (fun x => -f x) := by
  simpa only [neg_smul, one_smul] using hf.smul (-1)

theorem PiecewiseLinear.sub (hf : PiecewiseLinear s P f) (hg : PiecewiseLinear s P g) :
    PiecewiseLinear s P (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem PiecewiseLinear.min (hf : PiecewiseLinear s P f) (hg : PiecewiseLinear s P g) :
    PiecewiseLinear s P (fun x => min (f x) (g x)) := by
  simpa only [neg_sup, neg_neg] using (hf.neg.max hg.neg).neg

theorem PiecewiseLinear.abs (hf : PiecewiseLinear s P f) :
    PiecewiseLinear s P (fun x => |f x|) := by
  simp only [abs_eq_max_neg]
  exact hf.max hf.neg

theorem PiecewiseLinear.ratCast_mul (hf : PiecewiseLinear s P f) (q : ℚ) :
    PiecewiseLinear s P (fun x => q * f x) := by
  simpa only [Rat.smul_def] using hf.smul q

theorem PiecewiseLinear.div_ratCast (hf : PiecewiseLinear s P f) (q : ℚ) :
    PiecewiseLinear s P (fun x => f x / q) := by
  simpa only [Rat.cast_inv, inv_mul_eq_div] using hf.ratCast_mul q⁻¹

theorem PiecewiseLinear.natCast_mul (hf : PiecewiseLinear s P f) (n : ℕ) :
    PiecewiseLinear s P (fun x => n * f x) := by
  simpa only [Rat.cast_natCast] using hf.ratCast_mul n

theorem PiecewiseLinear.div_natCast (hf : PiecewiseLinear s P f) (n : ℕ) :
    PiecewiseLinear s P (fun x => f x / n) := by
  simpa only [Rat.cast_natCast] using hf.div_ratCast n

theorem PiecewiseLinear.nsmul (hf : PiecewiseLinear s P f) (n : ℕ) :
    PiecewiseLinear s P (fun x => n • f x) := by
  simp only [nsmul_eq_mul]
  exact hf.natCast_mul n

theorem PiecewiseLinear.intCast_mul (hf : PiecewiseLinear s P f) (n : ℤ) :
    PiecewiseLinear s P (fun x => n * f x) := by
  simpa only [Rat.cast_intCast] using hf.ratCast_mul n

theorem PiecewiseLinear.div_intCast (hf : PiecewiseLinear s P f) (n : ℤ) :
    PiecewiseLinear s P (fun x => f x / n) := by
  simpa only [Rat.cast_intCast] using hf.div_ratCast n

theorem PiecewiseLinear.zsmul (hf : PiecewiseLinear s P f) (n : ℤ) :
    PiecewiseLinear s P (fun x => n • f x) := by
  simp only [zsmul_eq_mul]
  exact hf.intCast_mul n

theorem PiecewiseLinear.empty : PiecewiseLinear ∅ P f :=
  .congr .zero (fun _ hx => hx.elim)

/-- The rational vector space of piecewise linear expressions. -/
def PiecewiseLinear.submodule (s : Set X) (P : Set (X → ValueField)) :
    Submodule ℚ (X → ValueField) := {
  carrier := {f | PiecewiseLinear s P f}
, add_mem' := PiecewiseLinear.add
  zero_mem' := PiecewiseLinear.zero
  smul_mem' q _ hf := PiecewiseLinear.smul hf q
}

theorem PiecewiseLinear.of_mem_span (hf : f ∈ Submodule.span ℚ P) : PiecewiseLinear s P f :=
  have h : Submodule.span ℚ P ≤ PiecewiseLinear.submodule s P :=
    Submodule.span_le.mpr fun _ hp => PiecewiseLinear.param hp
  h hf

theorem PiecewiseLinear.eval_mem (hf : PiecewiseLinear s P f) {x : X} (hx : x ∈ s)
    {M : Submodule ℚ ValueField}
    (hp : ∀ p ∈ P, p x ∈ M) : f x ∈ M := by
  induction hf with
  | zero => exact M.zero_mem
  | param h => exact hp _ h
  | add _ _ ih ih' => exact M.add_mem ih ih'
  | @max f g _ _ ih ih' =>
    rcases le_total (f x) (g x) with h | h
    · simpa only [max_eq_right h] using ih'
    · simpa only [max_eq_left h] using ih
  | smul _ q ih => exact M.smul_mem q ih
  | congr _ eq ih => exact eq hx ▸ ih

theorem PiecewiseLinear.mem_span_eval (hf : PiecewiseLinear s P f) {x : X} (hx : x ∈ s) :
    f x ∈ Submodule.span ℚ ((fun g => g x) '' P) :=
  hf.eval_mem hx (fun _ hp => Submodule.subset_span ⟨_, hp, rfl⟩)

/-! ### Finite sums and maxima -/

theorem PiecewiseLinear.sum {F : ι → X → ValueField} {a : Finset ι}
    (h : ∀ i ∈ a, PiecewiseLinear s P (F i)) : PiecewiseLinear s P (fun x => ∑ i ∈ a, F i x) := by
  induction a using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using (PiecewiseLinear.zero (s := s) (P := P))
  | cons i a _ ih =>
    simp only [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

theorem PiecewiseLinear.sup' {F : ι → X → ValueField} {a : Finset ι} (ha : a.Nonempty)
    (h : ∀ i ∈ a, PiecewiseLinear s P (F i)) : PiecewiseLinear s P (fun x => a.sup' ha (fun i => F i x)) := by
  induction ha using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.sup'_singleton] using h i (Finset.mem_singleton_self _)
  | cons i a _ ha ih =>
    simp only [Finset.forall_mem_cons] at h
    simpa only [Finset.sup'_cons ha] using h.1.max (ih h.2)

theorem PiecewiseLinear.inf' {F : ι → X → ValueField} {a : Finset ι} (ha : a.Nonempty)
    (h : ∀ i ∈ a, PiecewiseLinear s P (F i)) : PiecewiseLinear s P (fun x => a.inf' ha (fun i => F i x)) := by
  induction ha using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.inf'_singleton] using h i (Finset.mem_singleton_self _)
  | cons i a _ ha ih =>
    simp only [Finset.forall_mem_cons] at h
    simpa only [Finset.inf'_cons ha] using h.1.min (ih h.2)

/-- A finite pointwise maximum is PiecewiseLinear. State the maximum criterion by inequalities;
this also works for the empty family on the empty set. -/
theorem PiecewiseLinear.of_maximum_mem {F : ι → X → ValueField} {a : Set ι} (ha : a.Finite)
    (h : ∀ i ∈ a, PiecewiseLinear s P (F i)) (le : ∀ i ∈ a, ∀ x ∈ s, F i x ≤ f x)
    (att : ∀ x ∈ s, ∃ i ∈ a, f x ≤ F i x) : PiecewiseLinear s P f := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact PiecewiseLinear.empty
  obtain ⟨i, hi, -⟩ := att x hx
  refine (PiecewiseLinear.sup' (ha.toFinset_nonempty.mpr ⟨i, hi⟩)
    (fun i hi => h i (ha.mem_toFinset.mp hi))).congr ?_
  intro y hy
  exact le_antisymm
    (Finset.sup'_le _ _ (fun j hj => le j (ha.mem_toFinset.mp hj) y hy))
    (by
      obtain ⟨j, hj, hy'⟩ := att y hy
      exact hy'.trans (Finset.le_sup' (fun j => F j y) (ha.mem_toFinset.mpr hj)))

theorem PiecewiseLinear.of_maximum [Finite ι] {F : ι → X → ValueField}
    (h : ∀ i, PiecewiseLinear s P (F i)) (le : ∀ i, ∀ x ∈ s, F i x ≤ f x)
    (att : ∀ x ∈ s, ∃ i, f x ≤ F i x) : PiecewiseLinear s P f :=
  .of_maximum_mem (finite_univ (α := ι)) (fun i _ => h i) (fun i _ => le i)
    (fun x hx => (att x hx).imp (fun _ h => ⟨trivial, h⟩))

/-! ### Change of base -/

/-- Substitute piecewise linear formulas for all parameters, including changing the domain. -/
theorem PiecewiseLinear.pullback (hf : PiecewiseLinear s P f) {Y : Type*} {t : Set Y}
    {P' : Set (Y → ValueField)}
    {r : Y → X} (hr : MapsTo r t s) (hp : ∀ p ∈ P, PiecewiseLinear t P' (fun y => p (r y))) :
    PiecewiseLinear t P' (fun y => f (r y)) := by
  induction hf with
  | zero => exact PiecewiseLinear.zero
  | param h => exact hp _ h
  | add _ _ ih ih' => exact ih.add ih'
  | max _ _ ih ih' => exact ih.max ih'
  | smul _ q ih => exact ih.smul q
  | congr _ eq ih => exact ih.congr (fun _ hy => eq (hr hy))

theorem PiecewiseLinear.rebase (hf : PiecewiseLinear s P f) (hp : ∀ p ∈ P, PiecewiseLinear s P' p) :
    PiecewiseLinear s P' f :=
  hf.pullback (r := id) (fun _ => id) hp

theorem PiecewiseLinear.mono (hf : PiecewiseLinear s P f) (ht : t ⊆ s) : PiecewiseLinear t P f :=
  hf.pullback (r := id) ht (fun _ hp => PiecewiseLinear.param hp)

theorem PiecewiseLinear.mono_params (hf : PiecewiseLinear s P f) (hp : P ⊆ P') :
    PiecewiseLinear s P' f :=
  hf.rebase fun _ h => PiecewiseLinear.param (hp h)

/-- A piecewise linear formula extends to any larger domain. -/
theorem PiecewiseLinear.extend (hf : PiecewiseLinear s P f) (t : Set X) :
    ∃ g, PiecewiseLinear t P g ∧ EqOn g f s := by
  induction hf with
  | zero => exact ⟨_, PiecewiseLinear.zero, fun _ _ => rfl⟩
  | param h => exact ⟨_, PiecewiseLinear.param h, fun _ _ => rfl⟩
  | add _ _ ih ih' =>
    obtain ⟨_, hf, ef⟩ := ih
    obtain ⟨_, hg, eg⟩ := ih'
    exact ⟨_, hf.add hg, fun _ hx => congrArg₂ _ (ef hx) (eg hx)⟩
  | max _ _ ih ih' =>
    obtain ⟨_, hf, ef⟩ := ih
    obtain ⟨_, hg, eg⟩ := ih'
    exact ⟨_, hf.max hg, fun _ hx => congrArg₂ _ (ef hx) (eg hx)⟩
  | smul _ q ih =>
    obtain ⟨_, hf, ef⟩ := ih
    exact ⟨_, hf.smul q, fun _ hx => congrArg _ (ef hx)⟩
  | congr _ eq ih =>
    obtain ⟨_, hf, ef⟩ := ih
    exact ⟨_, hf, ef.trans eq⟩

theorem PiecewiseLinear.extend_univ (hf : PiecewiseLinear s P f) :
    ∃ g, PiecewiseLinear univ P g ∧ EqOn g f s :=
  hf.extend _

/-! ### Finite dependence -/

theorem PiecewiseLinear.of_directed (hf : PiecewiseLinear s P f)
    {J : ι → Set (X → ValueField)} [Nonempty ι] (hJ : Directed (· ⊆ ·) J)
    (hp : ∀ p ∈ P, ∃ i, PiecewiseLinear s (J i) p) : ∃ i, PiecewiseLinear s (J i) f := by
  induction hf with
  | zero =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, .zero⟩
  | param h => exact hp _ h
  | add _ _ ih ih' =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := ih'
    obtain ⟨k, ik, jk⟩ := hJ i j
    exact ⟨k, (hi.mono_params ik).add (hj.mono_params jk)⟩
  | max _ _ ih ih' =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := ih'
    obtain ⟨k, ik, jk⟩ := hJ i j
    exact ⟨k, (hi.mono_params ik).max (hj.mono_params jk)⟩
  | smul _ q ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i, hi.smul q⟩
  | congr _ eq ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i, hi.congr eq⟩

theorem PiecewiseLinear.finite_of_directed
    {J : ι → Set (X → ValueField)} [Nonempty ι] (hJ : Directed (· ⊆ ·) J)
    (hp : ∀ p ∈ P, ∃ i, PiecewiseLinear s (J i) p) {A : Set (X → ValueField)} (hA : A.Finite)
    (h : ∀ f ∈ A, PiecewiseLinear s P f) : ∃ i, ∀ f ∈ A, PiecewiseLinear s (J i) f := by
  induction A, hA using Set.Finite.induction_on with
  | empty =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, fun _ hx => hx.elim⟩
  | insert _ _ ih =>
    obtain ⟨hf, h⟩ := Set.forall_mem_insert.mp h
    obtain ⟨i, hi⟩ := hf.of_directed hJ hp
    obtain ⟨j, hj⟩ := ih h
    obtain ⟨k, ik, jk⟩ := hJ i j
    exact ⟨k, Set.forall_mem_insert.mpr
      ⟨hi.mono_params ik, fun f hf => (hj f hf).mono_params jk⟩⟩

/-- From a distinguished family of parameters used to express the functions
in a finite set, only finitely many parameters are needed. -/
theorem PiecewiseLinear.finiteDepend {A : Set (X → ValueField)} (hA : A.Finite)
    {B : Set ι} {z : ι → X → ValueField}
    (h : ∀ f ∈ A, PiecewiseLinear s (P ∪ z '' B) f) :
    ∃ B' ⊆ B, B'.Finite ∧ ∀ f ∈ A, PiecewiseLinear s (P ∪ z '' B') f := by
  let I := {b : Set ι // b ⊆ B ∧ b.Finite}
  let i₀ : I := ⟨∅, empty_subset _, finite_empty⟩
  have : Nonempty I := ⟨i₀⟩
  let J := fun i : I => P ∪ z '' i.val
  have hJ : Directed (· ⊆ ·) J :=
    fun i j => ⟨⟨_, union_subset i.2.1 j.2.1, i.2.2.union j.2.2⟩,
      union_subset_union_right P (image_mono subset_union_left),
      union_subset_union_right P (image_mono subset_union_right)⟩
  have hp : ∀ p ∈ P ∪ z '' B, ∃ i, PiecewiseLinear s (J i) p := by
    rintro _ (hp | ⟨b, hb, rfl⟩)
    · exact ⟨i₀, PiecewiseLinear.param (Or.inl hp)⟩
    · exact ⟨⟨{b}, singleton_subset_iff.mpr hb, finite_singleton b⟩,
        PiecewiseLinear.param (Or.inr ⟨b, rfl, rfl⟩)⟩
  obtain ⟨i, hi⟩ := PiecewiseLinear.finite_of_directed hJ hp hA h
  exact ⟨_, i.2.1, i.2.2, hi⟩

theorem PiecewiseLinear.finiteDepend_range {A : Set (X → ValueField)} (hA : A.Finite)
    {z : ι → X → ValueField}
    (h : ∀ f ∈ A, PiecewiseLinear s (P ∪ range z) f) :
    ∃ B : Set ι, B.Finite ∧ ∀ f ∈ A, PiecewiseLinear s (P ∪ z '' B) f := by
  rw [← image_univ] at h
  obtain ⟨B, -, hB⟩ := PiecewiseLinear.finiteDepend hA h
  exact ⟨B, hB⟩

theorem PiecewiseLinear.finite_params (hf : PiecewiseLinear s P f) :
    ∃ P' ⊆ P, P'.Finite ∧ PiecewiseLinear s P' f := by
  have h : ∀ g ∈ ({f} : Set _), PiecewiseLinear s (∅ ∪ id '' P) g := by
    simpa only [mem_singleton_iff, forall_eq, image_id, empty_union] using hf
  simpa only [mem_singleton_iff, forall_eq, image_id, empty_union]
    using PiecewiseLinear.finiteDepend (finite_singleton f) h

/-! ### Estimates -/

/-- A Lipschitz estimate relative to changes in all parameters. -/
theorem PiecewiseLinear.lipschitz (hf : PiecewiseLinear s P f) :
    ∃ C : ℚ, 0 < C ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ r : ValueField, 0 ≤ r →
      (∀ p ∈ P, |p x - p y| ≤ r) → |f x - f y| ≤ C * r := by
  suffices ∃ C : ℚ, ∀ x ∈ s, ∀ y ∈ s, ∀ r : ValueField, 0 ≤ r →
      (∀ p ∈ P, |p x - p y| ≤ r) → |f x - f y| ≤ C * r by
    obtain ⟨C, h⟩ := this
    refine ⟨C ⊔ 1, lt_of_lt_of_le zero_lt_one le_sup_right, fun x hx y hy r hr hp => ?_⟩
    exact (h x hx y hy r hr hp).trans (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr le_sup_left) hr)
  induction hf with
  | zero => exact ⟨0, fun _ _ _ _ _ _ _ => by simp⟩
  | param h =>
    exact ⟨1, fun _ _ _ _ _ _ hp => by simpa only [Rat.cast_one, one_mul] using hp _ h⟩
  | add _ _ ih ih' =>
    obtain ⟨C, h⟩ := ih
    obtain ⟨D, h'⟩ := ih'
    refine ⟨C + D, fun x hx y hy r hr hp => ?_⟩
    rw [add_sub_add_comm, Rat.cast_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h x hx y hy r hr hp) (h' x hx y hy r hr hp))
  | max _ _ ih ih' =>
    obtain ⟨C, h⟩ := ih
    obtain ⟨D, h'⟩ := ih'
    refine ⟨C ⊔ D, fun x hx y hy r hr hp => (abs_max_sub_max_le_max _ _ _ _).trans ?_⟩
    exact max_le
      ((h x hx y hy r hr hp).trans (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr le_sup_left) hr))
      ((h' x hx y hy r hr hp).trans (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr le_sup_right) hr))
  | smul _ q ih =>
    obtain ⟨C, h⟩ := ih
    refine ⟨|q| * C, fun x hx y hy r hr hp => ?_⟩
    rw [← smul_sub, Rat.smul_def, abs_mul, Rat.cast_mul, Rat.cast_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x hx y hy r hr hp) (abs_nonneg _)
  | congr _ eq ih =>
    obtain ⟨C, h⟩ := ih
    refine ⟨C, fun x hx y hy r hr hp => ?_⟩
    rw [← eq hx, ← eq hy]
    exact h x hx y hy r hr hp

end OAI.AlgebraicGeometry.Resolution.Simultaneous
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.PiecewiseLinear


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.CommonMax
section
open OAI.RingTheory

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

variable {X ι : Type*}

/-- Joint tropical bounds (on `s`), over parameters `P` and entry pairs `(m i, g i)`. -/
inductive TropicalBounds (s : Set X) (P : Set (X → ValueField)) (m g : ι → X → ValueField) :
    (X → ValueField) → (X → ValueField) → Prop
  | zero : TropicalBounds s P m g (fun _ => 0) (fun _ => 0)
  | param {p} : p ∈ P → TropicalBounds s P m g p p
  | entry (i : ι) : TropicalBounds s P m g (m i) (g i)
  | add {f f' h h'} : TropicalBounds s P m g f f' → TropicalBounds s P m g h h' →
      TropicalBounds s P m g (fun x => f x + h x) (fun x => f' x + h' x)
  | max {f f' h h'} : TropicalBounds s P m g f f' → TropicalBounds s P m g h h' →
      TropicalBounds s P m g (fun x => max (f x) (h x)) (fun x => max (f' x) (h' x))
  | smul_of_nonneg {f f'} {q : ℚ} : TropicalBounds s P m g f f' → 0 ≤ q →
      TropicalBounds s P m g (fun x => q • f x) (fun x => q • f' x)
  | neg {f} : TropicalBounds s P m g f f → TropicalBounds s P m g (fun x => -f x) (fun x => -f x)
  | weaken {f f' h h'} : TropicalBounds s P m g f f' → (∀ x ∈ s, h x ≤ f x) → (∀ x ∈ s, f' x ≤ h' x) →
      TropicalBounds s P m g h h'

/-- A common-maxima formula, expressed as a `TropicalBounds` with coincident bounds.
Methods in namespace `TropicalBounds`; can use dot style as for `TropicalBounds`. -/
abbrev CommonMax (s : Set X) (P : Set (X → ValueField)) (m g : ι → X → ValueField)
    (f : X → ValueField) : Prop :=
  TropicalBounds s P m g f f

variable {s : Set X} {P P' : Set (X → ValueField)} {m g : ι → X → ValueField} {f f' h h' : X → ValueField}
variable {κ : Type*}

namespace TropicalBounds

theorem weaken_left (hf : TropicalBounds s P m g f f') (le : ∀ x ∈ s, h x ≤ f x) :
    TropicalBounds s P m g h f' :=
  hf.weaken le (fun _ _ => le_rfl)

theorem weaken_right (hf : TropicalBounds s P m g f f') (le : ∀ x ∈ s, f' x ≤ h' x) :
    TropicalBounds s P m g f h' :=
  hf.weaken (fun _ _ => le_rfl) le

theorem congr (hf : TropicalBounds s P m g f f') (eq : Set.EqOn f h s) (eq' : Set.EqOn f' h' s) :
    TropicalBounds s P m g h h' :=
  hf.weaken (fun _ hx => (eq hx).ge) (fun _ hx => (eq' hx).le)

theorem congr_commonMax (hf : CommonMax s P m g f) (eq : Set.EqOn f h s) : CommonMax s P m g h :=
  hf.congr eq eq

theorem empty : TropicalBounds ∅ P m g f f' :=
  zero.weaken (fun _ hx => hx.elim) (fun _ hx => hx.elim)

theorem sub (hf : TropicalBounds s P m g f f') (hh : CommonMax s P m g h) :
    TropicalBounds s P m g (fun x => f x - h x) (fun x => f' x - h x) := by
  simpa only [sub_eq_add_neg] using hf.add hh.neg

theorem min (hf : CommonMax s P m g f) (hh : CommonMax s P m g h) :
    CommonMax s P m g (fun x => min (f x) (h x)) := by
  simpa only [neg_sup, neg_neg] using (hf.neg.max hh.neg).neg

theorem smul (hf : CommonMax s P m g f) (q : ℚ) : CommonMax s P m g (fun x => q • f x) := by
  rcases le_total 0 q with hq | hq
  · exact hf.smul_of_nonneg hq
  · simpa only [Rat.smul_def, Rat.cast_neg, neg_mul, neg_neg] using
      (hf.smul_of_nonneg (neg_nonneg.mpr hq)).neg

theorem ratCast_mul_of_nonneg (hf : TropicalBounds s P m g f f') {q : ℚ} (hq : 0 ≤ q) :
    TropicalBounds s P m g (fun x => (q : ValueField) * f x) (fun x => (q : ValueField) * f' x) := by
  simpa only [Rat.smul_def] using hf.smul_of_nonneg hq

theorem ratCast_mul (hf : CommonMax s P m g f) (q : ℚ) :
    CommonMax s P m g (fun x => (q : ValueField) * f x) := by
  simpa only [Rat.smul_def] using hf.smul q

theorem natCast_mul (hf : TropicalBounds s P m g f f') (n : ℕ) :
    TropicalBounds s P m g (fun x => (n : ValueField) * f x) (fun x => (n : ValueField) * f' x) := by
  simpa only [Rat.cast_natCast] using hf.ratCast_mul_of_nonneg (Nat.cast_nonneg n)

theorem nsmul (hf : TropicalBounds s P m g f f') (n : ℕ) :
    TropicalBounds s P m g (fun x => n • f x) (fun x => n • f' x) := by
  simpa only [nsmul_eq_mul] using hf.natCast_mul n

theorem div_natCast (hf : TropicalBounds s P m g f f') (n : ℕ) :
    TropicalBounds s P m g (fun x => f x / n) (fun x => f' x / n) := by
  simpa only [Rat.cast_inv, Rat.cast_natCast, div_eq_inv_mul] using
    hf.ratCast_mul_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))

section Finite

variable {a : Finset κ} {F F' : κ → X → ValueField}

theorem sum (b : ∀ i ∈ a, TropicalBounds s P m g (F i) (F' i)) :
    TropicalBounds s P m g (fun x => ∑ i ∈ a, F i x) (fun x => ∑ i ∈ a, F' i x) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i a hi ih =>
    simp only [Finset.sum_insert hi]
    exact (b i (Finset.mem_insert_self ..)).add
      (ih fun j hj => b j (Finset.mem_insert_of_mem hj))

theorem sup' (ha : a.Nonempty) (b : ∀ i ∈ a, TropicalBounds s P m g (F i) (F' i)) :
    TropicalBounds s P m g (fun x => a.sup' ha fun i => F i x) (fun x => a.sup' ha fun i => F' i x) := by
  classical
  induction ha using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.sup'_singleton] using b i (Finset.mem_singleton_self i)
  | cons i a hi ha ih =>
    simp only [Finset.sup'_cons ha]
    exact (b i (Finset.mem_cons_self ..)).max
      (ih fun j hj => b j (Finset.mem_cons.mpr (.inr hj)))

/-- To bound `(f,f')`, it suffices to bound a finite collection of pairs `(F i,f')` whose
left components cover `f` from above. In particular this proves CommonMax statements (`f'=f`)
directly from finite attainment witnesses. -/
theorem of_cover_finset (b : ∀ i ∈ a, TropicalBounds s P m g (F i) f')
    (att : ∀ x ∈ s, ∃ i ∈ a, f x ≤ F i x) : TropicalBounds s P m g f f' := by
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x₀, hx₀⟩
  · exact empty
  have ha : a.Nonempty := by
    obtain ⟨i, hi, _⟩ := att x₀ hx₀
    exact ⟨i, hi⟩
  refine (sup' (F' := fun _ => f') ha b).weaken ?_ ?_
  · intro x hx
    obtain ⟨i, hi, le⟩ := att x hx
    exact le.trans (a.le_sup' (fun j => F j x) hi)
  · intro x _
    exact Finset.sup'_le _ _ fun _ _ => le_rfl

theorem of_cover_mem {t : Set κ} (ht : t.Finite) (b : ∀ i ∈ t, TropicalBounds s P m g (F i) f')
    (att : ∀ x ∈ s, ∃ i ∈ t, f x ≤ F i x) : TropicalBounds s P m g f f' := by
  apply of_cover_finset (a := ht.toFinset) (F := F)
  · simpa only [Set.Finite.mem_toFinset] using b
  · simpa only [Set.Finite.mem_toFinset] using att

theorem of_cover [Finite κ] (b : ∀ i, TropicalBounds s P m g (F i) f')
    (att : ∀ x ∈ s, ∃ i, f x ≤ F i x) : TropicalBounds s P m g f f' :=
  of_cover_mem Set.finite_univ (fun i _ => b i) fun x hx =>
    (att x hx).imp fun _ h => ⟨Set.mem_univ _, h⟩

end Finite

/-! ### Substitution and rebasing -/

/-- Simultaneously pull back, replace parameters by common-maxima formulas, and replace
entry pairs by tropical bounds. -/
theorem pullback {Y : Type*} {t : Set Y} {P' : Set (Y → ValueField)} {m' g' : κ → Y → ValueField}
    (hf : TropicalBounds s P m g f f') {r : Y → X} (hr : Set.MapsTo r t s)
    (hp : ∀ p ∈ P, CommonMax t P' m' g' (fun y => p (r y)))
    (he : ∀ i, TropicalBounds t P' m' g' (fun y => m i (r y)) (fun y => g i (r y))) :
    TropicalBounds t P' m' g' (fun y => f (r y)) (fun y => f' (r y)) := by
  induction hf with
  | zero => exact zero
  | param h => exact hp _ h
  | entry i => exact he i
  | add _ _ a b => exact a.add b
  | max _ _ a b => exact a.max b
  | smul_of_nonneg _ h a => exact a.smul_of_nonneg h
  | neg _ a => exact a.neg
  | weaken _ h h' a =>
    exact a.weaken (fun _ hy => h _ (hr hy)) (fun _ hy => h' _ (hr hy))

theorem rebase {m' g' : κ → X → ValueField} (hf : TropicalBounds s P m g f f')
    (hp : ∀ p ∈ P, CommonMax s P' m' g' p) (he : ∀ i, TropicalBounds s P' m' g' (m i) (g i)) :
    TropicalBounds s P' m' g' f f' :=
  hf.pullback (r := id) (fun _ hx => hx) hp he

theorem mono {t : Set X} (hf : TropicalBounds s P m g f f') (ht : t ⊆ s) :
    TropicalBounds t P m g f f' :=
  hf.pullback (r := id) (fun _ hx => ht hx) (fun _ hp => param hp) entry

theorem mono_params (hf : TropicalBounds s P m g f f') (hp : P ⊆ P') :
    TropicalBounds s P' m g f f' :=
  hf.rebase (fun _ h => param (hp h)) entry

/-- Shrinking every entry interval preserves tropical bounds. -/
theorem narrow {m' g' : ι → X → ValueField} (hf : TropicalBounds s P m g f f')
    (hl : ∀ i x, x ∈ s → m i x ≤ m' i x) (hu : ∀ i x, x ∈ s → g' i x ≤ g i x) :
    TropicalBounds s P m' g' f f' :=
  hf.rebase (fun _ h => param h) (fun i => (entry i).weaken (hl i) (hu i))

end TropicalBounds

/-- A piecewise linear expression in CommonMax expressions is CommonMax. -/
theorem PiecewiseLinear.pullback_commonMax {Y : Type*} {t : Set Y} {P' : Set (Y → ValueField)}
    {m g : ι → Y → ValueField}
    (hf : PiecewiseLinear s P f) {r : Y → X} (hr : Set.MapsTo r t s)
    (hp : ∀ p ∈ P, CommonMax t P' m g (fun y => p (r y))) :
    CommonMax t P' m g (fun y => f (r y)) := by
  induction hf with
  | zero => exact .zero
  | param h => exact hp _ h
  | add _ _ a b => exact a.add b
  | max _ _ a b => exact a.max b
  | smul _ q a => exact a.smul q
  | congr _ h a => exact a.congr_commonMax (fun _ hy => h (hr hy))

theorem PiecewiseLinear.rebase_commonMax (hf : PiecewiseLinear s P f)
    (hp : ∀ p ∈ P, CommonMax s P' m g p) :
    CommonMax s P' m g f :=
  hf.pullback_commonMax (r := id) (fun _ hx => hx) hp

theorem PiecewiseLinear.commonMax (hf : PiecewiseLinear s P f) : CommonMax s P m g f :=
  hf.rebase_commonMax fun _ h => .param h

end OAI.AlgebraicGeometry.Resolution.Simultaneous
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.CommonMax


-- >>> OAI.RingTheory.ValueField.Embedding
section
/-!
# Embedding countable ordered groups in the common value field

First, countable interval constraints have a simultaneous solution when
finitely solvable, by diagonalization along the ultrafilter. This allows
embedding a countable ordered abelian group, also relative to any given such
embedding of a subgroup.
-/

open Filter

namespace OAI.RingTheory.ValueField

private theorem finite_between {I J : Type*} (L : Finset I) (U : Finset J)
    (f : I → ℝ) (g : J → ℝ) (h : ∀ i ∈ L, ∀ j ∈ U, f i < g j) :
    ∃ x, (∀ i ∈ L, f i < x) ∧ (∀ j ∈ U, x < g j) := by
  rcases L.eq_empty_or_nonempty with rfl | hl
  · rcases U.eq_empty_or_nonempty with rfl | hu
    · exact ⟨0, by simp⟩
    obtain ⟨j, _, hj⟩ := U.exists_min_image g hu
    obtain ⟨x, hx⟩ := exists_lt (g j)
    exact ⟨x, by simp, fun _ h => hx.trans_le (hj _ h)⟩
  obtain ⟨i, hi, hi'⟩ := L.exists_max_image f hl
  rcases U.eq_empty_or_nonempty with rfl | hu
  · obtain ⟨x, hx⟩ := exists_gt (f i)
    exact ⟨x, fun _ h => (hi' _ h).trans_lt hx, by simp⟩
  obtain ⟨j, hj, hj'⟩ := U.exists_min_image g hu
  obtain ⟨x, h₁, h₂⟩ := exists_between (h i hi j hj)
  exact ⟨x, fun _ h => (hi' _ h).trans_lt h₁, fun _ h => h₂.trans_le (hj' _ h)⟩

/-- Countable interval saturation of `ValueField`. -/
theorem realizes_countable_cut (L U : Set ValueField) (hl : L.Countable) (hu : U.Countable)
    (h : ∀ l ∈ L, ∀ u ∈ U, l < u) :
    ∃ x : ValueField, (∀ l ∈ L, l < x) ∧ (∀ u ∈ U, x < u) := by
  classical
  have := hl.to_subtype
  have := hu.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat L
  obtain ⟨d, hd⟩ := Countable.exists_injective_nat U
  let A (m : ℕ) := (Finset.range m).preimage e he.injOn
  let B (m : ℕ) := (Finset.range m).preimage d hd.injOn
  choose r hr using ofSeq_surjective
  let P n m := ∀ i ∈ A m, ∀ j ∈ B m, r i n < r j n
  let k n := Nat.findGreatest (P n) n
  have hk (n) : P n (k n) :=
    Nat.findGreatest_spec (Nat.zero_le _) (by simp [P, A])
  have hke (m : ℕ) : ∀ᶠ n in hyperfilter ℕ, m ≤ k n := by
    have hp : ∀ᶠ n in hyperfilter ℕ, P n m := by
      simp only [P, eventually_all_finset, ← ofSeq_lt, hr]
      exact fun i _ j _ => h _ i.property _ j.property
    have hn : ∀ᶠ n in hyperfilter ℕ, m ≤ n :=
      (eventually_ge_atTop m).filter_mono
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    filter_upwards [hp, hn] with n hp hn
    exact Nat.le_findGreatest hn hp
  choose x hx using fun n =>
    finite_between (A (k n)) (B (k n)) (fun i => r i n) (fun j => r j n) (hk n)
  refine ⟨ofSeq x, ?_, ?_⟩
  · intro l hl
    rw [← hr l, ofSeq_lt]
    filter_upwards [hke (e ⟨l, hl⟩ + 1)] with n hn
    exact (hx n).1 ⟨l, hl⟩ (by rw [Finset.mem_preimage, Finset.mem_range]; exact hn)
  · intro u hu
    rw [← hr u, ofSeq_lt]
    filter_upwards [hke (d ⟨u, hu⟩ + 1)] with n hn
    exact (hx n).2 ⟨u, hu⟩ (by rw [Finset.mem_preimage, Finset.mem_range]; exact hn)

variable {G : Type*} [AddCommGroup G] [LinearOrder G]

/-- Graph condition on a part embedding. -/
private def OrderedGraph (S : AddSubgroup (G × ValueField)) : Prop :=
  ∀ p ∈ S, 0 < p.1 ↔ 0 < p.2

variable {S : AddSubgroup (G × ValueField)}

private theorem exists_maximal (h : OrderedGraph S) :
    ∃ T, S ≤ T ∧ Maximal OrderedGraph T := by
  refine zorn_le_nonempty₀ {S | OrderedGraph S} ?_ S h
  intro c hc hd S hS
  have : Nonempty c := ⟨⟨S, hS⟩⟩
  refine ⟨iSup (fun S : c => S.val), ?_, fun S h => le_iSup (fun S : c => S.val) ⟨S, h⟩⟩
  intro p hp
  obtain ⟨T, hp⟩ :=
    (AddSubgroup.mem_iSup_of_directed hd.directedOn.directed_val).mp hp
  exact hc T.property p hp

private theorem mem_of_can_adjoin (h : Maximal OrderedGraph S) (q : G × ValueField)
    (hq : ∀ p ∈ S, ∀ n : ℤ,
      0 < p.1 + n • q.1 ↔ 0 < p.2 + n • q.2) :
    q ∈ S := by
  suffices h' : OrderedGraph (S ⊔ AddSubgroup.closure {q}) by
    exact h.2 h' le_sup_left
      ((le_sup_right (a := S)) (AddSubgroup.subset_closure (by simp)))
  intro t ht
  obtain ⟨p, hp, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp ht
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_closure_singleton.mp hz
  exact hq p hp n

variable [IsOrderedAddMonoid G]

private theorem OrderedGraph.lt_iff (h : OrderedGraph S) {p q : G × ValueField} (hp : p ∈ S) (hq : q ∈ S) :
    p.1 < q.1 ↔ p.2 < q.2 := by
  rw [← sub_pos, ← sub_pos (a := q.2)]
  exact h _ (S.sub_mem hq hp)

private theorem OrderedGraph.unique (h : OrderedGraph S) {p q : G × ValueField} (hp : p ∈ S) (hq : q ∈ S)
    (he : p.1 = q.1) : p.2 = q.2 := by
  rw [le_antisymm_iff, ← not_lt, ← h.lt_iff hq hp,
    ← not_lt (a := p.2), ← h.lt_iff hp hq, he]
  simp

private theorem mem_of_multiple (h : Maximal OrderedGraph S) {q : G × ValueField}
    {n : ℤ} (hn : 0 < n) (hq : n • q ∈ S) :
    q ∈ S := by
  apply mem_of_can_adjoin h
  intro p hp m
  have ht : n • (p + m • q) ∈ S := by
    rw [smul_add, smul_comm]
    exact S.add_mem (S.zsmul_mem hp n) (S.zsmul_mem hq m)
  simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_pos_iff_of_pos_left hn] using h.1 _ ht

variable [Countable G]

private theorem total (h : Maximal OrderedGraph S) (x : G) : ∃ y, (x, y) ∈ S := by
  -- Exact constraint, if any, already realizes x by saturation.
  by_cases hex : ∃ (p : G × ValueField), p ∈ S ∧ ∃ n : ℤ, 0 < n ∧ p.1 = n • x
  · obtain ⟨⟨a, b⟩, hp, n, hn, rfl⟩ := hex
    refine ⟨b / n, mem_of_multiple h hn ?_⟩
    have he : n • (x, b / (n : ValueField)) = (n • x, b) := by
      exact Prod.ext rfl (by
        change n • (b / (n : ValueField)) = b
        rw [zsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')])
    rwa [he]
  push Not at hex
  have : Countable S :=
    Function.Injective.countable (f := fun p : S => p.val.1)
      fun p q he => Subtype.ext (Prod.ext he (h.1.unique p.property q.property he))
  -- Rational constraints p.1/n < x or x < p.1/n transport to bounds in ValueField.
  let val : S × ℤ → ValueField := fun (p, n) => p.val.2 / n
  let L := val '' {t | 0 < t.2 ∧ t.1.val.1 < t.2 • x}
  let U := val '' {t | 0 < t.2 ∧ t.2 • x < t.1.val.1}
  have hLU : ∀ l ∈ L, ∀ u ∈ U, l < u := by
    rintro _ ⟨⟨p, m⟩, ⟨hm, hp⟩, rfl⟩ _ ⟨⟨q, n⟩, ⟨hn, hq⟩, rfl⟩
    change 0 < m at hm
    change 0 < n at hn
    have hc : n • p.val.1 < m • q.val.1 := calc
      _ < n • m • x := zsmul_lt_zsmul_right hn hp
      _ = m • n • x := smul_comm ..
      _ < _ := zsmul_lt_zsmul_right hm hq
    have hc' : n • p.val.2 < m • q.val.2 :=
      (h.1.lt_iff (S.zsmul_mem p.property n) (S.zsmul_mem q.property m)).mp hc
    change p.val.2 / m < q.val.2 / n
    rw [div_lt_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hn)]
    simpa only [zsmul_eq_mul, mul_comm] using hc'
  obtain ⟨y, hyL, hyU⟩ := realizes_countable_cut L U
    ((Set.to_countable _).image _) ((Set.to_countable _).image _) hLU
  have he (p : G × ValueField) (hp : p ∈ S) (n : ℤ) (hn : 0 < n) :
      (p.1 < n • x ↔ p.2 < n • y) ∧ (n • x < p.1 ↔ n • y < p.2) := by
    let t : S × ℤ := (⟨p, hp⟩, n)
    rw [zsmul_eq_mul, mul_comm _ y]
    have hn' : 0 < (n : ValueField) := by exact_mod_cast hn
    rcases (hex p hp n hn).lt_or_gt with h | h
    · have h' : p.2 < y * n :=
        (div_lt_iff₀ hn').mp (hyL (val t) ⟨t, ⟨hn, h⟩, rfl⟩)
      exact ⟨iff_of_true h h', iff_of_false h.not_gt h'.not_gt⟩
    · have h' : y * n < p.2 :=
        (lt_div_iff₀ hn').mp (hyU (val t) ⟨t, ⟨hn, h⟩, rfl⟩)
      exact ⟨iff_of_false h.not_gt h'.not_gt, iff_of_true h h'⟩
  refine ⟨y, mem_of_can_adjoin h _ fun p hp n => ?_⟩
  change 0 < p.1 + n • x ↔ 0 < p.2 + n • y
  rcases lt_trichotomy 0 n with hn | rfl | hn
  · simpa [neg_lt_iff_pos_add, add_comm] using (he _ (S.neg_mem hp) n hn).1
  · simpa using h.1 p hp
  · simpa [neg_lt_iff_pos_add, add_comm] using (he p hp (-n) (neg_pos.mpr hn)).2

/-- Relative embedding, from prescribed values on a group mapping into `G`. -/
theorem exists_embedding_over {A : Type*} [AddGroup A]
    (i : A →+ G) (f : A →+ ValueField)
    (h : ∀ x, 0 < i x ↔ 0 < f x) :
    ∃ g : G →+o ValueField, Function.Injective g ∧ ∀ x, g (i x) = f x := by
  have hs : OrderedGraph (i.prod f).range := by
    rintro _ ⟨x, rfl⟩
    exact h x
  obtain ⟨T, hle, hT⟩ := exists_maximal hs
  choose g hg using total hT
  have hm : StrictMono g := fun x y h => (hT.1.lt_iff (hg x) (hg y)).mp h
  let g' : G →+o ValueField := {
    toFun := g
    map_zero' := hT.1.unique (hg 0) T.zero_mem rfl
    map_add' := fun x y => hT.1.unique (hg (x + y)) (T.add_mem (hg x) (hg y)) rfl
    monotone' := hm.monotone
  }
  exact ⟨g', hm.injective, fun x =>
    hT.1.unique (hg (i x)) (show (i x, f x) ∈ T from hle ⟨x, rfl⟩) rfl⟩

/-- Extend an embedding from a subgroup of a countable ordered group. -/
theorem exists_embedding_extending (H : AddSubgroup G)
    (f : H →+o ValueField) (hf : Function.Injective f) :
    ∃ g : G →+o ValueField, Function.Injective g ∧ ∀ x : H, g x = f x := by
  apply exists_embedding_over H.subtype f.toAddMonoidHom
  intro x
  change 0 < x ↔ 0 < f x
  have hm : StrictMono f := f.monotone'.strictMono_of_injective hf
  rw [← map_zero f, hm.lt_iff_lt]

variable (G)

/-- Every countable linearly ordered abelian group embeds in `ValueField`. -/
theorem exists_embedding : ∃ f : G →+o ValueField, Function.Injective f := by
  obtain ⟨g, hg, -⟩ :=
    exists_embedding_over (0 : G →+ G) 0 (by simp)
  exact ⟨g, hg⟩

/-- A countable ordered abelian group embeds into the infinitesimals of the real ultrapower. -/
theorem exists_infinitesimal_embedding (G : Type*) [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] [Countable G] :
    ∃ e : G →+o ValueField, StrictMono e ∧
      ∀ g b, 0 < b → |e g| < algebraMap ℝ ValueField b := by
  obtain ⟨f, hf⟩ := ValueField.exists_embedding G
  obtain ⟨r, h, -⟩ := ValueField.realizes_countable_cut _ _
    (Set.countable_range f) Set.countable_empty (by simp)
  have hr : 0 < r := h 0 ⟨0, map_zero f⟩
  have hm : StrictMono (fun g => f g / r) := fun _ _ hlt =>
    div_lt_div_of_pos_right
      ((OrderHomClass.monotone f).strictMono_of_injective hf hlt) hr
  let e : G →+o ValueField := {
    toFun g := f g / r
    map_zero' := by simp
    map_add' := by simp [add_div]
    monotone' := hm.monotone }
  have he (g) : e g < 1 := (div_lt_one hr).mpr (h _ ⟨g, rfl⟩)
  refine ⟨e, hm, fun g b hb => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / b)
  have hnb := algebraMap_strictMono ValueField ((div_lt_iff₀ hb).mp hn)
  rw [map_one, map_mul, map_natCast] at hnb
  have hlt (x) : e x < algebraMap ℝ ValueField b := by
    by_contra! hge
    have hx := he (n • x)
    rw [map_nsmul, nsmul_eq_mul] at hx
    exact not_le.mpr (hx.trans hnb) (mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg n))
  exact abs_lt.mpr ⟨by simpa using neg_lt_neg (hlt (-g)), hlt g⟩

end OAI.RingTheory.ValueField
end
-- <<< OAI.RingTheory.ValueField.Embedding


-- >>> OAI.RingTheory.LogValuation.Center
section
/-!
# Centers of valuations in the common value field

In an extension of finite transcendence degree, every valuation ring containing
the base field can be represented by a logarithmic valuation in `ValueField`.
Its finite values can all be chosen infinitesimal. This yields valuations in
the same field with any prescribed center.
-/

section

open OAI.RingTheory

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

section

open ValuationSubring

variable {K : Type*} [Field K] (R : ValuationSubring K)
  (k : Type*) [Field k] [Algebra k K]

theorem exists_infinitesimal_of_subring (h : ∀ x, algebraMap k K x ∈ R) (hk : enatTrdeg k K < ⊤) :
    ∃ v : LogValuation K ValueField, v.Trivial k ∧ v.ring = R ∧
      (∀ f b, 0 < b → |v.value f| < algebraMap ℝ ValueField b) := by
  have : (ofSubring R).Trivial k :=
    (ofSubring R).trivial_iff_nonpos.mpr fun x => (ofSubring_le_zero_iff R _).mpr (h x)
  have : Countable (Additive R.ValueGroupˣ) := by
    refine Set.countable_univ_iff.mp
      (((ofSubring R).countable_range_value ((ofSubring R).rationalRank_lt_top hk)).mono fun g _ => ?_)
    obtain ⟨x, hx⟩ := ofSubring_surjective R g
    exact ⟨x, (ofSubring R).value_eq hx⟩
  obtain ⟨e, he, hsmall⟩ := ValueField.exists_infinitesimal_embedding (Additive R.ValueGroupˣ)
  refine ⟨(ofSubring R).map e, inferInstance, ValuationSubring.ext _ _ fun x => ?_, ?_⟩
  · rw [LogValuation.mem_ring, LogValuation.map_apply, ← ofSubring_le_zero_iff R]
    simpa only [WithBot.map_zero, map_zero, WithBot.coe_zero] using
      (he.withBot_map.le_iff_le (a := ofSubring R x) (b := 0))
  · simpa only [LogValuation.map_value] using fun f => hsmall ((ofSubring R).value f)

theorem exists_of_subring (h : ∀ x, algebraMap k K x ∈ R) (hk : enatTrdeg k K < ⊤) :
    ∃ v : LogValuation K ValueField, v.Trivial k ∧ v.ring = R := by
  obtain ⟨v, hv, hR, -⟩ := exists_infinitesimal_of_subring R k h hk
  exact ⟨v, hv, hR⟩

end

section

variable (k A K : Type*) [Field k] [CommRing A] [Field K]
  [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K]

theorem exists_infinitesimal_with_center (P : Ideal A) [P.IsPrime]
    (h : RingHom.ker (algebraMap A K) ≤ P) (hk : enatTrdeg k K < ⊤) :
    ∃ v : LogValuation K ValueField, v.Trivial k ∧
      (∀ x, v (algebraMap A K x) ≤ 0) ∧
      (∀ x, v (algebraMap A K x) < 0 ↔ x ∈ P) ∧
      (∀ f b, 0 < b → |v.value f| < algebraMap ℝ ValueField b) := by
  obtain ⟨S, hmem, hnon⟩ := exists_subring_with_center _ P h
  obtain ⟨v, hv, rfl, hs⟩ := exists_infinitesimal_of_subring S k
    (fun x => by rw [IsScalarTower.algebraMap_apply k A K x]; exact hmem _) hk
  refine ⟨v, hv, hmem, fun x => ?_, hs⟩
  let y : v.ring := ⟨_, hmem x⟩
  rw [← hnon]
  change v y < 0 ↔ (y : K) ∈ v.ring.nonunits
  rw [ValuationSubring.coe_mem_nonunits_iff, v.mem_maximalIdeal_iff]

theorem exists_with_center (P : Ideal A) [P.IsPrime]
    (h : RingHom.ker (algebraMap A K) ≤ P) (hk : enatTrdeg k K < ⊤) :
    ∃ v : LogValuation K ValueField, v.Trivial k ∧
      (∀ x, v (algebraMap A K x) ≤ 0) ∧
      (∀ x, v (algebraMap A K x) < 0 ↔ x ∈ P) := by
  obtain ⟨v, hv, ha, hb, -⟩ := exists_infinitesimal_with_center k A K P h hk
  exact ⟨v, hv, ha, hb⟩

end

open IsLocalRing

theorem exists_dominating {k K : Type*} [Field k] [Field K] [Algebra k K]
    (R : Subalgebra k K) [IsLocalRing R] (ht : enatTrdeg k K < ⊤) :
    ∃ v : LogValuation K ValueField,
      (∀ f ∈ R, v.value f ≤ 0 ∧ (v.value f = 0 → f⁻¹ ∈ R)) ∧
      (∀ f b, 0 < b → |v.value f| < algebraMap ℝ ValueField b) := by
  obtain ⟨v, -, h, h', hs⟩ := exists_infinitesimal_with_center k R K (maximalIdeal R)
    (by
      have hi : Function.Injective (algebraMap R K) := Subtype.val_injective
      rw [RingHom.injective_iff_ker_eq_bot] at hi
      rw [hi]
      exact bot_le) ht
  refine ⟨v, fun f hf => ?_, hs⟩
  by_cases hz : f = 0
  · simp [hz]
  have hv := v.eq_value hz
  have hle : v f ≤ 0 := h ⟨f, hf⟩
  refine ⟨WithBot.coe_le_coe.mp (hv ▸ hle), fun he => ?_⟩
  have hu : IsUnit (⟨f, hf⟩ : R) := by
    rw [← notMem_maximalIdeal, ← h']
    change ¬ v f < 0
    simp [hv, he]
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  have hb' : (b : K) * f = 1 := congrArg Subtype.val hb
  rw [← eq_inv_of_mul_eq_one_left hb']
  exact b.property

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.Center

-- >>> OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Basic
section
/-!
# A weighted algebra with marked boundary generators

We start from a graded algebra in its field of fractions together with finitely many
homogeneous generators of both the algebra and a boundary ideal. We assume smoothness
off the boundary. Later we specialize to the case of a positive-characteristic perfect
base field; the aim is to construct a homogeneous ideal resolving the boundary.

Each `x : s.CenteredValuation` has infinitesimal values and is centered on the algebra.
Its depth is the negative of the largest value of a boundary generator, hence zero
away from the boundary.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded

open OAI.RingTheory.CommonField

noncomputable section

/-- A weighted algebra with marked boundary generators. -/
structure MarkedAlgebra (k K : Type u) [Field k] [Field K] [Algebra k K] where
  A : Subalgebra k K
  [finiteType : Algebra.FiniteType k A]
  [isFractionRing : IsFractionRing A K]
  weight : Weight A
  /-- Algebra generators. -/
  generators : Finset K
  one_mem_generators : 1 ∈ generators
  generator_ne_zero : ∀ {f}, f ∈ generators → f ≠ 0
  generator_homogeneous : ∀ {f}, f ∈ generators → weight.Homogeneous f
  adjoin_generators : Algebra.adjoin k (generators : Set K) = A
  /-- Marked generators of the boundary ideal. -/
  mark : Finset K
  mark_subset : mark ⊆ generators
  mark_nonempty : mark.Nonempty
  smoothOff : SmoothOff A (ringSpan A mark)

namespace MarkedAlgebra

instance _oaiInst10 : _OaiProj (@finiteType) := @finiteType
instance _oaiInst11 : _OaiProj (@isFractionRing) := @isFractionRing

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (s : MarkedAlgebra k K) {f : K}

/-- The boundary ideal as submodule. -/
def boundary : Submodule k K := ringSpan s.A s.mark

/-- Some nonzero homogeneous ideal resolves the marked boundary. -/
def HasResolvingCenter : Prop :=
  ∃ S : Finset K, (∀ f ∈ S, f ∈ s.A ∧ s.weight.Homogeneous f) ∧
    ringSpan s.A S ≠ 0 ∧ Resolves s.A s.boundary (ringSpan s.A S)

lemma generator_mem (hf : f ∈ s.generators) : f ∈ s.A :=
  s.adjoin_generators ▸ Algebra.subset_adjoin hf

lemma mark_mem (hf : f ∈ s.mark) : f ∈ s.A := s.generator_mem (s.mark_subset hf)
lemma mark_ne_zero (hf : f ∈ s.mark) : f ≠ 0 := s.generator_ne_zero (s.mark_subset hf)
lemma mark_homogeneous (hf : f ∈ s.mark) :
    s.weight.Homogeneous f := s.generator_homogeneous (s.mark_subset hf)

/-- A log valuation of the fraction field centered on `A` with infinitesimal values. -/
structure CenteredValuation where
  valuation : LogValuation K ValueField
  infinitesimal (f : K) (b : ℝ) (hb : 0 < b) : |valuation.value f| < algebraMap ℝ ValueField b
  nonpos : ∀ {f}, f ∈ s.A → valuation.value f ≤ 0

namespace CenteredValuation

variable {s} (x : s.CenteredValuation)

instance trivial : x.valuation.Trivial k where
  eq_zero' c hc := by
    rw [x.valuation.eq_value ((map_ne_zero (algebraMap k K)).mpr hc)]
    have hi := x.nonpos (s.A.algebraMap_mem c⁻¹)
    rw [map_inv₀, x.valuation.value_inv, neg_nonpos] at hi
    rw [le_antisymm (x.nonpos (s.A.algebraMap_mem c)) hi, WithBot.coe_zero]

lemma map_nonpos (hf : f ∈ s.A) : x.valuation f ≤ 0 :=
  (x.valuation.le_value f).trans (WithBot.coe_le_coe.mpr (x.nonpos hf))

/-- Depth into the boundary. -/
def depth : ValueField := -s.mark.sup' s.mark_nonempty x.valuation.value

lemma le_neg_depth (hf : f ∈ s.mark) : x.valuation.value f ≤ -x.depth := by
  rw [depth, neg_neg]
  exact Finset.le_sup' _ hf

lemma exists_eq_neg_depth : ∃ f ∈ s.mark, x.valuation.value f = -x.depth := by
  rw [depth, neg_neg]
  obtain ⟨f, hf, he⟩ := Finset.exists_mem_eq_sup' s.mark_nonempty x.valuation.value
  exact ⟨f, hf, he.symm⟩

lemma depth_nonneg : 0 ≤ x.depth := by
  obtain ⟨f, hf, he⟩ := x.exists_eq_neg_depth
  rw [← neg_nonpos, ← he]
  exact x.nonpos (s.mark_mem hf)

lemma depth_infinitesimal (b : ℝ) (hb : 0 < b) : x.depth < algebraMap ℝ ValueField b := by
  obtain ⟨f, -, he⟩ := x.exists_eq_neg_depth
  have h := x.infinitesimal f b hb
  rwa [he, abs_neg, abs_of_nonneg x.depth_nonneg] at h

end CenteredValuation

lemma exists_depth_eq_zero : ∃ x : s.CenteredValuation, x.depth = 0 := by
  let v := s.weight.valuation.map (0 : ValueField →+o ValueField)
  have hv (f : K) : v.value f = 0 := by simp [v]
  have hi (f : K) (b : ℝ) (hb : 0 < b) : |v.value f| < algebraMap ℝ ValueField b := by
    rw [hv, abs_zero]
    exact algebraMap_pos _ hb
  let x : s.CenteredValuation := ⟨v, hi, fun _ => (hv _).le⟩
  obtain ⟨f, -, he⟩ := x.exists_eq_neg_depth
  exact ⟨x, neg_eq_zero.mp (he.symm.trans (hv f))⟩

/-- Infinitesimal valuations dominate every local subalgebra containing the given algebra. -/
theorem exists_dominating [Algebra.EssFiniteType k K] (R : Subalgebra k K)
    [IsLocalRing R] (hR : s.A ≤ R) :
    ∃ x : s.CenteredValuation, ∀ f ∈ R,
      x.valuation.value f ≤ 0 ∧ (x.valuation.value f = 0 → f⁻¹ ∈ R) := by
  obtain ⟨v, hv, hi⟩ := LogValuation.exists_dominating R (enatTrdeg_lt_top k K)
  exact ⟨⟨v, hi, fun hf => (hv _ (hR hf)).1⟩, hv⟩

/-- Depth and constant degrees. -/
def parameters : Set (s.CenteredValuation → ValueField) :=
  insert CenteredValuation.depth (Set.range fun f _ => s.weight.valuation.value f)

lemma depth_mem_parameters : CenteredValuation.depth ∈ s.parameters := .inl rfl

lemma weight_mem_parameters (f : K) : (fun _ => s.weight.valuation.value f) ∈ s.parameters :=
  .inr ⟨f, rfl⟩

end MarkedAlgebra
end
end OAI.AlgebraicGeometry.Resolution.Graded
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Basic


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.HomogeneousGenerators
section
/-!
# Homogeneous ideal generators and their values

The value of a nonempty finite generating set is the maximum of its log valuations.
Products of generating sets add these values and unions take their maximum.
-/

section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Graded

open OAI.RingTheory

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : MarkedAlgebra k K}

/-- A finite list of homogeneous ideal generators. -/
structure HomogeneousGenerators (s : MarkedAlgebra k K) where
  elems : Finset K
  nonempty : elems.Nonempty
  ne_zero : ∀ {f}, f ∈ elems → f ≠ 0
  mem : ∀ {f}, f ∈ elems → f ∈ s.A
  homogeneous : ∀ {f}, f ∈ elems → s.weight.Homogeneous f

namespace HomogeneousGenerators

variable (b : HomogeneousGenerators s) (v : K → ValueField)

/-- Maximum over a list. -/
def max : ValueField :=
  b.elems.sup' b.nonempty v

/-- Value of a list at `x`. -/
def value (x : s.CenteredValuation) : ValueField :=
  b.max x.valuation.value

lemma le_max {f : K} (hf : f ∈ b.elems) : v f ≤ b.max v :=
  Finset.le_sup' v hf

lemma max_le {a : ValueField} (h : ∀ f ∈ b.elems, v f ≤ a) : b.max v ≤ a :=
  Finset.sup'_le _ v h

lemma exists_eq_max : ∃ f ∈ b.elems, v f = b.max v := by
  obtain ⟨f, hf, h⟩ := Finset.exists_mem_eq_sup' b.nonempty v
  exact ⟨f, hf, h.symm⟩

lemma max_const {a : ValueField} (h : ∀ f ∈ b.elems, v f = a) : b.max v = a := by
  obtain ⟨f, hf, he⟩ := b.exists_eq_max v
  exact he.symm.trans (h f hf)

lemma value_nonpos (x : s.CenteredValuation) : b.value x ≤ 0 := by
  rw [value]
  exact b.max_le _ fun _ hf => x.nonpos (b.mem hf)

/-- The marked generators of the boundary ideal. -/
def boundary (s : MarkedAlgebra k K) : HomogeneousGenerators s where
  elems := s.mark
  nonempty := s.mark_nonempty
  ne_zero := s.mark_ne_zero
  mem := s.mark_mem
  homogeneous := s.mark_homogeneous

lemma value_boundary (s : MarkedAlgebra k K) (x : s.CenteredValuation) :
    (boundary s).value x = -x.depth :=
  (neg_neg _).symm

/-! ## Basic operations on generating sets -/

open scoped Classical

def single (t : K) (hn : t ≠ 0) (ht : t ∈ s.A) (hh : s.weight.Homogeneous t) :
    HomogeneousGenerators s where
  elems := {t}
  nonempty := Finset.singleton_nonempty t
  ne_zero := by simpa only [Finset.mem_singleton, forall_eq] using hn
  mem := by simpa only [Finset.mem_singleton, forall_eq] using ht
  homogeneous := by simpa only [Finset.mem_singleton, forall_eq] using hh

lemma max_single {t : K} {hn : t ≠ 0} {ht : t ∈ s.A} {hh : s.weight.Homogeneous t}
    (v : K → ValueField) :
    (single t hn ht hh).max v = v t :=
  Finset.sup'_singleton v

variable (b d : HomogeneousGenerators s)

def product : HomogeneousGenerators s where
  elems := Finset.image₂ (· * ·) b.elems d.elems
  nonempty := b.nonempty.image₂ d.nonempty
  ne_zero := by
    rw [Finset.forall_mem_image₂]
    exact fun _ ht _ hu => mul_ne_zero (b.ne_zero ht) (d.ne_zero hu)
  mem := by
    rw [Finset.forall_mem_image₂]
    exact fun _ ht _ hu => s.A.mul_mem (b.mem ht) (d.mem hu)
  homogeneous := by
    rw [Finset.forall_mem_image₂]
    exact fun _ ht _ hu => (b.homogeneous ht).mul (d.homogeneous hu)

lemma max_product {v : K → ValueField} (hv : ∀ {t r}, t ≠ 0 → r ≠ 0 → v (t * r) = v t + v r) :
    (b.product d).max v = b.max v + d.max v := by
  apply le_antisymm
  · apply max_le
    intro p hp
    obtain ⟨t, ht, r, hr, rfl⟩ := Finset.mem_image₂.mp hp
    rw [hv (b.ne_zero ht) (d.ne_zero hr)]
    exact add_le_add (b.le_max v ht) (d.le_max v hr)
  · obtain ⟨t, ht, ht'⟩ := b.exists_eq_max v
    obtain ⟨r, hr, hr'⟩ := d.exists_eq_max v
    rw [← ht', ← hr', ← hv (b.ne_zero ht) (d.ne_zero hr)]
    exact le_max _ _ (Finset.mem_image₂_of_mem ht hr)

def union : HomogeneousGenerators s where
  elems := b.elems ∪ d.elems
  nonempty := b.nonempty.inl
  ne_zero h := (Finset.mem_union.mp h).elim b.ne_zero d.ne_zero
  mem h := (Finset.mem_union.mp h).elim b.mem d.mem
  homogeneous h := (Finset.mem_union.mp h).elim b.homogeneous d.homogeneous

lemma max_union (v : K → ValueField) :
    (b.union d).max v = b.max v ⊔ d.max v :=
  Finset.sup'_union b.nonempty d.nonempty v

/-- Larger real offset dominates list values, since they are infinitesimal. -/
lemma offset_le {a e : ℝ} (hae : a < e) (x : s.CenteredValuation) :
    algebraMap ℝ ValueField a + b.value x ≤ algebraMap ℝ ValueField e + d.value x := by
  obtain ⟨r, -, he⟩ := d.exists_eq_max x.valuation.value
  have h := (abs_lt.mp (x.infinitesimal r (e - a) (sub_pos.mpr hae))).1
  rw [map_sub, neg_sub, he] at h
  exact (add_le_of_nonpos_right (b.value_nonpos x)).trans (sub_le_iff_le_add'.mp h.le)

end HomogeneousGenerators

end OAI.AlgebraicGeometry.Resolution.Graded
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.HomogeneousGenerators


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Tilt
section
/-!
# Tilting by the grading

Refine the grading valuation by a valuation at strictly smaller scale, applied to
leading parts. Centeredness of the latter ensures the refinement can only decrease
values on `A`.

We also include a Lipschitz comparison lemma for the grading valuation.
-/

open OAI.RingTheory

section

noncomputable section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (s : MarkedAlgebra k K) (x : s.CenteredValuation) {f g : K}

theorem lt_add_small {a b : K} (h : s.weight.valuation f < s.weight.valuation g) (hb : b ≠ 0) :
    s.weight.valuation f + x.valuation a < s.weight.valuation g + x.valuation b := by
  have hg := s.weight.valuation.ne_bot_iff.mp (bot_le.trans_lt h).ne'
  rw [s.weight.valuation.eq_value hg] at h ⊢
  rw [x.valuation.eq_value hb, ← WithBot.coe_add]
  by_cases ha : a = 0
  · simp [ha]
  by_cases hf : f = 0
  · simp [hf]
  rw [s.weight.valuation.eq_value hf] at h ⊢
  rw [x.valuation.eq_value ha, ← WithBot.coe_add, WithBot.coe_lt_coe]
  obtain ⟨r, hr⟩ := s.weight.value_real f
  obtain ⟨t, ht⟩ := s.weight.value_real g
  have hrt : r < t := (algebraMap_strictMono ValueField).lt_iff_lt.mp
    (hr.trans_lt ((WithBot.coe_lt_coe.mp h).trans_eq ht.symm))
  have hh := (abs_lt.mp (x.infinitesimal (a / b) (t - r) (sub_pos.mpr hrt))).2
  rw [x.valuation.value_div ha hb, map_sub, hr, ht] at hh
  calc
    _ = s.weight.valuation.value f +
        (x.valuation.value a - x.valuation.value b + x.valuation.value b) := by
      rw [sub_add_cancel]
    _ < s.weight.valuation.value f +
      (s.weight.valuation.value g - s.weight.valuation.value f + x.valuation.value b) :=
      by gcongr
    _ = _ := by rw [← add_assoc, add_sub_cancel]

private theorem tilt_add_aux (f g : K) :
    s.weight.valuation (f + g) + x.valuation (s.weight.lead (f + g)) ≤
      max (s.weight.valuation f + x.valuation (s.weight.lead f))
        (s.weight.valuation g + x.valuation (s.weight.lead g)) := by
  by_cases hf : s.weight.valuation (f + g) < s.weight.valuation f
  · have hne := s.weight.valuation.ne_bot_iff.mp (bot_le.trans_lt hf).ne'
    exact le_max_of_le_left (s.lt_add_small x hf (s.weight.lead_ne_zero hne)).le
  by_cases hg : s.weight.valuation (f + g) < s.weight.valuation g
  · have hne := s.weight.valuation.ne_bot_iff.mp (bot_le.trans_lt hg).ne'
    exact le_max_of_le_right (s.lt_add_small x hg (s.weight.lead_ne_zero hne)).le
  by_cases h : f + g = 0
  · rw [h, s.weight.valuation.map_zero, WithBot.bot_add]; exact bot_le
  let d := s.weight.valuation.value (f + g)
  have hd : s.weight.valuation (f + g) = ↑d := s.weight.valuation.eq_value h
  have aux (a : K) (ha : s.weight.valuation a ≤ s.weight.valuation (f + g)) :
      s.weight.valuation (f + g) + x.valuation (s.weight.coeff d a) ≤
        s.weight.valuation a + x.valuation (s.weight.lead a) := by
    rcases ha.eq_or_lt with he|hl
    · rw [s.weight.coeff_eq_lead (he.trans hd), he]
    · rw [s.weight.coeff_of_lt (hl.trans_eq hd), x.valuation.map_zero,
        WithBot.add_bot]; exact bot_le
  rw [← s.weight.coeff_eq_lead hd, map_add (s.weight.coeff d)]
  refine (add_le_add le_rfl (x.valuation.map_add _ _)).trans ?_
  rw [add_max]
  exact max_le_max (aux _ (not_lt.mp hf)) (aux _ (not_lt.mp hg))

/-- The valuation refining degree by `x` of the leading part. -/
def tilt : LogValuation K ValueField where
  toFun f := s.weight.valuation f + x.valuation (s.weight.lead f)
  map_zero' := by simp
  map_one' := by simp
  map_mul' f g := by
    rw [map_mul s.weight.lead, x.valuation.map_mul, s.weight.valuation.map_mul, add_add_add_comm]
  map_add' := s.tilt_add_aux x

theorem tilt_apply (f : K) :
    s.tilt x f = s.weight.valuation f + x.valuation (s.weight.lead f) := by rfl

instance : (s.tilt x).Trivial k where
  eq_zero' a ha := by
    rw [s.tilt_apply, s.weight.lead_algebraMap, s.weight.valuation.trivial ha,
      x.valuation.trivial ha, zero_add]

theorem tilt_value (f : K) :
    (s.tilt x).value f = s.weight.valuation.value f + x.valuation.value (s.weight.lead f) := by
  by_cases hf : f = 0
  · simp [hf]
  apply LogValuation.value_eq
  rw [s.tilt_apply, s.weight.valuation.eq_value hf,
    x.valuation.eq_value (s.weight.lead_ne_zero hf), WithBot.coe_add]

theorem tilt_value_le (hf : f ∈ s.A) :
    (s.tilt x).value f ≤ s.weight.valuation.value f := by
  rw [s.tilt_value, add_le_iff_nonpos_right]
  exact x.nonpos (s.weight.lead_mem hf)

theorem tilt_le (hf : f ∈ s.A) : s.tilt x f ≤ s.weight.valuation f := by
  by_cases h : f = 0
  · simp [h]
  rw [s.weight.valuation.eq_value h, (s.tilt x).eq_value h, WithBot.coe_le_coe]
  exact s.tilt_value_le x hf

theorem lt_tilt (h : s.weight.valuation f < s.weight.valuation g) :
    s.weight.valuation f < s.tilt x g := by
  have hg := s.weight.valuation.ne_bot_iff.mp (bot_le.trans_lt h).ne'
  rw [s.tilt_apply]
  simpa using s.lt_add_small x (a := 1) h (s.weight.lead_ne_zero hg)

/-- Valuations between the tilt and the degree are determined on `A` by leading parts. -/
theorem valuation_lead_of_bounds (g : LogValuation K ValueField)
    (hl : ∀ f ∈ s.A, s.tilt x f ≤ g f) (hu : ∀ f ∈ s.A, g f ≤ s.weight.valuation f) (hf : f ∈ s.A) :
    g (s.weight.lead f) = g f := by
  by_cases h : f = 0
  · simp [h]
  apply g.map_eq_of_sub_lt
  rw [g.map_sub_swap]
  refine (hu _ (s.A.sub_mem hf (s.weight.lead_mem hf))).trans_lt ?_
  exact (s.lt_tilt x (s.weight.sub_lead h)).trans_le (hl f hf)

/-! ### Comparison via homogeneous generators -/

open scoped Pointwise

private theorem comparison (m : LogValuation K ValueField) [m.Trivial k]
    (δ : ValueField) {S : Set K}
    (hS : ∀ a ∈ S, a ∈ s.A ∧ s.weight.Homogeneous a ∧ m a ≤ s.weight.valuation a + ↑δ)
    (hf : f ∈ Submodule.span k S) : m f ≤ s.weight.valuation f + ↑δ := by
  have hfA : f ∈ s.A := by
    have hle : Submodule.span k S ≤ s.A.toSubmodule :=
      Submodule.span_le.mpr fun a ha => (hS a ha).1
    exact hle hf
  have hc (d : ValueField) : m (s.weight.coeff d f) ≤ ↑d + ↑δ := by
    clear hfA
    induction hf using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨-, ha, hma⟩ := hS a ha
      rw [ha.coeff]
      split
      next he => exact he ▸ hma
      next => simp
    | zero => simp
    | add _ _ _ _ h g =>
      rw [map_add (s.weight.coeff d)]
      exact m.map_add_le h g
    | smul c _ _ h =>
      rw [map_smul]
      exact (m.map_smul_le _ _).trans h
  obtain ⟨t, ht⟩ := s.weight.exists_sum_coeff hfA
  conv_lhs => rw [← ht]
  refine m.map_sum_le fun d _ => ?_
  rcases lt_or_ge (s.weight.valuation f) ↑d with h | h
  · rw [s.weight.coeff_of_lt h, m.map_zero]
    exact bot_le
  · exact (hc d).trans (add_le_add h le_rfl)

theorem le_weight (v : LogValuation K ValueField) (htr : v.Trivial k)
    (hv : ∀ f ∈ s.generators, v f ≤ s.weight.valuation f) (hf : f ∈ s.A) : v f ≤
      s.weight.valuation f := by
  have h : f ∈ Submodule.span k (Submonoid.closure (s.generators : Set K) : Set K) := by
    rw [← Algebra.adjoin_eq_span, s.adjoin_generators]
    exact hf
  refine (s.comparison v 0 ?_ h).trans ?_
  · intro a ha
    simp only [WithBot.coe_zero, add_zero]
    induction ha using Submonoid.closure_induction with
    | mem a ha => exact ⟨s.generator_mem ha, s.generator_homogeneous ha, hv a ha⟩
    | one => simp
    | mul _ _ _ _ ih1 ih2 =>
      refine ⟨s.A.mul_mem ih1.1 ih2.1, ih1.2.1.mul ih2.2.1, ?_⟩
      rw [v.map_mul, s.weight.valuation.map_mul]
      exact add_le_add ih1.2.2 ih2.2.2
  · simp

/-- If slightly above the weight bound on homogeneous generators, then the excess
on degree `d` polynomials is bounded linearly in `d`. -/
theorem le_weight_add (v : LogValuation K ValueField) (htr : v.Trivial k) (ε : ValueField)
    (hv : ∀ f ∈ s.generators, v f ≤ s.weight.valuation f + ↑ε)
    {d : ℕ} (hf : f ∈ Submodule.span k (s.generators : Set K) ^ d) :
    v f ≤ s.weight.valuation f + ↑((d : ValueField) * ε) := by
  rw [Submodule.span_pow] at hf
  refine s.comparison v _ ?_ hf
  clear hf
  induction d with
  | zero =>
    intro a ha
    have : a = 1 := by simpa using ha
    simp [this]
  | succ d ih =>
    intro a ha
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := ha
    obtain ⟨hbA, hbH, hbv⟩ := ih b hb
    refine ⟨s.A.mul_mem hbA (s.generator_mem hc), hbH.mul (s.generator_homogeneous hc), ?_⟩
    rw [v.map_mul, s.weight.valuation.map_mul, Nat.cast_succ, add_mul, one_mul, WithBot.coe_add, add_add_add_comm (s.weight.valuation b)]
    exact add_le_add hbv (hv c hc)

end OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Tilt


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Presentation
section
/-!
# Scalar and componentwise degree bounds for Cartier expansions

A presentation is a homogeneous generating tuple with distinguished algebra and boundary
generators. A Cox frame assigns an integral character to each generator and a radius
vector to each valuation. Pairing characters with radii bounds the values of the generators.

Each generator has a Laurent expansion in the tuple. Outside a set of size at most the
transcendence degree, the exponents are divisible by the characteristic. Refining the
frame turns scalar bounds for these expansions into componentwise degree bounds on the
support of the radii.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- A homogeneous generating tuple with designated base and marked entries. -/
structure Presentation (s : MarkedAlgebra k K) where
  Index : Type u
  [finite : Fintype Index]
  coord : Index → K
  coord_ne_zero (j : Index) : coord j ≠ 0
  coord_mem (j : Index) : coord j ∈ s.A
  coord_homogeneous (j : Index) : s.weight.Homogeneous (coord j)
  base : Set Index
  mark : Set Index
  image_base : coord '' base = s.generators
  image_mark : coord '' mark = s.mark

namespace Presentation

instance _oaiInst12 : _OaiProj (@finite) := @finite

variable {s : MarkedAlgebra k K} (P : Presentation s)

/-- Coordinate values. -/
noncomputable def value (x : s.CenteredValuation) (j : P.Index) : ValueField :=
  x.valuation.value (P.coord j)

/-- Characters and radii. -/
abbrev Frame (T : Type u) := Cox.Frame s.CenteredValuation P.Index ValueField T

variable {T : Type u} [Fintype T]

/-- Conditions relating the frame to the grading and the boundary. The algebra
generators have degree zero. The marked generators all have one degree, and at
each valuation at least one attains its weight. -/
structure Compatible (F : P.Frame T) : Prop where
  bounds : F.Bounds P.value
  base_zero : ∀ j ∈ P.base, F.degree j = 0
  marked : ∃ b ≤ 0, ∀ j ∈ P.mark, F.degree j = b
  exists_active : ∀ x, ∃ j ∈ P.mark, P.value x j = F.weight x j
  outside : ∀ x, x.depth = 0 → F.radius x = 0

/-- At `x`, each coordinate `j` can be expressed as a Laurent polynomial. Exponents must be

* nonnegative at inactive coordinates,
* divisible by the characteristic off a fixed index set `Y`,
* subject to a predicate `p j`.
-/
def CartierExpansion (F : P.Frame T) (x : s.CenteredValuation)
    (p : P.Index → (P.Index → ℤ) → Prop) : Prop :=
  ∃ Y : Set P.Index, Y.ncard ≤ (enatTrdeg k K).toNat ∧
    ∀ j, P.coord j ∈ Submodule.span k (laurentMonomial P.coord '' {a |
      (∀ i, P.value x i ≠ F.weight x i → 0 ≤ a i) ∧
      (∀ i ∉ Y, (ringChar k : ℤ) ∣ a i) ∧ p j a})

/-- Uniform scalar weight bounds on the exponents in a finite set of Cartier expansions. -/
def ScalarBounds (F : P.Frame T) : Prop :=
  ∃ D : Set (P.Index → ℤ), D.Finite ∧ ∀ x, P.CartierExpansion F x
    (fun j a => a ∈ D ∧ Cox.dot a (F.weight x) ≤ F.weight x j)

/-- Componentwise degree bounds on the support of each radius vector. -/
def VectorBounds (F : P.Frame T) : Prop :=
  ∀ x, P.CartierExpansion F x (fun j a => ∀ t, F.radius x t ≠ 0 →
    Cox.dot a F.degree t ≤ F.degree j t)

/-- Some compatible frame has anchors and uniform scalar bounds. -/
def AdmitsAnchoredFrame : Prop :=
  ∃ (T : Type u) (_ : Fintype T) (F : P.Frame T),
    P.Compatible F ∧ P.ScalarBounds F ∧ F.Anchored P.value

lemma mark_nonempty : P.mark.Nonempty := by
  rw [← Set.image_nonempty (f := P.coord), P.image_mark]
  exact s.mark_nonempty

lemma mark_mem {j : P.Index} (h : j ∈ P.mark) : P.coord j ∈ s.mark := by
  change P.coord j ∈ (s.mark : Set K)
  rw [← P.image_mark]
  exact ⟨j, h, rfl⟩

lemma exists_mark {f : K} (h : f ∈ s.mark) : ∃ j ∈ P.mark, P.coord j = f := by
  change f ∈ P.coord '' P.mark
  rw [P.image_mark]
  exact h

variable {P} {F : P.Frame T}

lemma Compatible.weight_mark (h : P.Compatible F) (x : s.CenteredValuation) {j : P.Index}
    (hj : j ∈ P.mark) :
    F.weight x j = -x.depth := by
  obtain ⟨b, -, hb⟩ := h.marked
  have hw {i : P.Index} (hi : i ∈ P.mark) : F.weight x i = F.weight x j := by
    change Cox.dot (F.degree i) (F.radius x) = Cox.dot (F.degree j) (F.radius x)
    rw [hb i hi, hb j hj]
  apply le_antisymm
  · obtain ⟨i, hi, eq⟩ := h.exists_active x
    rw [← hw hi, ← eq]
    exact x.le_neg_depth (P.mark_mem hi)
  · obtain ⟨f, hf, eq⟩ := x.exists_eq_neg_depth
    obtain ⟨i, hi, rfl⟩ := P.exists_mark hf
    rw [← hw hi, ← eq]
    exact h.bounds.le_weight x i

lemma Compatible.radius_eq_zero_iff (h : P.Compatible F) (x : s.CenteredValuation) :
    F.radius x = 0 ↔ x.depth = 0 := by
  refine ⟨fun hx => ?_, h.outside x⟩
  obtain ⟨j, hj⟩ := P.mark_nonempty
  rw [← neg_eq_zero, ← h.weight_mark x hj]
  change Cox.dot (F.degree j) (F.radius x) = 0
  rw [hx, Cox.dot_zero]

end Presentation

end OAI.AlgebraicGeometry.Resolution.Graded
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Presentation


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Center.AmplePresentation
section
/-!
# Ample presentations and homogeneous Cartier expansions

After subdividing the Cox frame, adjoin a copy of the constant function one for each
basis character. This converts the componentwise inequality on each Laurent exponent
to equality of characters.
Here we also establish the basic valuation estimates leading to the construction of a center
from ample-character monomials.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded.Center

noncomputable section

open Cox

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- A homogeneous presentation with a common negative degree admitting an ample monomial
at every centered valuation. The Cartier bounds used to prove regularity depend on the
coefficient field and are imposed separately. -/
structure AmplePresentation (s : MarkedAlgebra k K) where
  presentation : Presentation s
  Axis : Type u
  [finite : Fintype Axis]
  frame : presentation.Frame Axis
  compatible : presentation.Compatible frame
  ampleDegree : Axis → ℤ
  degree_neg : ∀ t, ampleDegree t < 0
  monomial (x : s.CenteredValuation) : frame.AmpleMonomial presentation.value x ampleDegree

namespace AmplePresentation

instance _oaiInst13 : _OaiProj (@finite) := @finite

variable {s : MarkedAlgebra k K} (c : AmplePresentation s)

/-- Refining the Cox frame makes the Laurent degree bounds componentwise while
preserving active entries. A common ample degree supplies monomials at every center. -/
theorem exists_of_anchored {P : Presentation s} (h : P.AdmitsAnchoredFrame) :
    ∃ c : AmplePresentation s, c.presentation.VectorBounds c.frame := by
  obtain ⟨T, _, F, hv, ⟨D, hD, hcert⟩, ha⟩ := h
  -- Move one exponent of a certificate to the left of a comparison.
  let D' := Set.image2 (fun j a => unit j - a) Set.univ D
  have hD' : D'.Finite := Set.finite_univ.image2 _ hD
  obtain ⟨T', _, G, hb, hr, hu, hgc⟩ :=
    Cox.Frame.exists_ample_refinement P.value F hv.bounds ha D' hD'
  -- Active entries remain active.
  have stays {x : s.CenteredValuation} {j : P.Index} (hj : P.value x j =
    F.weight x j) : P.value x j = G.weight x j :=
    (hb.le_weight x j).antisymm ((hr.weight_le x j).trans_eq hj.symm)
  obtain ⟨θ, hθ, hc⟩ := hgc
  refine ⟨{ presentation := P, Axis := T', frame := G, compatible := ?_,
            ampleDegree := θ, degree_neg := hθ, monomial := fun x => (hc x).some }, ?_⟩
  · refine {
      bounds := hb
      base_zero := fun i hi => hr.degree_zero i (hv.base_zero i hi)
      marked := ?_
      exists_active := ?_
      outside := fun x hx => hr.radius_zero x (hv.outside x hx)
    }
    · obtain ⟨b, hlo, he⟩ := hv.marked
      obtain ⟨j, hj⟩ := P.mark_nonempty
      exact ⟨G.degree j, hr.degree_nonpos j ((he j hj).trans_le hlo),
        fun i hi => hr.degree_eq i j ((he i hi).trans (he j hj).symm)⟩
    · intro x
      obtain ⟨j, hj, eq⟩ := hv.exists_active x
      exact ⟨j, hj, stays eq⟩
  · intro x
    obtain ⟨Y, hY, hc⟩ := hcert x
    refine ⟨Y, hY, fun j => ?_⟩
    refine Submodule.span_mono (Set.image_mono ?_) (hc j)
    rintro a ⟨hn, hp, hm, hw⟩
    refine ⟨fun i hi => hn i (mt stays hi), hp, fun t ht => ?_⟩
    -- This comparison has at most a single positive occurrence in inactive slots.
    have he : F.AdmissibleComparison P.value x (unit j - a) :=
      ⟨j, fun i hi => sub_le_self _ (hn i hi)⟩
    have hm' : unit j - a ∈ D' := ⟨j, Set.mem_univ j, a, hm, rfl⟩
    have hw' : 0 ≤ dot (unit j - a) (F.weight x) := by
      rwa [sub_dot, unit_dot, sub_nonneg]
    have le := hu x _ hm' he hw' t ht
    rwa [sub_dot, unit_dot, Pi.sub_apply, sub_nonneg] at le

abbrev Index := c.presentation.Index ⊕ c.Axis

/-- Extend the tuple by a copy of the unit of each basis character. -/
def coordinates : Coordinates K c.Index c.Axis where
  coord := Sum.elim c.presentation.coord 1
  ne_zero i := by
    cases i with
    | inl j => exact c.presentation.coord_ne_zero j
    | inr t => exact one_ne_zero
  degree := c.frame.character

def active (x : s.CenteredValuation) : Set c.Index := c.frame.active c.presentation.value x

def characterLift (x : s.CenteredValuation) : c.coordinates.CharacterLift (c.active x) where
  basisLift := (c.monomial x).lift
  supported := (c.monomial x).lift_supported
  weight_basisLift := (c.monomial x).lift_degree

def pivot (x : s.CenteredValuation) := (c.monomial x).pivot

lemma pivot_nonneg (x : s.CenteredValuation) : 0 ≤ c.pivot x := (c.monomial x).pivot_nonneg

lemma pivot_supported (x : s.CenteredValuation) : SupportedOn (c.pivot x) (c.active x) :=
  (c.monomial x).pivot_supported

lemma pivot_weight (x : s.CenteredValuation) : c.coordinates.weight (c.pivot x) = c.ampleDegree :=
  (c.monomial x).pivot_degree

lemma shift_nonneg (x : s.CenteredValuation) (i : c.Index) :
    0 ≤ c.pivot x + (c.characterLift x).exponent i :=
  (c.monomial x).shifted_nonneg i

/-! ### Ring membership -/

lemma monomial_mem {a : c.Index → ℤ} (ha : 0 ≤ a) : c.coordinates.monomial a ∈ s.A := by
  refine prod_mem fun i _ => zpow_mem_of_nonneg ?_ (ha i)
  cases i with
  | inl j => exact c.presentation.coord_mem j
  | inr t => exact s.A.one_mem

lemma monomial_homogeneous (a : c.Index → ℤ) : s.weight.Homogeneous (c.coordinates.monomial a) := by
  refine s.weight.homogeneous_prod fun i _ => Weight.Homogeneous.zpow ?_ _
  cases i with
  | inl j => exact c.presentation.coord_homogeneous j
  | inr t => exact s.weight.homogeneous_one

lemma algebra_le_of_invariant_mem (x : s.CenteredValuation) {U : Subalgebra k K}
    (h : ∀ a, Admissible a (c.active x) → c.coordinates.weight a = 0 →
      c.coordinates.monomial a ∈ U) :
    s.A ≤ U := by
  rw [← s.adjoin_generators, Algebra.adjoin_le_iff, ← c.presentation.image_base]
  rintro _ ⟨j, hj, rfl⟩
  change c.coordinates.coord (.inl j) ∈ U
  rw [← Coordinates.monomial_unit]
  apply h _ (fun i _ => unit_nonneg _ i)
  rw [Coordinates.weight_unit]
  exact c.compatible.base_zero j hj

/-! ### Values -/

/-- Dot inequality when negative entries occur only on an equality set. -/
private lemma dot_pair {I : Type u} [Fintype I] {a : I → ℤ} {v w : I → ValueField} {S : Set I}
    (hle : v ≤ w) (he : ∀ i, i ∈ S ↔ v i = w i) (ha : Admissible a S) :
    dot a v ≤ dot a w ∧ (dot a v = dot a w ↔ SupportedOn a S) := by
  have h (i : I) (_ : i ∈ Finset.univ) : a i • v i ≤ a i • w i := by
    by_cases hi : i ∈ S
    · rw [(he i).mp hi]
    · exact zsmul_le_zsmul_right (ha i hi) (hle i)
  refine ⟨Finset.sum_le_sum h, fun heq i hi => ?_, fun hs => ?_⟩
  · by_contra hne
    have hi' := (Finset.sum_eq_sum_iff_of_le h).mp heq i (Finset.mem_univ i)
    exact hi ((he i).mpr (smul_right_injective _ hne hi'))
  · refine dot_congr fun i hi => (he i).mp ?_
    by_contra hni
    exact hi (hs i hni)

private lemma value_monomial_pair {x : s.CenteredValuation} {a : c.Index → ℤ}
    (ha : Admissible a (c.active x)) :
    x.valuation.value (c.coordinates.monomial a) ≤ dot (c.coordinates.weight a) (c.frame.radius x) ∧
    (x.valuation.value (c.coordinates.monomial a) =
      dot (c.coordinates.weight a) (c.frame.radius x) ↔ SupportedOn a (c.active x)) := by
  have hv : (fun i => x.valuation.value (c.coordinates.coord i)) =
    Sum.elim (c.presentation.value x) 0 := by
    funext i
    cases i with
    | inl j => rfl
    | inr t => exact x.valuation.value_one
  rw [Coordinates.monomial, value_laurentMonomial x.valuation c.coordinates.ne_zero,
    hv, Coordinates.weight, dot_assoc]
  exact dot_pair (c.compatible.bounds.le_dot x) (fun i => c.frame.mem_active) ha

lemma value_monomial_le {x : s.CenteredValuation} {a : c.Index → ℤ}
    (ha : Admissible a (c.active x)) :
    x.valuation.value (c.coordinates.monomial a) ≤
      dot (c.coordinates.weight a) (c.frame.radius x) :=
  (c.value_monomial_pair ha).1

lemma value_monomial_eq_iff {x : s.CenteredValuation} {a : c.Index → ℤ}
    (ha : Admissible a (c.active x)) :
    x.valuation.value (c.coordinates.monomial a) =
      dot (c.coordinates.weight a) (c.frame.radius x) ↔ SupportedOn a (c.active x) :=
  (c.value_monomial_pair ha).2

lemma dot_zero_iff (x : s.CenteredValuation) :
    dot c.ampleDegree (c.frame.radius x) = 0 ↔ x.depth = 0 := by
  constructor
  · intro h
    apply (c.compatible.radius_eq_zero_iff x).mp
    have hnonpos (t) (_ : t ∈ Finset.univ) : c.ampleDegree t • c.frame.radius x t ≤ 0 :=
      smul_nonpos_of_nonpos_of_nonneg (c.degree_neg t).le (c.compatible.bounds.radius_nonneg x t)
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp h
    funext t
    exact (smul_eq_zero.mp (hzero t (Finset.mem_univ _))).resolve_left (c.degree_neg t).ne
  · intro h
    rw [c.compatible.outside x h, Cox.dot_zero]

/-! ### Extending to exact character -/

lemma weight_elim (a : c.presentation.Index → ℤ) (b : c.Axis → ℤ) :
    c.coordinates.weight (Sum.elim a b) = dot a c.frame.degree + b := by
  rw [Coordinates.weight, dot_sum_type]
  exact congrArg (dot a c.frame.degree + ·) (dot_units b)

lemma monomial_elim (a : c.presentation.Index → ℤ) (b : c.Axis → ℤ) :
    c.coordinates.monomial (Sum.elim a b) = laurentMonomial c.presentation.coord a := by
  rw [Coordinates.monomial, laurentMonomial, Fintype.prod_sum_type]
  simp only [coordinates, Sum.elim_inl, Sum.elim_inr,
    Pi.one_apply, one_zpow, Finset.prod_const_one, mul_one]
  rfl

/-- The auxiliary exponents correct any discrepancy between the target and actual character;
on inactive auxiliary coordinates those exponents must be nonnegative, precisely as supplied by
the componentwise degree bounds. -/
lemma exists_cartierExpansion_of_degree_le {E : Type*} [Field E] [Algebra E K]
    {x : s.CenteredValuation} {p n : ℕ} {Y : Set c.presentation.Index} (hY : Y.ncard ≤ n)
    (hspan : ∀ j, c.presentation.coord j ∈
      Submodule.span E (laurentMonomial c.presentation.coord '' {a |
        (∀ i, c.presentation.value x i ≠ c.frame.weight x i → 0 ≤ a i) ∧
        (∀ i ∉ Y, (p : ℤ) ∣ a i) ∧
        ∀ t, c.frame.radius x t ≠ 0 → dot a c.frame.degree t ≤ c.frame.degree j t})) :
    ∃ P : Set c.Index, (∀ t, Sum.inr t ∈ P) ∧ P.ncard ≤ n + Fintype.card c.Axis ∧
      c.coordinates.CartierExpansion E p (c.active x) P := by
  let P : Set c.Index := Sum.inl '' Y ∪ Sum.inr '' Set.univ
  have hr (t) : Sum.inr t ∈ P := Or.inr ⟨t, Set.mem_univ _, rfl⟩
  refine ⟨P, hr, ?_, ?_⟩
  · refine (Set.ncard_union_le _ _).trans ?_
    rw [Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card]
    exact Nat.add_le_add_right hY _
  · rintro (j | t)
    · refine Submodule.span_mono ?_ (hspan j)
      rintro _ ⟨a, ⟨ha, hp, hw⟩, rfl⟩
      refine ⟨Sum.elim a (c.frame.degree j - dot a c.frame.degree), ?_, ?_, ?_,
        (c.monomial_elim ..).symm⟩
      · rintro (i | t) hi
        · exact ha i hi
        · exact sub_nonneg.mpr (hw t hi)
      · rw [weight_elim, add_sub_cancel]
        rfl
      · rintro (i | t) hi
        · exact hp i (fun h => hi (Or.inl ⟨i, h, rfl⟩))
        · exact (hi (hr t)).elim
    · refine Submodule.subset_span
        ⟨unit _, fun _ _ => unit_nonneg _ _, c.coordinates.weight_unit _, ?_,
          (c.coordinates.monomial_unit _).symm⟩
      intro i hi
      have hne : i ≠ Sum.inr t := fun h => hi (h.symm ▸ hr t)
      rw [unit_of_ne hne]
      exact dvd_zero _

lemma exists_cartierExpansion (h : c.presentation.VectorBounds c.frame)
    (x : s.CenteredValuation) :
    ∃ P : Set c.Index, (∀ t, Sum.inr t ∈ P) ∧
      P.ncard ≤ (enatTrdeg k K).toNat + Fintype.card c.Axis ∧
      c.coordinates.CartierExpansion k (ringChar k) (c.active x) P := by
  obtain ⟨Y, hY, hspan⟩ := h x
  exact c.exists_cartierExpansion_of_degree_le hY hspan

end AmplePresentation

end

end OAI.AlgebraicGeometry.Resolution.Graded.Center
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Center.AmplePresentation


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Center.Blowup
section
/-!
# The homogeneous center and its blowup

Take the ideal generated by all monomials of the common ample character. At every
centered valuation its maximum is attained on a monomial supported on active coordinates.
This pivot computes the support of the ideal and generates the extended ideal in any
dominated local ring of the blowup.

In that local ring the ratios of shifted monomials to the pivot give character-zero
coordinates, which are units exactly at the active indices. Every invariant Laurent
monomial with denominators confined to these indices belongs to the ring. Conversely
these monomials already principalize the center, so by the minimality criterion
`Blowup.IsPoint` they generate the local ring up to localization.
-/

open OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Graded.Center.AmplePresentation

open OAI.RingTheory.CommonField Blowup

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : MarkedAlgebra k K}
variable {R : Subalgebra k K}

/-! ### Dominating valuations over principalizing rings -/

private def DominatesRing (x : s.CenteredValuation) (R : Subalgebra k K) : Prop :=
  ∀ f ∈ R, x.valuation.value f ≤ 0 ∧ (x.valuation.value f = 0 → f⁻¹ ∈ R)

private lemma DominatesRing.inv_iff {x : s.CenteredValuation} (h : DominatesRing x R) {f : K}
    (hf : f ∈ R) :
    f⁻¹ ∈ R ↔ x.valuation.value f = 0 := by
  refine ⟨fun hi => le_antisymm (h f hf).1 ?_, (h f hf).2⟩
  simpa only [x.valuation.value_inv, neg_nonpos] using (h _ hi).1

-- If the generated ideal becomes principal, any generator attaining maximum
-- value (among the given generators) singly generates in R.
private lemma DominatesRing.principal [IsLocalRing R] {x : s.CenteredValuation}
    (h : DominatesRing x R)
    (hle : s.A ≤ R) {t : Set K}
    (hp : Principal R (ringSpan s.A t)) {f : K} (hf : f ∈ t) (hf0 : f ≠ 0)
    (hmax : ∀ g ∈ t, x.valuation.value g ≤ x.valuation.value f) :
    extendSpan R (ringSpan s.A t) = principalSpan R f := by
  have hn : ringSpan s.A t ≠ 0 :=
    (Submodule.ne_bot_iff _).mpr ⟨f, mem_ringSpan s.A hf, hf0⟩
  obtain ⟨g, hg, hgen⟩ := hp.exists_mem_of_ringSpan (extendSpan_ringSpan hle _) hn
  have hg0 : g ≠ 0 := generator_ne_zero hgen hn
  have hf' : f ∈ extendSpan R (ringSpan s.A t) := mem_extendSpan R (mem_ringSpan s.A hf)
  have hdiv : f / g ∈ R := (mem_principalSpan_iff_div_mem hg0).mp (hgen ▸ hf')
  refine le_antisymm ?_ ((stable_extendSpan ..).principalSpan_le.mpr hf')
  rw [hgen, (stable_principalSpan ..).principalSpan_le, mem_principalSpan_iff_div_mem hf0,
    ← inv_div f g, h.inv_iff hdiv]
  refine le_antisymm (h _ hdiv).1 ?_
  rw [x.valuation.value_div hf0 hg0]
  exact sub_nonneg.mpr (hmax g hg)

private lemma DominatesRing.unitSpan_iff [IsLocalRing R] {x : s.CenteredValuation}
    (h : DominatesRing x R)
    (hle : s.A ≤ R) {t : Set K} (ht : t ⊆ s.A)
    {f : K} (hf : f ∈ t) (hf0 : f ≠ 0)
    (hmax : ∀ g ∈ t, x.valuation.value g ≤ x.valuation.value f) :
    UnitSpan R (ringSpan s.A t) ↔ x.valuation.value f = 0 := by
  rw [← h.inv_iff (hle (ht hf)), ← one_div f, ← mem_principalSpan_iff_div_mem hf0]
  refine ⟨fun hu => ?_, fun h1 => ?_⟩
  · rw [← h.principal hle hu.principal hf hf0 hmax]
    exact hu.one_mem
  · apply CommonField.unitSpan_iff.mpr
    have hu : principalSpan R f ≤ extendSpan R (ringSpan s.A t) :=
      (stable_extendSpan ..).principalSpan_le.mpr (mem_extendSpan R (mem_ringSpan s.A hf))
    exact ⟨hu h1, ((stable_self _).of_le hle).ringSpan_le.mpr (fun _ hz => hle (ht hz))⟩

variable (c : AmplePresentation s)

/-! ### Generators and support -/

/-- The nonnegative monomials of the ample character. -/
noncomputable def generators : Set K :=
  c.coordinates.monomial '' {a | 0 ≤ a ∧ c.coordinates.weight a = c.ampleDegree}

lemma generators_subset : c.generators ⊆ s.A := by
  rintro _ ⟨a, ha, rfl⟩
  exact c.monomial_mem ha.1

private lemma pivot_mem (x : s.CenteredValuation) :
    c.coordinates.monomial (c.pivot x) ∈ c.generators :=
  ⟨_, ⟨c.pivot_nonneg x, c.pivot_weight x⟩, rfl⟩

private lemma value_pivot (x : s.CenteredValuation) :
    x.valuation.value (c.coordinates.monomial (c.pivot x)) =
      Cox.dot c.ampleDegree (c.frame.radius x) := by
  have hs := c.pivot_supported x
  rw [← c.pivot_weight x]
  exact (c.value_monomial_eq_iff hs.admissible).mpr hs

private lemma pivot_max (x : s.CenteredValuation) :
    ∀ g ∈ c.generators, x.valuation.value g ≤
      x.valuation.value (c.coordinates.monomial (c.pivot x)) := by
  rintro _ ⟨a, ⟨ha, hw⟩, rfl⟩
  rw [c.value_pivot x, ← hw]
  exact c.value_monomial_le (fun j _ => ha j)

private lemma support [IsLocalRing R] {x : s.CenteredValuation} (h : DominatesRing x R)
    (hle : s.A ≤ R) :
    UnitSpan R s.boundary ↔ UnitSpan R (ringSpan s.A c.generators) := by
  rw [h.unitSpan_iff hle c.generators_subset (c.pivot_mem x)
    (c.coordinates.monomial_ne_zero _) (c.pivot_max x),
    c.value_pivot x, c.dot_zero_iff x]
  obtain ⟨f, hf, hv⟩ := x.exists_eq_neg_depth
  have hs : (s.mark : Set K) ⊆ s.A := fun _ hz => s.mark_mem hz
  have hm : ∀ g ∈ (s.mark : Set K), x.valuation.value g ≤ x.valuation.value f :=
    fun g hg => hv.symm ▸ x.le_neg_depth hg
  change UnitSpan R (ringSpan s.A s.mark) ↔ _
  rw [h.unitSpan_iff hle hs hf (s.mark_ne_zero hf) hm, hv, neg_eq_zero]

/-! ### Saturation at blowup points -/

variable {x : s.CenteredValuation}

-- Every center generator, after dividing by the pivot, is an admissible
-- monomial of character zero. Thus overrings containing all such monomials
-- automatically principalize the ideal.
private lemma principal_of_admissible (x : s.CenteredValuation) (hle : s.A ≤ R)
    (hm : ∀ a, Admissible a (c.active x) → c.coordinates.weight a = 0 →
      c.coordinates.monomial a ∈ R) :
    Principal R (ringSpan s.A c.generators) := by
  refine ⟨c.coordinates.monomial (c.pivot x), extendSpan_eq_principalSpan.mpr ⟨?_, ?_⟩⟩
  · exact mem_extendSpan R (mem_ringSpan s.A (c.pivot_mem x))
  · rw [((stable_principalSpan ..).of_le hle).ringSpan_le]
    rintro _ ⟨a, ⟨ha, hw⟩, rfl⟩
    rw [SetLike.mem_coe, mem_principalSpan_iff_div_mem (c.coordinates.monomial_ne_zero _),
      ← c.coordinates.monomial_sub]
    apply hm
    · intro j hj
      rw [Pi.sub_apply, c.pivot_supported x j hj, sub_zero]
      exact ha j
    · rw [c.coordinates.weight_sub, hw, c.pivot_weight, sub_self]

-- Among admissible character-zero monomials in R, the valuation detects
-- units, which are exactly those supported on the active set.
private lemma inv_iff (h : DominatesRing x R)
    {a : c.Index → ℤ} (ha : Admissible a (c.active x)) (hw : c.coordinates.weight a = 0)
    (hm : c.coordinates.monomial a ∈ R) :
    (c.coordinates.monomial a)⁻¹ ∈ R ↔ SupportedOn a (c.active x) := by
  rw [h.inv_iff hm, ← c.value_monomial_eq_iff ha, hw, Cox.zero_dot]

private lemma saturation [IsLocalRing R] (h : DominatesRing x R)
    (hbl : IsPoint s.A (ringSpan s.A c.generators) R) :
    c.coordinates.Saturated (c.active x) R := by
  have hgen := h.principal hbl.le hbl.principal (c.pivot_mem x)
    (c.coordinates.monomial_ne_zero _) (c.pivot_max x)
  let g := c.characterLift x
  -- Every gauge-normalized coordinate is a ratio:
  -- the shifted pivot divided by the pivot.
  have hval (i : c.Index) : g.invariant i ∈ R := by
    have hm : c.coordinates.monomial (c.pivot x + g.exponent i) ∈ c.generators :=
      ⟨_, ⟨c.shift_nonneg x i, by rw [c.coordinates.weight_add, g.weight_exponent, add_zero, c.pivot_weight]⟩, rfl⟩
    have hv := mem_extendSpan R (mem_ringSpan s.A hm)
    rw [hgen, mem_principalSpan_iff_div_mem (c.coordinates.monomial_ne_zero _),
      c.coordinates.monomial_add,
      mul_div_cancel_left₀ _ (c.coordinates.monomial_ne_zero _)] at hv
    exact hv
  -- Obtain all admissible monomials: negative powers only occur on
  -- active coordinates, whose gauge normalization is a unit.
  have hm (a) (ha : Admissible a (c.active x)) (hw : c.coordinates.weight a = 0) :
      c.coordinates.monomial a ∈ R := by
    rw [g.monomial_eq_prod hw]
    apply prod_mem
    intro i _
    apply zpow_mem_of_inv_mem (hval i)
    intro hi
    apply (c.inv_iff h (g.exponent_admissible i) (g.weight_exponent i) (hval i)).mpr
    apply (g.exponent_supported_iff i).mpr
    by_contra hn
    exact hi.not_ge (ha i hn)
  refine ⟨hm, fun a ha hw => (c.inv_iff h ha hw (hm a ha hw)).mp, ?_⟩
  -- Generation follows from minimality among principalizing rings.
  intro U hu hu' hmon
  have hdom : DominatedBy U R :=
    ⟨hu, fun f hf hf' => ⟨hf, hu' f hf hf'.inv_mem, hf'.ne_zero⟩⟩
  have : IsLocalRing U := hdom.isLocalRing
  have hle := c.algebra_le_of_invariant_mem x hmon
  exact hbl.minimal U hle (c.principal_of_admissible x hle hmon) hdom

/-- The homogeneous center generated by the monomials of the ample character. -/
noncomputable def center : Ideal s.A := ideal s.A (ringSpan s.A c.generators)

private lemma ringSpan_generators_le :
    ringSpan s.A c.generators ≤ s.A.toSubmodule :=
  (stable_self _).ringSpan_le.mpr c.generators_subset

lemma radical_center [Algebra.EssFiniteType k K] :
    c.center.radical = (ideal s.A s.boundary).radical := by
  have hbd : s.boundary ≤ s.A.toSubmodule :=
    (stable_self _).ringSpan_le.mpr (fun _ => s.mark_mem)
  rw [Ideal.radical_eq_sInf, Ideal.radical_eq_sInf]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq]
  by_cases hp : p.IsPrime
  · obtain ⟨x, hx⟩ := s.exists_dominating _ (le_primeLocalization p)
    have h := c.support (x := x) hx (le_primeLocalization p)
    rw [unitSpan_primeLocalization_iff p hbd,
      unitSpan_primeLocalization_iff p c.ringSpan_generators_le, not_iff_not] at h
    rw [center, h]
  · simp [hp]

lemma saturated [Algebra.EssFiniteType k K] [IsLocalRing R]
    (hbl : IsPoint s.A (ofIdeal c.center) R) : ∃ x, c.coordinates.Saturated (c.active x) R := by
  obtain ⟨x, hx⟩ := s.exists_dominating _ hbl.le
  rw [center, (stable_ringSpan ..).ofIdeal_ideal_eq c.ringSpan_generators_le] at hbl
  exact ⟨x, c.saturation hx hbl⟩

/-- A finitely generated homogeneous center with the required support and saturated
description of local rings on its blowup. -/
theorem exists_saturated_blowup [Algebra.EssFiniteType k K] :
    ∃ S : Finset K, (∀ f ∈ S, f ∈ s.A ∧ s.weight.Homogeneous f) ∧
    ringSpan s.A (S : Set K) ≠ 0 ∧
    (∀ (R : Subalgebra k K) [IsLocalRing R], s.A ≤ R →
      (UnitSpan R s.boundary ↔ UnitSpan R (ringSpan s.A S))) ∧
    (∀ (R : Subalgebra k K) [IsLocalRing R], IsPoint s.A (ringSpan s.A S) R →
      ∃ x, c.coordinates.Saturated (c.active x) R) := by
  -- Take a finite generating set.
  have : IsNoetherianRing s.A := Algebra.FiniteType.isNoetherianRing k _
  have hfin : FinitelyGenerated s.A (Submodule.span k c.generators) :=
    finitelyGenerated_of_le (Submodule.span_le.mpr c.generators_subset)
  obtain ⟨t, ht, htf, he⟩ := hfin.exists_subset (s := c.generators) rfl
  change ringSpan s.A c.generators = ringSpan s.A t at he
  refine ⟨htf.toFinset, ?_, ?_⟩
  · intro f hf
    obtain ⟨a, ⟨ha, _⟩, rfl⟩ := ht (htf.mem_toFinset.mp hf)
    exact ⟨c.monomial_mem ha, c.monomial_homogeneous a⟩
  rw [Set.Finite.coe_toFinset, ← he]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, _⟩ := s.exists_depth_eq_zero
    exact (Submodule.ne_bot_iff _).mpr
      ⟨_, mem_ringSpan s.A (c.pivot_mem x), c.coordinates.monomial_ne_zero _⟩
  · intro R _ hle
    obtain ⟨x, hx⟩ := s.exists_dominating R hle
    exact c.support (x := x) hx hle
  · intro R _ hbl
    obtain ⟨x, hx⟩ := s.exists_dominating R hbl.le
    exact ⟨x, c.saturation hx hbl⟩

end OAI.AlgebraicGeometry.Resolution.Graded.Center.AmplePresentation
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Center.Blowup

