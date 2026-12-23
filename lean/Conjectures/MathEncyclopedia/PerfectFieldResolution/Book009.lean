import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Countable
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.SetTheory.Cardinal.ENat

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.

private abbrev _OaiProj {T : Sort _} (_ : T) := T



-- >>> OAI.RingTheory.Dimension.ExtendedRank
section
/-!
# Module rank in the extended natural numbers

`enatRank R M` records finite ranks exactly and sends all infinite ranks
to `⊤`. We prove rank-nullity, dimension bounds on independent families,
and invariance under localization. The localization formula also yields
countability of torsion-free modules of finite rank over countable domains.
-/

section

open Function Set
open scoped nonZeroDivisors

namespace OAI.RingTheory.Dimension

/-- Extended natural module rank. -/
noncomputable def enatRank (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] : ℕ∞ :=
  (Module.rank R M).toENat

section

variable {R M N ι : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
variable {n : ℕ}

lemma enatRank_def : enatRank R M = (Module.rank R M).toENat := rfl

lemma enatRank_eq_natCast : enatRank R M = n ↔ Module.rank R M = n :=
  Cardinal.toENat_eq_natCast

lemma enatRank_le_natCast : enatRank R M ≤ n ↔ Module.rank R M ≤ n :=
  Cardinal.toENat_le_natCast

lemma natCast_le_enatRank : n ≤ enatRank R M ↔ n ≤ Module.rank R M :=
  Cardinal.natCast_le_toENat

lemma natCast_le_enatRank_iff [Nontrivial R] :
    n ≤ enatRank R M ↔ ∃ v : Fin n → M, LinearIndependent R v :=
  natCast_le_enatRank.trans Module.le_rank_iff

variable (R M) in
lemma enatRank_toNat : (enatRank R M).toNat = Module.finrank R M :=
  Cardinal.toNat_toENat _

lemma LinearIndependent.card_le_enatRank [Nontrivial R] {v : ι → M}
    (hv : LinearIndependent R v) : ENat.card ι ≤ enatRank R M := by
  have h := Cardinal.toENat.monotone' hv.cardinal_lift_le_rank; change Cardinal.toENat _ ≤ Cardinal.toENat _ at h; simpa only [Cardinal.toENat_lift, enatRank, ENat.card] using h

lemma LinearIndepOn.encard_le_enatRank [Nontrivial R] {v : ι → M} {s : Set ι}
    (hv : LinearIndepOn R v s) : s.encard ≤ enatRank R M :=
  hv.encard_le_toENat_rank

lemma LinearMap.enatRank_le_of_injective (f : M →ₗ[R] N) (h : Injective f) :
    enatRank R M ≤ enatRank R N := by
  simpa [enatRank] using Cardinal.toENat.monotone' (f.lift_rank_le_of_injective h)

lemma LinearMap.enatRank_le_of_surjective (f : M →ₗ[R] N) (h : Surjective f) :
    enatRank R N ≤ enatRank R M := by
  simpa [enatRank] using Cardinal.toENat.monotone' (f.lift_rank_le_of_surjective h)

lemma LinearEquiv.enatRank_eq (f : M ≃ₗ[R] N) :
    enatRank R M = enatRank R N :=
  le_antisymm (LinearMap.enatRank_le_of_injective f.toLinearMap f.injective)
    (LinearMap.enatRank_le_of_surjective f.toLinearMap f.surjective)

lemma LinearMap.enatRank_range_le (f : M →ₗ[R] N) : enatRank R f.range ≤ enatRank R M := by
  simpa [enatRank] using Cardinal.toENat.monotone' (lift_rank_range_le f)

lemma LinearMap.enatRank_range_of_injective (f : M →ₗ[R] N) (h : Injective f) :
    enatRank R f.range = enatRank R M := by
  simpa [enatRank] using congrArg Cardinal.toENat (lift_rank_range_of_injective f h)

lemma Submodule.enatRank_map_le (s : Submodule R M) (f : M →ₗ[R] N) :
    enatRank R (s.map f) ≤ enatRank R s := by
  simpa [enatRank] using Cardinal.toENat.monotone' (lift_rank_map_le f s)

lemma Submodule.enatRank_le (s : Submodule R M) : enatRank R s ≤ enatRank R M :=
  Cardinal.toENat.monotone' s.rank_le

lemma Submodule.enatRank_mono {s t : Submodule R M} (hst : s ≤ t) :
    enatRank R s ≤ enatRank R t :=
  Cardinal.toENat.monotone' (Submodule.rank_mono hst)

variable (R M) in
@[simp]
lemma enatRank_top : enatRank R (⊤ : Submodule R M) = enatRank R M := by
  rw [enatRank, enatRank, rank_top]

variable (R M) in
@[simp]
lemma enatRank_bot [Nontrivial R] : enatRank R (⊥ : Submodule R M) = 0 := by
  rw [enatRank, rank_bot, map_zero]

section SRC

variable [StrongRankCondition R]

variable (R) in
@[simp]
lemma enatRank_self : enatRank R R = 1 := by
  rw [enatRank, Module.rank_self, map_one]

lemma Module.Basis.card_eq_enatRank (b : Module.Basis ι R M) :
    ENat.card ι = enatRank R M := by
  have h := congrArg Cardinal.toENat b.mk_eq_rank; simpa only [Cardinal.toENat_lift, enatRank, ENat.card] using h

variable (R M) in
lemma enatRank_lt_top [Module.Finite R M] : enatRank R M < ⊤ := by
  rw [enatRank, Cardinal.toENat_lt_top]
  exact Module.rank_lt_aleph0 R M

lemma enatRank_lt_top_iff [Module.Free R M] : enatRank R M < ⊤ ↔ Module.Finite R M :=
  Cardinal.toENat_lt_top.trans Module.rank_lt_aleph0_iff

variable (R M) in
lemma finrank_eq_enatRank [Module.Finite R M] : ↑(Module.finrank R M) = enatRank R M := by
  rw [enatRank, ← Module.finrank_eq_rank, map_natCast]

variable (R) in
lemma enatRank_span_le (s : Set M) : enatRank R (Submodule.span R s) ≤ s.encard :=
  Cardinal.toENat.monotone' (rank_span_le s)

variable (R) in
lemma enatRank_span_range_le (v : ι → M) :
    enatRank R (Submodule.span R (range v)) ≤ ENat.card ι :=
  (enatRank_span_le R _).trans (by simpa [Set.encard_univ] using Set.encard_image_le v univ)

lemma enatRank_le_of_span_eq_top {v : ι → M} (h : Submodule.span R (range v) = ⊤) :
    enatRank R M ≤ ENat.card ι := by
  rw [← enatRank_top R M, ← h]
  exact enatRank_span_range_le R v

lemma LinearIndependent.enatRank_span {v : ι → M} (h : LinearIndependent R v) :
    enatRank R (Submodule.span R (range v)) = ENat.card ι :=
  (Module.Basis.card_eq_enatRank (Module.Basis.span h)).symm

lemma LinearIndepOn.enatRank_span {v : ι → M} {s : Set ι} (h : LinearIndepOn R v s) :
    enatRank R (Submodule.span R (v '' s)) = s.encard :=
  toENat_rank_span_set h

variable [Module.Free R M]

variable (R M N) in
lemma enatRank_prod [Module.Free R N] :
    enatRank R (M × N) = enatRank R M + enatRank R N := by
  rw [enatRank, rank_prod, map_add, Cardinal.toENat_lift, Cardinal.toENat_lift]
  rfl

variable (R M) in
lemma enatRank_finsupp (ι : Type*) :
    enatRank R (ι →₀ M) = ENat.card ι * enatRank R M := by
  rw [enatRank, rank_finsupp, map_mul, Cardinal.toENat_lift, Cardinal.toENat_lift]
  rfl

variable (R M) in
lemma enatRank_fun (ι : Type*) [Finite ι] :
    enatRank R (ι → M) = ENat.card ι * enatRank R M := by
  have := Fintype.ofFinite ι
  rw [enatRank, rank_fun_eq_lift_mul, map_mul, map_natCast, Cardinal.toENat_lift,
    ENat.card_eq_coe_fintype_card]
  rfl

end SRC
end Semiring

lemma enatRank_mul_enatRank (R S M : Type*) [Semiring R] [Semiring S] [AddCommMonoid M]
    [Module R S] [Module S M] [Module R M] [IsScalarTower R S M]
    [StrongRankCondition R] [StrongRankCondition S] [Module.Free R S] [Module.Free S M] :
    enatRank R S * enatRank S M = enatRank R M := by
  simpa only [enatRank, map_mul, Cardinal.toENat_lift] using
    congrArg Cardinal.toENat (lift_rank_mul_lift_rank R S M)

section TorsionFree

variable [Ring R] [AddCommGroup M] [Module R M] [IsDomain R] [Module.IsTorsionFree R M]

lemma enatRank_zero_iff : enatRank R M = 0 ↔ Subsingleton M :=
  Cardinal.toENat_eq_zero.trans rank_zero_iff

variable (R M) in
lemma enatRank_pos [Nontrivial M] : 0 < enatRank R M :=
  pos_iff_ne_zero.mpr <| enatRank_zero_iff.not.mpr (not_subsingleton _)

lemma Submodule.enatRank_eq_zero {s : Submodule R M} : enatRank R s = 0 ↔ s = ⊥ :=
  Cardinal.toENat_eq_zero.trans Submodule.rank_eq_zero

end TorsionFree

end

section RankNullity

universe u

variable {R N : Type*} {M : Type u}
variable [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
variable [HasRankNullity.{u} R]

lemma Submodule.enatRank_quotient_add_enatRank (s : Submodule R M) :
    enatRank R (M ⧸ s) + enatRank R s = enatRank R M := by
  simpa only [enatRank, map_add] using congrArg Cardinal.toENat s.rank_quotient_add_rank

lemma Submodule.enatRank_sup_add_enatRank_inf_eq (s t : Submodule R M) :
    enatRank R ↥(s ⊔ t) + enatRank R ↥(s ⊓ t) = enatRank R s + enatRank R t := by
  simpa only [enatRank, map_add] using congrArg Cardinal.toENat (s.rank_sup_add_rank_inf_eq t)

lemma Submodule.enatRank_sup_le (s t : Submodule R M) :
    enatRank R ↥(s ⊔ t) ≤ enatRank R s + enatRank R t := by
  rw [← Submodule.enatRank_sup_add_enatRank_inf_eq s]
  exact le_self_add

lemma LinearMap.enatRank_range_add_enatRank_ker (f : M →ₗ[R] N) :
    enatRank R f.range + enatRank R f.ker = enatRank R M := by
  rw [← LinearEquiv.enatRank_eq f.quotKerEquivRange]
  exact Submodule.enatRank_quotient_add_enatRank f.ker

lemma Submodule.enatRank_map_mkQ_add_enatRank
    {s t : Submodule R M} (h : s ≤ t) :
    enatRank R (t.map s.mkQ) + enatRank R s = enatRank R t := by
  have e := LinearMap.enatRank_range_add_enatRank_ker (s.mkQ.domRestrict t)
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    LinearEquiv.enatRank_eq (Submodule.comapSubtypeEquivOfLe h)] at e

end RankNullity

section DivisionRing

variable {K M N ι : Type*}
variable [DivisionRing K] [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]

lemma Submodule.eq_top_of_enatRank_le {s : Submodule K M}
    (h : enatRank K M ≤ enatRank K s) (hfin : enatRank K M < ⊤) : s = ⊤ := by
  apply Submodule.Quotient.subsingleton_iff.mp
  apply (enatRank_zero_iff (R := K)).mp
  apply le_antisymm _ zero_le
  rw [← ENat.add_le_add_iff_right (lt_of_le_of_lt (Submodule.enatRank_le s) hfin).ne,
    Submodule.enatRank_quotient_add_enatRank s, zero_add]
  exact h

lemma LinearMap.surjective_of_enatRank_range (f : M →ₗ[K] N)
    (h : enatRank K N ≤ enatRank K f.range) (hfin : enatRank K N < ⊤) :
    Surjective f :=
  LinearMap.range_eq_top.mp (Submodule.eq_top_of_enatRank_le h hfin)

lemma LinearMap.injective_of_enatRank_range (f : M →ₗ[K] N)
    (h : enatRank K M ≤ enatRank K f.range) (hfin : enatRank K M < ⊤) :
    Injective f := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.enatRank_eq_zero.mp
  apply le_antisymm _ zero_le
  rw [← ENat.add_le_add_iff_left (lt_of_le_of_lt (LinearMap.enatRank_range_le f) hfin).ne,
    LinearMap.enatRank_range_add_enatRank_ker f, add_zero]
  exact h

lemma LinearMap.surjective_of_injective_of_enatRank_le (f : M →ₗ[K] N)
    (hf : Injective f) (h : enatRank K N ≤ enatRank K M) (hfin : enatRank K N < ⊤) :
    Surjective f :=
  LinearMap.surjective_of_enatRank_range f (by rwa [LinearMap.enatRank_range_of_injective f hf]) hfin

lemma LinearMap.injective_of_surjective_of_enatRank_le (f : M →ₗ[K] N)
    (hf : Surjective f) (h : enatRank K M ≤ enatRank K N) (hfin : enatRank K M < ⊤) :
    Injective f :=
  LinearMap.injective_of_enatRank_range f (by rwa [LinearMap.range_eq_top.mpr hf, enatRank_top]) hfin

lemma Submodule.eq_of_le_of_enatRank_le {s t : Submodule K M}
    (hst : s ≤ t) (h : enatRank K t ≤ enatRank K s) (hfin : enatRank K t < ⊤) : s = t := by
  refine le_antisymm hst fun x hx => ?_
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective_of_enatRank_le (Submodule.inclusion hst)
    (Submodule.inclusion_injective hst) h hfin ⟨x, hx⟩
  have : (y : M) = x := congrArg Subtype.val hy
  exact this ▸ y.property

lemma LinearIndependent.span_eq_top_of_enatRank_le {v : ι → M}
    (hv : LinearIndependent K v) (h : enatRank K M ≤ ENat.card ι) (hfin : enatRank K M < ⊤) :
    Submodule.span K (range v) = ⊤ :=
  Submodule.eq_top_of_enatRank_le ((LinearIndependent.enatRank_span hv).symm ▸ h) hfin

lemma linearIndependent_of_enatRank_span {v : ι → M}
    (h : ENat.card ι ≤ enatRank K (Submodule.span K (range v)))
    (hfin : ENat.card ι < ⊤) : LinearIndependent K v := by
  apply LinearMap.injective_of_enatRank_range (Finsupp.linearCombination K v)
  · rwa [enatRank_finsupp, enatRank_self, mul_one, Finsupp.range_linearCombination]
  · rwa [enatRank_finsupp, enatRank_self, mul_one]

lemma linearIndependent_of_span_eq_top_of_card_le {v : ι → M}
    (hv : Submodule.span K (range v) = ⊤)
    (h : ENat.card ι ≤ enatRank K M)
    (hfin : ENat.card ι < ⊤) : LinearIndependent K v :=
  linearIndependent_of_enatRank_span (by rwa [hv, enatRank_top]) hfin

lemma exists_linearIndependent_mem_of_enatRank_span {s : Set M} {n : ℕ}
    (h : enatRank K (Submodule.span K s) = n) :
    ∃ x : Fin n → M, (∀ i, x i ∈ s) ∧
      LinearIndependent K x ∧
      Submodule.span K (range x) = Submodule.span K s := by
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent K s
  have ht : ENat.card t = n := by
    rw [← LinearIndependent.enatRank_span hli, Subtype.range_coe, hspan, h]
  have := ENat.card_lt_top.mp (show ENat.card t < ⊤ by simp [ht])
  let := Fintype.ofFinite t
  have : Fintype.card t = n := by
    rw [ENat.card_eq_coe_fintype_card] at ht
    exact_mod_cast ht
  let e := (Fintype.equivFinOfCardEq this).symm
  refine ⟨_, ?_, hli.comp e e.injective, ?_⟩
  · intro i
    exact hts (e i).property
  · rw [e.surjective.range_comp, Subtype.range_coe, hspan]

lemma exists_linearIndependent_of_enatRank_span {v : ι → M} {n : ℕ}
    (h : enatRank K (Submodule.span K (range v)) = n) :
    ∃ f : Fin n → ι, LinearIndependent K (v ∘ f) ∧
      Submodule.span K (range (v ∘ f)) = Submodule.span K (range v) := by
  obtain ⟨x, hx, hli, hs⟩ := exists_linearIndependent_mem_of_enatRank_span h
  choose f hf using hx
  have : v ∘ f = x := funext hf
  exact ⟨f, this.symm ▸ hli, this.symm ▸ hs⟩

end DivisionRing

/-- Finite basis indexed by the rank. -/
noncomputable def finBasisOfENatRankEq (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] [Module.Free R M] [StrongRankCondition R]
    {n : ℕ} (h : enatRank R M = n) : Module.Basis (Fin n) R M :=
  have := enatRank_lt_top_iff.mp (show enatRank R M < ⊤ by simp [h])
  Module.finBasisOfFinrankEq R M (by rw [← enatRank_toNat, h, ENat.toNat_natCast])

section Localization

open scoped nonZeroDivisors

variable {R M N ι : Type*}
variable [CommRing R] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable (S : Type*) [CommRing S] [Algebra R S] [Module S N] [IsScalarTower R S N]
variable (p : Submonoid R) [IsLocalization p S]
variable (f : M →ₗ[R] N) [IsLocalizedModule p f]

lemma enatRank_localization_eq (hp : p ≤ R⁰) :
    enatRank S N = enatRank R N :=
  congrArg Cardinal.toENat (IsLocalization.rank_eq S p hp)

include f in
lemma enatRank_localizedModule_eq (hp : p ≤ R⁰) : enatRank S N = enatRank R M := by
  rw [enatRank_localization_eq S p hp]
  simpa [enatRank] using congrArg Cardinal.toENat (IsLocalizedModule.lift_rank_eq p f hp)

lemma enatRank_localizedModule_span (hp : p ≤ R⁰) (s : Set M) :
    enatRank S (Submodule.span S (f '' s)) = enatRank R (Submodule.span R s) := by
  rw [← Submodule.localized'_span S p f]
  exact enatRank_localizedModule_eq S p (Submodule.toLocalized' S p f _) hp

lemma enatRank_localization_span (hp : p ≤ R⁰) (s : Set N) :
    enatRank S (Submodule.span S s) = enatRank R (Submodule.span R s) := by
  have := isLocalizedModule_id p N S
  rw [← enatRank_localizedModule_span S p .id hp s,
    LinearMap.id_coe, Set.image_id]

variable (R) [IsDomain R]

/-- Extract a maximal independent subfamily for modules over a domain. -/
lemma exists_linearIndependent_enatRank_span_range (v : ι → M) :
    ∃ s : Set ι, LinearIndependent R (v ∘ ((↑) : s → ι)) ∧
      ENat.card s = enatRank R (Submodule.span R (range v)) := by
  let l := LocalizedModule.mkLinearMap R⁰ M
  obtain ⟨s, _, _, hspan, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (FractionRing R) (l ∘ v))
    (empty_subset (univ : Set ι))
  refine ⟨s, .of_comp l (hli.linearIndependent.restrict_scalars' _), ?_⟩
  rw [← enatRank_localizedModule_span (FractionRing R) R⁰ l le_rfl,
    ← range_comp]
  rw [image_univ] at hspan
  rw [← le_antisymm (Submodule.span_mono (image_subset_range _ _))
    (Submodule.span_le.mpr hspan)]
  exact (LinearIndepOn.enatRank_span hli).symm

end Localization

/-- Over a countable domain a torsion-free module of finite rank is countable. -/
lemma countable_of_enatRank_lt_top {R M : Type*} [CommRing R] [IsDomain R]
    [Countable R] [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    (h : enatRank R M < ⊤) : Countable M := by
  have : Countable (FractionRing R) :=
    (IsLocalization.mk'_surjective R⁰).countable
  have h' : enatRank (FractionRing R) (LocalizedModule R⁰ M) < ⊤ := by
    rwa [enatRank_localizedModule_eq _ _ (LocalizedModule.mkLinearMap _ _) le_rfl]
  have := enatRank_lt_top_iff.mp h'
  have : Countable (LocalizedModule R⁰ M) :=
    Finsupp.Countable.of_moduleFinite (R := FractionRing R)
  apply Injective.countable (f := LocalizedModule.mkLinearMap R⁰ M)
  rw [IsLocalizedModule.injective_iff_isRegular R⁰]
  exact fun s => smul_right_injective M (nonZeroDivisors.ne_zero s.property)

/-- Membership in the rational span is detected by clearing a positive integer denominator. -/
lemma mem_span_rat_iff {M : Type*} [AddCommGroup M] [Module ℚ M]
    {s : Set M} {x : M} :
    x ∈ Submodule.span ℚ s ↔ ∃ n : ℕ, 0 < n ∧ n • x ∈ Submodule.span ℤ s := by
  have := isLocalizedModule_id ℤ⁰ M ℚ
  have e := Submodule.localized'_span ℚ ℤ⁰ .id s
  rw [LinearMap.id_coe, image_id] at e
  rw [← e, Submodule.mem_localized']
  simp only [IsLocalizedModule.mk'_eq_iff, LinearMap.id_apply, Submonoid.smul_def]
  constructor
  · rintro ⟨_, hy, z, rfl⟩
    refine ⟨_, Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero z.property), ?_⟩
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq z with h|h <;> rw [h] at hy <;> simpa using hy
  · rintro ⟨n, hn, hy⟩
    refine ⟨_, hy, ⟨n, mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
    simp

end OAI.RingTheory.Dimension
end
-- <<< OAI.RingTheory.Dimension.ExtendedRank


-- >>> OAI.RingTheory.Dimension.MonomialIndependence
section
/-!
# Independence of monomials

A family is algebraically independent precisely when its monomials indexed
by finitely supported exponent vectors are linearly independent. In this
case they form a basis of the generated subalgebra. This gives tests for
linear independence over the subalgebra and over its field of fractions.
-/

section

open Function Set
open scoped nonZeroDivisors

namespace OAI.RingTheory.Dimension

variable {R S M N ι κ : Type*}

lemma LinearMap.injective_iff_linearIndependent_comp_basis
    [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (b : Module.Basis ι R M) :
    Injective f ↔ LinearIndependent R (f ∘ b) :=
  ⟨fun hf => b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf),
    LinearMap.injective_of_linearIndependent b.span_eq⟩

lemma linearIndependent_tower_iff
    [Ring R] [Ring S] [AddCommGroup M] [Module R S] [Module S M] [Module R M]
    [IsScalarTower R S S] [IsScalarTower R S M]
    (b : Module.Basis ι R S) (y : κ → M) :
    LinearIndependent S y ↔ LinearIndependent R (fun p : ι × κ => b p.1 • y p.2) := by
  change Injective ((Finsupp.linearCombination S y).restrictScalars R) ↔ _
  rw [LinearMap.injective_iff_linearIndependent_comp_basis _ (b.smulTower Finsupp.basisSingleOne)]
  apply Iff.of_eq
  congr 1
  ext
  simp [Module.Basis.smulTower_apply]

variable {A B : Type*}

section

variable [CommMonoid A] [CommMonoid B]

/-- Monomials in a family, indexed by finitely supported natural exponents. -/
def monomialProduct (x : ι → A) (d : ι →₀ ℕ) : A :=
  d.prod (fun i n => x i ^ n)

variable (x : ι → A)

lemma monomialProduct_def (d : ι →₀ ℕ) :
    monomialProduct x d = ∏ i ∈ d.support, x i ^ d i := rfl

lemma monomialProduct_eq_prod [Fintype ι] (d : ι →₀ ℕ) :
    monomialProduct x d = ∏ i, x i ^ d i :=
  Finsupp.prod_fintype _ _ fun _ => pow_zero _

@[simp] lemma monomialProduct_zero : monomialProduct x 0 = 1 := by simp [monomialProduct]

@[simp] lemma monomialProduct_single (i : ι) (n : ℕ) :
    monomialProduct x (.single i n) = x i ^ n :=
  Finsupp.prod_single_index (pow_zero _)

lemma monomialProduct_add (d e : ι →₀ ℕ) :
    monomialProduct x (d + e) = monomialProduct x d * monomialProduct x e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

lemma map_monomialProduct {F : Type*} [FunLike F A B] [MonoidHomClass F A B]
    (f : F) (x : ι → A) (d : ι →₀ ℕ) :
    f (monomialProduct x d) = monomialProduct (f ∘ x) d := by
  simp only [monomialProduct_def, map_prod, map_pow, comp_apply]

end

lemma range_monomialProduct [CommMonoid A] (x : ι → A) :
    range (monomialProduct x) = (Submonoid.closure (range x) : Set A) := by
  apply Subset.antisymm
  · rintro _ ⟨d, rfl⟩
    rw [monomialProduct_def]
    exact Submonoid.prod_mem _ fun i _ =>
      pow_mem (Submonoid.subset_closure (mem_range_self i)) _
  · intro a ha
    induction ha using Submonoid.closure_induction with
    | mem _ ha =>
      obtain ⟨i, rfl⟩ := ha
      exact ⟨.single i 1, by simp⟩
    | one => exact ⟨_, monomialProduct_zero _⟩
    | mul _ _ _ _ ha hb =>
      obtain ⟨d, rfl⟩ := ha
      obtain ⟨e, rfl⟩ := hb
      exact ⟨_, monomialProduct_add _ d e⟩

variable (R) in
lemma adjoin_range_eq_span_monomialProduct [CommSemiring R] [CommSemiring A] [Algebra R A] (x : ι → A) :
    (Algebra.adjoin R (range x)).toSubmodule = Submodule.span R (range (monomialProduct x)) := by
  rw [Algebra.adjoin_eq_span, range_monomialProduct]

lemma monomialProduct_ne_zero [CommMonoidWithZero A] [Nontrivial A] [NoZeroDivisors A]
    {x : ι → A} (h : ∀ i, x i ≠ 0) (d : ι →₀ ℕ) :
    monomialProduct x d ≠ 0 :=
  Finsupp.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i)

section

variable [CommRing R] [CommRing A] [Algebra R A] {x : ι → A}

lemma algebraicIndependent_iff_linearIndependent_monomialProduct :
    AlgebraicIndependent R x ↔ LinearIndependent R (monomialProduct x) := by
  change Injective (MvPolynomial.aeval (R := R) x).toLinearMap ↔ _
  rw [LinearMap.injective_iff_linearIndependent_comp_basis _ (MvPolynomial.basisMonomials ι R)]
  apply Iff.of_eq
  congr 1
  ext d
  simp [MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial, monomialProduct]

lemma AlgebraicIndependent.linearIndependent_monomialProduct (h : AlgebraicIndependent R x) :
    LinearIndependent R (monomialProduct x) :=
  algebraicIndependent_iff_linearIndependent_monomialProduct.mp h

/-- Monomial basis of the algebra generated by the family. -/
noncomputable def AlgebraicIndependent.basisMonomialProduct (h : AlgebraicIndependent R x) :
    Module.Basis (ι →₀ ℕ) R (Algebra.adjoin R (range x)) :=
  (MvPolynomial.basisMonomials _ _).map h.aevalEquiv.toLinearEquiv

@[simp] lemma AlgebraicIndependent.coe_basisMonomialProduct (h : AlgebraicIndependent R x)
    (d : ι →₀ ℕ) : (AlgebraicIndependent.basisMonomialProduct h d : A) = monomialProduct x d := by
  rw [AlgebraicIndependent.basisMonomialProduct, Module.Basis.map_apply,
    MvPolynomial.coe_basisMonomials]
  simp [MvPolynomial.aeval_monomial, monomialProduct]

lemma AlgebraicIndependent.linearIndependent_adjoin_iff (h : AlgebraicIndependent R x)
    (y : κ → A) :
    LinearIndependent (Algebra.adjoin R (range x)) y ↔
      LinearIndependent R (fun p : (ι →₀ ℕ) × κ => monomialProduct x p.1 * y p.2) := by
  rw [linearIndependent_tower_iff (AlgebraicIndependent.basisMonomialProduct h)]
  apply Iff.of_eq
  congr 1
  ext p
  rw [← AlgebraicIndependent.coe_basisMonomialProduct h]
  rfl

end

section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma linearIndependent_fieldAdjoin {s : Set K} {y : κ → K} :
    LinearIndependent (IntermediateField.adjoin k s) y ↔
      LinearIndependent (Algebra.adjoin k s) y :=
  ⟨fun h => h.restrict_scalars' _, fun h => h.localization _ (nonZeroDivisors _)⟩

lemma AlgebraicIndependent.linearIndependent_fieldAdjoin_iff
    {x : ι → K} (h : AlgebraicIndependent k x) (y : κ → K) :
    LinearIndependent (IntermediateField.adjoin k (range x)) y ↔
      LinearIndependent k (fun p : (ι →₀ ℕ) × κ => monomialProduct x p.1 * y p.2) :=
  linearIndependent_fieldAdjoin.trans (AlgebraicIndependent.linearIndependent_adjoin_iff h y)

end

lemma transcendental_iff_linearIndependent_pow {A k : Type*} [CommRing A] [CommRing k]
    [Algebra k A] {x : A} :
    Transcendental k x ↔ LinearIndependent k (fun n : ℕ => x ^ n) := by
  rw [transcendental_iff_injective]
  change Injective (Polynomial.aeval (R := k) x).toLinearMap ↔ _
  rw [LinearMap.injective_iff_linearIndependent_comp_basis _ (Polynomial.basisMonomials k)]
  apply Iff.of_eq
  congr 1
  ext n
  simp [Polynomial.coe_basisMonomials]

lemma linearIndependent_nat_iff {Γ : Type*} [AddCommGroup Γ] {x : ι → Γ} :
    LinearIndependent ℕ x ↔ LinearIndependent ℤ x := by
  refine ⟨fun hx => ?_, fun h => h.restrict_scalars' _⟩
  rw [linearIndependent_iff']
  intro s c h i hi
  rw [← (c i).toNat_sub_toNat_neg, sub_eq_zero, Nat.cast_inj]
  refine linearIndependent_iff'ₛ.mp hx s (fun i => (c i).toNat) (fun i => (-c i).toNat) ?_ i hi
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simpa only [← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg] using h

/-- Algebra generators of a domain contain a transcendence basis. -/
lemma exists_isTranscendenceBasis_subfamily
    {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]
    [IsDomain C] [FaithfulSMul R C]
    {x : ι → C} (h : Algebra.adjoin R (range x) = ⊤) :
    ∃ s : Set ι, IsTranscendenceBasis R (x ∘ ((↑) : s → ι)) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin R (range x)) C := by
    rw [h]
    exact ⟨fun y => isAlgebraic_algebraMap (⟨y, trivial⟩ : (⊤ : Subalgebra R C))⟩
  obtain ⟨t, ht, ht'⟩ := exists_isTranscendenceBasis_subset (R := R) (range x)
  choose f hf using fun y : t => ht y.property
  have hinj : Injective f := fun y z e => Subtype.ext ((hf y).symm.trans (e ▸ hf z))
  let e := Equiv.ofInjective f hinj
  suffices x ∘ ((↑) : range f → ι) = Subtype.val ∘ e.symm from
    ⟨range f, this.symm ▸ ht'.comp_equiv e.symm⟩
  funext y
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [comp_apply, comp_apply, e.symm_apply_apply]
  exact hf z

end OAI.RingTheory.Dimension
end
-- <<< OAI.RingTheory.Dimension.MonomialIndependence


-- >>> OAI.RingTheory.Dimension.TranscendenceDegree
section
/-!
# Transcendence degree with values in `ℕ∞`

Passing from cardinals to extended naturals lets us compare transcendence degrees
in different universes without cardinal lifts. The degree adds along injective
towers of domains and is unchanged by passage to the fraction field.

* `natCast_le_enatTrdeg_iff` tests a finite lower bound by independent families.
* `enatTrdeg_eq_card` computes the degree from a transcendence basis.
* `injective_of_enatTrdeg_range` detects injectivity for maps from domains of
  finite transcendence degree.
-/

section

noncomputable section

namespace OAI.RingTheory.Dimension

open Cardinal Function Set

/-- The transcendence degree of `A` over `k`, with every infinite degree represented by `⊤`. -/
def enatTrdeg (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] : ℕ∞ :=
  Cardinal.toENat (Algebra.trdeg k A)

/-! ### Algebra maps and subalgebras -/

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B]
variable {ι : Type*} {x : ι → A}

theorem enatTrdeg_lt_top_iff : enatTrdeg k A < ⊤ ↔ Algebra.trdeg k A < ℵ₀ :=
  toENat_lt_top

theorem enatTrdeg_eq_natCast_iff_trdeg {n : ℕ} : enatTrdeg k A = n ↔ Algebra.trdeg k A = n :=
  toENat_eq_natCast

theorem enatTrdeg_eq_zero_iff : enatTrdeg k A = 0 ↔ Algebra.IsAlgebraic k A :=
  toENat_eq_zero.trans trdeg_eq_zero_iff

variable (k A) in
theorem enatTrdeg_eq_zero [Algebra.IsAlgebraic k A] : enatTrdeg k A = 0 :=
  enatTrdeg_eq_zero_iff.mpr inferInstance

theorem enatTrdeg_eq_zero_of_not_injective (h : ¬ Injective (algebraMap k A)) :
    enatTrdeg k A = 0 :=
  toENat_eq_zero.mpr (trdeg_eq_zero_of_not_injective h)

theorem enatTrdeg_le_of_injective (f : A →ₐ[k] B) (hf : Injective f) :
    enatTrdeg k A ≤ enatTrdeg k B := by
  simpa only [enatTrdeg, toENat_lift] using enat_gc.monotone_u (lift_trdeg_le_of_injective f hf)

theorem enatTrdeg_le_of_surjective (f : A →ₐ[k] B) (hf : Surjective f) :
    enatTrdeg k B ≤ enatTrdeg k A := by
  simpa only [enatTrdeg, toENat_lift] using enat_gc.monotone_u (lift_trdeg_le_of_surjective f hf)

theorem enatTrdeg_eq_of_algEquiv (e : A ≃ₐ[k] B) : enatTrdeg k A = enatTrdeg k B := by
  simpa only [enatTrdeg, toENat_lift] using congrArg toENat e.lift_trdeg_eq

variable (k A B) in
theorem enatTrdeg_le_of_faithfulSMul [Algebra A B] [IsScalarTower k A B] [FaithfulSMul A B] :
    enatTrdeg k A ≤ enatTrdeg k B :=
  enatTrdeg_le_of_injective (IsScalarTower.toAlgHom k A B) (FaithfulSMul.algebraMap_injective A B)

variable (k) in
theorem enatTrdeg_quotient_le (I : Ideal A) : enatTrdeg k (A ⧸ I) ≤ enatTrdeg k A :=
  enatTrdeg_le_of_surjective (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I)

theorem enatTrdeg_subalgebra_le (S : Subalgebra k A) : enatTrdeg k S ≤ enatTrdeg k A :=
  enatTrdeg_le_of_injective S.val Subtype.val_injective

theorem enatTrdeg_subalgebra_mono {S T : Subalgebra k A} (h : S ≤ T) :
    enatTrdeg k S ≤ enatTrdeg k T :=
  enatTrdeg_le_of_injective (Subalgebra.inclusion h) (Subalgebra.inclusion_injective h)

theorem enatTrdeg_range_le (f : A →ₐ[k] B) : enatTrdeg k f.range ≤ enatTrdeg k A :=
  enatTrdeg_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective

section Intermediate
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem enatTrdeg_intermediateField_le (S : IntermediateField F E) :
    enatTrdeg F S ≤ enatTrdeg F E :=
  enatTrdeg_le_of_injective S.val S.val.injective

theorem enatTrdeg_intermediateField_mono {S T : IntermediateField F E} (h : S ≤ T) :
    enatTrdeg F S ≤ enatTrdeg F T :=
  enatTrdeg_le_of_injective (IntermediateField.inclusion h)
    (IntermediateField.inclusion h).injective

end Intermediate

/-! ### Towers -/

section Tower

variable (k A B) [Nontrivial k] [Algebra A B] [IsScalarTower k A B]

/-- Transcendence degrees add along an injective tower of domains. -/
theorem enatTrdeg_add_eq [NoZeroDivisors B] [FaithfulSMul k A] [FaithfulSMul A B] :
    enatTrdeg k A + enatTrdeg A B = enatTrdeg k B := by
  simpa only [enatTrdeg, map_add, toENat_lift] using congrArg toENat (lift_trdeg_add_eq k A B)

theorem enatTrdeg_add_le [FaithfulSMul k A] [FaithfulSMul A B] :
    enatTrdeg k A + enatTrdeg A B ≤ enatTrdeg k B := by
  simpa only [enatTrdeg, map_add, toENat_lift] using
    enat_gc.monotone_u (lift_trdeg_add_le (R := k) (S := A) (A := B))

theorem enatTrdeg_tower_right_le [FaithfulSMul k A] : enatTrdeg A B ≤ enatTrdeg k B := by
  by_cases h : Injective (algebraMap A B)
  · have := (faithfulSMul_iff_algebraMap_injective A B).mpr h
    exact le_add_self.trans (enatTrdeg_add_le k A B)
  · rw [enatTrdeg_eq_zero_of_not_injective h]
    exact bot_le

theorem enatTrdeg_eq_of_isAlgebraic [NoZeroDivisors B] [FaithfulSMul A B]
    [Algebra.IsAlgebraic A B] :
    enatTrdeg k B = enatTrdeg k A := by
  by_cases h : Injective (algebraMap k A)
  · have := (faithfulSMul_iff_algebraMap_injective k A).mpr h
    rw [← enatTrdeg_add_eq k A B, enatTrdeg_eq_zero A B, add_zero]
  · rw [enatTrdeg_eq_zero_of_not_injective h]
    apply enatTrdeg_eq_zero_of_not_injective
    rw [IsScalarTower.algebraMap_eq k A B]
    exact fun h' ↦ h (Function.Injective.of_comp h')

theorem enatTrdeg_eq_of_isAlgebraic_left [NoZeroDivisors B] [FaithfulSMul k A]
    [FaithfulSMul A B] [Algebra.IsAlgebraic k A] : enatTrdeg k B = enatTrdeg A B := by
  rw [← enatTrdeg_add_eq k A B, enatTrdeg_eq_zero k A, zero_add]

variable {k A B} in
theorem isAlgebraic_of_enatTrdeg_le [FaithfulSMul k A] (fin : enatTrdeg k A < ⊤)
    (h : enatTrdeg k B ≤ enatTrdeg k A) : Algebra.IsAlgebraic A B := by
  by_cases hj : Injective (algebraMap A B)
  · have := (faithfulSMul_iff_algebraMap_injective A B).mpr hj
    rw [← enatTrdeg_eq_zero_iff]
    refine le_antisymm ?_ bot_le
    rw [← ENat.add_le_add_iff_left fin.ne, add_zero]
    exact (enatTrdeg_add_le k A B).trans h
  · exact Algebra.isAlgebraic_of_not_injective hj

theorem enatTrdeg_of_isLocalization [IsDomain A]
    (M : Submonoid A) [IsLocalization M B] (h : M ≤ nonZeroDivisors A) :
    enatTrdeg k B = enatTrdeg k A := by
  have := IsLocalization.isDomain_of_le_nonZeroDivisors B h
  have := IsLocalization.isAlgebraic B M
  have := (faithfulSMul_iff_algebraMap_injective A B).mpr (IsLocalization.injective B h)
  exact enatTrdeg_eq_of_isAlgebraic k A B

theorem enatTrdeg_of_isFractionRing [IsDomain A] [IsFractionRing A B] :
    enatTrdeg k B = enatTrdeg k A :=
  enatTrdeg_of_isLocalization k A B _ le_rfl

theorem enatTrdeg_fractionRing [IsDomain A] : enatTrdeg k (FractionRing A) = enatTrdeg k A :=
  enatTrdeg_of_isFractionRing k A _

end Tower

/-! ### Independent sets and transcendence bases -/

section Bases

variable [Nontrivial k]

theorem card_le_enatTrdeg (hx : AlgebraicIndependent k x) :
    ENat.card ι ≤ enatTrdeg k A := by
  simpa only [ENat.card, enatTrdeg, toENat_lift] using
    enat_gc.monotone_u hx.lift_cardinalMk_le_trdeg

theorem finite_of_enatTrdeg_lt_top (hx : AlgebraicIndependent k x)
    (fin : enatTrdeg k A < ⊤) : Finite ι :=
  ENat.card_lt_top.mp ((card_le_enatTrdeg hx).trans_lt fin)

theorem enatTrdeg_eq_card [NoZeroDivisors A]
    (hx : IsTranscendenceBasis k x) : enatTrdeg k A = ENat.card ι := by
  simpa only [ENat.card, enatTrdeg, toENat_lift] using
    congrArg toENat hx.lift_cardinalMk_eq_trdeg.symm

theorem natCast_le_enatTrdeg_iff [FaithfulSMul k A] {n : ℕ} :
    ↑n ≤ enatTrdeg k A ↔ ∃ x : Fin n → A, AlgebraicIndependent k x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ by simpa using card_le_enatTrdeg hx⟩
  cases n with
  | zero =>
    exact ⟨Fin.elim0, algebraicIndependent_empty_type_iff.mpr
      (FaithfulSMul.algebraMap_injective k A)⟩
  | succ n =>
    rw [enatTrdeg, natCast_le_toENat, Nat.cast_succ, natCast_add_one_le_iff, Algebra.trdeg] at h
    obtain ⟨⟨s, hs⟩, h⟩ := exists_lt_of_lt_ciSup h
    obtain ⟨f⟩ : Nonempty (Fin (n + 1) ↪ s) := lift_mk_le'.mp (by
      rw [mk_fin, lift_natCast, lift_uzero, Nat.cast_add, Nat.cast_one, natCast_add_one_le_iff]
      exact h)
    exact ⟨_, AlgebraicIndependent.comp hs f f.injective⟩

/-- Bound `enatTrdeg` by testing finite independent families. -/
theorem enatTrdeg_le_of_finite_independent {d : ℕ∞}
    (h : ∀ (n : ℕ) (x : Fin n → A), AlgebraicIndependent k x → ↑n ≤ d) : enatTrdeg k A ≤ d := by
  by_cases hi : Injective (algebraMap k A)
  · have := (faithfulSMul_iff_algebraMap_injective k A).mpr hi
    refine ENat.forall_natCast_le_iff_le.mp fun n hn ↦ ?_
    obtain ⟨x, hx⟩ := natCast_le_enatTrdeg_iff.mp hn
    exact h n x hx
  · rw [enatTrdeg_eq_zero_of_not_injective hi]
    exact bot_le

theorem isTranscendenceBasis_of_enatTrdeg_le [Finite ι]
    (hx : AlgebraicIndependent k x) (h : enatTrdeg k A ≤ ENat.card ι) :
    IsTranscendenceBasis k x := by
  rw [hx.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun a ↦ of_not_not fun ha ↦ ?_⟩
  have hy := (hx.option_iff_transcendental a).mpr ha
  have := Fintype.ofFinite ι
  have hc := (card_le_enatTrdeg hy).trans h
  simp only [ENat.card_eq_coe_fintype_card, Nat.cast_le, Fintype.card_option] at hc
  exact Nat.not_succ_le_self _ hc

/-- A finite transcendence degree is attained by an independent family. The converse
assumes a domain in `enatTrdeg_eq_natCast_iff_exists_basis`, since maximal independent families
need not have maximum cardinality in general. -/
theorem exists_isTranscendenceBasis_fin [FaithfulSMul k A] {n : ℕ} (h : enatTrdeg k A = n) :
    ∃ x : Fin n → A, IsTranscendenceBasis k x := by
  obtain ⟨x, hx⟩ := natCast_le_enatTrdeg_iff.mp h.ge
  exact ⟨x, isTranscendenceBasis_of_enatTrdeg_le hx (by simp [h])⟩

theorem enatTrdeg_eq_natCast_iff_exists_basis [FaithfulSMul k A] [NoZeroDivisors A] {n : ℕ} :
    enatTrdeg k A = n ↔ ∃ x : Fin n → A, IsTranscendenceBasis k x := by
  refine ⟨exists_isTranscendenceBasis_fin, ?_⟩
  rintro ⟨x, hx⟩
  simpa using enatTrdeg_eq_card hx

end Bases

/-! ### Polynomial algebras and adjunction -/

section Adjoin

variable (k x) [IsDomain k]

variable (ι) in
theorem enatTrdeg_mvPolynomial : enatTrdeg k (MvPolynomial ι k) = ENat.card ι :=
  enatTrdeg_eq_card (IsTranscendenceBasis.mvPolynomial ι k)

theorem enatTrdeg_polynomial : enatTrdeg k (Polynomial k) = 1 := by simp [enatTrdeg]

theorem enatTrdeg_adjoin_range_le : enatTrdeg k (Algebra.adjoin k (range x)) ≤ ENat.card ι := by
  rw [Algebra.adjoin_range_eq_range_aeval, ← enatTrdeg_mvPolynomial k ι]
  exact enatTrdeg_range_le _

theorem enatTrdeg_adjoin_le (s : Set A) : enatTrdeg k (Algebra.adjoin k s) ≤ ENat.card s := by
  conv_lhs => rw [← Subtype.range_val (s := s)]
  exact enatTrdeg_adjoin_range_le k _

variable {k x} in
theorem enatTrdeg_adjoin_eq_card (hx : AlgebraicIndependent k x) :
    enatTrdeg k (Algebra.adjoin k (range x)) = ENat.card ι :=
  (enatTrdeg_eq_of_algEquiv hx.aevalEquiv.symm).trans (enatTrdeg_mvPolynomial k ι)

end Adjoin

/-- Spanning by exactly as many elements as the transcendence degree. -/
theorem isTranscendenceBasis_of_le_enatTrdeg [NoZeroDivisors A] [FaithfulSMul k A] [Finite ι]
    (alg : Algebra.IsAlgebraic (Algebra.adjoin k (range x)) A)
    (h : ENat.card ι ≤ enatTrdeg k A) : IsTranscendenceBasis k x := by
  apply Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite
  rw [← toENat_le_iff_of_le_aleph0 ((show lift #ι < ℵ₀ from by simp).le),
    toENat_lift, toENat_lift]
  exact h

section FieldAdjoin

open scoped IntermediateField.algebraAdjoinAdjoin
variable (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]

theorem enatTrdeg_fieldAdjoin (s : Set E) :
    enatTrdeg F (IntermediateField.adjoin F s) = enatTrdeg F (Algebra.adjoin F s) :=
  enatTrdeg_of_isFractionRing ..

theorem enatTrdeg_fieldAdjoin_le (s : Set E) :
    enatTrdeg F (IntermediateField.adjoin F s) ≤ ENat.card s :=
  (enatTrdeg_fieldAdjoin F s).trans_le (enatTrdeg_adjoin_le F s)

theorem enatTrdeg_fieldAdjoin_range_le (x : ι → E) :
    enatTrdeg F (IntermediateField.adjoin F (range x)) ≤ ENat.card ι :=
  (enatTrdeg_fieldAdjoin F _).trans_le (enatTrdeg_adjoin_range_le F x)

theorem isAlgebraic_adjoin_iff_fieldAdjoin (s : Set E) :
    Algebra.IsAlgebraic (Algebra.adjoin F s) E ↔
      Algebra.IsAlgebraic (IntermediateField.adjoin F s) E :=
  ⟨fun _ ↦ .extendScalars
      (FaithfulSMul.algebraMap_injective (Algebra.adjoin F s) (IntermediateField.adjoin F s)),
    fun _ ↦ .trans _ (IntermediateField.adjoin F s) _⟩

variable {F} in
theorem isAlgebraic_adjoin_of_fieldAdjoin_eq_top {s : Set E}
    (h : IntermediateField.adjoin F s = ⊤) : Algebra.IsAlgebraic (Algebra.adjoin F s) E := by
  rw [isAlgebraic_adjoin_iff_fieldAdjoin, h]
  refine ⟨fun x ↦ ?_⟩
  exact isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : IntermediateField F E))

variable {F} in
theorem enatTrdeg_fieldAdjoin_eq_card {x : ι → E}
    (hx : AlgebraicIndependent F x) :
    enatTrdeg F (IntermediateField.adjoin F (range x)) = ENat.card ι :=
  (enatTrdeg_fieldAdjoin F _).trans (enatTrdeg_adjoin_eq_card hx)

end FieldAdjoin

/-! ### Injectivity via transcendence degree -/

section

variable [Nontrivial k] [NoZeroDivisors A]

/-- If a transcendence basis stays independent under a hom from a domain, the hom is injective.
Indeed, injectivity on the polynomial subalgebra suffices by algebraicity. -/
theorem injective_of_isTranscendenceBasis
    (hx : IsTranscendenceBasis k x) (f : A →ₐ[k] B)
    (h : AlgebraicIndependent k (f ∘ x)) : Injective f := by
  let R := Algebra.adjoin k (range x)
  have : Algebra.IsAlgebraic R A := hx.isAlgebraic
  let : Algebra A B := f.toAlgebra
  suffices hi : Injective (algebraMap R B) from Algebra.IsAlgebraic.injective_tower_top A hi
  have hj : Injective (f.comp (MvPolynomial.aeval (R := k) x)) := by
    rw [MvPolynomial.comp_aeval]
    exact h
  rintro ⟨a, ha⟩ ⟨b, hb⟩ e
  change f a = f b at e
  apply Subtype.ext
  change a = b
  unfold R at ha hb
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  rw [show p = q from hj e]

theorem injective_of_algebraicIndependent [Finite ι]
    (f : A →ₐ[k] B) (hi : AlgebraicIndependent k (f ∘ x)) (h : enatTrdeg k A ≤ ENat.card ι) :
    Injective f :=
  injective_of_isTranscendenceBasis (isTranscendenceBasis_of_enatTrdeg_le (hi.of_comp f) h) f hi

theorem injective_of_surjective_of_enatTrdeg_le [FaithfulSMul k B]
    (fin : enatTrdeg k A < ⊤) (f : A →ₐ[k] B) (hf : Surjective f)
    (h : enatTrdeg k A ≤ enatTrdeg k B) :
    Injective f := by
  let n := (enatTrdeg k A).toNat
  have e : enatTrdeg k A = n := (ENat.natCast_toNat fin.ne).symm
  obtain ⟨y, hy⟩ := natCast_le_enatTrdeg_iff.mp (e.ge.trans h)
  choose x hx using fun i ↦ hf (y i)
  exact injective_of_algebraicIndependent (x := x) f (by rwa [show f ∘ x = y from funext hx])
    (by simp [e])

/-- If the image has the same finite transcendence degree as the domain, the
algebra map is injective. -/
theorem injective_of_enatTrdeg_range [FaithfulSMul k B]
    (fin : enatTrdeg k A < ⊤) (f : A →ₐ[k] B) (h : enatTrdeg k A ≤ enatTrdeg k f.range) :
    Injective f := by
  have : FaithfulSMul k f.range :=
    (faithfulSMul_iff_algebraMap_injective k f.range).mpr fun _ _ he ↦
      FaithfulSMul.algebraMap_injective k B (congrArg Subtype.val he)
  have hi :=
    injective_of_surjective_of_enatTrdeg_le fin f.rangeRestrict f.rangeRestrict_surjective h
  exact fun _ _ he ↦ hi (Subtype.ext he)

end

end OAI.RingTheory.Dimension
end
-- <<< OAI.RingTheory.Dimension.TranscendenceDegree


-- >>> OAI.RingTheory.Dimension.FiniteType
section
/-!
# Transcendence degree and finite generation

Algebraic independence over a domain persists in some prime quotient. This
reduces upper bounds for the transcendence degree to domains, even for
localizations and integral extensions of rings with zero divisors.

For field extensions, `Algebra.EssFiniteType` expresses finite generation.
We prove that intermediate fields inherit finite generation and characterize
finite generation of fraction fields by the rank over a polynomial subalgebra.
-/

section

noncomputable section

namespace OAI.RingTheory.Dimension

open Function Set

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-! ### Prime quotients, localization and integral extension -/

section Quotient

variable [IsDomain k]

/-- Some prime quotient preserves the independence of the entire family. -/
theorem exists_prime_quotient_algebraicIndependent
    {ι : Type*} {x : ι → A} (hx : AlgebraicIndependent k x) :
    ∃ P : Ideal A, P.IsPrime ∧ AlgebraicIndependent k (Ideal.Quotient.mk P ∘ x) := by
  let f := MvPolynomial.aeval (R := k) x
  obtain ⟨P, -, hp, h⟩ := Ideal.exists_ideal_comap_le_prime ⊥ ⊥
    (Ideal.comap_bot_of_injective f hx).le
  refine ⟨P, hp, ?_⟩
  have hi : Injective ((Ideal.Quotient.mkₐ k P).comp f) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply h
    exact show f p ∈ P from Ideal.Quotient.eq_zero_iff_mem.mp hp
  unfold f at hi
  rw [MvPolynomial.comp_aeval] at hi
  exact hi

theorem enatTrdeg_le_of_prime_quotients {d : ℕ∞}
    (h : ∀ (P : Ideal A) [P.IsPrime], enatTrdeg k (A ⧸ P) ≤ d) : enatTrdeg k A ≤ d := by
  apply enatTrdeg_le_of_finite_independent
  intro n x hx
  obtain ⟨P, hp, hi⟩ := exists_prime_quotient_algebraicIndependent hx
  simpa using (card_le_enatTrdeg hi).trans (h P)

end Quotient

section Extension

variable (k A B) [IsDomain k] [Algebra A B] [IsScalarTower k A B]

/-- Localization cannot increase transcendence degree (even with zero-divisors). -/
theorem enatTrdeg_le_of_isLocalization (M : Submonoid A) [IsLocalization M B] :
    enatTrdeg k B ≤ enatTrdeg k A := by
  apply enatTrdeg_le_of_prime_quotients
  intro P hP
  let f := (Ideal.Quotient.mkₐ k P).comp (IsScalarTower.toAlgHom k A B)
  have : Algebra.IsAlgebraic f.range (B ⧸ P) := by
    constructor
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨a, t⟩, e⟩ := IsLocalization.surj M b
    have u : IsUnit (f t) := (IsLocalization.map_units B t).map (Ideal.Quotient.mk P)
    have he : f t * Ideal.Quotient.mk P b = f a := by
      rw [mul_comm]
      exact (map_mul _ _ _).symm.trans (congrArg (Ideal.Quotient.mk P) e)
    have alg (a : A) : IsAlgebraic f.range (f a) :=
      isAlgebraic_algebraMap (f.rangeRestrict a)
    exact .of_mul (mem_nonZeroDivisors_of_ne_zero u.ne_zero) (alg _) (he.symm ▸ alg a)
  exact (enatTrdeg_eq_of_isAlgebraic k f.range _).trans_le (enatTrdeg_range_le f)

theorem enatTrdeg_le_of_isIntegral [Algebra.IsIntegral A B] : enatTrdeg k B ≤ enatTrdeg k A := by
  apply enatTrdeg_le_of_prime_quotients
  intro P hP
  let f := IsScalarTower.toAlgHom k A (B ⧸ P)
  let : Algebra A f.range := f.rangeRestrict.toAlgebra
  have : IsScalarTower A f.range (B ⧸ P) := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral f.range (B ⧸ P) := .tower_top A
  exact (enatTrdeg_eq_of_isAlgebraic k f.range _).trans_le (enatTrdeg_range_le f)

theorem enatTrdeg_eq_of_isIntegral [Algebra.IsIntegral A B] [FaithfulSMul A B] :
    enatTrdeg k B = enatTrdeg k A :=
  (enatTrdeg_le_of_isIntegral k A B).antisymm (enatTrdeg_le_of_faithfulSMul k A B)

end Extension

variable (k A) in
theorem enatTrdeg_lt_top [IsDomain k] [h : Algebra.EssFiniteType k A] : enatTrdeg k A < ⊤ := by
  obtain ⟨A₀, M, _, _⟩ := (Algebra.essFiniteType_iff_exists_subalgebra k A).mp h
  exact (enatTrdeg_le_of_isLocalization k A₀ A M).trans_lt
    (enatTrdeg_lt_top_iff.mpr trdeg_lt_aleph0_of_finiteType)

/-! ### Subextensions -/

section Subext

open scoped TensorProduct

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private theorem mem_baseField_of_tmul_eq {x : K} (h : x ⊗ₜ[F] (1 : K) = (1 : K) ⊗ₜ[F] x) :
    x ∈ range (algebraMap F K) := by
  obtain ⟨f, hf⟩ := (Algebra.linearMap F K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F K).injective)
  have hf1 : f 1 = 1 := by simpa using LinearMap.congr_fun hf 1
  refine ⟨f x, ?_⟩
  simpa only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hf1, map_one, one_mul,
    Algebra.smul_def, mul_one] using
    congrArg (fun z ↦ TensorProduct.lid F K (f.rTensor K z)) h

/-- Intermediate fields of a finitely generated extension are finitely generated.

In the noetherian self-tensor, imposing equality on the subfield is the same as imposing
equality on a finite list of elements of that subfield. Thus the field generated by that list
already contains the subfield, by the equalizer property for field extensions. -/
theorem essFiniteType_intermediateField [Algebra.EssFiniteType F K]
    (E : IntermediateField F K) : Algebra.EssFiniteType F E := by
  have : IsNoetherianRing (K ⊗[F] K) := Algebra.EssFiniteType.isNoetherianRing K _
  let d (x : K) := x ⊗ₜ[F] (1 : K) - (1 : K) ⊗ₜ[F] x
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (IsNoetherian.noetherian (Ideal.span (d '' E)))
  choose x hx hd using fun i : s ↦ hs i.2
  let L := IntermediateField.adjoin F (range x)
  let f := Algebra.TensorProduct.mapOfCompatibleSMul L F F K K
  have hf : Ideal.span (d '' E) ≤ RingHom.ker f := by
    rw [show Ideal.span (d '' E) = Ideal.span (s : Set _) from he, Ideal.span_le]
    rintro a ha
    let i : s := ⟨a, ha⟩
    change f i.val = 0
    rw [← hd i]
    simp only [d, f, map_sub, Algebra.TensorProduct.mapOfCompatibleSMul_tmul,
      sub_eq_zero]
    have hxL : x i ∈ L := IntermediateField.subset_adjoin _ _ (mem_range_self _)
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul (⟨x i, hxL⟩ : L)
  rw [IntermediateField.essFiniteType_iff, IntermediateField.fg_def]
  refine ⟨range x, finite_range x, le_antisymm ?_ ?_⟩
  · exact IntermediateField.adjoin_le_iff.mpr (range_subset_iff.mpr hx)
  · intro y hy
    have hz : f (d y) = 0 := hf (Ideal.subset_span ⟨y, hy, rfl⟩)
    simp only [d, f, map_sub, Algebra.TensorProduct.mapOfCompatibleSMul_tmul,
      sub_eq_zero] at hz
    obtain ⟨z, rfl⟩ := mem_baseField_of_tmul_eq hz
    exact z.2

variable {E : Type*} [Field E] [Algebra F E] [Algebra.EssFiniteType F K]

theorem essFiniteType_of_field_embedding (f : E →ₐ[F] K) :
    Algebra.EssFiniteType F E :=
  (Algebra.EssFiniteType.iff_of_algEquiv f.equivFieldRange).mpr (essFiniteType_intermediateField _)

theorem finite_of_enatTrdeg_le [Algebra E K] [IsScalarTower F E K]
    (h : enatTrdeg F K ≤ enatTrdeg F E) : Module.Finite E K := by
  have hf := (enatTrdeg_le_of_faithfulSMul F E K).trans_lt (enatTrdeg_lt_top F K)
  have := Algebra.EssFiniteType.of_comp F E K
  have := isAlgebraic_of_enatTrdeg_le hf h
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem finite_of_isTranscendenceBasis {ι : Type*} {x : ι → K}
    (hx : IsTranscendenceBasis F x) :
    Module.Finite (IntermediateField.adjoin F (range x)) K :=
  finite_of_enatTrdeg_le (F := F)
    ((enatTrdeg_eq_card hx).trans (enatTrdeg_fieldAdjoin_eq_card hx.1).symm).le

end Subext

/-! ### Base change and composita -/

section BaseChange

open scoped TensorProduct

variable (l : Type*) [CommRing l] [Algebra k l] [Algebra l B] [IsScalarTower k l B]

private theorem enatTrdeg_le_of_adjoin_eq_top_domain [Nontrivial k] [Nontrivial l]
    [FaithfulSMul k l] [IsDomain B] (f : A →ₐ[k] B) (h : Algebra.adjoin l (range f) = ⊤) :
    enatTrdeg l B ≤ enatTrdeg k A := by
  by_cases hj : Injective (algebraMap l B)
  · have := (faithfulSMul_iff_algebraMap_injective l B).mpr hj
    have : Algebra.IsAlgebraic (Algebra.adjoin l (range f)) B := by
      rw [h]
      exact ⟨fun b ↦ isAlgebraic_algebraMap (⟨b, trivial⟩ : (⊤ : Subalgebra l B))⟩
    obtain ⟨s, hs, hi⟩ := exists_isTranscendenceBasis_subset (R := l) (range f)
    choose x hx using fun i : s ↦ hs i.2
    have hix : AlgebraicIndependent k x := .of_comp f (by
      rw [show f ∘ x = Subtype.val from funext hx]
      exact hi.1.restrictScalars (FaithfulSMul.algebraMap_injective k l))
    exact (enatTrdeg_eq_card hi).trans_le (card_le_enatTrdeg hix)
  · rw [enatTrdeg_eq_zero_of_not_injective hj]
    exact bot_le

theorem enatTrdeg_le_of_adjoin_eq_top [Nontrivial k] [IsDomain l] [FaithfulSMul k l]
    (f : A →ₐ[k] B) (h : Algebra.adjoin l (range f) = ⊤) : enatTrdeg l B ≤ enatTrdeg k A := by
  apply enatTrdeg_le_of_prime_quotients
  intro P hp
  apply enatTrdeg_le_of_adjoin_eq_top_domain l ((Ideal.Quotient.mkₐ k P).comp f)
  change Algebra.adjoin l (range ((Ideal.Quotient.mkₐ l P) ∘ f)) = ⊤
  rw [range_comp, Algebra.adjoin_image, h, Algebra.map_top, AlgHom.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective _ _

variable (k A) in
theorem enatTrdeg_baseChange_le [Nontrivial k] [IsDomain l] [FaithfulSMul k l] :
    enatTrdeg l (l ⊗[k] A) ≤ enatTrdeg k A := by
  apply enatTrdeg_le_of_adjoin_eq_top l Algebra.TensorProduct.includeRight
  rw [← image_univ]
  exact Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ (Algebra.adjoin_univ k A)

private theorem exists_range_eq_adjoin (f : A →ₐ[k] B) :
    ∃ g : l ⊗[k] A →ₐ[l] B, Algebra.adjoin l (range f) = g.range := by
  let g : l ⊗[k] A →ₐ[l] B :=
    Algebra.TensorProduct.lift (Algebra.ofId l B) f (fun _ _ ↦ Commute.all ..)
  refine ⟨g, ?_⟩
  have e : range f = g '' ((fun x ↦ 1 ⊗ₜ[k] x) '' univ) := by
    simp [image_image, g]
  rw [e, Algebra.adjoin_image, Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _
    (Algebra.adjoin_univ k A), Algebra.map_top]

theorem enatTrdeg_adjoin_range_algHom_le [Nontrivial k] [IsDomain l] [FaithfulSMul k l]
    (f : A →ₐ[k] B) : enatTrdeg l (Algebra.adjoin l (range f)) ≤ enatTrdeg k A := by
  obtain ⟨g, hg⟩ := exists_range_eq_adjoin l f
  rw [hg]
  exact (enatTrdeg_range_le g).trans (enatTrdeg_baseChange_le k A l)

theorem essFiniteType_adjoin_range [Algebra.EssFiniteType k A]
    (f : A →ₐ[k] B) : Algebra.EssFiniteType l (Algebra.adjoin l (range f)) := by
  obtain ⟨g, hg⟩ := exists_range_eq_adjoin l f
  rw [hg]
  exact .of_surjective g.rangeRestrict g.rangeRestrict_surjective

end BaseChange

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L]
  [IsScalarTower k F L]

theorem enatTrdeg_fieldAdjoin_range_algHom_le [Nontrivial k] [FaithfulSMul k F]
    (f : A →ₐ[k] L) : enatTrdeg F (IntermediateField.adjoin F (range f)) ≤ enatTrdeg k A :=
  (enatTrdeg_fieldAdjoin F _).trans_le (enatTrdeg_adjoin_range_algHom_le F f)

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem essFiniteType_fieldAdjoin_range [Algebra.EssFiniteType k A]
    (f : A →ₐ[k] L) : Algebra.EssFiniteType F (IntermediateField.adjoin F (range f)) := by
  have := essFiniteType_adjoin_range F f
  have := Algebra.EssFiniteType.of_isLocalization (IntermediateField.adjoin F (range f))
    (nonZeroDivisors (Algebra.adjoin F (range f)))
  exact .comp _ (Algebra.adjoin F (range f)) _

/-! ### Finite generation of fraction fields -/

section
variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [FaithfulSMul R S] [IsDomain S]

local instance _oaiInst6 : _OaiProj (@FractionRing.liftAlgebra) := @FractionRing.liftAlgebra

/-- In an algebraic extension of domains, finite generic rank is equivalent to the
fraction field being essentially of finite type over the base. -/
lemma essFiniteType_fractionRing_iff [Algebra.IsAlgebraic R S] :
    Algebra.EssFiniteType R (FractionRing S) ↔ enatRank R S < ⊤ := by
  have := IsDomain.of_faithfulSMul R S
  have := Algebra.EssFiniteType.of_isLocalization (FractionRing R) (nonZeroDivisors R)
  have := Algebra.IsPushout.isAlgebraic R S (FractionRing R) (FractionRing S)
  rw [Algebra.EssFiniteType.comp_iff R (FractionRing R), enatRank,
    ← Algebra.IsAlgebraic.rank_fractionRing, ← enatRank_def, enatRank_lt_top_iff]
  exact ⟨fun _ => Algebra.finite_of_essFiniteType_of_isAlgebraic, fun _ => inferInstance⟩

lemma essFiniteType_fractionRing_iff_of_tower
    (k : Type*) [CommRing k] [Algebra k R] [Algebra k S] [IsScalarTower k R S]
    [Algebra.EssFiniteType k R] [Algebra.IsAlgebraic R S] :
    Algebra.EssFiniteType k (FractionRing S) ↔ enatRank R S < ⊤ := by
  have : IsScalarTower k R (FractionRing S) := IsScalarTower.to₁₂₄ k R S _
  rw [Algebra.EssFiniteType.comp_iff k R, essFiniteType_fractionRing_iff]

variable {R S} in
/-- For a finite transcendence basis, finite generation of the fraction field is
equivalent to finite rank over the polynomial algebra on that basis. -/
lemma essFiniteType_fractionRing_iff_of_isTranscendenceBasis
    {ι : Type*} [Finite ι] {x : ι → S} (h : IsTranscendenceBasis R x) :
    Algebra.EssFiniteType R (FractionRing S) ↔ enatRank (Algebra.adjoin R (range x)) S < ⊤ := by
  have := IsDomain.of_faithfulSMul R S
  have := h.isAlgebraic
  have : Algebra.FiniteType R (Algebra.adjoin R (range x)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, finite_range x, rfl⟩)
  exact essFiniteType_fractionRing_iff_of_tower _ _ _

end

end OAI.RingTheory.Dimension
end
-- <<< OAI.RingTheory.Dimension.FiniteType


-- >>> OAI.RingTheory.Dimension.KrullDimension
section
/-!
# Krull dimension and transcendence degree over a field

For a nonzero finite type algebra, `ringKrullDim_eq_enatTrdeg` identifies
Krull dimension with transcendence degree. The upper bound follows by
specializing along chains of primes. For the lower bound, pass to a domain
quotient and apply Noether normalization and going down.

For an essentially finite type local algebra, `ringKrullDim_add_enatTrdeg`
adds the transcendence degree of the residue field to the local dimension.
Lifting a transcendence basis of that residue field reduces the proof to
the case of an algebraic residue extension.
-/

section

noncomputable section

namespace OAI.RingTheory.Dimension

open Function Set IsLocalRing

variable (k : Type*) {A : Type*} [Field k] [CommRing A] [Algebra k A]

/-! ### Upper bound -/

theorem enatTrdeg_quotient_antitone {I J : Ideal A} (h : I ≤ J) :
    enatTrdeg k (A ⧸ J) ≤ enatTrdeg k (A ⧸ I) :=
  enatTrdeg_le_of_surjective (Ideal.Quotient.factorₐ k h) (Ideal.Quotient.factor_surjective h)

theorem enatTrdeg_quotient_add_one_le {P J : Ideal A} [P.IsPrime] (h : P < J) (hj : J ≠ ⊤) :
    enatTrdeg k (A ⧸ J) + 1 ≤ enatTrdeg k (A ⧸ P) := by
  rcases eq_top_or_lt_top (enatTrdeg k (A ⧸ P)) with e | fin
  · rw [e]; exact le_top
  have := Ideal.Quotient.nontrivial_iff.mpr hj
  apply Order.add_one_le_of_lt
  by_contra! h'
  have hi := injective_of_surjective_of_enatTrdeg_le fin (Ideal.Quotient.factorₐ k h.le)
    (Ideal.Quotient.factor_surjective h.le) h'
  refine h.not_ge fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp (hi ?_)
  rw [Ideal.Quotient.factorₐ_apply_mk, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

private theorem length_add_enatTrdeg_le (s : LTSeries (PrimeSpectrum A)) :
    ↑s.length + enatTrdeg k (A ⧸ s.last.asIdeal) ≤ enatTrdeg k A := by
  induction s using RelSeries.inductionOn' with
  | singleton x => simpa using! enatTrdeg_quotient_le k x.asIdeal
  | snoc s x hx ih =>
    rw [RelSeries.last_snoc, RelSeries.snoc_length, Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1]
    refine le_trans (add_le_add le_rfl ?_) ih
    exact enatTrdeg_quotient_add_one_le k hx x.isPrime.ne_top

theorem height_add_enatTrdeg_quotient_le (P : Ideal A) [hp : P.IsPrime] :
    P.height + enatTrdeg k (A ⧸ P) ≤ enatTrdeg k A := by
  rcases eq_top_or_lt_top (enatTrdeg k A) with e | fin
  · rw [e]; exact le_top
  have hf := ((enatTrdeg_quotient_le k P).trans_lt fin).ne
  rw [← tsub_add_cancel_of_le (enatTrdeg_quotient_le k P), ENat.add_le_add_iff_right hf]
  have e : P.height = Order.height (⟨P, hp⟩ : PrimeSpectrum A) :=
    PrimeSpectrum.height_eq_orderHeight ⟨P, hp⟩
  rw [e]
  refine Order.height_le fun s hs ↦ ?_
  rw [← ENat.add_le_add_iff_right hf, tsub_add_cancel_of_le (enatTrdeg_quotient_le k P)]
  rw [← show s.last.asIdeal = P by rw [hs]]
  exact length_add_enatTrdeg_le k s

theorem height_le_enatTrdeg (P : Ideal A) [P.IsPrime] : P.height ≤ enatTrdeg k A :=
  le_self_add.trans (height_add_enatTrdeg_quotient_le k P)

variable (A) in
theorem ringKrullDim_le_enatTrdeg : ringKrullDim A ≤ (enatTrdeg k A : WithBot ℕ∞) :=
  (ringKrullDim_le_iff_height_le _).mpr fun P _ ↦ WithBot.coe_le_coe.mpr (height_le_enatTrdeg k P)

/-! ### Maximal ideals in affine domains -/

private theorem le_height_maximal_mvPolynomial (n : ℕ) (P : Ideal (MvPolynomial (Fin n) k))
    [P.IsMaximal] : ↑n ≤ P.height := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    have : (P.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := (P.map e).under (MvPolynomial (Fin n) k)
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing _
    rw [← e.height_map, Polynomial.height_eq_height_add_one p, Nat.cast_succ]
    exact add_le_add (ih p) le_rfl

/-- Every maximal ideal in an affine domain has height equal to the transcendence degree. -/
theorem height_eq_enatTrdeg_of_isMaximal [Algebra.FiniteType k A] [IsDomain A]
    (P : Ideal A) [P.IsMaximal] : P.height = enatTrdeg k A := by
  refine le_antisymm (height_le_enatTrdeg k P) ?_
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg k A
  algebraize [f.toRingHom]
  let R := MvPolynomial (Fin n) k
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hf
  have : (P.under R).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
  have := Algebra.EssFiniteType.isNoetherianRing k A
  rw [enatTrdeg_eq_of_isIntegral k R, enatTrdeg_mvPolynomial,
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.under R)]
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact (le_height_maximal_mvPolynomial k n (P.under R)).trans le_self_add

variable {k} in
theorem exists_prime_enatTrdeg_quotient_eq [Nontrivial A] (h : enatTrdeg k A < ⊤) :
    ∃ P : Ideal A, P.IsPrime ∧ enatTrdeg k (A ⧸ P) = enatTrdeg k A := by
  obtain ⟨x, hx⟩ := natCast_le_enatTrdeg_iff.mp (ENat.natCast_toNat h.ne).le
  obtain ⟨P, hp, hi⟩ := exists_prime_quotient_algebraicIndependent hx
  refine ⟨P, hp, le_antisymm (enatTrdeg_quotient_le k P) ?_⟩
  simpa [ENat.natCast_toNat h.ne] using card_le_enatTrdeg hi

variable (A) in
theorem ringKrullDim_eq_enatTrdeg [Algebra.FiniteType k A] [Nontrivial A] :
    ringKrullDim A = (enatTrdeg k A : WithBot ℕ∞) := by
  refine le_antisymm (ringKrullDim_le_enatTrdeg k A) ?_
  obtain ⟨P, hp, e⟩ := exists_prime_enatTrdeg_quotient_eq (enatTrdeg_lt_top k A)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (A ⧸ P)
  rw [← e, ← height_eq_enatTrdeg_of_isMaximal k m]
  exact Ideal.height_le_ringKrullDim_of_isPrime.trans (ringKrullDim_quotient_le P)

/-! ### Local rings -/

variable (A) in
private theorem enatTrdeg_le_height [IsDomain A] [IsLocalRing A] [h : Algebra.EssFiniteType k A]
    [Algebra.IsAlgebraic k (ResidueField A)] :
    enatTrdeg k A ≤ (maximalIdeal A).height := by
  obtain ⟨B, M, _, _⟩ := (Algebra.essFiniteType_iff_exists_subalgebra k A).mp h
  have : Algebra.IsIntegral B (ResidueField A) := .tower_top k
  have : ((maximalIdeal A).under B).IsMaximal := by
    have H := Algebra.ker_algebraMap_isMaximal_of_isIntegral B (ResidueField A)
    rw [IsScalarTower.algebraMap_eq B A] at H
    rw [← ker_residue]
    exact H
  rw [← IsLocalization.height_under M, height_eq_enatTrdeg_of_isMaximal k]
  exact enatTrdeg_le_of_isLocalization k B A M

variable {k} in
/-- Lifts of algebraically independent residue classes give a rational function field
inside the local ring, since nonzero polynomials in the lifts are units. -/
theorem exists_fractionRing_lift_of_residue [IsLocalRing A] {ι : Type*} {x : ι → A}
    (hx : AlgebraicIndependent k (residue A ∘ x)) :
    ∃ f : FractionRing (MvPolynomial ι k) →ₐ[k] A, ∀ i : ι,
      f (algebraMap (MvPolynomial ι k) _ (MvPolynomial.X i)) = x i := by
  let g := MvPolynomial.aeval (R := k) x
  have hg (p : nonZeroDivisors (MvPolynomial ι k)) : IsUnit (g p) := by
    rw [← residue_ne_zero_iff_isUnit]
    have hi : Injective ((IsScalarTower.toAlgHom k A (ResidueField A)).comp g) := by
      unfold g
      rw [MvPolynomial.comp_aeval]
      exact hx
    exact (map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero p.2)
  refine ⟨IsLocalization.liftAlgHom hg, fun i ↦ ?_⟩
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  exact MvPolynomial.aeval_X _ _

variable (A) in
private theorem enatTrdeg_le_height_add [IsDomain A] [IsLocalRing A] [Algebra.EssFiniteType k A] :
    enatTrdeg k A ≤ (maximalIdeal A).height + enatTrdeg k (ResidueField A) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (ResidueField A)
  choose x hx using fun i : s ↦ residue_surjective i.val
  have hi : AlgebraicIndependent k (residue A ∘ x) := by
    rw [show residue A ∘ x = Subtype.val from funext hx]
    exact hs.1
  let L := FractionRing (MvPolynomial s k)
  obtain ⟨f, -⟩ := exists_fractionRing_lift_of_residue hi
  change L →ₐ[k] A at f
  algebraize [f.toRingHom]
  have e : enatTrdeg k L = enatTrdeg k (ResidueField A) := by
    rw [enatTrdeg_fractionRing, enatTrdeg_mvPolynomial, enatTrdeg_eq_card hs]
  have fin := (enatTrdeg_le_of_faithfulSMul k L A).trans_lt (enatTrdeg_lt_top k A)
  have := isAlgebraic_of_enatTrdeg_le fin e.ge
  have := Algebra.EssFiniteType.of_comp k L A
  rw [← enatTrdeg_add_eq k L A, e, add_comm]
  exact add_le_add (enatTrdeg_le_height L A) le_rfl

variable (A) in
theorem maximalIdeal_height_add_enatTrdeg [IsLocalRing A] [Algebra.EssFiniteType k A] :
    (maximalIdeal A).height + enatTrdeg k (ResidueField A) = enatTrdeg k A := by
  apply le_antisymm
  · exact height_add_enatTrdeg_quotient_le k (maximalIdeal A)
  obtain ⟨P, hp, e⟩ := exists_prime_enatTrdeg_quotient_eq (enatTrdeg_lt_top k A)
  have : IsLocalRing (A ⧸ P) := .of_surjective' _ Ideal.Quotient.mk_surjective
  rw [← e]
  refine (enatTrdeg_le_height_add k (A ⧸ P)).trans (add_le_add ?_ ?_)
  · rw [← WithBot.coe_le_coe, maximalIdeal_height_eq_ringKrullDim,
      maximalIdeal_height_eq_ringKrullDim]
    exact ringKrullDim_quotient_le P
  · let f := Ideal.Quotient.mkₐ k P
    have hf : Surjective f := Ideal.Quotient.mkₐ_surjective _ _
    have : IsLocalHom f := ⟨(IsLocalHom.of_surjective f.toRingHom hf).1⟩
    apply enatTrdeg_le_of_surjective (ResidueField.mapAlgHom f)
    intro x
    obtain ⟨x, rfl⟩ := residue_surjective x
    obtain ⟨x, rfl⟩ := hf x
    exact ⟨_, ResidueField.mapAlgHom_residue f x⟩

variable (A) in
/-- The dimension formula for an essentially finite type local algebra over a field. -/
theorem ringKrullDim_add_enatTrdeg [IsLocalRing A] [Algebra.EssFiniteType k A] :
    ringKrullDim A + (enatTrdeg k (ResidueField A) : WithBot ℕ∞) =
      (enatTrdeg k A : WithBot ℕ∞) := by
  rw [← maximalIdeal_height_eq_ringKrullDim, ← WithBot.coe_add, maximalIdeal_height_add_enatTrdeg]

/-! ### Arbitrary primes -/

theorem enatTrdeg_residueField (P : Ideal A) [P.IsPrime] :
    enatTrdeg k P.ResidueField = enatTrdeg k (A ⧸ P) :=
  enatTrdeg_of_isFractionRing ..

theorem enatTrdeg_atPrime [IsDomain A] (P : Ideal A) [P.IsPrime] :
    enatTrdeg k (Localization.AtPrime P) = enatTrdeg k A :=
  enatTrdeg_of_isLocalization k A _ _ P.primeCompl_le_nonZeroDivisors

variable [Algebra.EssFiniteType k A]

theorem height_add_enatTrdeg_eq_atPrime (P : Ideal A) [P.IsPrime] :
    P.height + enatTrdeg k P.ResidueField = enatTrdeg k (Localization.AtPrime P) := by
  rw [← WithBot.coe_inj, WithBot.coe_add,
    ← IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
  exact ringKrullDim_add_enatTrdeg k (Localization.AtPrime P)

/-- In an essentially finite type domain, the height of a prime complements the
transcendence degree of its residue field. -/
theorem height_add_enatTrdeg_residueField [IsDomain A] (P : Ideal A) [P.IsPrime] :
    P.height + enatTrdeg k P.ResidueField = enatTrdeg k A := by
  rw [height_add_enatTrdeg_eq_atPrime, enatTrdeg_atPrime]

theorem height_add_enatTrdeg_quotient [IsDomain A] (P : Ideal A) [P.IsPrime] :
    P.height + enatTrdeg k (A ⧸ P) = enatTrdeg k A := by
  rw [← enatTrdeg_residueField, height_add_enatTrdeg_residueField]

variable (A) in
include k in
theorem finiteRingKrullDim_of_essFiniteType [Nontrivial A] : FiniteRingKrullDim A := by
  rw [finiteRingKrullDim_iff_ne_bot_and_top]
  exact ⟨((WithBot.bot_lt_coe _).trans_le ringKrullDim_nonneg_of_nontrivial).ne',
    ((ringKrullDim_le_enatTrdeg k A).trans_lt (WithBot.coe_lt_coe.mpr (enatTrdeg_lt_top k A))).ne⟩

end OAI.RingTheory.Dimension
end
-- <<< OAI.RingTheory.Dimension.KrullDimension


-- >>> OAI.RingTheory.Frobenius.PBasis
section
/-!
# Absolute p-bases and Cartier coefficients

For a finite family `x` in a commutative ring, `pSum p x` sends a family
of coefficients to the sum of their p-th powers times the corresponding
monomials in `x` with exponents below `p`. Injectivity gives p-independence
and surjectivity gives p-spanning. For a p-basis the inverse map
`IsPBasis.coeff` recovers the Cartier coefficients.

For nonzero exponents with additive power map, the expansion is additive.
This includes iterated Frobenius in prime characteristic.
-/

section

namespace OAI.RingTheory.Frobenius

noncomputable section

variable {p : ℕ} {ι : Type*}

section Monomial

variable {M N : Type*} [CommMonoid M] [CommMonoid N]

/-- A monomial with exponents in `[0,p)`. -/
def pMonomial [Finite ι] (x : ι → M) (e : ι → Fin p) : M :=
  letI := Fintype.ofFinite ι
  ∏ i, x i ^ (e i).val

theorem pMonomial_eq [inst : Fintype ι] (x : ι → M) (e : ι → Fin p) :
    pMonomial x e = ∏ i, x i ^ (e i).val := by
  unfold pMonomial
  rw [Subsingleton.elim (Fintype.ofFinite ι) inst]

variable [Finite ι]

@[simp] theorem pMonomial_zero [NeZero p] (x : ι → M) :
    pMonomial x (0 : ι → Fin p) = 1 := by
  let := Fintype.ofFinite ι
  simp [pMonomial_eq]

theorem pMonomial_single [NeZero p] [DecidableEq ι] (x : ι → M) (i : ι) (a : Fin p) :
    pMonomial x (Pi.single i a) = x i ^ a.val := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Fin.val_zero, pow_zero]
  · simp

@[simp] theorem pMonomial_single_one [Fact (1 < p)] [DecidableEq ι] (x : ι → M) (i : ι) :
    pMonomial x (Pi.single i (1 : Fin p)) = x i := by
  rw [pMonomial_single, Fin.val_one', Nat.mod_eq_of_lt Fact.out, pow_one]

theorem map_pMonomial {F : Type*} [FunLike F M N] [MonoidHomClass F M N]
    (f : F) (x : ι → M) (e : ι → Fin p) :
    f (pMonomial x e) = pMonomial (fun i => f (x i)) e := by
  let := Fintype.ofFinite ι
  simp only [pMonomial_eq, map_prod, map_pow]

@[simp] theorem pMonomial_one (e : ι → Fin p) :
    pMonomial (1 : ι → M) e = 1 := by
  let := Fintype.ofFinite ι
  simp [pMonomial_eq]

theorem pMonomial_mul (x y : ι → M) (e : ι → Fin p) :
    pMonomial (x * y) e = pMonomial x e * pMonomial y e := by
  let := Fintype.ofFinite ι
  simp only [pMonomial_eq, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

theorem pMonomial_pow (x : ι → M) (k : ℕ) (e : ι → Fin p) :
    pMonomial (x ^ k) e = pMonomial x e ^ k :=
  (map_pMonomial (powMonoidHom k) x e).symm

end Monomial

/-! ## Basic definitions -/

variable {R S : Type*} [CommRing R] [CommRing S]
variable [Finite ι]

/-- Sum of p-monomials in `x` with p-th power coefficients. -/
def pSum (p : ℕ) (x : ι → R) (c : (ι → Fin p) → R) : R :=
  letI := Fintype.ofFinite (ι → Fin p)
  ∑ e, c e ^ p * pMonomial x e

theorem pSum_eq (p : ℕ) [inst : Fintype (ι → Fin p)]
    (x : ι → R) (c : (ι → Fin p) → R) :
    pSum p x c = ∑ e, c e ^ p * pMonomial x e := by
  unfold pSum
  rw [Subsingleton.elim (Fintype.ofFinite (ι → Fin p)) inst]

/-- The monomials with exponents less than `p` are independent with respect to `p`-th powers.
We use the strong formulation: injectivity of the map from a free `R`-module to the Frobenius
pushforward. (Thus for `p` the positive characteristic, this implies `R` reduced.) -/
def IsPIndependent (p : ℕ) (x : ι → R) : Prop :=
  Function.Injective (pSum p x)

/-- Every element has a `pSum`-expansion. -/
def IsPSpanning (p : ℕ) (x : ι → R) : Prop :=
  Function.Surjective (pSum p x)

/-- An absolute p-basis. We use the strong formulation: the restriction of scalars of `R`
along Frobenius is free over `R` with basis given by the monomials in `x` with exponents
less than `p`. For a reduced ring of characteristic p this is equivalent to these monomials
giving a basis over the subring of p-th powers.

Although normally used with `p` a prime and the characteristic of the ring, we don't require
this in the definition. In particular we can also use a power of the characteristic. -/
def IsPBasis (p : ℕ) (x : ι → R) : Prop :=
  Function.Bijective (pSum p x)

theorem isPBasis_iff (p : ℕ) (x : ι → R) :
    IsPBasis p x ↔ IsPIndependent p x ∧ IsPSpanning p x :=
  Iff.rfl

variable {x : ι → R}

theorem IsPBasis.independent (h : IsPBasis p x) : IsPIndependent p x :=
  h.1

theorem IsPBasis.spanning (h : IsPBasis p x) : IsPSpanning p x :=
  h.2

theorem IsPBasis.injective_pSum (h : IsPBasis p x) : Function.Injective (pSum p x) :=
  h.1

theorem IsPBasis.surjective_pSum (h : IsPBasis p x) : Function.Surjective (pSum p x) :=
  h.2

theorem IsPIndependent.injective_pSum (h : IsPIndependent p x) :
    Function.Injective (pSum p x) := h

theorem IsPSpanning.surjective_pSum (h : IsPSpanning p x) :
    Function.Surjective (pSum p x) := h

/-- Cartier components with respect to a p-basis. -/
def IsPBasis.coeff (h : IsPBasis p x) (r : R) : (ι → Fin p) → R :=
  (Equiv.ofBijective (pSum p x) h).symm r

@[simp] theorem IsPBasis.coeff_pSum (h : IsPBasis p x) (c : (ι → Fin p) → R) :
    h.coeff (pSum p x c) = c :=
  (Equiv.ofBijective _ h).symm_apply_apply _

@[simp] theorem IsPBasis.pSum_coeff (h : IsPBasis p x) (r : R) :
    pSum p x (h.coeff r) = r :=
  (Equiv.ofBijective _ h).apply_symm_apply _

theorem IsPBasis.coeff_injective (h : IsPBasis p x) :
    Function.Injective h.coeff :=
  (Equiv.ofBijective _ h).symm.injective

theorem IsPBasis.coeff_eq_iff (h : IsPBasis p x) (r : R) (c : (ι → Fin p) → R) :
    h.coeff r = c ↔ r = pSum p x c :=
  (Equiv.ofBijective _ h).symm_apply_eq

theorem map_pSum {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (p : ℕ) (x : ι → R) (c : (ι → Fin p) → R) :
    f (pSum p x c) = pSum p (fun i => f (x i)) (fun e => f (c e)) := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq, map_sum, map_mul, map_pow, map_pMonomial]

theorem IsPBasis.map_coeff {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (h : IsPBasis p x) (f : F) (hx : IsPBasis p (fun i => f (x i)))
    (r : R) (e : ι → Fin p) :
    f (h.coeff r e) = hx.coeff (f r) e := by
  exact congrFun
    ((hx.coeff_eq_iff _ (fun e => f (h.coeff r e))).2
      (by rw [← map_pSum, h.pSum_coeff])).symm _

theorem pSum_smul (p : ℕ) (x : ι → R) (r : R) (c : (ι → Fin p) → R) :
    pSum p x (r • c) = r ^ p * pSum p x c := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq, Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc, Finset.mul_sum]

theorem IsPBasis.coeff_pow_mul (h : IsPBasis p x) (a r : R) :
    h.coeff (a ^ p * r) = a • h.coeff r :=
  (h.coeff_eq_iff _ _).2 (by rw [pSum_smul, h.pSum_coeff])

theorem IsPIndependent.of_map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (h : IsPIndependent p (fun i => f (x i))) (hf : Function.Injective f) :
    IsPIndependent p x := by
  intro a b hab
  have h' := congrArg f hab
  rw [map_pSum, map_pSum] at h'
  exact funext fun e => hf (congrFun (h h') e)

theorem IsPSpanning.map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (h : IsPSpanning p x) (hf : Function.Surjective f) :
    IsPSpanning p (fun i => f (x i)) := by
  intro s
  obtain ⟨r, rfl⟩ := hf s
  obtain ⟨c, rfl⟩ := h r
  exact ⟨_, (map_pSum f _ x c).symm⟩

theorem IsPIndependent.map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (h : IsPIndependent p x) (hf : Function.Bijective f) :
    IsPIndependent p (fun i => f (x i)) := by
  intro a b hab
  choose a' ha using fun e => hf.2 (a e)
  choose b' hb using fun e => hf.2 (b e)
  rw [← funext ha, ← funext hb] at hab ⊢
  rw [← map_pSum, ← map_pSum] at hab
  rw [h (hf.1 hab)]

theorem IsPBasis.map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (h : IsPBasis p x) (hf : Function.Bijective f) :
    IsPBasis p (fun i => f (x i)) :=
  ⟨h.independent.map f hf, h.spanning.map f hf.2⟩

section Single

@[simp] theorem pSum_zero (p : ℕ) [NeZero p] (x : ι → R) :
    pSum p x 0 = 0 := by
  let := Fintype.ofFinite (ι → Fin p)
  simp [pSum_eq, NeZero.ne]

theorem pSum_single (p : ℕ) [NeZero p] [DecidableEq (ι → Fin p)] (x : ι → R)
    (e : ι → Fin p) (r : R) :
    pSum p x (Pi.single e r) = r ^ p * pMonomial x e := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [pSum_eq, Finset.sum_eq_single e, Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, zero_pow (NeZero.ne p), zero_mul]
  · simp

@[simp] theorem IsPBasis.coeff_zero [NeZero p] (h : IsPBasis p x) :
    h.coeff 0 = 0 :=
  (h.coeff_eq_iff _ _).2 (pSum_zero p x).symm

section
variable [NeZero p] [DecidableEq (ι → Fin p)]

theorem IsPBasis.coeff_pMonomial (h : IsPBasis p x) (e : ι → Fin p) :
    h.coeff (pMonomial x e) = Pi.single e 1 :=
  (h.coeff_eq_iff _ _).2 (by rw [pSum_single, one_pow, one_mul])

theorem IsPBasis.coeff_one (h : IsPBasis p x) :
    h.coeff 1 = Pi.single 0 1 := by
  simpa only [pMonomial_zero] using h.coeff_pMonomial 0

theorem IsPBasis.coeff_pow (h : IsPBasis p x) (r : R) :
    h.coeff (r ^ p) = Pi.single 0 r :=
  (h.coeff_eq_iff _ _).2 (by rw [pSum_single, pMonomial_zero, mul_one])

end

theorem IsPBasis.coeff_self [Fact (1 < p)] [DecidableEq ι] [DecidableEq (ι → Fin p)]
    (h : IsPBasis p x) (i : ι) :
    h.coeff (x i) = Pi.single (Pi.single i 1) 1 := by
  rw [← h.coeff_pMonomial, pMonomial_single_one]

theorem IsPIndependent.pow_injective [NeZero p] (h : IsPIndependent p x) :
    Function.Injective (fun r : R => r ^ p) := by
  classical
  intro a b hab
  change a ^ p = b ^ p at hab
  have : (Pi.single 0 a : (ι → Fin p) → R) = Pi.single 0 b :=
    h (by rw [pSum_single, pSum_single, hab])
  simpa only [Pi.single_eq_same] using congrFun this 0

end Single

theorem IsPIndependent.isReduced [Fact (1 < p)] (h : IsPIndependent p x) :
    IsReduced R := by
  have hp : 2 ≤ p := (Fact.out : 1 < p)
  refine ⟨?_⟩
  rintro r ⟨n, hn⟩
  induction n with
  | zero =>
    have : r ^ 1 = 0 := pow_eq_zero_of_le (by decide : 0 ≤ 1) hn
    rwa [pow_one] at this
  | succ n ih =>
    cases n with
    | zero => rwa [pow_one] at hn
    | succ n =>
      apply ih
      apply h.pow_injective
      change (r ^ (n + 1)) ^ p = 0 ^ p
      rw [zero_pow (NeZero.ne _), ← pow_mul]
      exact pow_eq_zero_of_le
        (le_trans (by omega) (Nat.mul_le_mul_left (n + 1) hp)) hn

theorem IsPBasis.isReduced [Fact (1 < p)] (h : IsPBasis p x) :
    IsReduced R :=
  h.independent.isReduced

/-! ## Additivity for Frobenius powers -/

/-- Raising to this exponent preserves addition. In prime characteristic this
includes every power of the characteristic. -/
class IsFrobeniusExponent (R : Type*) [CommRing R] (p : ℕ) : Prop where add_pow : ∀ a b : R, (a + b) ^ p = a ^ p + b ^ p

instance (priority := 100) [ExpChar R p] : IsFrobeniusExponent R p :=
  ⟨fun a b => add_pow_expChar a b p⟩

instance [ExpChar R p] (n : ℕ) : IsFrobeniusExponent R (p ^ n) :=
  ⟨fun a b => add_pow_expChar_pow a b p n⟩

instance : IsFrobeniusExponent R 1 :=
  ⟨fun a b => by simp⟩

/-- Ring endomorphism for an `IsFrobeniusExponent` exponent. -/
def frobeniusPower (R : Type*) [CommRing R] (p : ℕ) [IsFrobeniusExponent R p] [NeZero p] :
    R →+* R where
  toFun a := a ^ p
  map_one' := one_pow _
  map_mul' _ _ := mul_pow ..
  map_zero' := zero_pow (NeZero.ne _)
  map_add' := IsFrobeniusExponent.add_pow

theorem frobeniusPower_apply (p : ℕ) [IsFrobeniusExponent R p] [NeZero p] (a : R) :
    frobeniusPower R p a = a ^ p := rfl

theorem pSum_add (p : ℕ) [IsFrobeniusExponent R p] (x : ι → R) (a b : (ι → Fin p) → R) :
    pSum p x (a + b) = pSum p x a + pSum p x b := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq, Pi.add_apply, IsFrobeniusExponent.add_pow, add_mul, Finset.sum_add_distrib]

/-- Additive form of `pSum`. -/
def pSumHom (p : ℕ) [IsFrobeniusExponent R p] [NeZero p] (x : ι → R) :
    ((ι → Fin p) → R) →+ R where
  toFun := pSum p x
  map_zero' := pSum_zero _ _
  map_add' := pSum_add _ _

section
variable (p : ℕ) [IsFrobeniusExponent R p] [NeZero p] (x : ι → R)

theorem pSumHom_apply (a : (ι → Fin p) → R) : pSumHom p x a = pSum p x a := rfl

theorem pSum_neg (a : (ι → Fin p) → R) : pSum p x (-a) = -pSum p x a :=
  map_neg (pSumHom p x) _

theorem pSum_sub (a b : (ι → Fin p) → R) :
    pSum p x (a - b) = pSum p x a - pSum p x b :=
  map_sub (pSumHom p x) _ _

theorem pSum_sum {J : Type*} (s : Finset J) (a : J → (ι → Fin p) → R) :
    pSum p x (∑ j ∈ s, a j) = ∑ j ∈ s, pSum p x (a j) :=
  map_sum (pSumHom p x) _ _

theorem isPIndependent_iff :
    IsPIndependent p x ↔ ∀ c, pSum p x c = 0 → c = 0 := by
  constructor
  · intro h c hc
    exact h (hc.trans (pSum_zero _ _).symm)
  · intro h a b hab
    exact sub_eq_zero.mp (h (a - b) (by rw [pSum_sub, hab, sub_self]))

end

variable [IsFrobeniusExponent R p]

theorem IsPBasis.coeff_add (h : IsPBasis p x) (a b : R) :
    h.coeff (a + b) = h.coeff a + h.coeff b :=
  (h.coeff_eq_iff _ _).2 (by rw [pSum_add, h.pSum_coeff, h.pSum_coeff])

/-- Cartier decomposition as an additive isomorphism. -/
def IsPBasis.coeffEquiv (h : IsPBasis p x) : R ≃+ ((ι → Fin p) → R) where
  toFun := h.coeff
  invFun := pSum p x
  left_inv := h.pSum_coeff
  right_inv := h.coeff_pSum
  map_add' := h.coeff_add

theorem IsPBasis.coeff_neg (h : IsPBasis p x) (a : R) :
    h.coeff (-a) = -h.coeff a :=
  map_neg h.coeffEquiv _

theorem IsPBasis.coeff_sub (h : IsPBasis p x) (a b : R) :
    h.coeff (a - b) = h.coeff a - h.coeff b :=
  map_sub h.coeffEquiv _ _

theorem IsPBasis.coeff_sum (h : IsPBasis p x) {J : Type*} (s : Finset J) (a : J → R) :
    h.coeff (∑ j ∈ s, a j) = ∑ j ∈ s, h.coeff (a j) :=
  map_sum h.coeffEquiv _ _

end

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.PBasis


-- >>> OAI.RingTheory.Frobenius.Expansion
section
/-!
# Absolute p-bases of arbitrary cardinality

Both the monomials in a p-expansion and their coefficients have finite support.
The exponents are strictly less than `p`. Injectivity of `PBasis.pExpansion` gives
`PIndependent`, surjectivity gives `PSpans`, and bijectivity gives `PBasis`.
Its inverse `PBasis.coeff` extracts Cartier coefficients.

The index type can be infinite. The equivalence with the finite definitions
`IsPIndependent`, `IsPSpanning` and `IsPBasis` is in `Frobenius.ExpansionSpan`.
-/

section

noncomputable section

namespace OAI.RingTheory.Frobenius

section

open Function

variable {ι R : Type*}

/-- Index of a p-monomial. -/

structure PIndex (p : ℕ) (ι : Type*) where
  val : ι →₀ ℕ
  isLt : ∀ i, val i < p

namespace PIndex

variable {p : ℕ}

lemma val_injective : Injective (val : PIndex p ι → _) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

theorem ext {a b : PIndex p ι} (h : a.val = b.val) : a = b := val_injective h

instance : CoeOut (PIndex p ι) (ι →₀ ℕ) := ⟨val⟩

instance : CoeFun (PIndex p ι) (fun _ => ι → ℕ) := ⟨fun e => e.val⟩

variable [NeZero p]

instance : Zero (PIndex p ι) := ⟨⟨0, fun _ => NeZero.pos p⟩⟩

@[simp] lemma val_zero : (0 : PIndex p ι).val = 0 := rfl

end PIndex

/-- Monomial in `x`, with exponents `e`. -/
def PBasis.powMonomial [CommMonoid R] (x : ι → R) (e : ι →₀ ℕ) : R :=
  e.prod fun i n => x i ^ n

variable [CommRing R]

open PBasis

/-- Sum of p-monomials in `x` with p-th power coefficients. -/
def PBasis.pExpansion (p : ℕ) (x : ι → R) (c : PIndex p ι →₀ R) : R :=
  c.sum fun e a => a ^ p * PBasis.powMonomial x e

/-- Injectivity of p-expansion in `x`: in characteristic p, linear independence
of the p-monomials as elements of the Frobenius pushforward. -/
def PIndependent (p : ℕ) (x : ι → R) : Prop :=
  Injective (PBasis.pExpansion p x)

/-- Every element has a p-expansion in `x`. -/
def PSpans (p : ℕ) (x : ι → R) : Prop :=
  Surjective (PBasis.pExpansion p x)

/-- An absolute p-basis: bijectivity of p-expansion. -/
def PBasis (p : ℕ) (x : ι → R) : Prop :=
  Bijective (PBasis.pExpansion p x)

variable {p : ℕ} {x : ι → R}

lemma pBasis_iff : PBasis p x ↔ PIndependent p x ∧ PSpans p x :=
  Iff.rfl

lemma PBasis.independent (h : PBasis p x) : PIndependent p x := h.1

lemma PBasis.spans (h : PBasis p x) : PSpans p x := h.2

lemma PIndependent.injective_pExpansion (h : PIndependent p x) :
    Injective (PBasis.pExpansion p x) := h

lemma PSpans.surjective_pExpansion (h : PSpans p x) :
    Surjective (PBasis.pExpansion p x) := h

namespace PBasis

variable (h : PBasis p x)

lemma injective_pExpansion (h : PBasis p x) : Injective (pExpansion p x) := h.1

lemma surjective_pExpansion (h : PBasis p x) : Surjective (pExpansion p x) := h.2

/-- Cartier coefficients (inverse to `pExpansion`). -/
def coeff (h : PBasis p x) (r : R) : PIndex p ι →₀ R :=
  (Equiv.ofBijective _ h).symm r

@[simp] lemma coeff_pExpansion (c : PIndex p ι →₀ R) :
    h.coeff (pExpansion p x c) = c :=
  (Equiv.ofBijective _ h).symm_apply_apply _

@[simp] lemma pExpansion_coeff (r : R) :
    pExpansion p x (h.coeff r) = r :=
  (Equiv.ofBijective _ h).apply_symm_apply _

lemma coeff_injective : Injective h.coeff :=
  (Equiv.ofBijective _ h).symm.injective

lemma coeff_eq_iff (r : R) (c : PIndex p ι →₀ R) :
    h.coeff r = c ↔ r = pExpansion p x c :=
  (Equiv.ofBijective _ h).symm_apply_eq

end PBasis

end

/-! ## Basic p-expansion identities -/

section

open Function
open PBasis

variable {p : ℕ} {ι κ : Type*}

namespace PIndex

/-- Index of a single power. -/
def single (i : ι) (n : ℕ) (hn : n < p) : PIndex p ι where
  val := Finsupp.single i n
  isLt := by
    classical
    intro j
    rw [Finsupp.single_apply]
    split
    · exact hn
    · exact Nat.zero_lt_of_lt hn

@[simp] lemma val_single (i : ι) (n : ℕ) (hn : n < p) :
    (single i n hn).val = Finsupp.single i n := rfl

/-- Index of a variable. -/
def unit (p : ℕ) [Fact (1 < p)] (i : ι) : PIndex p ι :=
  single i 1 Fact.out

@[simp] lemma val_unit (p : ℕ) [Fact (1 < p)] (i : ι) :
    (unit p i).val = Finsupp.single i 1 := rfl

lemma unit_injective (p : ℕ) [Fact (1 < p)] :
    Injective (unit p : ι → _) := by
  classical
  intro i j h
  by_contra hn
  have := congrArg (fun e : PIndex p ι => e j) h
  simp only [val_unit, Finsupp.single_apply, ite_eq_right hn, ite_true, Nat.zero_ne_one] at this

end PIndex

namespace PBasis

section Monomial

variable {M N : Type*} [CommMonoid M] [CommMonoid N]

@[simp] lemma powMonomial_zero (x : ι → M) : powMonomial x 0 = 1 :=
  Finsupp.prod_zero_index

@[simp] lemma powMonomial_single (x : ι → M) (i : ι) (n : ℕ) :
    powMonomial x (Finsupp.single i n) = x i ^ n :=
  Finsupp.prod_single_index (pow_zero _)

lemma powMonomial_add (x : ι → M) (e f : ι →₀ ℕ) :
    powMonomial x (e + f) = powMonomial x e * powMonomial x f :=
  Finsupp.prod_add_index' (fun i => pow_zero (x i)) (fun i => pow_add (x i))

lemma powMonomial_nsmul (x : ι → M) (n : ℕ) (e : ι →₀ ℕ) :
    powMonomial x (n • e) = powMonomial x e ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, powMonomial_add, ih, pow_succ]

lemma map_powMonomial {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (f : F)
    (x : ι → M) (e : ι →₀ ℕ) :
    f (powMonomial x e) = powMonomial (fun i => f (x i)) e := by
  simp only [powMonomial, map_finsuppProd, map_pow]

@[simp] lemma one_powMonomial (e : ι →₀ ℕ) : powMonomial (1 : ι → M) e = 1 := by
  simp [powMonomial]

lemma mul_powMonomial (x y : ι → M) (e : ι →₀ ℕ) :
    powMonomial (x * y) e = powMonomial x e * powMonomial y e := by
  simp only [powMonomial, Pi.mul_apply, mul_pow, Finsupp.prod_mul]

lemma pow_powMonomial (x : ι → M) (n : ℕ) (e : ι →₀ ℕ) :
    powMonomial (x ^ n) e = powMonomial x e ^ n :=
  (map_powMonomial (powMonoidHom n) x e).symm

lemma powMonomial_embDomain (x : ι → M) (j : κ ↪ ι) (e : κ →₀ ℕ) :
    powMonomial x (e.embDomain j) = powMonomial (x ∘ j) e :=
  Finsupp.prod_embDomain

lemma powMonomial_congr {x y : ι → M} {e : ι →₀ ℕ}
    (h : ∀ i ∈ e.support, x i = y i) : powMonomial x e = powMonomial y e :=
  Finsupp.prod_congr fun i hi => congrArg (· ^ e i) (h i hi)

lemma powMonomial_fintype [Fintype ι] (x : ι → M) (e : ι →₀ ℕ) :
    powMonomial x e = ∏ i, x i ^ e i :=
  Finsupp.prod_fintype _ _ (fun i => pow_zero (x i))

end Monomial

lemma powMonomial_ne_zero {R : Type*} [CommRing R] [IsDomain R] {x : ι → R}
    (hx : ∀ i, x i ≠ 0) (e : ι →₀ ℕ) : powMonomial x e ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)

end PBasis

variable {R S : Type*} [CommRing R] [CommRing S]

namespace PBasis

@[simp] lemma pExpansion_zero (p : ℕ) (x : ι → R) : pExpansion p x 0 = 0 :=
  Finsupp.sum_zero_index

@[simp] lemma coeff_zero {x : ι → R} (h : PBasis p x) : h.coeff 0 = 0 :=
  (h.coeff_eq_iff _ _).mpr (pExpansion_zero _ _).symm

section
variable (p : ℕ) [NeZero p] (x : ι → R)

@[simp] lemma pExpansion_single (e : PIndex p ι) (r : R) :
    pExpansion p x (Finsupp.single e r) = r ^ p * powMonomial x e :=
  Finsupp.sum_single_index (by simp only [zero_pow (NeZero.ne p), zero_mul])

lemma pExpansion_smul (r : R) (c : PIndex p ι →₀ R) :
    pExpansion p x (r • c) = r ^ p * pExpansion p x c := by
  have : r • c = c.mapRange (r * ·) (mul_zero r) := by ext; rfl
  rw [this, pExpansion, Finsupp.sum_mapRange_index]
  · simp only [mul_pow, mul_assoc, pExpansion, Finsupp.sum, Finset.mul_sum]
  · intro
    rw [zero_pow (NeZero.ne p), zero_mul]

lemma pExpansion_fintype [Fintype (PIndex p ι)] (c : PIndex p ι →₀ R) :
    pExpansion p x c = ∑ e, c e ^ p * powMonomial x e :=
  Finsupp.sum_fintype _ _ (fun _ => by rw [zero_pow (NeZero.ne p), zero_mul])

variable [IsFrobeniusExponent R p]

lemma pExpansion_add (a b : PIndex p ι →₀ R) :
    pExpansion p x (a + b) = pExpansion p x a + pExpansion p x b :=
  Finsupp.sum_add_index'
    (fun _ => by rw [zero_pow (NeZero.ne p), zero_mul])
    (fun _ _ _ => by rw [IsFrobeniusExponent.add_pow, add_mul])

/-- Additive form of `pExpansion`. -/
def pExpansionHom : (PIndex p ι →₀ R) →+ R where
  toFun := pExpansion p x
  map_zero' := pExpansion_zero _ _
  map_add' := pExpansion_add _ _

lemma pExpansionHom_apply (c : PIndex p ι →₀ R) : pExpansionHom p x c = pExpansion p x c := rfl

lemma pExpansion_neg (c : PIndex p ι →₀ R) :
    pExpansion p x (-c) = -pExpansion p x c :=
  map_neg (pExpansionHom p x) _

lemma pExpansion_sub (a b : PIndex p ι →₀ R) :
    pExpansion p x (a - b) = pExpansion p x a - pExpansion p x b :=
  map_sub (pExpansionHom p x) _ _

lemma pExpansion_sum (s : Finset κ) (c : κ → PIndex p ι →₀ R) :
    pExpansion p x (∑ i ∈ s, c i) = ∑ i ∈ s, pExpansion p x (c i) :=
  map_sum (pExpansionHom p x) _ _

lemma pExpansion_finsuppSum {A : Type*} [Zero A] (s : κ →₀ A) (c : κ → A → PIndex p ι →₀ R) :
    pExpansion p x (s.sum c) = s.sum (fun i a => pExpansion p x (c i a)) :=
  map_finsuppSum (pExpansionHom p x) _ _

end

end PBasis

variable {x : ι → R}

lemma PIndependent.pExpansion_eq_zero (h : PIndependent p x) (c : PIndex p ι →₀ R) :
    PBasis.pExpansion p x c = 0 ↔ c = 0 := by
  rw [← PBasis.pExpansion_zero p x, h.injective_pExpansion.eq_iff]

lemma pIndependent_iff (p : ℕ) [NeZero p] [IsFrobeniusExponent R p] (x : ι → R) :
    PIndependent p x ↔ ∀ c, PBasis.pExpansion p x c = 0 → c = 0 := by
  constructor
  · exact fun h c => (h.pExpansion_eq_zero c).mp
  · intro h a b hab
    exact sub_eq_zero.mp (h (a - b) (by rw [PBasis.pExpansion_sub, hab, sub_self]))

namespace PBasis

section
variable [NeZero p]

lemma coeff_pow_mul (h : PBasis p x) (a r : R) :
    h.coeff (a ^ p * r) = a • h.coeff r :=
  (h.coeff_eq_iff _ _).mpr (by rw [pExpansion_smul, pExpansion_coeff])

lemma coeff_pow_mul_powMonomial (h : PBasis p x) (a : R) (e : PIndex p ι) :
    h.coeff (a ^ p * powMonomial x e) = Finsupp.single e a :=
  (h.coeff_eq_iff _ _).mpr (pExpansion_single ..).symm

lemma coeff_powMonomial (h : PBasis p x) (e : PIndex p ι) :
    h.coeff (powMonomial x e) = Finsupp.single e 1 := by
  simpa only [one_pow, one_mul] using h.coeff_pow_mul_powMonomial 1 e

lemma coeff_one (h : PBasis p x) : h.coeff 1 = Finsupp.single 0 1 := by
  simpa only [PIndex.val_zero, powMonomial_zero] using h.coeff_powMonomial 0

lemma coeff_pow (h : PBasis p x) (r : R) : h.coeff (r ^ p) = Finsupp.single 0 r := by
  simpa only [PIndex.val_zero, powMonomial_zero, mul_one] using h.coeff_pow_mul_powMonomial r 0

variable [IsFrobeniusExponent R p]

lemma coeff_add (h : PBasis p x) (a b : R) :
    h.coeff (a + b) = h.coeff a + h.coeff b :=
  (h.coeff_eq_iff _ _).mpr (by rw [pExpansion_add, pExpansion_coeff, pExpansion_coeff])

/-- Cartier decomposition as an additive isomorphism. -/
def coeffEquiv (h : PBasis p x) : R ≃+ (PIndex p ι →₀ R) where
  toFun := h.coeff
  invFun := pExpansion p x
  left_inv := h.pExpansion_coeff
  right_inv := h.coeff_pExpansion
  map_add' := h.coeff_add

lemma coeff_neg (h : PBasis p x) (a : R) :
    h.coeff (-a) = -h.coeff a :=
  map_neg h.coeffEquiv _

lemma coeff_sub (h : PBasis p x) (a b : R) :
    h.coeff (a - b) = h.coeff a - h.coeff b :=
  map_sub h.coeffEquiv _ _

lemma coeff_sum (h : PBasis p x) (s : Finset κ) (a : κ → R) :
    h.coeff (∑ j ∈ s, a j) = ∑ j ∈ s, h.coeff (a j) :=
  map_sum h.coeffEquiv _ _

lemma coeff_finsuppSum (h : PBasis p x) {A : Type*} [Zero A] (s : κ →₀ A) (b : κ → A → R) :
    h.coeff (s.sum b) = s.sum (fun i a => h.coeff (b i a)) :=
  map_finsuppSum h.coeffEquiv _ _

end

lemma coeff_self [Fact (1 < p)] (h : PBasis p x) (i : ι) :
    h.coeff (x i) = Finsupp.single (PIndex.unit p i) 1 := by
  simpa only [PIndex.val_unit, powMonomial_single, pow_one] using h.coeff_powMonomial (PIndex.unit p i)

end PBasis

namespace PIndependent

lemma pow_injective [NeZero p] (h : PIndependent p x) :
    Injective (fun a : R => a ^ p) := by
  intro a b hab
  change a ^ p = b ^ p at hab
  have hs : (Finsupp.single 0 a : PIndex p ι →₀ R) = Finsupp.single 0 b :=
    h (by rw [PBasis.pExpansion_single, PBasis.pExpansion_single, hab])
  simpa only [Finsupp.single_eq_same] using DFunLike.congr_fun hs 0

lemma isReduced [Fact (1 < p)] (h : PIndependent p x) :
    IsReduced R := by
  have hp : 2 ≤ p := (Fact.out : 1 < p)
  refine ⟨?_⟩
  rintro r ⟨n, hn⟩
  induction n with
  | zero =>
    have : r ^ 1 = 0 := pow_eq_zero_of_le (by decide : 0 ≤ 1) hn
    rwa [pow_one] at this
  | succ n ih =>
    cases n with
    | zero => rwa [pow_one] at hn
    | succ n =>
      apply ih
      apply h.pow_injective
      change (r ^ (n + 1)) ^ p = 0 ^ p
      rw [zero_pow (NeZero.ne _), ← pow_mul]
      exact pow_eq_zero_of_le
        (le_trans (by omega) (Nat.mul_le_mul_left (n + 1) hp)) hn

variable [Nontrivial R]

lemma powMonomial_injective [NeZero p] (h : PIndependent p x) :
    Injective (fun e : PIndex p ι => PBasis.powMonomial x e) := by
  classical
  intro i j hij
  change PBasis.powMonomial x i = PBasis.powMonomial x j at hij
  have hs : Finsupp.single i (1 : R) = Finsupp.single j 1 :=
    h (by rw [PBasis.pExpansion_single, PBasis.pExpansion_single, hij])
  by_contra ne
  have := DFunLike.congr_fun hs j
  simp only [Finsupp.single_apply, ite_eq_right ne, ite_true, zero_ne_one] at this

lemma powMonomial_ne_zero [NeZero p] (h : PIndependent p x) (e : PIndex p ι) :
    PBasis.powMonomial x e ≠ 0 := by
  intro he
  have hs : Finsupp.single e (1 : R) = 0 :=
    h (by rw [PBasis.pExpansion_single, he, mul_zero, PBasis.pExpansion_zero])
  have := DFunLike.congr_fun hs e
  simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply, one_ne_zero] at this

variable [Fact (1 < p)]

lemma injective (h : PIndependent p x) : Injective x :=
  fun _ _ he => PIndex.unit_injective p (h.powMonomial_injective (by simpa using he))

lemma ne_zero (h : PIndependent p x) (i : ι) : x i ≠ 0 := by
  simpa using h.powMonomial_ne_zero (PIndex.unit p i)

end PIndependent

lemma PBasis.isReduced [Fact (1 < p)] (h : PBasis p x) : IsReduced R :=
  h.independent.isReduced

section map

variable {F : Type*} [FunLike F R S] [RingHomClass F R S]

lemma PBasis.map_pExpansion (f : F) (p : ℕ) [NeZero p] (x : ι → R) (c : PIndex p ι →₀ R) :
    f (PBasis.pExpansion p x c) =
      PBasis.pExpansion p (fun i => f (x i)) (c.mapRange f (map_zero f)) := by
  rw [PBasis.pExpansion, PBasis.pExpansion, map_finsuppSum, Finsupp.sum_mapRange_index]
  · simp only [map_mul, map_pow, PBasis.map_powMonomial]
  · intro
    rw [zero_pow (NeZero.ne p), zero_mul]

variable [NeZero p]

lemma PBasis.coeff_map (hx : PBasis p x) (f : F) (hy : PBasis p (fun i => f (x i))) (a : R) :
    hy.coeff (f a) = (hx.coeff a).mapRange f (map_zero f) :=
  (hy.coeff_eq_iff _ _).mpr (by rw [← PBasis.map_pExpansion, hx.pExpansion_coeff])

lemma PBasis.map_coeff (hx : PBasis p x) (f : F) (hy : PBasis p (fun i => f (x i))) (a : R)
    (e : PIndex p ι) : f (hx.coeff a e) = hy.coeff (f a) e := by
  exact DFunLike.congr_fun (hx.coeff_map f hy a).symm e

lemma PIndependent.of_map (f : F) (hy : PIndependent p (fun i => f (x i))) (hf : Injective f) :
    PIndependent p x := by
  intro a b hab
  have h := congrArg f hab
  rw [PBasis.map_pExpansion, PBasis.map_pExpansion] at h
  exact Finsupp.ext fun i => hf (DFunLike.congr_fun (hy h) i)

lemma PSpans.map (hx : PSpans p x) (f : F) (hf : Surjective f) :
    PSpans p (fun i => f (x i)) := by
  intro s
  obtain ⟨r, rfl⟩ := hf s
  obtain ⟨c, rfl⟩ := hx r
  exact ⟨_, (PBasis.map_pExpansion f p x c).symm⟩

lemma PIndependent.map (hx : PIndependent p x) (f : F) (hf : Bijective f) :
    PIndependent p (fun i => f (x i)) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Finsupp.mapRange_surjective f (map_zero f) hf.2 a
  obtain ⟨b, rfl⟩ := Finsupp.mapRange_surjective f (map_zero f) hf.2 b
  rw [← PBasis.map_pExpansion, ← PBasis.map_pExpansion] at hab
  rw [hx (hf.1 hab)]

lemma PSpans.of_map (f : F) (hy : PSpans p (fun i => f (x i))) (hf : Bijective f) :
    PSpans p x := by
  intro a
  obtain ⟨c, hc⟩ := hy (f a)
  obtain ⟨c, rfl⟩ := Finsupp.mapRange_surjective f (map_zero f) hf.2 c
  exact ⟨c, hf.1 (by rw [PBasis.map_pExpansion, hc])⟩

lemma PBasis.map (hx : PBasis p x) (f : F) (hf : Bijective f) :
    PBasis p (fun i => f (x i)) :=
  ⟨hx.independent.map f hf, hx.spans.map f hf.2⟩

lemma PBasis.of_map (f : F) (hy : PBasis p (fun i => f (x i))) (hf : Bijective f) :
    PBasis p x :=
  ⟨hy.independent.of_map f hf.1, hy.spans.of_map f hf⟩

end map

/-- To check a property of ring elements when a p-spanning family is given. -/

lemma PSpans.induction {C : R → Prop} (h : PSpans p x) (a : R)
    (zero : C 0)
    (add : ∀ a b, C a → C b → C (a + b))
    (monomial : ∀ (e : PIndex p ι) a, C (a ^ p * PBasis.powMonomial x e)) : C a := by
  obtain ⟨c, rfl⟩ := h a
  exact Finset.sum_induction _ C (fun a b => add a b) zero (fun _ _ => monomial _ _)

end

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.Expansion

