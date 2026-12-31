import Conjectures.Liuxiv.UnitriangularAdeleQuotient
import Conjectures.Liuxiv.UnitriangularAdelicCoordinates
import Conjectures.Liuxiv.FunctionFieldAdeleDuality

/-!
# The period of the restricted product of upper unitriangular groups

Liu, 2612.0205v1, pp. 62–63. The quotient by global points carries a
unique invariant regular probability with full support. The actual
Whittaker integral agrees with the successive column averages, using
one global principal character throughout.
-/

noncomputable section
namespace Liuxiv.FunctionFieldUnipotentPeriod

open Matrix MeasureTheory Topology
open UnitriangularWhittakerCharacter UnitriangularColumnExtension
open UnitriangularAdeleQuotient UnitriangularAdelicCoordinates
open UnipotentPeriodAverage UnipotentGroupExtension PrincipalAdeleDiscreteness
open AdelicWhittakerDatum FunctionFieldAdeleDuality SpecialLinearWhittakerDescent

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (n : ℕ)

abbrev Fields (k F : Type*) [Field k] [Field F] [Algebra k F] :=
  fun v : GlobalFunctionFieldPlace k F => v.localField

omit [Algebra (RatFunc k) F] in
instance localFieldFamily (v : GlobalFunctionFieldPlace k F) : Field (Fields k F v) :=
  inferInstanceAs (Field v.localField)

abbrev Orders {ι : Type*} (K : ι → Type*) [∀ i, Field (K i)] := ∀ i, Subring (K i)

abbrev O (k F : Type*) [Field k] [Field F] [Algebra k F] : Orders (Fields k F) :=
  fun v => v.localIntegers

abbrev N (k F : Type*) [Field k] [Field F] [Algebra k F] (n : ℕ) := Unipotent (O k F) n

def rational (h : IsGlobalFunctionField k F) (n : ℕ) : Subgroup (N k F n) := points n (O k F) (diagonalEmbedding h).range

omit [Algebra (RatFunc k) F] in
instance upper_open :
    Fact (∀ v, IsOpen (integralUpper (O k F) n v : Set (upper n (Fields k F v)))) :=
  ⟨local_open n (O k F) (fun v => v.localIntegers_open)⟩

omit [Algebra (RatFunc k) F] in
theorem coordinate (x : N k F n) (i j : Fin n) (v : GlobalFunctionFieldPlace k F) :
    entry n (O k F) x i j v = (x v).val.val i j := rfl

theorem principal_iff (x : N k F n) :
    x ∈ rational h n ↔ ∃ a : upper n F, ∀ i j v,
      algebraMap F (Fields k F v) (a.val.val i j) = (x v).val.val i j := by
  rw [rational,← assemble_mem]
  change assemble n (O k F) x ∈ rationalPoints n h ↔ _
  rw [rational_iff]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,fun i j v => congrArg (fun y : FunctionFieldAdeleRing k F => y v) (ha i j)⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,fun i j => RestrictedProduct.ext _ _ (ha i j)⟩

theorem discrete : DiscreteTopology (rational h n) := by
  have : DiscreteTopology (diagonalEmbedding h).range := principalAdeles_discrete h
  exact points_discrete _ _ _

theorem compact : CompactSpace (N k F n ⧸ rational h n) := by
  have : CompactSpace (upper n (AdditiveRing (O k F)) ⧸ lattice (diagonalEmbedding h).range n) :=
    rational_compact n h
  exact coset_compact n (O k F) _

theorem separated : T2Space (N k F n ⧸ rational h n) := by
  have : T2Space (upper n (AdditiveRing (O k F)) ⧸ lattice (diagonalEmbedding h).range n) :=
    rational_separated n h
  exact coset_separated n (O k F) _

include h in
theorem compact_exhaustion : UnipotentPeriodAverage.CompactExhaustion (N k F n) :=
  UnitaryWeightQuotient.Pattern.pullback_exhaustion (equiv n (O k F)).symm.toMonoidHom
    (topEquiv n (O k F)).symm.toHomeomorph.isClosedEmbedding (adelic_exhaustion n h)

theorem closed : IsClosed (rational h n : Set (N k F n)) := by
  have := discrete h n
  exact Subgroup.isClosed_of_discreteTopology

variable (χ : AddChar (FunctionFieldAdeleRing k F) ℂ)

def unitsChar : Multiplicative (FunctionFieldAdeleRing k F) →* ℂˣ :=
  χ.toMonoidHom.toHomUnits

omit [Algebra (RatFunc k) F] in
theorem unitsChar_val (x : Multiplicative (FunctionFieldAdeleRing k F)) :
    (unitsChar χ x).val = χ x.toAdd := rfl

omit [Algebra (RatFunc k) F] in
theorem unitsChar_lc (hc : IsLocallyConstant χ) : IsLocallyConstant (unitsChar χ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(hc.comp_continuous continuous_toAdd).eventually_eq x] with y hy
  exact Units.ext hy

def principalChar : N k F n →* ℂ := character (O k F) n (unitsChar χ)

omit [Algebra (RatFunc k) F] in
theorem principalChar_apply (x : N k F n) :
    principalChar n χ x = χ (coords (O k F) n x).toAdd := rfl

theorem trivial (hp : principalTrivial h χ) (x : N k F n) (hx : x ∈ rational h n) :
    principalChar n χ x = 1 := by
  apply trivial_on_points n (O k F) (diagonalEmbedding h).range _ _ x hx
  rintro a ⟨y,hy⟩
  exact Units.ext (show χ a.toAdd = 1 by rw [← hy]; exact hp y)

omit [Algebra (RatFunc k) F] in
theorem principalChar_lc (hc : IsLocallyConstant χ) : IsLocallyConstant (principalChar n χ) :=
  character_locally _ _ _ (unitsChar_lc χ hc)

omit [Algebra (RatFunc k) F] in
theorem principal_separate (x : upper n (FunctionFieldAdeleRing k F)) :
    principalChar n χ (separate n (O k F) x) = χ (simple x) := by
  rw [principalChar_apply,coords_separate]
  rfl

theorem trivial_iff (hn : 2 ≤ n) :
    (∀ x ∈ rational h n, principalChar n χ x = 1) ↔ principalTrivial h χ := by
  refine ⟨fun hx a => ?_,trivial h n χ⟩
  obtain ⟨g,hg⟩ := simple_surjective (R := F) hn a
  let x := changeRing n (diagonalEmbedding h) g
  have hr : x ∈ rationalPoints n h := (rational_iff n h x).mpr ⟨g,fun _ _ => rfl⟩
  have he := hx _ ((separate_mem n (O k F) (diagonalEmbedding h).range x).mpr hr)
  rw [principal_separate] at he
  unfold x at he
  rw [simple_changeRing,hg] at he
  exact he

variable (J : ∀ r : ℕ, ((Fin r → AdeleAdd k F) → ℂ) → ℂ)
    (hJ : ∀ r, Normalized (vectors (diagonalEmbedding h).range r) (J r))

include hJ in
theorem by_columns_normalized :
    Normalized (rational h n) (fun f => byColumns J n (f ∘ separate n (O k F))) := by
  have : CompactSpace (AdeleAdd k F ⧸ (diagonalEmbedding h).range.toAddSubgroup.toSubgroup) :=
    adele_quotient h
  exact UnitaryRationalQuotient.transport (rationalPoints n h) (rational h n)
    (equiv n (O k F)) (separate_continuous n (O k F))
    (fun _ hx => (separate_mem _ _ _ _).mpr hx)
    (columns_normalized (diagonalEmbedding h).range n (adele_exhaustion h) J hJ)

variable [MeasurableSpace (N k F n ⧸ rational h n)] [BorelSpace (N k F n ⧸ rational h n)]

theorem probability :
    ∃! μ : Measure (N k F n ⧸ rational h n), IsProbabilityMeasure μ ∧ μ.Regular ∧
      SMulInvariantMeasure (N k F n) (N k F n ⧸ rational h n) μ := by
  have := compact h n
  have := separated h n
  exact UnipotentQuotientMeasure.quotient_probability _ (compact_exhaustion h n)

theorem full_probability :
    ∃ μ : Measure (N k F n ⧸ rational h n), IsProbabilityMeasure μ ∧ μ.Regular ∧
      SMulInvariantMeasure (N k F n) (N k F n ⧸ rational h n) μ ∧ μ.support = Set.univ ∧
      Normalized (rational h n) (UnipotentPeriodAverage.average (rational h n) μ) := by
  have := compact h n
  have := separated h n
  have he := compact_exhaustion h n
  obtain ⟨hp,hr,hi⟩ := UnipotentQuotientMeasure.probability_spec (rational h n) he
  exact ⟨_,hp,hr,hi,UnipotentQuotientMeasure.full_support _ he,
    UnipotentQuotientMeasure.canonical_normalized _ he⟩

variable (μ : Measure (N k F n ⧸ rational h n))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure (N k F n) (N k F n ⧸ rational h n) μ]

include hJ in
theorem integral_by_columns (f : N k F n → ℂ) (hf : Smooth (rational h n) f) :
    UnipotentPeriodAverage.average (rational h n) μ f =
      byColumns J n (f ∘ separate n (O k F)) := by
  have := compact h n
  exact Normalized.unique _ f (compact_exhaustion h n) hf (average_normalized _ μ)
    (by_columns_normalized h n J hJ)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ι : N k F n →* G) (f : G → ℂ)
    (hi : Continuous ι) (hc : IsLocallyConstant χ) (hp : principalTrivial h χ)
    (hf : IsLocallyConstant f) (hl : ∀ γ ∈ rational h n, ∀ x, f (ι γ * x) = f x)

omit [MeasurableSpace (N k F n ⧸ rational h n)] [BorelSpace (N k F n ⧸ rational h n)] in
include hi hc hp hf hl in
theorem smooth (z : G) :
    Smooth (rational h n) (integrand ι (principalChar n χ) f z) :=
  integrand_smooth _ _ _ _ hi (principalChar_lc n χ hc) hf (trivial h n χ hp) hl z

include hJ hi hc hp hf hl in
theorem period_by_columns (z : G) :
    period (rational h n) ι (principalChar n χ) f μ z =
    byColumns J n (fun x => (χ (simple x))⁻¹ * f (ι (separate n (O k F) x) * z)) := by
  unfold period
  rw [integral_by_columns h n J hJ μ _ (smooth h n χ ι f hi hc hp hf hl z)]
  simp only [Function.comp_def,integrand,principal_separate]

include hi hc hp hf hl in
theorem period_transfer
    [MeasurableSpace (upper n (FunctionFieldAdeleRing k F) ⧸ rationalPoints n h)]
    [BorelSpace (upper n (FunctionFieldAdeleRing k F) ⧸ rationalPoints n h)]
    (ν : Measure (upper n (FunctionFieldAdeleRing k F) ⧸ rationalPoints n h))
    [IsProbabilityMeasure ν] [SMulInvariantMeasure (upper n (FunctionFieldAdeleRing k F))
      (upper n (FunctionFieldAdeleRing k F) ⧸ rationalPoints n h) ν] (z : G) :
    period (rational h n) ι (principalChar n χ) f μ z =
      period (rationalPoints n h) (ι.comp (separate n (O k F)))
        ((principalChar n χ).comp (separate n (O k F))) f ν z := by
  obtain ⟨J,hJ⟩ := column_averages h
  rw [period_by_columns h n χ J hJ μ ι f hi hc hp hf hl z]
  rw [UnitriangularAdeleQuotient.period_by_columns n h J hJ ν _ _ _
    (hi.comp (separate_continuous _ _)) ((principalChar_lc n χ hc).comp_continuous
      (separate_continuous _ _)) hf (fun γ hγ => trivial h n χ hp _ ((separate_mem _ _ _ _).mpr hγ))
    (fun γ hγ => hl _ ((separate_mem _ _ _ _).mpr hγ)) z]
  simp only [MonoidHom.comp_apply,principal_separate]

include hi hc hp hf hl in
theorem equivariant (a : N k F n) (z : G) :
    period (rational h n) ι (principalChar n χ) f μ (ι a * z) =
      χ (coords (O k F) n a).toAdd * period (rational h n) ι (principalChar n χ) f μ z := by
  have := compact h n
  exact period_equivariant _ _ _ _ μ hi (principalChar_lc n χ hc) hf (trivial h n χ hp) hl a z

omit [Algebra (RatFunc k) F] in
theorem char_injective (hn : 2 ≤ n) :
    Function.Injective (principalChar (k := k) (F := F) n) := by
  intro φ ψ he
  apply AddChar.ext
  intro x
  obtain ⟨a,rfl⟩ := simple_surjective hn x
  rw [← principal_separate n φ,← principal_separate n ψ,he]

theorem self_period :
    period (rational h n) (MonoidHom.id (N k F n)) (principalChar n χ)
      (principalChar n χ) μ 1 = 1 := by
  have he : integrand (MonoidHom.id (N k F n)) (principalChar n χ) (principalChar n χ) 1 =
      fun _ => 1 := by
    funext x
    rw [integrand,MonoidHom.id_apply,mul_one,inv_mul_cancel₀ ((Group.isUnit x).map _).ne_zero]
  rw [period,he]
  have := compact h n
  exact (average_normalized (rational h n) μ).const _

variable (φ : AddChar (FunctionFieldAdeleRing k F) ℂ)
    (hc' : IsLocallyConstant φ) (hp' : principalTrivial h φ)

include hc hp hc' hp' in
theorem orthogonal (hn : 2 ≤ n) (hne : χ ≠ φ) :
    period (rational h n) (MonoidHom.id (N k F n)) (principalChar n χ)
      (principalChar n φ) μ 1 = 0 := by
  let P := period (rational h n) (MonoidHom.id (N k F n)) (principalChar n χ) (principalChar n φ) μ
  have := compact h n
  by_contra hz
  apply hne
  apply char_injective n hn
  apply MonoidHom.ext
  intro a
  have he : P (a * 1) = principalChar n χ a * P 1 :=
    period_equivariant _ _ _ _ μ continuous_id (principalChar_lc n χ hc)
      (principalChar_lc n φ hc') (trivial h n χ hp)
      (fun γ hγ x => by rw [MonoidHom.id_apply,map_mul,trivial h n φ hp' γ hγ,one_mul]) a 1
  have hl : P (a * 1) = principalChar n φ a * P 1 := by
    have hm (x : N k F n) :
        integrand (MonoidHom.id _) (principalChar n χ) (principalChar n φ) (a * 1) x =
        principalChar n φ a * integrand (MonoidHom.id _) (principalChar n χ) (principalChar n φ) 1 x := by
      simp only [integrand,mul_one,map_mul]
      ac_rfl
    unfold P period UnipotentPeriodAverage.average quotientFunction
    simp_rw [hm,integral_const_mul]
  exact mul_right_cancel₀ hz (he.symm.trans hl)

end Liuxiv.FunctionFieldUnipotentPeriod
