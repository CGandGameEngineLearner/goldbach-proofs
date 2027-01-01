import Conjectures.Liuxiv.RationalPeriodExchange
import Conjectures.Liuxiv.UnitriangularAdeleQuotient

/-!
# Fourier detection in an adelic column

Liu, 2612.0205v1, p. 63 (Type A) and the column expansion of a cusp
form. Use exactly the column averages of the unitriangular period.
For a smooth function on a vector quotient, a nonzero value and a
vanishing mean force a nonzero rational frequency with a nonvanishing
twisted average. No regularity of the representatives is assumed.
-/

noncomputable section
namespace Liuxiv.FunctionFieldVectorFourier

open MeasureTheory FunctionFieldAdeleDuality FunctionFieldAdeleCocompact
open PrincipalAdeleDiscreteness UnitriangularAdeleQuotient UnipotentGroupExtension
open UnipotentPeriodAverage RationalPeriodExchange CompactPeriodFourier

abbrev Vec (k F : Type*) [Field k] [Field F] [Algebra k F] (n : ℕ) := Fin n → AdeleAdd k F

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (n : ℕ)

def points : Subgroup (Vec k F n) := vectors (diagonalEmbedding h).range n

theorem points_iff (x : Vec k F n) :
    x ∈ points h n ↔ ∀ i, (x i).toAdd ∈ principalAdeles h :=
  ⟨fun hx i => hx i (Set.mem_univ _),fun hx i _ => hx i⟩

def rationalVector (a : Fin n → F) : Vec k F n :=
  fun i => Multiplicative.ofAdd (diagonalEmbedding h (a i))

theorem rational_mem (a : Fin n → F) : rationalVector h n a ∈ points h n :=
  (points_iff h n _).mpr (fun i => ⟨a i,rfl⟩)

theorem rational_iff (x : Vec k F n) :
    x ∈ points h n ↔ ∃ a, rationalVector h n a = x := by
  rw [points_iff]
  constructor
  · intro hx
    choose a ha using hx
    exact ⟨a,funext fun i => congrArg Multiplicative.ofAdd (ha i)⟩
  rintro ⟨a,rfl⟩
  exact (points_iff h n _).mp (rational_mem h n a)

def coordinates : Coordinates (points h n) (Fin n → Classes h) :=
  adelicCoordinates h (points_iff h n)

theorem coordinates_apply (x : Vec k F n) (i : Fin n) :
    (coordinates h n).proj x i = QuotientAddGroup.mk (x i).toAdd := rfl

theorem quotient_compact : CompactSpace (Vec k F n ⧸ points h n) :=
  vector_quotient h (Fin n)

theorem compact : CompactSpace (Fin n → Classes h) := by
  have := compact_adele_quotient h
  infer_instance

variable (f : Vec k F n → ℂ) (J : (Vec k F n → ℂ) → ℂ)
    (hf : Smooth (points h n) f) (hJ : Normalized (points h n) J)

def descend (y : Fin n → Classes h) : ℂ := f ((coordinates h n).rep y)

include hf in
theorem descend_proj (x : Vec k F n) :
    descend h n f ((coordinates h n).proj x) = f x :=
  (coordinates h n).descend hf x

include hf in
theorem descend_zero : descend h n f 0 = f 1 := by
  rw [← (coordinates h n).one,descend_proj h n f hf]

include hf in
theorem descend_lc : IsLocallyConstant (descend h n f) := (coordinates h n).lc hf

section Integration

variable [MeasurableSpace (Fin n → Classes h)] [BorelSpace (Fin n → Classes h)]

theorem probability :
    ∃ μ : Measure (Fin n → Classes h), μ.IsAddHaarMeasure ∧ IsProbabilityMeasure μ := by
  have := compact h n
  let S : TopologicalSpace.PositiveCompacts (Fin n → Classes h) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  exact ⟨Measure.addHaarMeasure S,inferInstance,⟨Measure.addHaarMeasure_self (K₀ := S)⟩⟩

variable (μ : Measure (Fin n → Classes h)) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

include hf hJ in
theorem integral_eq : J f = ∫ y, descend h n f y ∂μ := by
  have := compact h n
  have := quotient_compact h n
  exact Normalized.unique (points h n) f (pi_exhaustion (Fin n) (adele_exhaustion h)) hf hJ
    ((coordinates h n).normalized μ)

end Integration

include hf hJ in
theorem mul_mean (c : ℂ) :
    J (fun x => c * f x) = c * J f := by
  let := borel (Fin n → Classes h)
  have : BorelSpace (Fin n → Classes h) := ⟨rfl⟩
  obtain ⟨μ,hm,hi⟩ := probability h n
  have hs : Smooth (points h n) (fun x => c * f x) :=
    ⟨(IsLocallyConstant.const c).mul hf.1,fun a ha x => congrArg (c * ·) (hf.2 a ha x)⟩
  rw [integral_eq h n _ J hs hJ μ,integral_eq h n f J hf hJ μ]
  exact integral_const_mul c _

variable (χ : AddChar (FunctionFieldAdeleRing k F) ℂ)
    (hn : χ ≠ 0) (hp : principalTrivial h χ) (hc : IsLocallyConstant χ)
    (a : Fin n → F)

def dot (x : Vec k F n) : FunctionFieldAdeleRing k F :=
  ∑ i, diagonalEmbedding h (a i) * (x i).toAdd

theorem dot_zero (x : Vec k F n) : dot h n 0 x = 0 := by simp [dot]

theorem dot_single (i : Fin n) (x : Vec k F n) :
    dot h n (Pi.single i 1) x = (x i).toAdd := by
  rw [dot,Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb,map_zero,zero_mul]
  simp

theorem frequency_value (hp : principalTrivial h χ) (x : Vec k F n) :
    vectorFrequency h χ hp a ((coordinates h n).proj x) = χ (dot h n a x) :=
  vectorFrequency_mk h χ hp a (fun i => (x i).toAdd)

def twist (x : Vec k F n) : ℂ := (χ (dot h n a x))⁻¹ * f x

theorem twist_zero : twist h n f χ 0 = f := by
  funext x
  rw [twist,dot_zero,AddChar.map_zero_eq_one,inv_one,one_mul]

include hp hc hf in
theorem smooth_twist : Smooth (points h n) (twist h n f χ a) := by
  have he : (fun x => χ (dot h n a x)) =
      ⇑(vectorFrequency h χ hp a) ∘ (coordinates h n).proj :=
    funext fun x => (frequency_value h n χ a hp x).symm
  constructor
  · have ht : IsLocallyConstant (fun x => χ (dot h n a x)) := by
      rw [he]
      exact (vectorFrequency_locallyConstant h χ hp hc a).comp_continuous
        (coordinates h n).quotient.continuous
    exact ht.inv.mul hf.1
  intro u hu x
  rw [twist,twist,hf.2 u hu,← frequency_value h n χ a hp,
    (coordinates h n).mul,((coordinates h n).kernel u).mpr hu,zero_add,frequency_value]

include hp in
theorem twist_rep (y : Fin n → Classes h) :
    twist h n f χ a ((coordinates h n).rep y) =
      descend h n f y * vectorFrequency h χ hp a (-y) := by
  rw [twist,← frequency_value h n χ a hp,(coordinates h n).section_spec,
    AddChar.map_neg_eq_inv, mul_comm]
  rfl

section Coefficients
variable [MeasurableSpace (Fin n → Classes h)] [BorelSpace (Fin n → Classes h)]
    (μ : Measure (Fin n → Classes h)) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

include hf hJ hc in
theorem coefficient_eq :
    J (twist h n f χ a) = coeff μ (descend h n f) (vectorFrequency h χ hp a) := by
  rw [integral_eq h n _ J (smooth_twist h n f hf χ hp hc a) hJ μ]
  exact integral_congr_ae (Filter.Eventually.of_forall (twist_rep h n f χ hp a))

include hf hJ hn hp hc μ in
theorem all_zero_iff :
    (∀ b, J (twist h n f χ b) = 0) ↔ f = 0 := by
  have := compact h n
  have he : ∀ b, J (twist h n f χ b) = coeff μ (descend h n f) (vectorFrequency h χ hp b) :=
    fun b => coefficient_eq h n f J hf hJ χ hp hc b μ
  simp_rw [he]
  rw [all_coeff_zero_iff μ _ _ (descend_lc h n f hf)
    (fun ψ hl => (vectorFrequency_exhaustive h χ hn hp hc ψ hl).exists)]
  constructor
  · intro hz
    funext x
    rw [← descend_proj h n f hf x,hz]
    rfl
  intro hz
  subst f
  rfl

end Coefficients

include hf hJ hn hp hc in
theorem detects : (∃ b, J (twist h n f χ b) ≠ 0) ↔ f ≠ 0 := by
  let := borel (Fin n → Classes h)
  have : BorelSpace (Fin n → Classes h) := ⟨rfl⟩
  obtain ⟨μ,hm,hi⟩ := probability h n
  rw [← not_forall,not_iff_not]
  exact all_zero_iff h n f J hf hJ χ hn hp hc μ

include hf hJ hn hp hc in
theorem nonconstant_frequency (hne : f 1 ≠ 0) (h0 : J f = 0) :
    ∃ b, b ≠ 0 ∧ J (twist h n f χ b) ≠ 0 := by
  obtain ⟨b,hb⟩ := (detects h n f J hf hJ χ hn hp hc).mpr (fun he => hne (congrFun he 1))
  refine ⟨b,?_,hb⟩
  rintro rfl
  rw [twist_zero,h0] at hb
  exact hb rfl

include hf hJ hn hp hc in
theorem rational_expansion :
    ∃ S : Finset (Fin n → F),
      (∀ b ∉ S, J (twist h n f χ b) = 0) ∧
      ∀ x, f x = ∑ b ∈ S, J (twist h n f χ b) * χ (dot h n b x) := by
  classical
  let := borel (Fin n → Classes h)
  have : BorelSpace (Fin n → Classes h) := ⟨rfl⟩
  have := compact h n
  obtain ⟨μ,hm,hi⟩ := probability h n
  let g := descend h n f
  have hg : IsLocallyConstant g := descend_lc h n f hf
  have : Finite ((Fin n → Classes h) ⧸ periods g) := finite_quotient g hg
  let q := QuotientAddGroup.mk' (periods g)
  have hl (ψ : AddChar ((Fin n → Classes h) ⧸ periods g) ℂ) :
      ∃ a, vectorFrequency h χ hp a = ψ.compAddMonoidHom q :=
    (vectorFrequency_exhaustive h χ hn hp hc _ ((locallyConstant_quotient g hg).comp ψ)).exists
  choose u hu using hl
  have hu' : Function.Injective u := by
    intro a b he
    apply AddChar.compAddMonoidHom_injective_left q (QuotientAddGroup.mk'_surjective _)
    dsimp only
    rw [← hu,← hu,he]
  refine ⟨Finset.univ.image u,?_,?_⟩
  · intro b hb
    rw [coefficient_eq h n f J hf hJ χ hp hc b μ]
    by_contra hne
    let θ := vectorFrequency h χ hp b
    have ht : periods g ≤ θ.toAddMonoidHom.ker := by
      intro x hx
      change θ x = 1
      exact by_contra (fun hx' => hne (coeff_eq_zero_of_period μ g θ x hx hx'))
    let ψ := AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift _ θ.toAddMonoidHom ht)
    have he : vectorFrequency h χ hp (u ψ) = θ := hu ψ
    exact hb (Finset.mem_image.mpr ⟨ψ,Finset.mem_univ _,vectorFrequency_injective h χ hn hp he⟩)
  intro x
  refine (descend_proj h n f hf x).symm.trans ?_
  refine (inversion μ g hg ((coordinates h n).proj x)).trans ?_
  rw [Finset.sum_image hu'.injOn]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [coefficient_eq h n f J hf hJ χ hp hc (u ψ) μ,
    ← frequency_value h n χ (u ψ) hp,hu]
  rfl

include hf hJ hn hp hc in
theorem finite_support :
    (Function.support (fun b => J (twist h n f χ b))).Finite := by
  obtain ⟨S,hs,_⟩ := rational_expansion h n f J hf hJ χ hn hp hc
  exact S.finite_toSet.subset (fun b hb => by_contra (fun hn' => hb (hs b hn')))

include hf hJ hn hp hc in
theorem finsum_expansion (x : Vec k F n) :
    f x = ∑ᶠ b, J (twist h n f χ b) * χ (dot h n b x) := by
  obtain ⟨S,hs,he⟩ := rational_expansion h n f J hf hJ χ hn hp hc
  refine (he x).trans (finsum_eq_sum_of_support_subset _ ?_).symm
  intro b hb
  by_contra hn'
  exact hb (by dsimp only; rw [hs b hn',zero_mul])

include hf hJ hn hp hc in
theorem inversion_cuspidal (h0 : J f = 0) :
    ∃ S : Finset (Fin n → F), 0 ∉ S ∧
      ∀ x, f x = ∑ b ∈ S, J (twist h n f χ b) * χ (dot h n b x) := by
  classical
  obtain ⟨S,_,he⟩ := rational_expansion h n f J hf hJ χ hn hp hc
  refine ⟨S.erase 0,Finset.notMem_erase 0 S,fun x => (he x).trans ?_⟩
  symm
  apply Finset.sum_subset (Finset.erase_subset 0 S)
  intro b hb hn'
  have : b = 0 := by_contra (fun hb' => hn' (Finset.mem_erase.mpr ⟨hb',hb⟩))
  rw [this,twist_zero,h0,zero_mul]

include hf hJ in
theorem reindex (L : Vec k F n →* Vec k F n) (hL : Continuous L)
    (hl : ∀ x ∈ points h n, L x ∈ points h n) (hs : Function.Surjective L) :
    J (fun x => f (L x)) = J f := by
  have := quotient_compact h n
  exact Normalized.reindex _ _ _ (pi_exhaustion (Fin n) (adele_exhaustion h)) hJ hf hL hl hs

include hf hJ hp hc in
theorem transfer (L : Vec k F n →* Vec k F n) (hL : Continuous L)
    (hl : ∀ x ∈ points h n, L x ∈ points h n) (hs : Function.Surjective L)
    (b : Fin n → F) (he : ∀ x, dot h n a (L x) = dot h n b x) :
    J (twist h n f χ a) = J (twist h n (f ∘ L) χ b) := by
  rw [← reindex h n _ J (smooth_twist h n f hf χ hp hc a) hJ L hL hl hs]
  congr 1
  funext x
  rw [twist,twist,Function.comp_apply,he]

end Liuxiv.FunctionFieldVectorFourier
