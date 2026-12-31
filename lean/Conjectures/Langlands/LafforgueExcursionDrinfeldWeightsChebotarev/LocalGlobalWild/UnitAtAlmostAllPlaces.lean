
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.GlobalFunctionField
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.GlobalFunctionFieldPlace
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.Valuation.Discrete.RankOne

/-!
# A dimension bound for the pole set of a rational function
-/



open scoped LFInfra.LocalGlobalWild.GlobalFunctionFieldPlace

noncomputable section
namespace LFInfra.LocalGlobalWild

open Polynomial IntermediateField Module
open scoped IntermediateField.algebraAdjoinAdjoin NNReal

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem GlobalFunctionFieldPlace.ext_valSubring {v w : GlobalFunctionFieldPlace k F}
    (h : v.valSubring = w.valSubring) : v = w := by
  cases v
  cases w
  cases h
  rfl

theorem valuation_algebraMap_eq_one (v : GlobalFunctionFieldPlace k F) (a : k) (ha : a ≠ 0) :
    v.valSubring.valuation (algebraMap k F a) = 1 :=
  Valuation.IsTrivialOn.eq_one a ha

private theorem abs_le_one_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) [v.RankLeOne] (a : F) : v.absoluteValue a ≤ 1 ↔ v a ≤ 1 := by
  simpa [Valuation.absoluteValue_apply, Valuation.norm_def] using
    (Valuation.RankLeOne.strictMono' (v := v)).le_iff_le (a := v.restrict a) (b := 1)

private theorem abs_lt_one_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) [v.RankLeOne] (a : F) : v.absoluteValue a < 1 ↔ v a < 1 := by
  simpa [Valuation.absoluteValue_apply, Valuation.norm_def] using
    (Valuation.RankLeOne.strictMono' (v := v)).lt_iff_lt (a := v.restrict a) (b := 1)

variable {ι : Type*} {P : ι → GlobalFunctionFieldPlace k F}

/-- Weak approximation used only for a finite list of distinct places. -/
private theorem separate_places [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
    [Finite ι] (hP : Function.Injective P) (i : ι) :
    ∃ u : F, (P i).valSubring.valuation u = 1 ∧
      ∀ j ≠ i, (P j).valSubring.valuation u < 1 := by
  have hd (j : ι) : IsDiscreteValuationRing (P j).valSubring :=
    isDiscreteValuationRing (P j) h
  let rank (j : ι) : (P j).valSubring.valuation.RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (show (1 : ℝ≥0) < 2 from one_lt_two)
  let A (j : ι) := (P j).valSubring.valuation.absoluteValue
  have le (j : ι) (a : F) : A j a ≤ 1 ↔ a ∈ (P j).valSubring :=
    (abs_le_one_iff _ a).trans ((P j).valSubring.valuation_le_one_iff a)
  have hn (j : ι) : (A j).IsNontrivial := by
    by_contra hc
    apply (P j).ne_top
    apply top_unique
    intro a _
    by_cases ha : a = 0
    · exact ha ▸ (P j).valSubring.zero_mem
    have he : A j a = 1 := by_contra fun hh => hc ⟨a, ha, hh⟩
    exact (le j a).mp he.le
  have hp : Pairwise fun i j => ¬(A i).IsEquiv (A j) := by
    intro a b hab he
    apply hab
    apply hP
    apply GlobalFunctionFieldPlace.ext_valSubring
    ext x
    rw [← le a, ← le b]
    exact he.le_one_iff
  obtain ⟨z, hz, hrest⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv hn hp i
  refine ⟨z / (z + 1), ?_, ?_⟩
  · let v := (P i).valSubring.valuation
    have hzi : 1 < v z := lt_of_not_ge fun hle => hz.not_ge ((abs_le_one_iff v z).2 hle)
    change v (z / (z + 1)) = 1
    rw [map_div₀, v.map_add_eq_of_lt_left (by rwa [map_one]), div_self (zero_lt_one.trans hzi).ne']
  · intro j hj
    let v := (P j).valSubring.valuation
    have hzj : v z < 1 := (abs_lt_one_iff v z).1 (hrest j hj)
    change v (z / (z + 1)) < 1
    rw [map_div₀, v.map_add_eq_of_lt_right (by rwa [map_one]), map_one, div_one]
    exact hzj

/-- At a pole, the evaluation of a nonzero polynomial has size determined
by its degree. For a coefficient of largest degree, its own place then
separates that summand from every other summand of the relation. -/
private theorem independent_at_poles {t : F} (ht : ∀ i, 1 < (P i).valSubring.valuation t)
    (u : ι → F) (hu : ∀ i, (P i).valSubring.valuation (u i) = 1)
    (hu' : ∀ i j, j ≠ i → (P j).valSubring.valuation (u i) < 1) :
    LinearIndependent k⟮t⟯ u := by
  classical
  apply (LinearIndependent.iff_fractionRing (Algebra.adjoin k {t}) k⟮t⟯).mp
  rw [linearIndependent_iff']
  intro s g hg l hl
  have hex (i : ι) : ∃ p : k[X], aeval t p = (g i : F) := by
    have hm : (g i : F) ∈ (aeval (R := k) t).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact (g i).property
    exact hm
  choose p hp using hex
  by_contra hn
  let a := s.filter fun i => p i ≠ 0
  have ha : a.Nonempty := by
    refine ⟨l, Finset.mem_filter.mpr ⟨hl, fun h => hn ?_⟩⟩
    apply Subtype.ext
    rw [← hp, h, map_zero]
    rfl
  obtain ⟨j, hj, hmax⟩ := a.exists_max_image (fun i => (p i).natDegree) ha
  obtain ⟨hjs, hpj⟩ := Finset.mem_filter.mp hj
  let v := (P j).valSubring.valuation
  have he (i : ι) (hi : p i ≠ 0) : v (g i • u i) = v t ^ (p i).natDegree * v (u i) := by
    change v ((g i : F) * u i) = _
    rw [map_mul, ← hp,
      valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X t (ht j) hi]
  have hjv : v (g j • u j) = v t ^ (p j).natDegree := by
    rw [he j hpj, show v (u j) = 1 from hu j, mul_one]
  have hvt : 0 < v t := zero_lt_one.trans (ht j)
  have hsum : v (∑ i ∈ s, g i • u i) = v (g j • u j) := by
    apply v.map_sum_eq_of_lt hjs
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hi
    rw [hjv]
    by_cases hpi : p i = 0
    · change v ((g i : F) * u i) < _
      rw [← hp, hpi, map_zero, zero_mul, map_zero]
      exact pow_pos hvt _
    rw [he i hpi]
    have hd := hmax i (Finset.mem_filter.mpr ⟨hi.1, hpi⟩)
    exact lt_of_lt_of_le ((mul_lt_mul_of_pos_left (hu' i j (Ne.symm hi.2))
      (pow_pos hvt (p i).natDegree)).trans_eq (mul_one _))
      (pow_le_pow_right₀ (ht j).le hd)
  rw [hg, map_zero, hjv] at hsum
  exact (pow_pos hvt (p j).natDegree).ne hsum

variable [Algebra (RatFunc k) F]

/-- Any finite list of distinct poles of a nonzero function has length at most
the degree of F over the subfield generated by the function. -/
theorem card_poles_le_finrank (h : IsGlobalFunctionField k F) (t : F) (ht : t ≠ 0)
    (s : Finset (GlobalFunctionFieldPlace k F))
    (hs : ∀ v ∈ s, 1 < v.valSubring.valuation t) :
    s.card ≤ finrank k⟮t⟯ F := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  have htr := Valuation.transcendental_of_ne_one k t ht (hs v hv).ne'
  have : FunctionField k F := h.2.2.1
  have : IsScalarTower k (RatFunc k) F := h.2.1
  have := FunctionField.finiteDimensional_of_adjoin_transcendental htr
  let P : ↥s → GlobalFunctionFieldPlace k F := Subtype.val
  choose u hu hu' using separate_places h (P := P) Subtype.val_injective
  have hind := independent_at_poles (P := P) (t := t) (fun i => hs i.val i.property) u hu hu'
  simpa only [Fintype.card_coe] using hind.fintype_card_le_finrank

private theorem finite_poles (h : IsGlobalFunctionField k F) (t : F) (ht : t ≠ 0) :
    {v : GlobalFunctionFieldPlace k F | 1 < v.valSubring.valuation t}.Finite := by
  by_contra hn
  obtain ⟨s, hs, he⟩ := Set.Infinite.exists_subset_card_eq hn (finrank k⟮t⟯ F + 1)
  have hle := card_poles_le_finrank h t ht s fun v hv => hs hv
  rw [he] at hle
  exact Nat.not_succ_le_self _ hle

/-- A nonzero element is a unit at all but finitely many places. -/
theorem finite_valuation_ne_one (h : IsGlobalFunctionField k F) (x : F) (hx : x ≠ 0) :
    {v : GlobalFunctionFieldPlace k F | v.valSubring.valuation x ≠ 1}.Finite := by
  apply ((finite_poles h x hx).union (finite_poles h x⁻¹ (inv_ne_zero hx))).subset
  intro v hv
  rcases lt_or_gt_of_ne hv with hl | hg
  · exact Or.inr ((v.valSubring.valuation.val_lt_one_iff hx).mp hl)
  · exact Or.inl hg

/-- Only finitely many places fail to contain the given element. -/
theorem finite_not_mem_valSubring (h : IsGlobalFunctionField k F) (x : F) (hx : x ≠ 0) :
    {v : GlobalFunctionFieldPlace k F | x ∉ v.valSubring}.Finite := by
  apply (finite_poles h x hx).subset
  intro v hv
  exact lt_of_not_ge fun hle => hv (v.valSubring.mem_of_valuation_le_one x hle)

/-- The exceptional set need not be empty. -/
theorem ratFuncInftyPlace_valuation_X_ne_one (k : Type*) [Field k] :
    (ratFuncInftyPlace k).valSubring.valuation (RatFunc.X : RatFunc k) ≠ 1 := by
  classical
  apply ne_of_gt
  apply (RatFunc.inftyValuation k).isEquiv_valuation_valuationSubring.one_lt_iff_one_lt.mp
  rw [RatFunc.inftyValuation.X]
  simp

end LFInfra.LocalGlobalWild
