import Mathlib

/- Pole independence argument adapted from
Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.UnitAtAlmostAllPlaces. -/
namespace WP
noncomputable section

open Polynomial IntermediateField Module
open scoped IntermediateField.algebraAdjoinAdjoin NNReal

private abbrev Places (F : Type) [Field F] := {v : ValuationSubring F // IsDiscreteValuationRing v}

variable {k F : Type} [Field k] [Field F] [Algebra k F] [Finite k]

private theorem abs_le_one_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) [v.RankLeOne] (a : F) : v.absoluteValue a ≤ 1 ↔ v a ≤ 1 := by
  simpa [Valuation.absoluteValue_apply, Valuation.norm_def] using
    (Valuation.RankLeOne.strictMono' (v := v)).le_iff_le (a := v.restrict a) (b := 1)

private theorem abs_lt_one_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) [v.RankLeOne] (a : F) : v.absoluteValue a < 1 ↔ v a < 1 := by
  simpa [Valuation.absoluteValue_apply, Valuation.norm_def] using
    (Valuation.RankLeOne.strictMono' (v := v)).lt_iff_lt (a := v.restrict a) (b := 1)

variable {ι : Type*} {P : ι → Places F}

/-- Weak approximation used only for a finite list of distinct places. -/
private theorem separate_places (t : F) (ht : ∀ i, 1 < (P i).val.valuation t)
    [Finite ι] (hP : Function.Injective P) (i : ι) :
    ∃ u : F, (P i).val.valuation u = 1 ∧
      ∀ j ≠ i, (P j).val.valuation u < 1 := by
  have hd (j : ι) : IsDiscreteValuationRing (P j).val :=
    (P j).property
  let rank (j : ι) : (P j).val.valuation.RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (show (1 : ℝ≥0) < 2 from one_lt_two)
  let A (j : ι) := (P j).val.valuation.absoluteValue
  have le (j : ι) (a : F) : A j a ≤ 1 ↔ a ∈ (P j).val :=
    (abs_le_one_iff _ a).trans ((P j).val.valuation_le_one_iff a)
  have hn (j : ι) : (A j).IsNontrivial := by
    refine ⟨t,fun hz => ?_,fun he => ?_⟩
    · have h := ht j
      rw [hz,map_zero] at h
      exact not_lt_of_ge zero_le_one h
    · exact (ht j).not_ge ((abs_le_one_iff _ t).mp he.le)
  have hp : Pairwise fun i j => ¬(A i).IsEquiv (A j) := by
    intro a b hab he
    apply hab
    apply hP
    apply Subtype.ext
    ext x
    rw [← le a, ← le b]
    exact he.le_one_iff
  obtain ⟨z, hz, hrest⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv hn hp i
  refine ⟨z / (z + 1), ?_, ?_⟩
  · let v := (P i).val.valuation
    have hzi : 1 < v z := lt_of_not_ge fun hle => hz.not_ge ((abs_le_one_iff v z).2 hle)
    change v (z / (z + 1)) = 1
    rw [map_div₀, v.map_add_eq_of_lt_left (by rwa [map_one]), div_self (zero_lt_one.trans hzi).ne']
  · intro j hj
    let v := (P j).val.valuation
    have hzj : v z < 1 := (abs_lt_one_iff v z).1 (hrest j hj)
    change v (z / (z + 1)) < 1
    rw [map_div₀, v.map_add_eq_of_lt_right (by rwa [map_one]), map_one, div_one]
    exact hzj

/-- At a pole, the evaluation of a nonzero polynomial has size determined
by its degree. For a coefficient of largest degree, its own place then
separates that summand from every other summand of the relation. -/
private theorem independent_at_poles {t : F} (ht : ∀ i, 1 < (P i).val.valuation t)
    (u : ι → F) (hu : ∀ i, (P i).val.valuation (u i) = 1)
    (hu' : ∀ i j, j ≠ i → (P j).val.valuation (u i) < 1) :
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
  let v := (P j).val.valuation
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

variable [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- Any finite list of distinct poles of a nonzero function has length at most
the degree of F over the subfield generated by the function. -/
theorem card_poles_le_finrank (t : F) (ht : t ≠ 0)
    (s : Finset (Places F))
    (hs : ∀ v ∈ s, 1 < v.val.valuation t) :
    s.card ≤ finrank k⟮t⟯ F := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  have htr := Valuation.transcendental_of_ne_one k t ht (hs v hv).ne'
  have := FunctionField.finiteDimensional_of_adjoin_transcendental htr
  let P : ↥s → Places F := Subtype.val
  choose u hu hu' using separate_places (P := P) t (fun i => hs i.val i.property) Subtype.val_injective
  have hind := independent_at_poles (k := k) (P := P) (t := t) (fun i => hs i.val i.property) u hu hu'
  simpa only [Fintype.card_coe] using hind.fintype_card_le_finrank

include k in
private theorem finite_poles (t : F) (ht : t ≠ 0) :
    {v : Places F | 1 < v.val.valuation t}.Finite := by
  by_contra hn
  obtain ⟨s, hs, he⟩ := Set.Infinite.exists_subset_card_eq hn (finrank k⟮t⟯ F + 1)
  have hle := card_poles_le_finrank (k := k) t ht s fun v hv => hs hv
  rw [he] at hle
  exact Nat.not_succ_le_self _ hle

end

theorem poles (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (x : F) (hx : x ≠ 0) :
    {v : {v : ValuationSubring F // IsDiscreteValuationRing v} | x ∉ v.val}.Finite := by
  let _ : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  have : IsScalarTower (ZMod p) (RatFunc (ZMod p)) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply (finite_poles (k := ZMod p) x hx).subset
  intro v hv
  exact lt_of_not_ge fun hle => hv (v.val.mem_of_valuation_le_one x hle)

end WP
