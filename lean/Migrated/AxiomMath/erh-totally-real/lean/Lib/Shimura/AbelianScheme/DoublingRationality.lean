import Lib.Shimura.AbelianScheme.DoublingUniqueness
import Lib.General.Algebra.CountableOrbitDescent

/-!
# Rationality of a formal exponential from the doubling equation

Let `K` be a countable field with a map to `ℂ`, and `d` a family of power series over `K` without
constant term (the coordinates of multiplication by `2` in a formal group over `K`). Let `c` be a
family of complex power series without constant term that solves the doubling equation
`d (c (X)) = c (2 X)` (the expansion of an exponential map in the coordinates). If the linear
terms of `c` have coefficients in `K` and are linearly independent, then all the coefficients of
`c` lie in `K` (`New.coeff_mem_range_of_subst_doubling`).

The proof: for an automorphism `τ` of `ℂ` over `K`, the series `τ c` solve the same equation and
have the same linear terms, so they are equal to `c` (`New.eq_of_subst_doubling`); a complex
number fixed by all automorphisms over `K` lies in `K`
(`New.CountableOrbit.mem_range_of_forall_apply_eq`).

## Relation to the literature

Known: the logarithm and the exponential of a commutative formal group over a field of
characteristic zero have coefficients in that field (Hazewinkel, *Formal groups and applications*,
§5.4; Honda). The usual proof constructs the logarithm from the invariant differentials; here
the series is given over `ℂ` and its rationality is read from its uniqueness.
-/

open MvPowerSeries

noncomputable section

namespace New

variable {K ι σ : Type} [Field K] [Algebra K ℂ]

/-- An automorphism of `ℂ` over `K`, applied to the coefficients, commutes with the substitution
into a series over `K`. -/
lemma map_subst_of_algEquiv (τ : ℂ ≃ₐ[K] ℂ) {c : ι → MvPowerSeries σ ℂ} (hc : HasSubst c)
    (f : MvPowerSeries ι K) :
    (subst c f).map (τ : ℂ →+* ℂ) = subst (fun i ↦ (c i).map (τ : ℂ →+* ℂ)) f := by
  ext n
  rw [coeff_map, coeff_subst hc, coeff_subst (hc.map (τ : ℂ →+* ℂ))]
  have h1 : ((τ : ℂ →+* ℂ) (finsum fun e ↦ coeff e f • coeff n (e.prod fun s m ↦ c s ^ m))) =
      finsum fun e ↦ (τ : ℂ →+* ℂ) (coeff e f • coeff n (e.prod fun s m ↦ c s ^ m)) :=
    AddMonoidHom.map_finsum (τ : ℂ →+* ℂ).toAddMonoidHom (coeff_subst_finite hc f n)
  rw [h1]
  refine finsum_congr fun e ↦ ?_
  have h2 : (τ : ℂ →+* ℂ) (coeff e f • coeff n (e.prod fun s m ↦ c s ^ m)) =
      coeff e f • τ (coeff n (e.prod fun s m ↦ c s ^ m)) := map_smul τ _ _
  rw [h2]
  congr 1
  change (τ : ℂ →+* ℂ) (coeff n (e.prod fun s m ↦ c s ^ m)) = _
  rw [← coeff_map]
  congr 1
  simp only [Finsupp.prod, map_prod, map_pow]

variable [Countable K] [Fintype ι]

/-- **The coefficients of a solution of the doubling equation lie in the field of the
equation**, when its linear terms do and are linearly independent. -/
theorem coeff_mem_range_of_subst_doubling (d : ι → MvPowerSeries ι K)
    (hd : ∀ i, constantCoeff (d i) = 0) (c : ι → MvPowerSeries σ ℂ)
    (hc : ∀ i, constantCoeff (c i) = 0)
    (hdc : ∀ i, subst c (d i) = rescale (fun _ : σ ↦ (2 : ℂ)) (c i))
    (hlin : ∀ i s, coeff (Finsupp.single s 1) (c i) ∈ (algebraMap K ℂ).range)
    (hJ : ∀ a : ι → K, (∀ s : σ, ∑ k, algebraMap K ℂ (a k) * coeff (Finsupp.single s 1) (c k) = 0) →
      a = 0) (i : ι) (e : σ →₀ ℕ) : coeff e (c i) ∈ (algebraMap K ℂ).range := by
  refine CountableOrbit.mem_range_of_forall_apply_eq fun τ ↦ ?_
  let c' : ι → MvPowerSeries σ ℂ := fun i ↦ (c i).map (τ : ℂ →+* ℂ)
  have hc' (i : ι) : constantCoeff (c' i) = 0 := by
    change constantCoeff ((c i).map (τ : ℂ →+* ℂ)) = 0
    rw [constantCoeff_map, hc, map_zero]
  have hdc' (i : ι) : subst c' (d i) = rescale (fun _ : σ ↦ (2 : ℂ)) (c' i) := by
    rw [← map_subst_of_algEquiv τ (hasSubst_of_constantCoeff_zero hc), hdc]
    ext n
    simp only [c', coeff_map, coeff_rescale_two, map_mul, map_pow]
    congr 2
    exact map_ofNat τ 2
  have hl (i : ι) : c i - c' i ∈ orderIdeal σ ℂ 2 := by
    intro n hn
    rw [map_sub, sub_eq_zero]
    change coeff n (c i) = coeff n ((c i).map (τ : ℂ →+* ℂ))
    rw [coeff_map]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h0 | h1
    · have hn0 : n = 0 := by
        rw [Nat.lt_one_iff] at h0
        exact (Finsupp.degree_eq_zero_iff n).1 h0
      rw [hn0, coeff_zero_eq_constantCoeff_apply, hc]
      exact (map_zero τ).symm
    · obtain ⟨s, rfl⟩ := exists_single_of_degree_eq_one n h1
      obtain ⟨a, ha⟩ := hlin i s
      rw [← ha]
      exact (τ.commutes a).symm
  have h := congrFun (eq_of_subst_doubling d hd c c' hc hc' hdc hdc' hl hJ) i
  have h' := congrArg (coeff e) h
  change coeff e (c i) = coeff e ((c i).map (τ : ℂ →+* ℂ)) at h'
  rw [coeff_map] at h'
  exact h'.symm

end New
