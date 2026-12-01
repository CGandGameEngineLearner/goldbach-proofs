import New.Colmez.AdelicStandardRestrict
import New.Colmez.AdelicIwasawa

/-!
# The product of the local factors of (6.2.1) is `(conj (ρ∞ δ))^k` times a sign

For `V = V₁ ⊕ V₂` with `dim V₂ = 2k`, the local factors `restrictFactor` of the identity (6.2.1)
(`AdelicStandardRestrict.lean`) multiply to

`∏ᶠ v, c_v(g) = ε_S(g) · (conj (ρ∞(g) δ(g)))^k`   (`finprod_restrictFactor`)

for `g` with `δ_w(g_w) = 1` at the places of `S`, where `ε_S(g) = ∏_{w ∉ S} ε_w(g_w)` is the
product of the local signs (`signProd`) and `ρ∞ δ` is `adelicRhoDelta` of the key lemma.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField Matrix Filter Complex Function

open scoped ComplexConjugate

namespace AdelicWeilDatum

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] {n₂ : Type}
  [Fintype n₂] (𝒟₂ : AdelicWeilDatum K n₂)

open scoped Classical in
/-- The product over the finite places outside `S` of the local signs. -/
def signProd (S : Finset (FinPlace K)) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) : ℂ :=
  ∏ᶠ w : FinPlace K, if w ∈ S then 1 else (𝒟₂.fin w).unramSign (evalFiniteGL K w g)

lemma realComponent_eq (v : InfinitePlace K) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    realComponent K v g = (realGL K v g).1 := rfl

open scoped Classical in
/-- **The product of the local factors of (6.2.1)**: `ε_S(g) · (conj (ρ∞(g) δ(g)))^k`. -/
theorem finprod_restrictFactor (S : Finset (FinPlace K))
    (hur : ∀ w, w ∉ S → (𝒟₂.fin w).IsUnramified) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (k : ℕ)
    (hk : ∀ w, (𝒟₂.fin w).m = k) (hk' : ∀ v, (𝒟₂.real v).m = k)
    (hS : ∀ w ∈ S, nonarchDelta (evalFiniteGL K w g).1 = 1) :
    ∏ᶠ v, 𝒟₂.restrictFactor S g v = 𝒟₂.signProd S g * conj (adelicRhoDelta K g) ^ k := by
  set T : Finset (FinPlace K) := (finite_not_integralGL K g).toFinset with hT
  have hint : ∀ w, w ∉ T → IsIntegralAt K w g := by
    intro w hw
    by_contra hcon
    exact hw (by rw [hT, Set.Finite.mem_toFinset]; exact hcon)
  have hδ : ∀ w, w ∉ T → nonarchDelta (evalFiniteGL K w g).1 = 1 := fun w hw ↦
    WeilDatum.nonarchDelta_of_integral _ (hint w hw).1 (hint w hw).2
  have hsgn : ∀ w, w ∉ T →
      (if w ∈ S then (1 : ℂ) else (𝒟₂.fin w).unramSign (evalFiniteGL K w g)) = 1 := by
    intro w hw
    by_cases hwS : w ∈ S
    · rw [ite_eq_left hwS]
    · rw [ite_eq_right hwS, (hur w hwS).unramSign_of_integral _ (hint w hw).1 (hint w hw).2]
  -- the supports
  have hsupp : mulSupport (𝒟₂.restrictFactor S g) ⊆
      ((T.disjSum (Finset.univ : Finset (InfinitePlace K)) : Finset (Place K)) : Set (Place K)) := by
    rintro (w | v) hv
    · rw [Finset.mem_coe, Finset.inl_mem_disjSum]
      by_contra hw
      refine hv ?_
      change (if w ∈ S then (1 : ℂ) else _) = 1
      by_cases hwS : w ∈ S
      · rw [ite_eq_left hwS]
      · rw [ite_eq_right hwS, (hur w hwS).unramSign_of_integral _ (hint w hw).1 (hint w hw).2,
          hδ w hw]
        simp
    · rw [Finset.mem_coe, Finset.inr_mem_disjSum]
      exact Finset.mem_univ v
  have hsupp1 : mulSupport (fun w : FinPlace K ↦
      if w ∈ S then (1 : ℂ) else (𝒟₂.fin w).unramSign (evalFiniteGL K w g)) ⊆ (T : Set _) := by
    intro w hw
    by_contra hwT
    exact hw (hsgn w hwT)
  have hsupp2 : mulSupport (fun w : FinPlace K ↦ nonarchDelta (finiteComponent K w g)) ⊆
      (T : Set _) := by
    intro w hw
    by_contra hwT
    exact hw (hδ w hwT)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_disjSum]
  -- the finite places
  have hfin : ∏ w ∈ T, 𝒟₂.restrictFactor S g (Sum.inl w) =
      𝒟₂.signProd S g * ((adelicDeltaFin K g : ℝ) : ℂ) ^ k := by
    have h1 : ∀ w ∈ T, 𝒟₂.restrictFactor S g (Sum.inl w) =
        (if w ∈ S then (1 : ℂ) else (𝒟₂.fin w).unramSign (evalFiniteGL K w g)) *
          ((nonarchDelta (finiteComponent K w g) : ℝ) : ℂ) ^ k := by
      intro w _
      change (if w ∈ S then (1 : ℂ) else _) = _
      by_cases hwS : w ∈ S
      · rw [ite_eq_left hwS, ite_eq_left hwS]
        change (1 : ℂ) = 1 * ((nonarchDelta (evalFiniteGL K w g).1 : ℝ) : ℂ) ^ k
        rw [hS w hwS]
        simp
      · rw [ite_eq_right hwS, ite_eq_right hwS, hk w]
        rfl
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_pow, signProd,
      finprod_eq_prod_of_mulSupport_subset _ hsupp1, adelicDeltaFin,
      finprod_eq_prod_of_mulSupport_subset _ hsupp2, ofReal_prod]
  -- the real places
  have hreal : ∏ v : InfinitePlace K, 𝒟₂.restrictFactor S g (Sum.inr v) =
      (conj (adelicRho K g) * ((adelicDeltaInf K g : ℝ) : ℂ)) ^ k := by
    have h1 : ∀ v ∈ (Finset.univ : Finset (InfinitePlace K)),
        𝒟₂.restrictFactor S g (Sum.inr v) =
          (conj (realRho (realComponent K v g)) * ((realDelta (realComponent K v g) : ℝ) : ℂ)) ^ k := by
      intro v _
      change (conj (realRho (realGL K v g).1) * ((realDelta (realGL K v g).1 : ℝ) : ℂ)) ^
        (𝒟₂.real v).m = _
      rw [hk' v, realComponent_eq]
    rw [Finset.prod_congr rfl h1, Finset.prod_pow, Finset.prod_mul_distrib, adelicRho,
      adelicDeltaInf, map_prod, ofReal_prod]
  rw [hfin, hreal, adelicRhoDelta, map_mul, conj_ofReal, mul_pow, mul_pow, ofReal_mul, mul_pow]
  ring

end AdelicWeilDatum

end ERH.Colmez
