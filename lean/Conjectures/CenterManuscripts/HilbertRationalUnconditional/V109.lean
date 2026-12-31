import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V104
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V106
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V105
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V108

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H28AuxiliaryFunction
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Mordell/AuxiliaryFunction.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Curve MvPolynomial


namespace PlaneModel

variable {K : Type} [Field K] {p N m : ℕ}

def jetWeight (p m : ℕ) (o : Option (Fin 2)) : ℕ := o.elim 0 fun _ ↦ p + p / m + 1

variable (K m) in

def jetFunctions {S : Type} [CommRing S] [Algebra K S] (z : Fin 2 → WittVector p S) (n : ℕ) :
    Submodule K S :=
  (weightLE K (Sum.elim 1 (jetWeight p m ∘ some)) n).map
    (aeval (Sum.elim (z · |>.coeff 0) (z · |>.coeff 1))).toLinearMap

variable [Fact p.Prime] {G : MvPolynomial (Fin 2) (WittVector p K)}

variable (G) in

def jetSpaceEquationCoeffs (o : Option (Fin 2)) : MvPolynomial (Fin 2) K :=
  o.elim (WittVector.coeffOneAtTeichmuller G) fun l ↦ pderiv l (G.map WittVector.constantCoeff) ^ p

theorem totalDegree_jetSpaceEquationCoeffs_le (hG : G.totalDegree ≤ N) :
    ∀ o, (jetSpaceEquationCoeffs G o).totalDegree ≤ p * N
  | none => by

    let 𝒜 := weightLE K (1 : Fin 2 → ℕ)
    have lifts (l) : WittVector.IsIsobaricBelow 𝒜 2 1 (.teichmuller p (X l)) :=
      .teichmuller (X_mem_weightLE l)
    have value : WittVector.IsIsobaricBelow 𝒜 2 N
        (WittJet.valueAt (fun l ↦ .teichmuller p (X l)) G) :=
      WittJet.isIsobaricBelow_eval₂ weightLE_mono lifts (mem_weightLE_one_iff_totalDegree_le.2 hG)
    simpa using! mem_weightLE_one_iff_totalDegree_le.1 (value 1 one_lt_two)
  | some l => by
    change (pderiv l (G.map WittVector.constantCoeff) ^ p).totalDegree ≤ p * N
    grw [totalDegree_pow, totalDegree_pderiv_le, totalDegree_map_le, hG]

variable [CharP K p] [IsAlgClosed K] (h : IsOrbifoldHyperbolic N m (G.map WittVector.constantCoeff))
include h

theorem IsOrbifoldHyperbolic.independent_jetSpaceEquationCoeffs {n : ℕ}
    (lt : m * N * (2 * n + N + 1) < p) :
    IsIndependentMod (n + jetWeight p m ·) (G.map WittVector.constantCoeff)
      (jetSpaceEquationCoeffs G) := by

  intro x x_le ⟨q, relation⟩
  have independent := h.independent_pderiv_pow lt
  set G₀ := G.map WittVector.constantCoeff
  let α := x none
  let β (l) := x (some l)
  let c := WittVector.coeffOneAtTeichmuller G
  let g (l) := pderiv l G₀
  let r := α * c + β ⬝ᵥ (g · ^ p)
  replace relation : r = G₀ * q := by simpa [r, dotProduct, jetSpaceEquationCoeffs] using relation
  have hα : α.totalDegree ≤ n := x_le none
  have hβ (l) : (β l).totalDegree ≤ n + (p + p / m + 1) := x_le (some l)
  let D := g 1 • pderiv 0 - g 0 • pderiv (R := K) (1 : Fin 2)
  have tangent : D G₀ = 0 := by simp [D, g, mul_comm]
  have D_le (v) : (D v).totalDegree ≤ N + v.totalDegree := by
    have term (i j) : (g i * pderiv j v).totalDegree ≤ N + v.totalDegree := by
      grw [totalDegree_mul, totalDegree_pderiv_le, totalDegree_pderiv_le, h.totalDegree_le]
    exact (totalDegree_sub ..).trans (max_le (term 1 0) (term 0 1))

  have chain : D c = ∑ l, g l ^ p * (X l ^ (p - 1) * D (X l)) := by
    simpa [WittVector.coeff_zero_eval₂, tangent, ← pderiv_map, G₀, -algebraMap_eq]
      using! WittVector.derivation_coeff_one_eval₂ G D fun l ↦ .teichmuller p (X l)

  let γ (l) := α * D (β l) - β l * D α + α ^ 2 * X l ^ (p - 1) * D (X l)
  have derived : γ ⬝ᵥ (g · ^ p) = G₀ * (α * D q - q * D α) :=
    calc _ = α * D r - r * D α := by
          simp [γ, r, dotProduct, chain]
          ring
      _ = _ := by
          simp [relation, tangent]
          ring
  have γ_le (l) : (γ l).totalDegree ≤ p + p / m + (2 * n + N + 1) := by
    grw [totalDegree_add, totalDegree_sub, totalDegree_mul, totalDegree_mul, totalDegree_mul,
      totalDegree_mul, D_le, D_le, D_le, totalDegree_pow, totalDegree_X_pow, totalDegree_X, hα, hβ]
    lia
  have dvd : G₀ ∣ γ 0 := independent γ γ_le ⟨_, derived⟩ 0

  suffices zero : G₀ ∣ α from Option.forall.2 ⟨zero, independent β (fun l ↦ by lia [hβ l])
    ((dvd_add_right (zero.mul_right c)).1 ⟨q, relation⟩)⟩

  obtain ⟨L, _, _, _, t, s, equation, dt, -⟩ := h
  rw [← equation.aeval_eq_zero_iff_dvd] at dvd ⊢
  set φ := aeval (R := K) ![t, s]
  have simple : φ (g 1) ≠ 0 := equation.aeval_pderiv_ne_zero dt
  have D_eq (v) : φ (D v) = φ (g 1) * derivation K t (φ v) := by
    simp [D, φ, g, Derivation.map_aeval_eq_sum_pderiv, derivation_self dt,
      equation.derivation_eq_neg_pderiv_div_pderiv dt]
    field

  by_contra ne
  let u := -φ (β 0) / φ α
  have value : φ (γ 0) = φ α ^ 2 * φ (g 1) * (t ^ (p - 1) - derivation K t u) := by
    simp [γ, u, D_eq, φ, derivation_self dt, Derivation.leibniz_div]
    field
  exact derivation_ne_pow_char_sub_one (p := p) dt u
    (.symm (by simpa [value, ne, simple, sub_eq_zero] using dvd))

theorem IsOrbifoldHyperbolic.exists_auxiliaryFunction (hG : G.totalDegree ≤ N) {κ n : ℕ}
    (κ_pos : 0 < κ) (thin : 10 * (m * N) ^ 2 * κ ≤ p) (hn : n + κ = p * (4 * N))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : Fin 2 → WittVector p S)
    (π : S →ₐ[K] K) :
    ∃ y ∈ jetFunctions K m z n, π y ≠ 0 ∧ VanishesAtInfinity (jetFunctions K m z) (z · |>.coeff 0)
      ((WittJet.valueAt z G).coeff 1) ((WittJet.valueAt z G).coeff 0 ^ κ) n (p * (4 * N)) y := by

  have κ_le : κ ≤ N * κ := Nat.le_mul_of_pos_left κ h.pos
  have N_le : N ≤ N * κ := Nat.le_mul_of_pos_right N κ_pos
  have count : m * N * (2 * (κ + N * κ + 1) + N + 1) < p :=
    calc _ < m * N * (10 * (N * κ)) := by
          gcongr
          · exact mul_pos h.one_le h.pos
          · lia
      _ ≤ m * (m * N * (10 * (N * κ))) := Nat.le_mul_of_pos_left _ h.one_le
      _ ≤ p := by linarith

  have le_n : N * κ + (p + p / m + 1 + p * N) ≤ n := by
    have le_p : κ + N * κ + 1 ≤ p := by
      lia [(Nat.le_mul_of_pos_left _ (mul_pos h.one_le h.pos)).trans_lt count]
    suffices (κ + N * κ + 1) + p + p / m + p * N ≤ 3 * p + p * N by
      lia [Nat.le_mul_of_pos_right p h.pos]
    lia [Nat.div_le_self p m]

  let 𝒥 := jetFunctions K m z
  have : SetLike.GradedMonoid 𝒥 := .map _
  have mono : Monotone 𝒥 := fun _ _ le ↦ Submodule.map_mono (weightLE_mono le)
  have head (l) : (z l).coeff 0 ∈ 𝒥 1 := ⟨X (.inl l), X_mem_weightLE _, aeval_X ..⟩
  have jet : ∀ o : Option (Fin 2), o.elim 1 (z · |>.coeff 1) ∈ 𝒥 (jetWeight p m o)
    | none => SetLike.one_mem_graded 𝒥
    | some l => ⟨X (.inr l), X_mem_weightLE _, aeval_X ..⟩

  let G₀ := G.map WittVector.constantCoeff
  have first : (WittJet.valueAt z G).coeff 0 ^ κ = aeval (z · |>.coeff 0) (G₀ ^ κ) := by
    rw [WittVector.coeff_zero_eval₂, map_pow]
  have second : (WittJet.valueAt z G).coeff 1 =
      ∑ o, o.elim 1 (z · |>.coeff 1) * aeval (z · |>.coeff 0) (jetSpaceEquationCoeffs G o) := by
    simp [WittVector.coeff_one_eval₂, jetSpaceEquationCoeffs, mul_comm]

  have degree_le : (G₀ ^ κ).totalDegree ≤ N * κ := by
    grw [totalDegree_pow, h.totalDegree_le, mul_comm]
  have low (o) :
      jetWeight p m o + (jetSpaceEquationCoeffs G o).totalDegree ≤ p + p / m + 1 + p * N := add_le_add (by cases o <;> simp [jetWeight]) (totalDegree_jetSpaceEquationCoeffs_le hG o)
  have independent : IsIndependentMod (κ + N * κ + 1 + jetWeight p m ·) (G₀ ^ κ)
      (jetSpaceEquationCoeffs G) :=
    (h.independent_jetSpaceEquationCoeffs count).pow h.ne_zero κ
  rw [first, ← hn]
  exact independent.exists_vanishingAtInfinity mono head le_n
    (pow_ne_zero κ h.ne_zero) degree_le low jet second π (l₀ := none) (map_one π)

end PlaneModel
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H32Reduction
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Mordell/Reduction.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Curve NumberField IntermediateField Module


namespace PlaneModel

theorem exists_aeval_derivation_eq_zero_iff_dvd {R : Type} [CommRing R]
    (H P : MvPolynomial (Fin 2) R) : ∃ Q : MvPolynomial (Fin 2) R,
      ∀ {κ L : Type} [Field κ] [PerfectField κ] [Field L] [Algebra κ L] [IsFunctionField κ L]
        (φ : R →+* κ) {t s : L}, IsIrreducibleEquation (H.map φ) t s → diff κ t ≠ 0 →
          ((P.map φ).aeval ![t, derivation κ t s] = 0 ↔ H.map φ ∣ Q.map φ) := by

  let x : Fin 3 → MvPolynomial (Fin 2) R := ![H.pderiv 1, .X 0 * H.pderiv 1, -H.pderiv 0]
  use (P.homogenize 0 Fin.succ P.totalDegree).aeval x
  intro κ L _ _ _ _ _ φ t s equation dt
  algebraize [φ, (algebraMap κ L).comp φ]
  have value (A : MvPolynomial (Fin 2) R) (z : Fin 2 → L) : (A.map φ).aeval z = A.aeval z :=
    A.aeval_map_algebraMap κ z
  have simple : (H.pderiv 1).aeval ![t, s] ≠ 0 := by
    simpa [MvPolynomial.pderiv_map, value] using equation.aeval_pderiv_ne_zero dt
  have point : ∀ l, (x l.succ).aeval ![t, s] = ![t, derivation κ t s] l * (x 0).aeval ![t, s] := by
    simp [x, equation.derivation_eq_neg_pderiv_div_pderiv dt, MvPolynomial.pderiv_map, value,
      neg_div, div_mul_cancel₀ _ simple]
  have numerator : ((P.homogenize 0 Fin.succ P.totalDegree).aeval x).aeval ![t, s] =
      (x 0).aeval ![t, s] ^ P.totalDegree * P.aeval ![t, derivation κ t s] :=
    (MvPolynomial.comp_aeval_apply ..).trans (MvPolynomial.aeval_homogenize le_rfl point)
  rw [← equation.aeval_eq_zero_iff_dvd, value, value, numerator, mul_eq_zero_iff_left]
  exact pow_ne_zero _ simple

theorem lt_finrank_iff {κ L : Type} [Field κ] [Field L] [Algebra κ L]
    [IsFunctionField κ L] {H P : MvPolynomial (Fin 2) κ} {t s ψ : L} {m : ℕ}
    (hH : IsIrreducibleEquation H t s) (hP : IsIrreducibleEquation P t ψ) :
    (m + 1) * (finrank κ⟮t⟯ L + finrank κ⟮s⟯ L) < m * finrank κ⟮ψ⟯ L ↔
      (m + 1) * (1 + H.degreeOf 0 / H.degreeOf 1 : ℚ) < m * (P.degreeOf 0 / P.degreeOf 1) := by

  have ratio {Q : MvPolynomial (Fin 2) κ} {u} (h : IsIrreducibleEquation Q t u) :
      (finrank κ⟮u⟯ L : ℚ) = Q.degreeOf 0 / Q.degreeOf 1 * finrank κ⟮t⟯ L := by
    simp [← h.degreeOf_mul_finrank, ← h.degreeOf_zero_mul_finrank, h.degreeOf_ne_zero, ← mul_assoc]
  have := finiteDimensional_adjoin hH.transcendental
  have pos : (0 : ℚ) < finrank κ⟮t⟯ L := mod_cast finrank_pos
  qify
  rw [ratio hH, ratio hP, ← one_add_mul, ← mul_assoc, ← mul_assoc, mul_lt_mul_iff_left₀ pos]

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {N m : ℕ}

theorem IsOrbifoldHyperbolic.good_reduction_of_large_prime [Algebra.IsAlgebraic ℚ k] {F : Type}
    [Field F]
    [Algebra F k] {G : MvPolynomial (Fin 2) (𝓞 F)}
    (h : IsOrbifoldHyperbolic N m (G.map (algebraMap _ k))) :
    ∀ᶠ p in Filter.atTop, ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] (φ : 𝓞 F →+* κ),
      IsOrbifoldHyperbolic N m (G.map φ) := by

  let R := 𝓞 k
  have : Algebra.IsAlgebraic ℤ k := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 ‹_›
  have : IsFractionRing R k := integralClosure.isFractionRing_of_algebraic (by simp)
  rw [IsScalarTower.algebraMap_eq _ R, ← MvPolynomial.map_map] at h
  set H := G.map (algebraMap _ R)

  obtain ⟨L, _, _, _, t, s, hH, dt, deg_le, lt_deg⟩ := h
  obtain ⟨P₀, hP₀⟩ := exists_isIrreducibleEquation hH.transcendental (derivation k t s)
  obtain ⟨c, hc, P, P_eq⟩ := P₀.exists_map_eq_smul (nonZeroDivisors R)
  have hP : IsIrreducibleEquation (P.map (algebraMap R k)) t (derivation k t s) := by
    rw [P_eq, ← algebraMap_smul k, MvPolynomial.smul_eq_C_mul]
    exact hP₀.C_mul (by simpa using hc)

  obtain ⟨Q, vanishes_iff⟩ := exists_aeval_derivation_eq_zero_iff_dvd H P
  simp only [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span] at vanishes_iff
  filter_upwards [Q.eventually_map_mem k ((vanishes_iff _ hH dt).1 hP.aeval_eq_zero),
    H.eventually_irreducible_map k hH.irreducible, P.eventually_irreducible_map k hP.irreducible,
    Filter.eventually_gt_atTop N.factorial] with p reduce_dvd reduce_H reduce_P large κ _ _ _ φ₀

  obtain ⟨φ, rfl⟩ := IsAlgClosed.exists_ringHom_extend_of_isIntegral (B := R) φ₀ (by simp)
  rw [← MvPolynomial.map_map]
  obtain ⟨same_H, H_irreducible⟩ := reduce_H κ φ
  obtain ⟨same_P, P_irreducible⟩ := reduce_P κ φ

  obtain ⟨L', _, _, t', s', model⟩ :=
    exists_isPlaneModel_of_irreducible H_irreducible (same_H 1 ▸ hH.degreeOf_ne_zero)
  have := model.isFunctionField
  have deg_le' : finrank κ⟮t'⟯ L' + finrank κ⟮s'⟯ L' ≤ N := by
    grw [model.finrank_eq_degreeOf, model.finrank_snd_eq_degreeOf, same_H, same_H,
      hH.degreeOf_add_le_finrank_add, deg_le]

  have : IsTame κ t' := .of_not_dvd κ <| Nat.not_dvd_of_pos_of_lt (Nat.factorial_pos _) <|
    (Nat.factorial_le (le_of_add_le_left deg_le')).trans_lt large
  have dt' : diff κ t' ≠ 0 := model.transcendental.diff_ne_zero
  have hP' : IsIrreducibleEquation (P.map φ) t' (derivation κ t' s') :=
    ⟨P_irreducible, model.transcendental, (vanishes_iff φ model.1 dt').2 (reduce_dvd κ φ)⟩
  refine ⟨L', _, _, ‹_›, t', s', model.1, dt', deg_le', ?_⟩
  rwa [lt_finrank_iff model.1 hP', same_H, same_H, same_P, same_P, ← lt_finrank_iff hH hP]

end PlaneModel
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H37Cover
section
/-
SPDX-License-Identifier: Apache-2.0
Plane high-genus finiteness. Independent connecting argument for the
effective Mordell bound of lsernau/abc-lean, Luke Sernau, commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, after Alpöge et al. with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Uses the verified PlaneHighDecision results by the Goldbach contributors.
The entry file includes the complete notices and Apache 2.0 license.
-/

namespace PlaneHighPort

open Curve IntermediateField

-- Pole orders 2 and 3 are both available, including in genus zero.
theorem cover_of_small_genus {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsFunctionField K F] (hg : genus K F ≤ 1) :
    Covered K F := by
  obtain ⟨P⟩ : Nonempty (Place K F) := inferInstance
  have h2 := Place.mem_poleOrders_of_le (k := 2) P.deg_eq_one (by omega)
  have h3 := Place.mem_poleOrders_of_le (k := 3) P.deg_eq_one (by omega)
  obtain ⟨x, hx⟩ := Place.exists_isMonic P.deg_eq_one P.ord_uniformizer h2
  obtain ⟨y, hy⟩ := Place.exists_isMonic P.deg_eq_one P.ord_uniformizer h3
  have coprime : Nat.Coprime 2 3 := by decide
  obtain ⟨c, hc⟩ := hx.exists_isWeierstrassPair P.deg_eq_one (by decide) hy (by decide) coprime
  exact pair_cover (c := c) hc.isRoot (hx.transcendental (by decide))
    (hx.adjoin_eq_top P.deg_eq_one hy coprime)

end PlaneHighPort
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H33SmallModel
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Mordell/SmallModel.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Curve IntermediateField Module Size WithZero Set

namespace PlaneModel

variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]
  {m : ℕ} {t s : Ω} (ht : Transcendental k t)
  (ramified : (finrank k⟮t⟯ Ω : ℤ) < m * (2 * genus k Ω - 2 + (poles k t).support.card))
include ht ramified

theorem lt_finrank_derivation_pow [IsFunctionField k Ω] (hs : Transcendental k s)
    (simple : ∀ P : Place k Ω, -1 ≤ P.ord s)
    (coordinate : ∀ P : Place k Ω, P.ordForm (diff k t) ≠ 0 →
      P.ord s = 0 ∧ P.ordForm (diff k s) = 0) :
    (m + 1) * (finrank k⟮t⟯ Ω + finrank k⟮s ^ m⟯ Ω) < m * finrank k⟮derivation k t (s ^ m)⟯ Ω := by
  have hm : 0 < m := by grind
  have dt := ht.diff_ne_zero
  have ds := hs.diff_ne_zero

  let ψ := derivation k t (s ^ m)
  have order (P : Place k Ω) :
      P.ord ψ = (m - 1) * P.ord s + (P.ordForm (diff k s) - P.ordForm (diff k t)) := by
    have ψ_eq : ψ = (m : k) • (s ^ (m - 1) * derivation k t s) := by simp [ψ, Algebra.smul_def]
    rw [ψ_eq, P.ord_smul (by simpa using hm.ne'), ← P.ord_derivation dt ds]
    simp [P.1.ord_mul, hs.ne_zero, derivation_ne_zero dt ds, hm]

  have le : (divForm (diff k t))⁺ + (m + 1) • poles k s ≤ poles k ψ := by
    intro P
    simp only [Finsupp.add_apply, Finsupp.smul_apply, posPart_def, poles_apply]
    by_cases pole : P.ord s = -1
    ·
      have dt_order : P.ordForm (diff k t) = 0 := by grind [coordinate P]
      simp [order, pole, dt_order, P.ordForm_diff_of_ord_ne_zero]
      omega
    ·
      have regular : 0 ≤ P.ord s := by grind [simple P]
      simp [order, regular]
      grind [coordinate P]

  have count : 2 * genus k Ω - 2 + (poles k t).support.card + finrank k⟮t⟯ Ω +
      (m + 1) * finrank k⟮s⟯ Ω ≤ (finrank k⟮ψ⟯ Ω : ℤ) := by
    simpa [riemann_hurwitz ht, deg_poles_eq_finrank, add_right_comm] using Divisor.deg_mono le
  rw [finrank_adjoin_pow]
  zify
  grw [← count]
  linarith

theorem exists_isOrbifoldHyperbolic {G : MvPolynomial (Fin 2) k} {x y : Ω} {δ D : ℕ} {S : Set k}
    (model : IsPlaneModel G x y) (degree_le : G.totalDegree ≤ δ)
    (hG : G ∈ smallPolysOver (7 * δ) S (Fin 2))
    (t_mem : t ∈ smallFractions (7 * δ) (planeGenerators S x y)) (hD : (15 * δ * m) ^ 24 ≤ D) :
    ∃ s ∈ smallFractions D (planeGenerators S x y),
      ∃ N, (8 * (m * N)) ^ 3 ≤ D ∧ ∃ H ∈ smallPolysOver (D ^ 33) S (Fin 2),
        IsOrbifoldHyperbolic N m H ∧ H.aeval ![t, s ^ m] = 0 := by
  have := model.isFunctionField

  have card_le : (divForm (diff k t)).support.card ≤ (7 * δ) ^ 2 :=
    (card_support_divForm_diff_le model degree_le ht t_mem).trans (by nlinarith)
  obtain ⟨v, v_mem, dv, v_coordinate⟩ := exists_small_forall_localCoordinate model hG card_le
  obtain ⟨s, s_mem, hs, simple, -, s_coordinate⟩ :=
    exists_small_simplePoles model (by omega) dv v_mem card_le

  have slope : (m + 1) * (finrank k⟮t⟯ Ω + finrank k⟮s ^ m⟯ Ω) <
      m * finrank k⟮derivation k t (s ^ m)⟯ Ω := lt_finrank_derivation_pow ht ramified hs simple
    (by simpa using fun P hP ↦ s_coordinate P hP (v_coordinate P hP))

  have δ_pos := model.totalDegree_pos.trans_le degree_le
  have le_pow : 7 * δ ≤ (7 * δ) ^ 7 := Nat.le_self_pow (by simp) _
  replace s_mem : s ∈ smallFractions (66 * (7 * δ) ^ 7) (planeGenerators S x y) :=
    smallFractions_mono (by omega) subset_rfl s_mem

  have hm : 0 < m := by grind
  set e := m * (66 * (7 * δ) ^ 7)
  have s_le : 66 * (7 * δ) ^ 7 ≤ e := Nat.le_mul_of_pos_left _ hm
  have G_le : 7 * δ ≤ e := by omega
  have power : s ^ m ∈ smallFractions e (planeGenerators S x y) :=
    pow_mem_smallFractions s_mem m
  replace t_mem := smallFractions_mono G_le subset_rfl t_mem

  have deg_add_le : finrank k⟮t⟯ Ω + finrank k⟮s ^ m⟯ Ω ≤ e * (4 * δ) := by
    grw [model.finrank_le_of_mem_smallFractions t_mem,
      model.finrank_le_of_mem_smallFractions power, degree_le]
    lia

  have base : 8 * (m * (e * (4 * δ))) ≤ (15 * δ * m) ^ 8 :=
    calc _ = 8 * (4 * 66 * 7 ^ 7) * δ ^ 8 * m ^ 2 := by ring
      _ ≤ _ := by rw [mul_pow, mul_pow]; gcongr <;> omega
  have large : (8 * (m * (e * (4 * δ)))) ^ 3 ≤ D :=
    (Nat.pow_le_pow_left base 3).trans ((pow_mul ..).symm.trans_le hD)

  obtain ⟨H, H_mem, equation⟩ := model.exists_small_isIrreducibleEquation
    (smallPolysOver_mono G_le subset_rfl hG) t_mem power ht
  have e_le : 2 * e ≤ D := by
    grw [← large, ← Nat.le_self_pow three_ne_zero]
    nlinarith only [mul_pos hm δ_pos]

  have hyperbolic : IsOrbifoldHyperbolic (e * (4 * δ)) m H :=
    ⟨Ω, _, _, ‹_›, t, s ^ m, equation, ht.diff_ne_zero, deg_add_le, slope⟩
  exact ⟨s, smallFractions_mono (by omega) subset_rfl s_mem, _, large, H,
    smallPolysOver_mono (by gcongr) subset_rfl H_mem, hyperbolic, equation.aeval_eq_zero⟩

end PlaneModel
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H34VanishingChain
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Mordell/VanishingChain.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open MvPolynomial WittJet WittVanishing Valuation
open WittVector (ghostComponent)
open Real (log)


namespace PlaneModel

variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S] [Algebra (AlgebraicClosure (ZMod p)) S]
  {N m k d n : ℕ} {z : Fin 2 → WittVector p S}

theorem jetFunctions_le {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    {𝒜 : M → Submodule (AlgebraicClosure (ZMod p)) S} [SetLike.GradedMonoid 𝒜] (mono : Monotone 𝒜) {μ : M} (nonneg : 0 ≤ μ)
    (head : ∀ l, (z l).coeff 0 ∈ 𝒜 μ) (jet : ∀ l, (z l).coeff 1 ∈ 𝒜 ((p + p / m + 1) • μ)) :
    jetFunctions (AlgebraicClosure (ZMod p)) m z n ≤ 𝒜 (n • μ) := by

  rintro _ ⟨u, hu, rfl⟩
  have scaled : u ∈ weightLE (AlgebraicClosure (ZMod p)) (Sum.elim (fun _ ↦ μ) fun _ ↦ (p + p / m + 1) • μ) (n • μ) :=
    weightLE_le_weightLE_nsmul nonneg (by simp [jetWeight]) hu
  exact aeval_mem_of_mem_weightLE 𝒜 mono (Sum.forall.2 ⟨head, jet⟩) scaled

section Point

variable [CharP S p] {v : Valuation S NNReal} {w u ρ : WittVector p S}
  {a b ν : ℝ} (unit : w * u = 1) (hw : v.WittSizeLE (AlgebraicClosure (ZMod p)) 2 b w)
  (hν : b - log (v (w.coeff 0)) = ν)
include unit hw hν

theorem jetFunctions_le_ball (hm : 1 ≤ m) (hz : ∀ l, v.WittSizeLE (AlgebraicClosure (ZMod p)) 2 (m * b) (w ^ m * z l)) :
    jetFunctions (AlgebraicClosure (ZMod p)) m z n ≤ v.ball (AlgebraicClosure (ZMod p)) (n * (m * ν)) := by

  have ne : v (w.coeff 0) ≠ 0 := apply_coeff_zero_ne_zero_of_mul_eq_one unit
  have nonneg : 0 ≤ ν := by linarith [log_le_of_mem_ball ne (hw.coeff_zero_mem two_pos)]
  have divide (l) {j : ℕ} (hj : j < 2) : v.WittSizeLE (AlgebraicClosure (ZMod p)) (j + 1) ((m + j) * ν) (z l) := by
    rw [← hν, mul_sub, add_mul _ _ b]
    exact .of_pow_mul le_rfl (fun i hi ↦ hw i (by omega)) ne fun i hi ↦ hz l i (by omega)
  have head (l) : (z l).coeff 0 ∈ v.ball (AlgebraicClosure (ZMod p)) (m * ν) := by simpa using divide l two_pos 0 one_pos
  have jet (l) : (z l).coeff 1 ∈ v.ball (AlgebraicClosure (ZMod p)) (p * (m + 1) * ν) := by
    simpa [mul_assoc] using divide l one_lt_two 1 one_lt_two

  have weight_le : p * (m + 1) * ν ≤ (p + p / m + 1) • (m * ν) := by
    have le : (p * (m + 1) : ℝ) ≤ (p + p / m + 1 : ℕ) * m :=
      mod_cast by linarith [Nat.lt_mul_div_succ p hm]
    grw [le, mul_assoc, nsmul_eq_mul]
  rw [← nsmul_eq_mul]
  exact jetFunctions_le ball_mono (by positivity) head fun l ↦ ball_mono weight_le (jet l)

theorem wittSizeLE_of_inv_pow_mul (hρ : v.WittSizeLE (AlgebraicClosure (ZMod p)) 2 a (u ^ (k + 1) * ρ)) :
    v.WittSizeLE (AlgebraicClosure (ZMod p)) 2 (a + (k + 1) * b - k * ν) ρ := by

  have power : v.WittSizeLE (AlgebraicClosure (ZMod p)) 2 ((k + 1) * log (v (w.coeff 0)) + ν) (w ^ (k + 1)) := by
    simpa [hν, zpow_add_one, pow_succ] using
      WittSizeLE.zpow (u := .mkOfMulEqOne w u unit) hw (k + 1)
  have eq : w ^ (k + 1) * (u ^ (k + 1) * ρ) = ρ := by simp [← mul_assoc, ← mul_pow, unit]
  exact .mono (eq ▸ power.mul hρ) (by rw [← hν]; linarith)

end Point

variable {x : Option (Fin 2) ⊕ Unit → WittVector p S}

variable (N m k) in

abbrev coneCharts (G : MvPolynomial (Fin 2) R) (β : ℝ) : ChartFamily R (Option (Fin 2) ⊕ Unit) where
  ChartIndex := Option (Fin 2)
  CoordIndex := Option (Fin 2) ⊕ Unit
  coord _

    | .inl none => .X (.inl none)

    | .inl (some l) => .X (.inl none) ^ m * .X (.inl l)

    | .inr _ => .X (.inr ()) ^ (k + 1) * G.rename (.inl ∘ some)
  coordWeight
    | .inl none => β
    | .inl (some _) => m * β
    | .inr _ => -((k + 1) * β)

  multiplier c := c.elim 1 (fun l ↦ .X (.inl l)) ^ (4 * N)
  γ := (4 * N * m - 2 / k) * β

variable (N m k) in

abbrev coneAtlas (G : MvPolynomial (Fin 2) R) (β : ℝ) : Atlas R (Option (Fin 2)) Unit where
  J := Unit
  den _ := .X none
  chartFamily _ := coneCharts N m k G β

theorem clearsPoles_coneCharts [CharP S p] {G : MvPolynomial (Fin 2) R} {σ : R →+* WittVector p (AlgebraicClosure (ZMod p))}
    {ρ : WittVector p S} {y : S} {κ : ℕ} (thick : 8 * (m * N) * p ≤ k * κ) (κ_le : κ ≤ p)
    (hn : n * m ≤ (4 * N * m - 2 / k : ℝ) * p) {β : ℝ}
    (hd : n * m + p * (k + 2) ≤ d * p) (hβ : 0 ≤ β) (hm : 1 ≤ m) (hz : z = x ∘ .inl ∘ some)
    (hρ : ρ = WittJet.valueAt z (G.map σ)) (unit : x (.inl none) * x (.inr ()) = 1)
    (vanishes : VanishesAtInfinity (jetFunctions (AlgebraicClosure (ZMod p)) m z) (z · |>.coeff 0) (ρ.coeff 1)
      (ρ.coeff 0 ^ κ) n (p * (4 * N)) y)
    (v : Valuation S NNReal) :
    (coneCharts N m k G β).ClearsPoles 2 d σ x v (((x (.inl none)).coeff 0 ^ m) ^ n * y) := by

  intro o α hα e he size
  let φ : MvPolynomial (Fin 2) (AlgebraicClosure (ZMod p)) := o.elim 1 X ^ (p * (4 * N))
  set w := x (.inl none)
  let b := aeval (z · |>.coeff 0) φ
  have multiplier_eq : ghostComponent 1
      (((coneCharts N m k G β).multiplier o).eval₂ (baseChange S σ) x) = b := by
    cases o <;> simp [b, φ, hz, WittVector.ghostComponent_eq_pow 1 (x _), ← pow_mul]
  suffices (w.coeff 0 ^ m) ^ n * (b * y) ∈
      v.ball (AlgebraicClosure (ZMod p)) ((α * ((4 * N * m - 2 / k) * β) + d * e) * p) by
    simpa only [Nat.add_one_sub_one, multiplier_eq, pow_one, mul_left_comm b] using this

  have w_le : v.WittSizeLE (AlgebraicClosure (ZMod p)) 2 (α * β + e) w := by simpa using size (.inl none)
  have z_le (l : Fin 2) : v.WittSizeLE (AlgebraicClosure (ZMod p)) 2 (α * (m * β) + e) (w ^ m * z l) := by
    simpa [hz] using size (.inl l)
  have ρ_le : v.WittSizeLE (AlgebraicClosure (ZMod p)) 2 (α * -((k + 1) * β) + e) (x (.inr ()) ^ (k + 1) * ρ) := by
    simpa [hρ, hz, eval₂_rename, eval₂_map] using size (.inr ())

  let ν := α * β + e - log (v (w.coeff 0))
  let a := (k + 2) * e
  have ν_nonneg : 0 ≤ ν := sub_nonneg.2 (w_le.log_le (by positivity))
  have poles (i) : jetFunctions (AlgebraicClosure (ZMod p)) m z i ≤ v.ball (AlgebraicClosure (ZMod p)) (i * (m * ν)) :=
    jetFunctions_le_ball unit w_le rfl hm fun l ↦
      (z_le l).mono (by linarith [le_mul_of_one_le_left he (Nat.one_le_cast.2 hm)])
  have zero : v.WittSizeLE (AlgebraicClosure (ZMod p)) 2 (a - k * ν) ρ :=
    (wittSizeLE_of_inv_pow_mul unit w_le rfl ρ_le).mono (by linarith)

  let c := n * (m * ν) + p * a
  obtain ⟨r, hr, q, hq, light : b * y - ρ.coeff 1 * r - ρ.coeff 0 ^ κ * q ∈ jetFunctions (AlgebraicClosure (ZMod p)) m z n⟩ :=
    vanishes φ (by cases o <;> simp [φ])
  have cancel {i : ℕ} {f g : S} (le_i : κ ≤ i) (i_le : i ≤ p) (hf : f ∈ v.ball (AlgebraicClosure (ZMod p)) (i * (a - k * ν)))
      (hg : g ∈ jetFunctions (AlgebraicClosure (ZMod p)) m z (2 * (p * (4 * N)))) : f * g ∈ v.ball (AlgebraicClosure (ZMod p)) c := by
    refine ball_mono ?_ (mul_mem_ball hf (poles _ hg))
    calc _ = i * a + ((8 * (m * N) * p : ℕ) - (k * i : ℕ)) * ν := by
          push_cast
          ring
      _ ≤ p * a := by grw [thick, le_i, sub_self, zero_mul, add_zero, i_le]
      _ ≤ c := le_add_of_nonneg_left (by positivity)
  have first : ρ.coeff 1 * r ∈ v.ball (AlgebraicClosure (ZMod p)) c :=
    cancel (i := p) κ_le le_rfl (by simpa using zero 1 one_lt_two) hr
  have second : ρ.coeff 0 ^ κ * q ∈ v.ball (AlgebraicClosure (ZMod p)) c :=
    cancel (i := κ) le_rfl κ_le (pow_mem_ball (zero.coeff_zero_mem two_pos) κ) hq
  have rest : b * y - ρ.coeff 1 * r - ρ.coeff 0 ^ κ * q ∈ v.ball (AlgebraicClosure (ZMod p)) c :=
    ball_mono (le_add_of_nonneg_right (by positivity)) (poles n light)
  have y_mem : b * y ∈ v.ball (AlgebraicClosure (ZMod p)) c := by simpa using add_mem (add_mem rest second) first

  have w_mem : (w.coeff 0 ^ m) ^ n ∈ v.ball (AlgebraicClosure (ZMod p)) (n * (m * log (v (w.coeff 0)))) :=
    pow_mem_ball (pow_mem_ball (mem_ball_log _) m) n
  refine ball_mono ?_ (mul_mem_ball w_mem y_mem)
  calc n * (m * log (v (w.coeff 0))) + c = n * m * (α * β) + (n * m + p * (k + 2) : ℕ) * e := by
        push_cast
        ring
    _ ≤ (4 * N * m - 2 / k) * p * (α * β) + (d * p : ℕ) * e := by grw [hn, hd]
    _ = _ := by
        push_cast
        ring

theorem jetFunctions_le_valuesWeightLE :
    jetFunctions (AlgebraicClosure (ZMod p)) m (x ∘ .inl ∘ some) n ≤ valuesWeightLE 2 x n := by
  have isobaric := isIsobaricBelow_valuesWeightLE 2 x
  simpa using jetFunctions_le (z := x ∘ .inl ∘ some) valuesWeightLE_mono zero_le_one
    (fun l ↦ isobaric _ 0 two_pos)
    fun l ↦ valuesWeightLE_mono (by simp [add_assoc]) (isobaric _ 1 one_lt_two)

theorem vanishingChain_prime_le {G : MvPolynomial (Fin 2) R} {β : ℝ}
    (𝒯 : (coneAtlas N m k G β).VanishingChain 2 1 d)
    (hyperbolic : IsOrbifoldHyperbolic N m ((G.map 𝒯.σ).map WittVector.constantCoeff))
    (hG : G.totalDegree ≤ N) (hk : 160 * (m * N) ^ 3 ≤ k) (hd : 2 * k ≤ d) (hβ : 0 ≤ β) :
    𝒯.p ≤ k := by

  by_contra! hp
  have hm := hyperbolic.one_le
  have hN := hyperbolic.pos
  set a := m * N with ha
  have a_pos : 0 < a := mul_pos hm hN
  have le_k : 8 * a ≤ k := by linarith [Nat.le_self_pow three_ne_zero a]
  let z := 𝒯.x ∘ .inl ∘ some

  let κ := 𝒯.p / (10 * a ^ 2)
  have κ_pos : 0 < κ := Nat.div_pos (by nlinarith) (by positivity)
  have κ_le : κ ≤ 𝒯.p := Nat.div_le_self ..
  have thick := calc 8 * a * 𝒯.p
    _ ≤ 8 * a * (10 * a ^ 2 * (κ + 1)) := by grw [← Nat.lt_mul_div_succ _ (by positivity)]
    _ ≤ 160 * a ^ 3 * κ := by nlinarith [pow_pos a_pos 3]
    _ ≤ k * κ := by gcongr
  obtain ⟨n, sum_eq⟩ : ∃ n, n + κ = 𝒯.p * (4 * N) := ⟨_, Nat.sub_add_cancel (by nlinarith)⟩
  obtain ⟨y, hy, value_ne : 𝒯.π y ≠ 0, vanishes⟩ :=
    hyperbolic.exists_auxiliaryFunction ((totalDegree_map_le ..).trans hG) κ_pos
      (Nat.mul_div_le ..) sum_eq z 𝒯.π

  let w := (𝒯.x (.inl none)).coeff 0
  have room := calc n * m + 𝒯.p * (k + 2)
    _ ≤ (4 * a + (k + 2)) * 𝒯.p := by nlinarith
    _ ≤ d * 𝒯.p := Nat.mul_le_mul_right _ (by omega)
  have degree_le : n * m + n ≤ d * 𝒯.p := by nlinarith [Nat.le_mul_of_pos_left N hm]
  have mem : (w ^ m) ^ n * y ∈ valuesDegreeLE 2 d 𝒯.x :=
    valuesWeightLE_mono (by simpa using degree_le) <| SetLike.mul_mem_graded
      (SetLike.pow_mem_graded n <| SetLike.pow_mem_graded m <|
        isIsobaricBelow_valuesWeightLE 2 𝒯.x _ 0 two_pos)
      (jetFunctions_le_valuesWeightLE hy)

  have n_le : n * m ≤ (4 * N * m - 2 / k : ℝ) * 𝒯.p := by
    have le : 2 * 𝒯.p ≤ κ * m * k :=
      calc _ ≤ 8 * a * 𝒯.p := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by grw [thick, ← hm, mul_one, mul_comm]
    have div_le : (2 * 𝒯.p / k : ℝ) ≤ κ * m :=
      div_le_of_le_mul₀ k.cast_nonneg (by positivity) (mod_cast le)
    rify at sum_eq
    linear_combination m * sum_eq + div_le

  have unit : 𝒯.x (.inl none) * 𝒯.x (.inr ()) = 1 := by simpa using 𝒯.isPoint ()
  have clears (V : BoundedValuation 2 𝒯.x) :
      (coneCharts N m k G β).ClearsPoles 2 d 𝒯.σ 𝒯.x V.v ((w ^ m) ^ n * y) :=
    clearsPoles_coneCharts thick κ_le n_le room hβ hm rfl rfl unit vanishes V.v
  have zero : 𝒯.π ((w ^ m) ^ n * y) = 0 := (𝒯.cleared () 0 _ mem fun V _ ↦ clears V).2 one_pos
  have isUnit : IsUnit w := (IsUnit.of_mul_eq_one _ unit).map WittVector.constantCoeff
  simp [value_ne, (isUnit.map 𝒯.π).ne_zero] at zero

end PlaneModel
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H38Boundary
section
/-
SPDX-License-Identifier: Apache-2.0
Plane high-genus finiteness. Independent connecting argument for the
effective Mordell bound of lsernau/abc-lean, Luke Sernau, commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, after Alpöge et al. with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Uses the verified PlaneHighDecision results by the Goldbach contributors.
The entry file includes the complete notices and Apache 2.0 license.
-/

namespace PlaneHighPort

open MvPolynomial Curve
open Conjectures.CenterManuscripts.PlaneHighAux

def NoCover (K : Type) [Field K] (P : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ E : WeierstrassCurve K, ∀ [_h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
    aeval ![x, y] P = 0 → IsAlgebraic K x ∧ IsAlgebraic K y

theorem send_point {F L : Type} [CommSemiring F] [CommSemiring L] [Algebra ℤ F] [Algebra ℤ L] (φ : F →+* L)
    {P : MvPolynomial (Fin 2) ℤ} {x y : F} (h : aeval ![x, y] P = 0) :
    aeval ![φ x, φ y] P = 0 := by
  have eq := congrArg φ h
  have e : (fun i ↦ φ (![x, y] i)) = ![φ x, φ y] := by
    funext i
    fin_cases i <;> rfl
  rw [map_zero, map_aeval, RingHom.ext_int (φ.comp (algebraMap ℤ F)) (algebraMap ℤ L), e] at eq
  exact eq

-- If P stops depending on its second argument, a single rational solution would
-- give a solution with a transcendental second coordinate on an elliptic curve.
theorem uses_second {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
    {P : MvPolynomial (Fin 2) ℤ} (no : NoCover K P)
    {x y : ℚ} (h : aeval ![x, y] P = 0) :
    (P.map (algebraMap ℤ K)).degreeOf 1 ≠ 0 := by
  intro hy
  let E := SimplePole.shortCurve (-1 : K) 0
  have hE : E.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    simp only [E, SimplePole.shortCurve, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  let φ : ℚ →+* E.toAffine.FunctionField :=
    (algebraMap K E.toAffine.FunctionField).comp (algebraMap ℚ K)
  have same : aeval ![φ x, U E.toAffine] P = aeval ![φ x, φ y] P := by
    rw [← aeval_map_algebraMap K _ P, ← aeval_map_algebraMap K ![φ x, φ y] P,
      aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
    refine eval₂Hom_congr' rfl ?_ rfl
    intro i hi _
    fin_cases i
    · rfl
    · exact False.elim ((mem_vars_iff_degreeOf_ne_zero.mp hi) hy)
  have hz := same.trans (send_point φ h)
  exact trU E.toAffine (no E (φ x) (U E.toAffine) hz).2

theorem genus_lower {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] {x y : F} {P : MvPolynomial (Fin 2) ℤ}
    (no : NoCover K P) (model : IsPlaneModel (P.map (algebraMap ℤ K)) x y) :
    2 ≤ genus K F := by
  have := model.isFunctionField
  by_contra! small
  obtain ⟨E, hE, ⟨φ⟩⟩ := cover_of_small_genus (K := K) (F := F) (by omega)
  have eq : aeval ![x, y] P = 0 := by
    rw [← aeval_map_algebraMap K _ P]
    exact model.aeval_eq_zero
  have ha := no E (φ x) (φ y) (send_point φ.toRingHom eq)
  exact model.transcendental ((isAlgebraic_algHom_iff φ φ.injective).mp ha.1)

end PlaneHighPort
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H29Height
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Mordell/Height.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open NumberField IsDedekindDomain Module Real WittVanishing Size


namespace PlaneModel

variable {F : Type} [Field F] [NumberField F] {D N m k : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
  {z : Fin 2 → F} {Λ β : ℝ} {S : Set (HeightOneSpectrum (𝓞 F))}

variable (F) in

def fieldErrorOfDegree (D : ℕ) : ℝ :=
  D ^ 2 ^ 45 * (1 + log (finrank ℚ F)) ^ (2 ^ 21 * 2) + log (rootDiscr F)

theorem logDegreeRootDiscr_le_fieldErrorOfDegree (hD : 8 ≤ D) :
    logDegreeRootDiscr F ≤ fieldErrorOfDegree F D := by
  grw [fieldErrorOfDegree, ← le_self_pow₀ (one_le_one_add_log_finrank F) (by norm_num),
    ← le_self_pow₀ (mod_cast by omega) (by norm_num), ← hD]
  rfl

omit [NumberField F] in

theorem coneAtlas_sizeLE (hm : m < D) (hk : k + 4 * N < D) {C}
    (hG : G ∈ smallPolysOver (4 * N) C (Fin 2)) : (coneAtlas N m k G β).SizeLE D C where

  den _ := smallPolysOver_mono hm.pos subset_rfl (X_mem_smallPolysOver _)
  coord

    | _, _, .inl none => smallPolysOver_mono hm.pos subset_rfl (X_mem_smallPolysOver _)

    | _, _, .inl (some _) => smallPolysOver_mono hm subset_rfl <|
        mul_mem_smallPolyValues_add (X_pow_mem_smallPolysOver _ m) (X_mem_smallPolysOver _)

    | _, _, .inr _ => smallPolysOver_mono (show k + 1 + 4 * N ≤ D by omega) subset_rfl <|
        mul_mem_smallPolyValues_add (X_pow_mem_smallPolysOver ..) (rename_mem_smallPolysOver hG _)
  mult

    | _, none => by simpa using! one_mem_smallPolyValues
    | _, some _ => smallPolysOver_mono (show 4 * N ≤ D by omega) subset_rfl <|
        X_pow_mem_smallPolysOver ..

theorem inVanishingRange (hD : 2 ^ 9 ≤ D) (hN : N + 2 ≤ D) (hΛ : fieldErrorOfDegree F D ≤ Λ) {H : ℝ}
    (hH : D ^ (7 * 10 ^ 6) * Λ ≤ H) :
    InVanishingRange (.top F) 25 1 2 D ((N + 1) ^ 2 * Λ + logDegreeRootDiscr F) H := by

  have field_le : logDegreeRootDiscr F ≤ Λ :=
    (logDegreeRootDiscr_le_fieldErrorOfDegree (by omega)).trans hΛ
  have field_nonneg : 0 ≤ logDegreeRootDiscr F := zero_le_one.trans (one_le_logDegreeRootDiscr F)
  have nonneg : 0 ≤ Λ := field_nonneg.trans field_le
  have one_le : (1 : ℝ) ≤ D := mod_cast by omega

  have sum_le : (N + 1) ^ 2 * Λ + logDegreeRootDiscr F + logDegreeRootDiscr F ≤ D ^ 2 * Λ := by
    grw [field_le, ← hN, ← add_one_mul, ← add_one_mul]
    gcongr
    exact mod_cast by lia
  have small : D ^ (2 ^ 13 * ((1 + 3) ^ 2 * 25 * 2)) *
      ((N + 1) ^ 2 * Λ + logDegreeRootDiscr F + logDegreeRootDiscr F) ≤ H := by
    grw [sum_le, ← mul_assoc, ← pow_add, ← hH]
    gcongr
    norm_num

  have large : D ^ (2 ^ 35 * ((1 + 3) ^ 2 * 25 * 2)) * (1 + log (finrank ℚ F)) ^ (2 ^ 21 * 2) ≤ H :=
    calc _ ≤ D ^ 2 ^ 45 * (1 + log (finrank ℚ F)) ^ (2 ^ 21 * 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le (by norm_num)) (by positivity)
      _ ≤ Λ := by grw [← hΛ, fieldErrorOfDegree, ← log_rootDiscr_nonneg F, add_zero]
      _ ≤ D ^ (7 * 10 ^ 6) * Λ := le_mul_of_one_le_left nonneg (one_le_pow₀ one_le)
      _ ≤ H := hH
  exact inVanishingRange_top two_pos (by omega) ⟨by omega, by omega⟩ (by positivity) large small

theorem inv_mul_log_iSup_mem_valueGroup (hm : m ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (dvd : ∀ l, v.ord (z l) < 0 → (m : ℤ) ∣ v.ord (z l)) :
    (m : ℝ)⁻¹ * log (⨆ o : Option (Fin 2), (Place.finite v).abs (o.elim 1 z)) ∈
      (Place.finite v).valueGroup := by

  obtain ⟨l, largest⟩ : ∃ l, (Place.finite v).abs (z l) = ⨆ l, (Place.finite v).abs (z l) :=
    exists_eq_ciSup_of_finite
  obtain ⟨k, order⟩ : (m : ℤ) ∣ (-v.ord (z l))⁺ := by
    obtain pole | regular := lt_or_ge (v.ord (z l)) 0
    · simpa [pole.le] using dvd l pole
    · simp [regular]
  rw [AbsoluteValue.log_iSup_elim_one, ← largest, Place.posLog_abs_finite, order]
  simp [mul_assoc, hm, Place.valueGroup]

omit [NumberField F] in

theorem abs_weight_coneCharts_le (hm : 1 ≤ m) (hN : 1 ≤ N) (hk : 4 * N * m ≤ k) (hD : k < D)
    (hβ : 0 ≤ β) : (∀ l, |(coneCharts N m k G β).coordWeight l| ≤ D * β) ∧
      |(coneCharts N m k G β).γ| ≤ D * β := by

  obtain ⟨two_le, m_le⟩ : 2 ≤ 4 * N * m ∧ m ≤ 4 * N * m := by
    constructor <;> nlinarith only [hm, hN]
  have bound {a : ℝ} (nonneg : 0 ≤ a) (le : a ≤ D) : |a * β| ≤ D * β := by
    grw [abs_of_nonneg (by positivity), le]
  have saving_le : (2 / k : ℝ) ≤ 4 * N * m :=
    (div_le_self zero_le_two (mod_cast by omega)).trans (mod_cast two_le)
  refine ⟨?_, bound (sub_nonneg.2 saving_le)
    ((sub_le_self _ (by positivity)).trans (mod_cast by omega))⟩
  exact fun
    | .inl none => show |β| ≤ D * β by simpa using bound zero_le_one (mod_cast by omega)
    | .inl (some _) => bound m.cast_nonneg (mod_cast by omega)
    | .inr _ => (abs_neg _).trans_le (bound (by positivity) (mod_cast hD))

theorem exists_hasLargeMultipliers_coneAtlas (hm : 1 ≤ m) (hN : 1 ≤ N) (hk : 4 * N * m ≤ k)
    (hD : k < D) (hS : S.Finite) (dvd : ∀ v ∉ S, ∀ l, v.ord (z l) < 0 → (m : ℤ) ∣ v.ord (z l))
    (field_le : truncatedCount S + logDegreeRootDiscr F ≤ Λ)
    (large : D ^ 3 * Λ ≤ affineAbsLogHeight z) (root : G.aeval z = 0) :
    ∃ β ≥ 0, affineAbsLogHeight z ≤ D * β ∧
      ∃ x, (coneAtlas N m k G β).HasLargeMultipliers (.top F) (D * β) (D * β / D ^ 2) x := by

  have m_le : m ≤ 4 * N * m := Nat.le_mul_of_pos_left m (by omega)
  set h := affineAbsLogHeight z
  have h_nonneg : 0 ≤ h := affineAbsLogHeight_nonneg z
  have nonneg : 0 ≤ Λ := by linarith [truncatedCount_nonneg (S := S), one_le_logDegreeRootDiscr F]
  obtain ⟨β, hβ : 0 ≤ β, β_eq⟩ : ∃ β ≥ 0, m * β = h + m * Λ :=
    ⟨_, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  have h_le : h ≤ m * β := β_eq ▸ le_add_of_nonneg_right (by positivity)
  have h_le_bound : h ≤ D * β := by grw [h_le, show m ≤ D by omega]

  have room : h + m * (truncatedCount S + logDegreeRootDiscr F) ≤ m * β := by grw [field_le, β_eq]
  obtain ⟨w, hw, abs_le : ∀ (o : Option (Fin 2)) (v : Place F),
      v.abs (w ^ m * o.elim 1 z) ≤ exp (v.arch * (m * β))⟩ := exists_abs_pow_mul_le (by omega) hS
    (fun v hv ↦ inv_mul_log_iSup_mem_valueGroup (by omega) (dvd v hv)) room

  set x : Option (Fin 2) ⊕ Unit → F := Sum.elim (·.elim w z) fun _ ↦ w⁻¹
  let ρ := coneCharts N m k G β
  have w_le (v : Place F) : v.abs w ≤ exp (v.arch * β) :=
    le_of_pow_le_pow_left₀ (Nat.ne_zero_of_lt hm) (exp_nonneg _)
      (by simpa [← exp_nat_mul, mul_left_comm] using abs_le none v)
  have coord_le (c) (v : Place F) :
      ∀ l, v.abs ((ρ.coord c l).aeval x) ≤ exp (v.arch * ρ.coordWeight l)
    | .inl none => by simpa [ρ, x] using w_le v
    | .inl (some l) => by simpa [ρ, x] using abs_le l v
    | .inr _ => by simp [ρ, MvPolynomial.aeval_rename, x, Function.comp_def, root, exp_nonneg]

  have multiplier_eq (o : Option (Fin 2)) : (ρ.multiplier o).aeval x = o.elim 1 z ^ (4 * N) := by
    cases o <;> simp [ρ, x]
  have loss_le := calc 4 * N * m * Λ
    _ ≤ D * Λ := mul_le_mul_of_nonneg_right (mod_cast by omega) nonneg
    _ ≤ D * β / D ^ 2 := (le_div_iff₀' (mod_cast Nat.pow_pos (by omega))).2 (by linarith)
  have surplus := calc D * β / D ^ 2
    _ = β / D := by rw [sq, mul_div_mul_left _ _ (mod_cast hD.ne_zero)]
    _ ≤ β / k := by
      gcongr
      exact mod_cast by omega
  have gain := calc (4 * N * m - 2 / k) * β + D * β / D ^ 2
    _ ≤ (4 * N : ℕ) * h := by
      push_cast
      linear_combination loss_le + 2 * surplus + 4 * N * β_eq
    _ = absLogHeight fun c ↦ (ρ.multiplier c).aeval x := by
      rw [funext multiplier_eq, absLogHeight_pow]
      rfl

  obtain ⟨chart, ne, mean⟩ := exists_absLogHeight_eq_placeAverage
    (fun c ↦ (ρ.multiplier c).aeval x) ⟨none, by simp [ρ]⟩

  obtain ⟨weight_le, γ_le⟩ := abs_weight_coneCharts_le (G := G) hm hN hk hD hβ
  have low : ∀ o, absLogHeight₁ (x (.inl o)) ≤ |ρ.coordWeight (.inl o)|
    | none => absLogHeight₁_le_abs_of_abs_le w_le
    | some l => (absLogHeight₁_le_affineAbsLogHeight z l).trans (h_le.trans (le_abs_self _))
  exact ⟨β, hβ, h_le_bound, x,
    { isPoint := by simp [Atlas.IsPoint, x, hw]
      height_le o := (low o).trans (weight_le _)
      abs_coordWeight_le _ := weight_le
      abs_γ_le _ := γ_le
      exists_chart _ := ⟨chart, fun v l ↦ OrderWithModulus.isNear_top (coord_le _ v l), ne,
        gain.trans_eq mean⟩ }⟩

variable {K : Type} [Field K] [Algebra F K] {E : MvPolynomial (Fin 2) F}
  (hyperbolic : IsOrbifoldHyperbolic N m (E.map (algebraMap F K)))
  (height_le : ∀ e, absLogHeight₁ (E.coeff e) ≤ Λ) (root : E.eval z = 0)
include hyperbolic height_le root

theorem IsOrbifoldHyperbolic.exists_small_integral_model :
    ∃ G ∈ smallPolysOver (4 * N)
        (Subring.logHouseBall ⊤ ((N + 1) ^ 2 * Λ + logDegreeRootDiscr F)) (Fin 2),
      IsOrbifoldHyperbolic N m (G.map (algebraMap (𝓞 F) K)) ∧ G.aeval z = 0 := by

  have degree_le : E.totalDegree ≤ N :=
    E.totalDegree_map_of_injective (algebraMap F K).injective ▸ hyperbolic.totalDegree_le
  have size_le : N * 2 + (1 + N) ≤ 4 * N := by lia [hyperbolic.pos]
  obtain ⟨c, c_ne, small⟩ := exists_C_mul_mem_smallPolysOver degree_le height_le size_le le_rfl
  obtain ⟨G, G_mem, G_eq⟩ := (image_map_smallPolysOver _).ge small

  have map_eq : G.map (algebraMap _ K) = .C (algebraMap F K c) * E.map (algebraMap F K) := by
    simpa [MvPolynomial.map_map] using! congr(($G_eq).map (algebraMap F K))
  have G_root : G.aeval z = 0 := by
    simpa [root, MvPolynomial.eval_map] using! congr(($G_eq).eval z)
  exact ⟨G, G_mem, map_eq ▸ hyperbolic.C_mul (by simpa), G_root⟩

theorem IsOrbifoldHyperbolic.affineAbsLogHeight_le [IsAlgClosed K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (hD : (8 * (m * N)) ^ 3 ≤ D) (hS : S.Finite)
    (hΛ : truncatedCount S + fieldErrorOfDegree F D ≤ Λ)
    (dvd : ∀ v ∉ S, ∀ l, v.ord (z l) < 0 → (m : ℤ) ∣ v.ord (z l)) :
    affineAbsLogHeight z ≤ D ^ (7 * 10 ^ 6) * Λ := by

  have hN := hyperbolic.pos
  have hm := hyperbolic.one_le
  obtain ⟨m_le, N_le, mul_le⟩ : m ≤ m * N ∧ N ≤ m * N ∧ m * N ≤ (m * N) ^ 3 :=
    ⟨Nat.le_mul_of_pos_right m hN, Nat.le_mul_of_pos_left N hm, Nat.le_self_pow three_ne_zero _⟩

  replace hD : 512 * (m * N) ^ 3 ≤ D := by simpa [mul_pow 8] using hD
  refine (le_total _ _).resolve_right
    fun (large : D ^ (7 * 10 ^ 6) * Λ ≤ affineAbsLogHeight z) ↦ ?_
  obtain ⟨G, hG, hyperbolic, root⟩ := hyperbolic.exists_small_integral_model height_le root

  set k := 160 * (m * N) ^ 3 with hk
  have field_le : truncatedCount S + logDegreeRootDiscr F ≤ Λ := by
    grw [logDegreeRootDiscr_le_fieldErrorOfDegree (D := D) (by omega), hΛ]
  have nonneg : 0 ≤ Λ := (absLogHeight₁_nonneg _).trans (height_le 0)
  have cube_le : D ^ 3 * Λ ≤ affineAbsLogHeight z := by
    grw [pow_le_pow_right₀ (mod_cast by omega) (show 3 ≤ 7 * 10 ^ 6 by norm_num), large]
  obtain ⟨β, β_nonneg, h_le, x, gains⟩ := exists_hasLargeMultipliers_coneAtlas (k := k) hm hN
    (by lia) (by omega) hS dvd field_le cube_le root
  let 𝒜 := coneAtlas N m k G β
  let house := (N + 1) ^ 2 * Λ + logDegreeRootDiscr F
  have range : InVanishingRange (.top F) 25 1 2 D house (D * β) :=
    inVanishingRange (by omega) (by omega)
      (hΛ.trans' (le_add_of_nonneg_left truncatedCount_nonneg)) (large.trans h_le)
  have width_le : 𝒜.width ≤ 25 := by simp [𝒜, Atlas.width]
  have size : 𝒜.SizeLE D (Subring.logHouseBall ⊤ house) :=
    coneAtlas_sizeLE (by omega) (by omega) hG

  obtain ⟨p₀, good⟩ := hyperbolic.good_reduction_of_large_prime.exists_forall_of_atTop
  obtain ⟨𝒯, lt : p₀ + k < 𝒯.p⟩ := Atlas.exists_vanishingChain range width_le size gains (p₀ + k)
  have reduced : IsOrbifoldHyperbolic N m ((G.map 𝒯.σ).map WittVector.constantCoeff) := by
    simpa only [MvPolynomial.map_map] using good 𝒯.p (by omega) _ _
  have degree_le : G.totalDegree ≤ N :=
    G.totalDegree_map_of_injective (FaithfulSMul.algebraMap_injective _ K) ▸
      hyperbolic.totalDegree_le

  have degree_large : 2 * k ≤ D ^ 2 := (Nat.le_self_pow two_ne_zero D).trans' (by omega)
  have le : 𝒯.p ≤ k := vanishingChain_prime_le 𝒯 reduced degree_le le_rfl degree_large β_nonneg
  omega

end PlaneModel
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H31PlaneCurve
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Mordell/PlaneCurve.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open NumberField IsDedekindDomain IntermediateField Module Real Curve Size Set


namespace PlaneModel

variable {F : Type} [Field F] [NumberField F] {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
  {i : F →+* k} {D δ m n : ℕ} {Λ : ℝ}

variable {x y t : Ω} {p : Fin 2 → F} {S : Set (HeightOneSpectrum (𝓞 F))} {T : Finset F}

theorem absLogHeight₁_le_pow_mul_of_mem_smallPolyRoots (hD : 2 ≤ D) (card_lt : T.card < D)
    (one_le : 1 ≤ Λ) (height_le : ∀ c ∈ T, absLogHeight₁ c ≤ Λ) {a : F}
    (mem : a ∈ smallPolyRoots ((2 * D) ^ 33) T) : absLogHeight₁ a ≤ D ^ 68 * Λ :=
  calc absLogHeight₁ a ≤ 2 * (2 * D) ^ 33 * (T.card + 1) * Λ :=
        mod_cast absLogHeight₁_le_card_mul_of_mem_smallPolyRoots mem one_le height_le
    _ ≤ D * (D * D) ^ 33 * D * Λ := by gcongr <;> exact mod_cast by omega
    _ = D ^ 68 * Λ := by ring

variable [IsAlgClosed k]

theorem exists_mem_fibre_of_large_height {G : MvPolynomial (Fin 2) k} (model : IsPlaneModel G x y)
    (hG : G ∈ smallPolysOver D (i '' T) (Fin 2)) (card_lt : T.card + 1 < D)
    (one_le : 1 ≤ Λ) (height_le : ∀ c ∈ T, absLogHeight₁ c ≤ Λ) {P : Place k Ω}
    (above : ∀ l, P ∈ fibre k (![x, y] l) (i (p l))) {j : Fin 2}
    (large : ¬absLogHeight₁ (p j) ≤ D ^ 68 * Λ)
    (t_mem : t ∈ smallFractions D (planeGenerators (i '' T) x y)) :
    ∃ a, P ∈ fibre k t (i a) ∧ (absLogHeight₁ a ≤ Λ → t = algebraMap k Ω (i a)) := by

  classical
  have constant {u a} (mem : u ∈ smallFractions D (planeGenerators (i '' T) x y))
      (value : P ∈ fibre k u (i a)) (low : absLogHeight₁ a ≤ Λ) : u = algebraMap k Ω (i a) := by
    by_contra ne
    have root : p j ∈ smallPolyRoots ((2 * D) ^ 33) (insert a T : Finset F) := by
      rw [← map_mem_smallPolyRoots_iff i.injective, Finset.coe_insert, image_insert_eq]
      exact model.mem_smallPolyRoots_of_mem_fibre hG mem (coord_mem_smallFractions (by omega) j)
        value (above j) ne
    exact large <| absLogHeight₁_le_pow_mul_of_mem_smallPolyRoots (by omega)
      ((T.card_insert_le a).trans_lt card_lt) one_le (by simpa using ⟨low, height_le⟩) root

  have value {q} (hq : q ∈ smallPolyValues D (planeGenerators (i '' T) x y)) :
      ∃ a, P ∈ fibre k q (i a) := by
    obtain ⟨_, mem, rfl⟩ := mem_smallPolyValues_iff_exists_aeval.1 hq
    obtain ⟨Q, -, rfl⟩ := (image_map_smallPolysOver i).ge mem
    exact ⟨Q.eval p, Q.map_eval i p ▸ P.aeval_mem_fibre above _⟩

  obtain ⟨_, hr, q, hq, unit, rfl⟩ := id t_mem
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (value hr) (value hq)
  have ne : b ≠ 0 := by
    rintro rfl
    have zero : q = algebraMap k Ω (i 0) :=
      constant (mem_smallFractions_of_mem_smallPolyValues hq) hb (by grind [absLogHeight₁_zero])
    exact unit.ne_zero (by simpa using zero)
  have quotient : P ∈ fibre k t (i (b⁻¹ * a)) := by
    simpa [unit.ne_zero] using mul_mem_fibre (inv_mem_fibre hb (by simpa)) ha
  exact ⟨_, quotient, constant t_mem quotient⟩

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] {H : ℝ} {G : MvPolynomial (Fin 2) F}
  (hG : IsPlaneModel (G.map i) x y) (degree_le : G.totalDegree ≤ δ)
  (height_le : ∀ e, absLogHeight₁ (G.coeff e) ≤ H)
include degree_le

omit [NumberField F] in

theorem card_coeffs_le : G.coeffs.card ≤ (δ + 1) ^ 2 := by
  classical
  exact Finset.card_image_le.trans (G.card_support_le_pow_of_totalDegree_le degree_le)

include hG height_le

theorem absLogHeight₁_le_of_finrank_lt (hp : G.eval p = 0) (ht : Transcendental k t)
    (ramified : (finrank k⟮t⟯ Ω : ℤ) < m * (2 * genus k Ω - 2 + (poles k t).support.card))
    (t_mem : t ∈ smallFractions (7 * δ) (planeGenerators (i '' G.coeffs) x y)) (hS : S.Finite)
    (dvd : ∀ P, (∀ l, P ∈ fibre k (![x, y] l) (i (p l))) → ∀ a, P ∈ fibre k t (i a) →
      ∀ v ∉ S, v.ord a < 0 → (m : ℤ) ∣ v.ord a) (j : Fin 2) :
    absLogHeight₁ (p j) ≤
      (15 * δ * m : ℕ) ^ (2 * 10 ^ 8) * (H + truncatedCount S + log (rootDiscr F)) +
        ((15 * δ * m : ℕ) * (1 + log (finrank ℚ F))) ^ 10 ^ 15 := by

  obtain ⟨D, hD⟩ : ∃ D, D = (15 * δ * m) ^ 24 := exists_eq
  have degree_le' := (G.totalDegree_map_of_injective i.injective).trans_le degree_le
  have δ_pos := hG.totalDegree_pos.trans_le degree_le'
  have G_mem : G.map i ∈ smallPolysOver (7 * δ) (i '' G.coeffs) (Fin 2) :=
    smallPolysOver_mono le_rfl (G.coe_coeffs_map i)
      (mem_smallPolysOver_coeffs degree_le' (show δ * 2 + (1 + δ) ≤ 7 * δ by omega))
  obtain ⟨s, s_mem, N, N_le, E', E'_mem, hyperbolic, equation : E'.aeval ![t, s ^ m] = 0⟩ :=
    exists_isOrbifoldHyperbolic ht ramified hG degree_le' G_mem t_mem hD.ge
  obtain ⟨E, E_mem, rfl⟩ := (image_map_smallPolysOver i).ge E'_mem

  have sq_le : (15 * δ) ^ 2 ≤ D :=
    calc _ ≤ (15 * δ) ^ 24 := Nat.pow_le_pow_right (by omega) (by simp)
      _ ≤ D := by grw [hD, ← hyperbolic.one_le, mul_one]
  obtain ⟨eight_le, δ_le, card_lt⟩ : 8 ≤ D ∧ 7 * δ ≤ D ∧ G.coeffs.card + 1 < D := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [sq_le, δ_pos, card_coeffs_le degree_le]
  have hH : 0 ≤ H := (absLogHeight₁_nonneg _).trans (height_le 0)
  have count_nonneg := truncatedCount_nonneg (S := S)
  set Λ := H + truncatedCount S + fieldErrorOfDegree F D
  obtain ⟨one_le, H_le, field_le⟩ :
      1 ≤ Λ ∧ H ≤ Λ ∧ truncatedCount S + fieldErrorOfDegree F D ≤ Λ := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [one_le_logDegreeRootDiscr F,
      logDegreeRootDiscr_le_fieldErrorOfDegree (F := F) eight_le]
  have coeff_le : ∀ c ∈ G.coeffs, absLogHeight₁ c ≤ Λ := by
    simp [MvPolynomial.coeffs, (height_le _).trans H_le]

  have one_le_pow (n : ℕ) : (1 : ℝ) ≤ D ^ n := one_le_pow₀ (mod_cast by omega)
  let Λ₁ := D ^ 68 * Λ
  let Λ₂ := D ^ (7 * 10 ^ 6) * Λ₁
  have le₁ : Λ ≤ Λ₁ := le_mul_of_one_le_left (by positivity) (one_le_pow _)
  have le₂ : Λ ≤ Λ₂ := le₁.trans (le_mul_of_one_le_left (by positivity) (one_le_pow _))
  have E_le (e) : absLogHeight₁ (E.coeff e) ≤ Λ₁ := by
    have root : E.coeff e ∈ smallPolyRoots (D ^ 33 + 1) G.coeffs :=
      mem_smallPolyRoots_succ_of_mem_smallPolyValues (coeff_mem_smallPolyValues E_mem e)
    have size_le : D ^ 33 + 1 ≤ (2 * D) ^ 33 := Nat.pow_lt_pow_left (by omega) (by simp)
    exact absLogHeight₁_le_pow_mul_of_mem_smallPolyRoots (by omega) card_lt.le one_le coeff_le
      (smallPolyRoots_mono size_le le_rfl root)

  suffices absLogHeight₁ (p j) ≤ D ^ 68 * Λ₂ by
    have pow_le {a b : ℕ} (le : 24 * a ≤ b) : (D : ℝ) ^ a ≤ (15 * δ * m : ℕ) ^ b := by
      rw [hD, Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Nat.mul_pos (by omega) hyperbolic.one_le)) le
    have one_le_log := one_le_one_add_log_finrank F
    have discr_nonneg := log_rootDiscr_nonneg F
    calc _ ≤ D ^ 68 * Λ₂ := this
      _ = D ^ (7 * 10 ^ 6 + 136) * (H + truncatedCount S + log (rootDiscr F)) +
          D ^ (7 * 10 ^ 6 + 136 + 2 ^ 45) * (1 + log (finrank ℚ F)) ^ (2 ^ 21 * 2) := by
        simp only [Λ₂, Λ₁, Λ, fieldErrorOfDegree]
        generalize 1 + log (finrank ℚ F) = L
        ring
      _ ≤ _ := by
        grw [mul_pow, pow_le (b := 2 * 10 ^ 8) (by simp), pow_le (b := 10 ^ 15) (by simp),
          show 2 ^ 21 * 2 ≤ 10 ^ 15 by simp]

  by_contra large
  have := hG.isFunctionField
  obtain ⟨P, above⟩ : ∃ P : Place k Ω, ∀ l, P ∈ fibre k (![x, y] l) (i (p l)) :=
    hG.exists_mem_fibre (p := i ∘ p) (by simp [← MvPolynomial.eval₂_comp, hp])
  have values {u} (mem : u ∈ smallFractions D (planeGenerators (i '' G.coeffs) x y)) :
      ∃ a, P ∈ fibre k u (i a) ∧ (absLogHeight₁ a ≤ Λ₂ → u = algebraMap k Ω (i a)) :=
    exists_mem_fibre_of_large_height hG (smallPolysOver_mono δ_le le_rfl G_mem) card_lt
      (one_le.trans le₂) (fun c hc ↦ (coeff_le c hc).trans le₂) above large mem
  obtain ⟨a, ha, constant : absLogHeight₁ a ≤ Λ₂ → t = algebraMap k Ω (i a)⟩ :=
    values (smallFractions_mono δ_le le_rfl t_mem)
  obtain ⟨b, hb, -⟩ := values s_mem

  have root : E.eval ![a, b ^ m] = 0 := by
    have point : ∀ l, P ∈ fibre k (![t, s ^ m] l) ((i ∘ ![a, b ^ m]) l) :=
      Fin.forall_fin_two.2 ⟨ha, by simpa using pow_mem_fibre hb m⟩
    rw [← map_eq_zero i, E.map_eval, ← fibre.value_eq (P.aeval_mem_fibre point _), equation,
      map_zero]

  algebraize [i]
  have low : affineAbsLogHeight ![a, b ^ m] ≤ Λ₂ :=
    hyperbolic.affineAbsLogHeight_le E_le root N_le hS (field_le.trans le₁)
      fun v hv ↦ Fin.forall_fin_two.2 ⟨dvd P above a ha v hv, by simp⟩
  have t_eq : t = algebraMap k Ω (i a) :=
    constant ((absLogHeight₁_le_affineAbsLogHeight ![a, b ^ m] 0).trans low)
  exact ht (t_eq ▸ isAlgebraic_algebraMap _)

theorem absLogHeight₁_le_of_two_le_genus (genus : 2 ≤ genus k Ω)
    (hp : MvPolynomial.eval p G = 0) (j : Fin 2) :
    absLogHeight₁ (p j) ≤ (15 * δ) ^ (2 * 10 ^ 8) * (H + log (rootDiscr F)) +
      (15 * δ * (1 + log (finrank ℚ F))) ^ 10 ^ 15 := by

  have := hG.isFunctionField
  have degree_le' := (G.totalDegree_map_of_injective i.injective).trans_le degree_le
  have δ_pos := hG.totalDegree_pos.trans_le degree_le'
  have dx := hG.transcendental.diff_ne_zero
  obtain ⟨t, t_mem, ht, simple, -⟩ := exists_small_simplePoles hG degree_le' dx
    (coord_mem_smallFractions δ_pos 0) (Z := ∅) (by simp)

  have ramified : (finrank k⟮t⟯ Ω : ℤ) < 2 * Curve.genus k Ω - 2 + (poles k t).support.card := by
    lia [finrank_eq_card_support simple]

  have bound := absLogHeight₁_le_of_finrank_lt hG degree_le height_le hp (m := 1) ht
    (ramified := by simpa)
    (smallFractions_mono (by omega) subset_rfl t_mem) finite_empty
    (dvd := by simp) j
  rwa [mul_one, truncatedCount_empty, add_zero, Nat.cast_mul, Nat.cast_ofNat] at bound

theorem absLogHeight₁_le_of_places_at_infinity
    (card_infinite : {v : Place k Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard = n)
    (hyperbolic : 2 < 2 * genus k Ω + n) (hS : S.Finite)
    (hp : MvPolynomial.eval p G = 0) (integral : ∀ v ∉ S, ∀ j, v.valuation F (p j) ≤ 1)
    (j : Fin 2) :
    absLogHeight₁ (p j) ≤
      (225 * δ ^ 3) ^ (2 * 10 ^ 8) * (H + truncatedCount S + log (rootDiscr F)) +
        (225 * δ ^ 3 * (1 + log (finrank ℚ F))) ^ 10 ^ 15 := by

  have := hG.isFunctionField
  have degree_le' := (G.totalDegree_map_of_injective i.injective).trans_le degree_le
  classical
  let Z := (poles k x).support ∪ (poles k y).support
  have mem_iff {P} : P ∈ Z ↔ 1 < P.1 x ∨ 1 < P.1 y := by
    simp [Z, poles_apply, P.one_lt_valuation_iff]
  obtain rfl : Z.card = n := by simpa [← mem_iff] using card_infinite
  have card_le : Z.card ≤ δ + δ := by
    grw [Finset.card_union_le, card_support_poles_le, card_support_poles_le,
      hG.finrank_le_totalDegree, hG.finrank_snd_le_totalDegree, degree_le']

  have hδ : 2 ≤ δ := by
    have genus_lt : genus k Ω < δ ^ 2 := hG.genus_lt_totalDegree_sq.trans_le (by gcongr)
    nlinarith only [genus_lt, card_le, hyperbolic]

  let t := x + y ^ (δ + 1)
  have pole {P} (hP : P ∈ Z) : P.ord t < 0 := by
    have bounded : |P.ord x| < δ + 1 := by
      grw [P.abs_ord_le_finrank, hG.finrank_le_totalDegree, degree_le', ← lt_add_one]
    have distinct : P.1 x ≠ P.1 (y ^ (δ + 1)) := fun eq ↦ by
      have multiple : P.ord x = (δ + 1) * P.ord y := by simpa using P.1.ord_congr eq
      have x_unit : P.ord x = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, multiple⟩ bounded
      have y_unit : P.ord y = 0 := by nlinarith
      simp [mem_iff, P.one_lt_valuation_iff, x_unit, y_unit] at hP
    simpa [← P.one_lt_valuation_iff, t, P.1.map_add_of_distinct_val distinct, one_lt_pow_iff]
      using mem_iff.1 hP
  have le_card : Z.card ≤ (poles k t).support.card :=
    Finset.card_le_card fun P hP ↦ by simpa [poles_apply] using pole hP
  obtain ⟨P, x_pole⟩ := exists_one_lt_valuation_of_transcendental hG.transcendental
  have ht : Transcendental k t :=
    P.transcendental_of_ord_ne_zero (pole (mem_iff.2 (.inl x_pole))).ne

  have small : t ∈ smallFractions (7 * δ) (planeGenerators (i '' G.coeffs) x y) :=
    smallFractions_mono (by omega) subset_rfl <| add_mem_smallFractions
      (coord_mem_smallFractions one_pos 0)
      (pow_mem_smallFractions (coord_mem_smallFractions one_pos 1) (δ + 1))
  have degree_lt := calc finrank k⟮t⟯ Ω
    _ ≤ 7 * δ * (2 * δ) := by grw [hG.finrank_le_of_mem_smallFractions small, degree_le']
    _ < 15 * δ ^ 2 := by nlinarith

  have ramified := calc (finrank k⟮t⟯ Ω : ℤ)
    _ < (15 * δ ^ 2 : ℕ) * (1 : ℤ) := by simpa only [mul_one] using mod_cast degree_lt
    _ ≤ (15 * δ ^ 2 : ℕ) * (2 * genus k Ω - 2 + (poles k t).support.card) := by
      gcongr
      lia

  have no_pole {P a v} (above : ∀ l, P ∈ fibre k (![x, y] l) (i (p l)))
      (value : P ∈ fibre k t (i a)) (hv : v ∉ S) : 0 ≤ v.ord a := by
    have sum : P ∈ fibre k t (i (p 0 + p 1 ^ (δ + 1))) := by
      simpa using P.aeval_mem_fibre above (.X 0 + .X 1 ^ (δ + 1))
    obtain rfl : a = p 0 + p 1 ^ (δ + 1) := i.injective (fibre.unique value sum)
    have regular (l) : p l ∈ (v.valuation F).integer := integral v hv l
    exact v.ord_nonneg_iff.2 (add_mem (regular 0) (pow_mem (regular 1) _))

  have bound := absLogHeight₁_le_of_finrank_lt hG degree_le height_le hp ht ramified small hS
    (fun _ above _ value _ hv pole ↦ absurd (no_pole above value hv) pole.not_ge) j

  have parameter : ((15 * δ * (15 * δ ^ 2) : ℕ) : ℝ) = 225 * δ ^ 3 := by
    push_cast
    ring
  rwa [parameter] at bound

end PlaneModel
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H39Finiteness
section
/-
SPDX-License-Identifier: Apache-2.0
Plane high-genus finiteness. Independent connecting argument for the
effective Mordell bound of lsernau/abc-lean, Luke Sernau, commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, after Alpöge et al. with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Uses the verified PlaneHighDecision results by the Goldbach contributors.
The entry file includes the complete notices and Apache 2.0 license.
-/

/-
The last height step adapts src/Theorems/Mordell.lean and
src/Theorems/Bridge/Curves.lean of lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16. Copyright 2026 Anthropic, PBC.
The argument applies the bound directly to the function field of the
given equation and includes all affine solutions.
-/

namespace PlaneHighPort

open MvPolynomial Curve NumberField

theorem model_finite {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] [Field F] [Algebra K F]
    {G : MvPolynomial (Fin 2) ℚ} {x y : F}
    (model : IsPlaneModel (G.map (algebraMap ℚ K)) x y) (hg : 2 ≤ genus K F) :
    {u : Fin 2 → ℚ | eval u G = 0}.Finite := by
  have bound (e : Fin 2 →₀ ℕ) : absLogHeight₁ (G.coeff e) ≤ G.coeffHeight :=
    G.coeff.single_eval_le_sum absLogHeight₁_zero absLogHeight₁_nonneg e
  exact (Set.Finite.pi' fun _ ↦ finite_setOf_absLogHeight₁_le ℚ _).subset fun _ ↦
    PlaneModel.absLogHeight₁_le_of_two_le_genus model le_rfl bound hg

theorem finite_of_high (P : MvPolynomial (Fin 2) ℤ)
    (irr : Irreducible (P.map (Int.castRingHom (AlgebraicClosure ℚ))))
    (no : NoCover (AlgebraicClosure ℚ) P) :
    {u : ℚ × ℚ | aeval ![u.1, u.2] P = 0}.Finite := by
  classical
  let K := AlgebraicClosure ℚ
  let G := P.map (algebraMap ℤ ℚ)
  let T := {u : ℚ × ℚ | aeval ![u.1, u.2] P = 0}
  change T.Finite
  rcases T.eq_empty_or_nonempty with hT | ⟨⟨a, b⟩, hab⟩
  · rw [hT]
    exact Set.finite_empty
  change aeval ![a, b] P = 0 at hab
  have ir : Irreducible (P.map (algebraMap ℤ K)) := by
    rw [RingHom.ext_int (algebraMap ℤ K) (Int.castRingHom K)]
    exact irr
  obtain ⟨F, _, _, x, y, model⟩ :=
    Curve.exists_isPlaneModel_of_irreducible ir (uses_second no hab)
  have eq : G.map (algebraMap ℚ K) = P.map (algebraMap ℤ K) := by
    unfold G
    rw [map_map, RingHom.ext_int ((algebraMap ℚ K).comp (algebraMap ℤ ℚ)) (algebraMap ℤ K)]
  have mf : IsPlaneModel (G.map (algebraMap ℚ K)) x y := eq.symm ▸ model
  have fin := model_finite mf (genus_lower no model)
  let f : (ℚ × ℚ) → (Fin 2 → ℚ) := fun u ↦ ![u.1, u.2]
  refine Set.Finite.of_injOn (f := f) ?_ ?_ fin
  · intro u h
    change eval (f u) G = 0
    rw [← aeval_eq_eval, show G = P.map (algebraMap ℤ ℚ) from rfl, aeval_map_algebraMap]
    exact h
  · intro u _ v _ huv
    exact Prod.ext (congrFun huv 0) (congrFun huv 1)

end PlaneHighPort
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness
section
/-
SPDX-License-Identifier: Apache-2.0
Finiteness on high-genus plane curves over the rationals

Adapted from lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Luke Sernau with Claude rewrote the argument of Alpöge et al. with Claude.
The H00 to H34 files adapt the effective Mordell argument and its dependencies.
They use different module boundaries, scopes, explicit proof steps and a
smaller selection of declarations. M117 from MerelAllDimensions and S36 from
SerreTorsionUniform supply shared results. H35 to H39 connect the exclusion
of elliptic parametrizations to the genus and to the rational affine points.
Thanks to the authors of PlaneHighDecision for the verified inverse model
and double root lemmas. The problem follows Section 5 of Taoyu Zhu's paper
Hilbert's Tenth Problem in Two Variables over the Rationals.
https://github.com/GFRIEND-Eunha-Yuju/deciding-rational-points-on-plane-curves/tree/6a1c1f1dbf69c4b209b966d2b3084c17f9f03487

https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Mordell.lean
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Mordell/PlaneCurve.lean
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/NOTICE
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/ATTRIBUTION.md
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/LICENSE

abc, Riemann, Vojta and related theorems, in Lean4
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

This product is a rewriting of the public Lean4 proof in the release of Alpöge et al. (https://math.mit.edu/~drew/alpoge-anon-claude/).
The definitions in src/Definitions and the statements of the stronger forms in src/Theorems are adapted, with
changes, from the statement files of that release, and lakefile.toml is adapted from it. The other Lean4 files were
written with that release's proofs as a guide.
The material from the release is included under Apache 2.0.

This product depends on, but does not include, Lean4 (https://github.com/leanprover/lean4) and Mathlib
(https://github.com/leanprover-community/mathlib4), both under the Apache License, Version 2.0, and Mathlib's
dependencies. The build tool fetches Mathlib and its dependencies from their public repositories at the revisions
pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, importGraph, LeanSearchClient and plausible
under the Apache License, Version 2.0, and Cli (leanprover/lean4-cli) under the MIT License (Copyright (c) 2021
mhuisi).

Some declarations, or parts of their proofs, adapt definitions, statements and proofs from Mathlib, with changes
(copyright the Mathlib authors, Apache License, Version 2.0).
See ATTRIBUTION.md.


Attribution for material adapted in this archive
# Attribution

## The release
This project is a rewriting of the public Lean4 proof in the release of Alpöge et al. (<https://math.mit.edu/~drew/alpoge-anon-claude/>). The definitions in `src/Definitions` and the statements of the stronger forms in `src/Theorems` are adapted, with changes, from the statement files of that release, and `lakefile.toml` is adapted from it. The other Lean4 files were written with that release's proofs as a guide. The material from the release is included under Apache 2.0.

## Other sources
Comments cite the literature; the citations were supplied by Claude and no person has checked them. Some proofs follow a text closely: the uniformisation theorem (Marshall's notes, Ahlfors), the Morse lemma (Stacks Project, 0CBY), Khovanskii's bound (order of proof after Lotz–Natarajan and Sottile), André–Oort from Zilber–Pink (Daw–Ren). The first outline of Landau's lemma (`Lib.Analysis.Mellin.Laplace`) followed the Lean4 proof of the Generalized Riemann Hypothesis for Dirichlet L-functions (<https://github.com/lsernau/grh-lean>) and Montgomery–Vaughan, Lemma 15.1.

## Mathlib
Each declaration below adapts or closely follows, in whole or in part and with changes, a definition, statement or proof from Mathlib (Apache License, Version 2.0). Names may omit a namespace. Mathlib names and files are those of commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

| file | declaration | Mathlib declaration | Mathlib file |
|---|---|---|---|
| `src/Lib/Curve/Pointed/Monic.lean` | `Curve.Place.IsMonic.exists_isWeierstrassPair` | `Valuation.exists_map_eq_of_map_sum_eq_zero` | `Mathlib/RingTheory/Valuation/Basic.lean` |

## Copyright and author lines of these Mathlib files
| `Mathlib/RingTheory/Valuation/Basic.lean` | Copyright (c) 2020 Johan Commelin. All rights reserved. | Authors: Kevin Buzzard, Johan Commelin, Patrick Massot, Filippo A. E. Nuccio |

Apache License text with typographic quotation marks and line breaks
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50 %) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, anno-
      tations, el-
      aborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, im-
      port, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syn-
      tax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

theorem Conjectures.CenterManuscripts.PlaneHighFiniteness : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; ∀ l, high l → (Z l).Finite) := by
  classical
  intro poly Z high l condition
  exact PlaneHighPort.finite_of_high (poly l) condition.1 condition.2
end

-- Merged module: Conjectures.CenterManuscripts.FieldSmoothHighFinite
section
/- SPDX-License-Identifier: Apache-2.0
   Copyright 2026 Anthropic, PBC.
   Adapt the plane-model argument of PlaneHighFiniteness.H38Boundary and
   H39Finiteness (Goldbach commit 8c7177e836) to arbitrary number fields.
   The height theorem in H31PlaneCurve comes from lsernau/abc-lean
   6b1a33c1a32933e35fb9584b09ac00f74f4eea16, after Alpöge et al.
   The imported PlaneHighFiniteness module includes attribution and license. -/

namespace FieldSmoothHighAux

open MvPolynomial Curve NumberField
open Conjectures.CenterManuscripts.PlaneHighAux

def High {L : Type} [Field L] (G : MvPolynomial (Fin 2) L) : Prop :=
  ∀ E : WeierstrassCurve L, ∀ [_e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
    aeval ![x, y] G = 0 → IsAlgebraic L x ∧ IsAlgebraic L y

theorem second {L : Type} [Field L] [CharZero L] {G : MvPolynomial (Fin 2) L}
    (no : High G) {p : Fin 2 → L} (hp : eval p G = 0) : G.degreeOf 1 ≠ 0 := by
  intro hy
  let E := SimplePole.shortCurve (-1 : L) 0
  have hE : E.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    simp only [E, SimplePole.shortCurve, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  let j := algebraMap L E.toAffine.FunctionField
  have hz : aeval (j ∘ p) G = 0 := by
    rw [aeval_def, ← eval₂_comp, hp, map_zero]
  have same : aeval ![j (p 0), U E.toAffine] G = aeval (j ∘ p) G := by
    rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
    refine eval₂Hom_congr' rfl ?_ rfl
    intro i hi _
    fin_cases i
    · rfl
    · exact False.elim ((mem_vars_iff_degreeOf_ne_zero.mp hi) hy)
  exact trU E.toAffine (no E (j (p 0)) (U E.toAffine) (same.trans hz)).2

theorem lower {L F : Type} [Field L] [CharZero L] [IsAlgClosed L]
    [Field F] [Algebra L F] {x y : F} {G : MvPolynomial (Fin 2) L}
    (no : High G) (model : IsPlaneModel G x y) : 2 ≤ genus L F := by
  have := model.isFunctionField
  by_contra! small
  obtain ⟨E, hE, ⟨φ⟩⟩ := PlaneHighPort.cover_of_small_genus (K := L) (F := F) (by omega)
  have eq := congrArg φ model.aeval_eq_zero
  have e : (fun i ↦ φ (![x, y] i)) = ![φ x, φ y] := by
    funext i
    fin_cases i <;> rfl
  rw [map_zero, comp_aeval_apply, e] at eq
  exact model.transcendental ((isAlgebraic_algHom_iff φ φ.injective).mp
    (no E (φ x) (φ y) eq).1)

theorem finite {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
    [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L] (i : K →+* L)
    (G : MvPolynomial (Fin 2) K) (irr : Irreducible (G.map i)) (no : High (G.map i)) :
    {u : Fin 2 → K | eval u G = 0}.Finite := by
  classical
  rcases Set.eq_empty_or_nonempty {u : Fin 2 → K | eval u G = 0} with h | ⟨p, hp⟩
  · rw [h]
    exact Set.finite_empty
  change eval p G = 0 at hp
  have hp' : eval (i ∘ p) (G.map i) = 0 := by rw [← map_eval, hp, map_zero]
  obtain ⟨F, _, _, x, y, model⟩ :=
    Curve.exists_isPlaneModel_of_irreducible irr (second no hp')
  have bound (e : Fin 2 →₀ ℕ) : absLogHeight₁ (G.coeff e) ≤ G.coeffHeight :=
    G.coeff.single_eval_le_sum absLogHeight₁_zero absLogHeight₁_nonneg e
  exact (Set.Finite.pi' fun _ ↦ finite_setOf_absLogHeight₁_le K _).subset fun _ ↦
    PlaneModel.absLogHeight₁_le_of_two_le_genus model le_rfl bound (lower no model)

end FieldSmoothHighAux

open MvPolynomial in
set_option maxHeartbeats 1600000 in
theorem Conjectures.CenterManuscripts.FieldSmoothHighFinite : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → Hi a p → (Z a p).Finite) := by
  classical
  intro A P pol valid val Z H Abs Sm Par Hi K _ _ a l _ p irr _ no
  let L := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ L := .trans ℚ K L
  have fin := FieldSmoothHighAux.finite (algebraMap K L) (H a p) irr no
  let f : K × K → (Fin 2 → K) := fun u ↦ ![u.1, u.2]
  refine Set.Finite.of_injOn (f := f) ?_ ?_ fin
  · intro u hu
    change (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0 at hu
    change eval (f u) (H a p) = 0
    simpa [H, map_list_sum, List.map_map, Function.comp_def, f] using hu
  · intro u _ v _ huv
    exact Prod.ext (congrFun huv 0) (congrFun huv 1)
end
