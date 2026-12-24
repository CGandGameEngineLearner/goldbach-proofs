import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H03Cartier
import Conjectures.PaperProblems.SerreTorsionUniform.S36SecondCoeff
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H30Model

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

noncomputable section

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
