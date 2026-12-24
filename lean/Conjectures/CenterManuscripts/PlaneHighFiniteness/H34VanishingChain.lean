import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H28AuxiliaryFunction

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

noncomputable section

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
