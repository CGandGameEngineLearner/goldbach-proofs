import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Point
import Conjectures.MathEncyclopedia.ExactRank28.Ideals

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/

-- EllipticCurves.IntegralModel
section
section

open IsDedekindDomain

namespace WeierstrassCurve.Affine

open WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)

section IntegralModel

variable (W : Affine (v.adicCompletion K))

private lemma pow_mul_mem_adicCompletionIntegers {z : v.adicCompletion K}
    (hz : Valued.v z = exp (-1)) {N i : ℕ} (hi : 1 ≤ i) {a : v.adicCompletion K}
    (ha : log (Valued.v a) ≤ (N : ℤ)) :
    (z ^ N) ^ i * a ∈ v.adicCompletionIntegers K := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  refine (HeightOneSpectrum.mem_adicCompletionIntegers R K v).mpr ?_
  have hva : Valued.v a = exp (log (Valued.v a)) :=
    (exp_log ((Valuation.ne_zero_iff _).mpr ha0)).symm
  rw [map_mul, map_pow, map_pow, hz, ← exp_nsmul, ← exp_nsmul, hva, ← exp_add, ← exp_zero]
  refine exp_le_exp.mpr ?_
  have h2 : (N : ℤ) ≤ ((i * N : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left N hi
  push_cast at h2 ⊢
  lia

theorem exists_variableChange_map_eq :
    ∃ (C : VariableChange (v.adicCompletion K))
      (W₀ : WeierstrassCurve (v.adicCompletionIntegers K)),
      W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = C • W := by

  obtain ⟨z, hz⟩ := v.valuedAdicCompletion_surjective K (exp (-1))
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, map_zero] at hz
    exact exp_ne_zero hz.symm
  set w : (v.adicCompletion K)ˣ := Units.mk0 z hz0 with hw

  set M : ℤ := log (Valued.v W.a₁) ⊔ log (Valued.v W.a₂) ⊔ log (Valued.v W.a₃) ⊔
    log (Valued.v W.a₄) ⊔ log (Valued.v W.a₆) ⊔ 0
  set N : ℕ := M.toNat

  have key (a : v.adicCompletion K) (ha : log (Valued.v a) ≤ M) {i : ℕ} (hi : 1 ≤ i) :
      (z ^ N) ^ i * a ∈ v.adicCompletionIntegers K :=
    pow_mul_mem_adicCompletionIntegers v hz hi (ha.trans (Int.self_le_toNat M))

  set C : VariableChange (v.adicCompletion K) := ⟨w⁻¹ ^ N, 0, 0, 0⟩ with hC
  have hu (i : ℕ) : ((C.u⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) ^ i =
      (z ^ N) ^ i := by
    simp [hC, hw]
  have hb₁ : log (Valued.v W.a₁) ≤ M :=
    le_sup_left.trans <| le_sup_left.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left
  have hb₂ : log (Valued.v W.a₂) ≤ M :=
    le_sup_right.trans <| le_sup_left.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left
  have hb₃ : log (Valued.v W.a₃) ≤ M :=
    le_sup_right.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left
  have hb₄ : log (Valued.v W.a₄) ≤ M := le_sup_right.trans <| le_sup_left.trans le_sup_left
  have hb₆ : log (Valued.v W.a₆) ≤ M := le_sup_right.trans le_sup_left
  refine ⟨C, ⟨⟨_, key W.a₁ hb₁ le_rfl⟩, ⟨_, key W.a₂ hb₂ one_le_two⟩,
    ⟨_, key W.a₃ hb₃ (i := 3) (by lia)⟩, ⟨_, key W.a₄ hb₄ (i := 4) (by lia)⟩,
    ⟨_, key W.a₆ hb₆ (i := 6) (by lia)⟩⟩, ?_⟩
  ext : 1
  · show (z ^ N) ^ 1 * W.a₁ = (C • W).a₁
    rw [variableChange_a₁, ← hu 1]
    ring
  · show (z ^ N) ^ 2 * W.a₂ = (C • W).a₂
    rw [variableChange_a₂, ← hu 2]
    ring
  · show (z ^ N) ^ 3 * W.a₃ = (C • W).a₃
    rw [variableChange_a₃, ← hu 3]
    ring
  · show (z ^ N) ^ 4 * W.a₄ = (C • W).a₄
    rw [variableChange_a₄, ← hu 4]
    ring
  · show (z ^ N) ^ 6 * W.a₆ = (C • W).a₆
    rw [variableChange_a₆, ← hu 6]
    ring

end IntegralModel

end WeierstrassCurve.Affine

end
end

-- EllipticCurves.VariableChange
section
section

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field

lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field

lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

namespace Point

variable [W.IsElliptic]

def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      (equation_iff_nonsingular.mp
        ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h)))

@[simp] lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl

lemma mapVariableChangeFun_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy; rfl

lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F) ^ 2 * C.s * hx))

variable [DecidableEq F]

def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl

def mapVariableChange : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [mapVariableChangeFun_some]
    have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
    have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2, mapVariableChangeFun_zero]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, mapVariableChangeFun_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C e₁ e₂ hxy, variableChange_addX, variableChange_addY]

def equivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun W C
      (mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · simp [← zero_def]
    · rw [equivOfEq_some, mapVariableChangeFun_some, mapVariableChangeFun_some]
      refine some_eq_some W ?_ ?_ <;>
        (simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := mapVariableChangeFun W C
    invFun := fun P ↦ mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun_injective W C)
    right_inv := hright
    map_add' := (mapVariableChange W C).map_add' }

lemma equivVariableChange_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    equivVariableChange W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

end Point

end WeierstrassCurve.Affine

end
end

-- EllipticCurves.WeierstrassFormalGroup.Filtration
section
section

open ChabautyColeman IsLocalRing MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

namespace WeierstrassCurve.Affine

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R} {W : Affine (v.adicCompletion K)}
  {W₀ : WeierstrassCurve (v.adicCompletionIntegers K)}
  (hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W)
  {t : v.adicCompletionIntegers K}

variable [W.IsElliptic]

include hW in

theorem formalPoint_nonsingular
    (ht : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (ht0 : t ≠ 0) :
    W.Nonsingular ((t : v.adicCompletion K) / (W₀.wEval t : v.adicCompletion K))
      (-1 / (W₀.wEval t : v.adicCompletion K)) := by
  exact W.chord_point_nonsingular (coe_wEval_eq hW ht) (coe_wEval_ne_zero ht ht0)
    W.isUnit_Δ.ne_zero

variable [DecidableEq (v.adicCompletion K)]

noncomputable def formalPoint (z : W₀.formalGroupLaw.Points) : W.Point :=
  if h0 : (z () : v.adicCompletionIntegers K) = 0 then 0
  else .some _ _ (formalPoint_nonsingular hW (z ()).2 h0)

@[simp]
lemma formalPoint_of_param_eq_zero {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) = 0) : formalPoint hW z = 0 :=
  dite_eq_left h0

lemma formalPoint_of_param_ne_zero {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0) :
    formalPoint hW z = .some _ _ (formalPoint_nonsingular hW (z ()).2 h0) :=
  dite_eq_right h0

theorem formalPoint_injective : Function.Injective (formalPoint hW) := by
  intro z z' h
  have key : (z () : v.adicCompletionIntegers K) = z' () := by
    rcases eq_or_ne (z () : v.adicCompletionIntegers K) 0 with h0 | h0 <;>
      rcases eq_or_ne (z' () : v.adicCompletionIntegers K) 0 with h0' | h0'
    · rw [h0, h0']
    · rw [formalPoint_of_param_eq_zero hW h0, formalPoint_of_param_ne_zero hW h0'] at h
      exact absurd h.symm (by simp)
    · rw [formalPoint_of_param_ne_zero hW h0, formalPoint_of_param_eq_zero hW h0'] at h
      exact absurd h (by simp)
    · rw [formalPoint_of_param_ne_zero hW h0, formalPoint_of_param_ne_zero hW h0'] at h
      simp only [Point.some.injEq] at h
      obtain ⟨hX, hY⟩ := h
      have hw0 := coe_wEval_ne_zero (W₀ := W₀) (z ()).2 h0
      have hw0' := coe_wEval_ne_zero (W₀ := W₀) (z' ()).2 h0'
      have hw : ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) =
          ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) := by
        field_simp at hY
        exact (neg_injective hY).symm
      rw [hw, div_eq_div_iff hw0' hw0'] at hX
      exact_mod_cast mul_right_cancel₀ hw0' hX
  funext i
  exact Subtype.ext key

theorem exists_formalPoint_eq_some {x y : v.adicCompletion K} (h : W.Nonsingular x y)
    (hx : exp (2 : ℤ) ≤ Valued.v x) :
    ∃ z : W₀.formalGroupLaw.Points, formalPoint hW z = .some x y h := by
  obtain ⟨hy0, hs, hr⟩ := valued_of_mem hW h.left hx
  have hexp1 : (exp (-1 : ℤ) : ℤᵐ⁰) ≤ 1 := by
    rw [← exp_zero, exp_le_exp]
    lia
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    simp at hx
  set t : v.adicCompletionIntegers K :=
    ⟨-x / y, by rw [mem_adicCompletionIntegers]; exact hs.trans hexp1⟩ with htdef
  set r : v.adicCompletionIntegers K :=
    ⟨-1 / y, by rw [mem_adicCompletionIntegers]; exact hr.trans hexp1⟩ with hrdef
  have htm : t ∈ maximalIdeal (v.adicCompletionIntegers K) := mem_maximalIdeal_iff.mpr hs
  have hrm : r ∈ maximalIdeal (v.adicCompletionIntegers K) := mem_maximalIdeal_iff.mpr hr
  have ht0 : t ≠ 0 := by
    intro hteq
    have h0 : (-x / y : v.adicCompletion K) = 0 := congrArg Subtype.val hteq
    rw [div_eq_zero_iff, neg_eq_zero] at h0
    exact h0.elim hx0 hy0

  have hfixK : (-1 / y : v.adicCompletion K) =
      (-x / y) ^ 3 + W.a₁ * (-x / y) * (-1 / y) + W.a₂ * (-x / y) ^ 2 * (-1 / y) +
        W.a₃ * (-1 / y) ^ 2 + W.a₄ * (-x / y) * (-1 / y) ^ 2 + W.a₆ * (-1 / y) ^ 3 := by
    have heq := (W.equation_iff x y).mp h.left
    field_simp
    linear_combination -heq
  have hfixO : r = W₀.wPoly t r := by
    refine Subtype.coe_injective ?_
    rw [wPoly]
    push_cast
    rw [coe_a₁ hW, coe_a₂ hW, coe_a₃ hW, coe_a₄ hW, coe_a₆ hW]
    exact hfixK
  have huniq : W₀.wEval t = r :=
    W₀.eq_of_wPoly_fixed htm (W₀.wEval_mem htm) hrm (W₀.wEval_eq htm) hfixO

  set u : W₀.formalGroupLaw.Points := fun _ ↦ ⟨t, htm⟩
  refine ⟨u, ?_⟩
  rw [formalPoint_of_param_ne_zero hW ht0]
  simp only [Point.some.injEq]
  have hrcoe : ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) = -1 / y := by
    rw [huniq]
  constructor
  · rw [hrcoe]
    show (-x / y) / (-1 / y) = x
    field_simp
  · rw [hrcoe]
    show -1 / (-1 / y) = y
    field_simp

theorem formalPoint_eq_zero_iff {z : W₀.formalGroupLaw.Points} :
    formalPoint hW z = 0 ↔ (z () : v.adicCompletionIntegers K) = 0 := by
  refine ⟨fun h ↦ ?_, formalPoint_of_param_eq_zero hW⟩
  by_contra h0
  rw [formalPoint_of_param_ne_zero hW h0] at h
  exact absurd h (by simp)

include hW in

theorem formalPoint_negPoint (z : W₀.formalGroupLaw.Points) :
    formalPoint hW (W₀.negPoint z) = -formalPoint hW z := by
  rcases eq_or_ne ((z ()) : v.adicCompletionIntegers K) 0 with h0 | h0
  · rw [formalPoint_of_param_eq_zero hW h0, formalPoint_of_param_eq_zero hW
      (by rw [W₀.negPoint_apply_coe, h0, W₀.iotaEval_zero]), neg_zero]
  · have hm := (z ()).2
    have hι0 : W₀.iotaEval (z () : v.adicCompletionIntegers K) ≠ 0 :=
      W₀.iotaEval_ne_zero hm h0
    rw [formalPoint_of_param_ne_zero hW h0,
      formalPoint_of_param_ne_zero hW (by rw [W₀.negPoint_apply_coe]; exact hι0),
      Point.neg_some]
    simp only [Point.some.injEq, W₀.negPoint_apply_coe]
    have hWT0 := coe_wEval_ne_zero (W₀ := W₀) hm h0
    have hDU0 := coe_duEval_ne_zero (W₀ := W₀) hm
    constructor
    · rw [coe_iotaEval_eq hm, coe_wEval_iotaEval hm]
      field_simp
    · rw [coe_wEval_iotaEval hm, Affine.negY]
      field_simp
      linear_combination -coe_uEval_mul_duEval hm +
        ((W₀.duEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) *
          coe_uEval_eq hW hm

include hW in

private lemma paramPoint_add {t₁ t₂ : v.adicCompletionIntegers K}
    (hm : t₁ ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hm' : t₂ ∈ maximalIdeal (v.adicCompletionIntegers K))
    (h0 : t₁ ≠ 0) (h0' : t₂ ≠ 0)
    (hx : ((t₁ : v.adicCompletion K)) *
        ((W₀.wEval t₂ : v.adicCompletionIntegers K) : v.adicCompletion K) ≠
      ((t₂ : v.adicCompletion K)) *
        ((W₀.wEval t₁ : v.adicCompletionIntegers K) : v.adicCompletion K))
    (hT0 : W₀.thirdRootEval t₁ t₂ ≠ 0)
    (hιm : W₀.iotaEval (W₀.thirdRootEval t₁ t₂) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hι0 : W₀.iotaEval (W₀.thirdRootEval t₁ t₂) ≠ 0) :
    (.some _ _ (formalPoint_nonsingular hW hm h0) : W.Point) +
        .some _ _ (formalPoint_nonsingular hW hm' h0') =
      .some _ _ (formalPoint_nonsingular hW hιm hι0) := by
  have hTm : W₀.thirdRootEval t₁ t₂ ∈ maximalIdeal (v.adicCompletionIntegers K) :=
    W₀.thirdRootEval_mem hm hm'

  have hslope := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.slopeEval_mul_sub hm hm')
  have hNc := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.interceptEval_eq hm hm')
  have hT₃c := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.thirdRootEval_relation hm hm')
  have hwTc := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.wEval_thirdRootEval hm hm')
  push_cast at hslope hNc hT₃c hwTc
  rw [coe_a₁ hW, coe_a₂ hW, coe_a₃ hW, coe_a₄ hW, coe_a₆ hW] at hT₃c
  have hAc := coe_chordCoeff_ne_zero hW (W₀.slopeEval_mem hm hm')
  have hw₁0 := coe_wEval_ne_zero (W₀ := W₀) hm h0
  have hw₂0 := coe_wEval_ne_zero (W₀ := W₀) hm' h0'
  have hwT0 := coe_wEval_ne_zero (W₀ := W₀) hTm hT0
  obtain ⟨h₃, hsum⟩ := W.chord_point_add (coe_wEval_eq hW hm) (coe_wEval_eq hW hm')
    hslope hNc hT₃c hwTc hAc hw₁0 hw₂0 hwT0 (sub_ne_zero.mpr hx)
    (formalPoint_nonsingular hW hm h0) (formalPoint_nonsingular hW hm' h0')
  rw [hsum]
  simp only [Point.some.injEq]

  have hDU0 := coe_duEval_ne_zero (W₀ := W₀) hTm
  constructor
  · rw [coe_iotaEval_eq hTm, coe_wEval_iotaEval hTm]
    field_simp
  · rw [coe_wEval_iotaEval hTm]
    field_simp
    linear_combination coe_uEval_mul_duEval hTm -
      ((W₀.duEval (W₀.thirdRootEval t₁ t₂) : v.adicCompletionIntegers K) :
        v.adicCompletion K) * coe_uEval_eq hW hTm

include hW in

private lemma formalPoint_add_of_x_ne {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hx : ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) ≠
      ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K)) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  have hm := (z ()).2
  have hm' := (z' ()).2

  have hT0 : W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
      (z' () : v.adicCompletionIntegers K) ≠ 0 :=
    W₀.thirdRootEval_ne_zero hm hm' fun hc ↦ hx (by
      have := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K)) hc
      push_cast at this
      exact this)
  have hTm := W₀.thirdRootEval_mem hm hm'
  have hιm : W₀.iotaEval (W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
      (z' () : v.adicCompletionIntegers K)) ∈ maximalIdeal (v.adicCompletionIntegers K) :=
    W₀.iotaEval_mem hTm
  have hι0 : W₀.iotaEval (W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
      (z' () : v.adicCompletionIntegers K)) ≠ 0 := W₀.iotaEval_ne_zero hTm hT0
  have hpcoe : ((z + z') () : v.adicCompletionIntegers K) =
      W₀.iotaEval (W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
        (z' () : v.adicCompletionIntegers K)) := by
    rw [W₀.add_apply_coe_eq_addEval, W₀.addEval_eq hm hm']
  have hp0 : ((z + z') () : v.adicCompletionIntegers K) ≠ 0 := by
    rw [hpcoe]
    exact hι0
  rw [formalPoint_of_param_ne_zero hW h0, formalPoint_of_param_ne_zero hW h0',
    formalPoint_of_param_ne_zero hW hp0,
    paramPoint_add hW hm hm' h0 h0' hx hT0 hιm hι0]
  simp only [hpcoe]

include hW in

private lemma eq_or_eq_negPoint_of_x_cond {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hx : ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K)) :
    z' = z ∨ z' = W₀.negPoint z := by
  have hm := (z ()).2
  have hm' := (z' ()).2
  have hWT0 := coe_wEval_ne_zero (W₀ := W₀) hm h0
  have hWT0' := coe_wEval_ne_zero (W₀ := W₀) hm' h0'
  have hns := formalPoint_nonsingular hW hm h0
  have hns' := formalPoint_nonsingular hW hm' h0'
  have hxeq : ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) /
      ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) /
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) := by
    rw [div_eq_div_iff hWT0' hWT0]
    linear_combination -hx
  rcases W.Y_eq_of_X_eq hns'.left hns.left hxeq with hy | hy
  · left
    refine formalPoint_injective hW ?_
    rw [formalPoint_of_param_ne_zero hW h0', formalPoint_of_param_ne_zero hW h0]
    simp only [Point.some.injEq]
    exact ⟨hxeq, hy⟩
  · right
    refine formalPoint_injective hW ?_
    rw [formalPoint_negPoint hW, formalPoint_of_param_ne_zero hW h0',
      formalPoint_of_param_ne_zero hW h0, Point.neg_some]
    simp only [Point.some.injEq]
    exact ⟨hxeq, hy⟩

include hW in

private lemma formalPoint_add_of_ne {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hne : z' ≠ z) (hnneg : z' ≠ W₀.negPoint z) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  refine formalPoint_add_of_x_ne hW h0 h0' fun hx ↦ ?_
  rcases eq_or_eq_negPoint_of_x_cond hW h0 h0' hx with h | h
  · exact hne h
  · exact hnneg h

include hW in

private lemma add_param_ne_zero {z w : W₀.formalGroupLaw.Points}
    (hc : formalPoint hW (z + w) = formalPoint hW z + formalPoint hW w)
    (hne : w ≠ W₀.negPoint z) :
    ((z + w) () : v.adicCompletionIntegers K) ≠ 0 := by
  intro h
  rw [formalPoint_of_param_eq_zero hW h] at hc
  refine hne (formalPoint_injective hW ?_)
  rw [formalPoint_negPoint hW]
  exact eq_neg_of_add_eq_zero_right hc.symm

variable [CharZero K]

include hW in

private lemma formalPoint_add_self {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h2t : (z () : v.adicCompletionIntegers K) ≠ W₀.iotaEval (z ())) :
    formalPoint hW (z + z) = formalPoint hW z + formalPoint hW z := by
  obtain ⟨u, hu0, hune, hunneg, hnune, hnunneg, huιu⟩ := exists_aux_point h0
  have hnu0 : ((W₀.negPoint u) () : v.adicCompletionIntegers K) ≠ 0 := by
    rw [W₀.negPoint_apply_coe]
    exact W₀.iotaEval_ne_zero (u ()).2 hu0
  have c1 : formalPoint hW (z + u) = formalPoint hW z + formalPoint hW u :=
    formalPoint_add_of_ne hW h0 hu0 hune hunneg
  have c2 : formalPoint hW (z + W₀.negPoint u) =
      formalPoint hW z + formalPoint hW (W₀.negPoint u) :=
    formalPoint_add_of_ne hW h0 hnu0 hnune hnunneg
  have hcne : z + W₀.negPoint u ≠ z + u := by
    intro h
    have h' := congrArg (formalPoint hW) h
    rw [c1, c2] at h'
    have h3 := congrArg (fun w ↦ (w () : v.adicCompletionIntegers K))
      (formalPoint_injective hW (add_left_cancel h'))
    rw [W₀.negPoint_apply_coe] at h3
    exact huιu h3.symm
  have hcnneg : z + W₀.negPoint u ≠ W₀.negPoint (z + u) := by
    intro h
    have h' := congrArg (formalPoint hW) h
    simp only [c1, c2, formalPoint_negPoint hW, neg_add] at h'
    have h'' := add_right_cancel h'
    rw [← formalPoint_negPoint hW] at h''
    exact h2t (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K))
      (formalPoint_injective hW h''))
  have c3 : formalPoint hW ((z + u) + (z + W₀.negPoint u)) =
      formalPoint hW (z + u) + formalPoint hW (z + W₀.negPoint u) :=
    formalPoint_add_of_ne hW (add_param_ne_zero hW c1 hunneg)
      (add_param_ne_zero hW c2 hnunneg) hcne hcnneg
  have hkey : (z + u) + (z + W₀.negPoint u) = z + z := by
    rw [add_add_add_comm, W₀.add_negPoint, add_zero]
  rw [← hkey, c3, c1, c2, formalPoint_negPoint hW]
  abel

include hW in

theorem formalPoint_add (z z' : W₀.formalGroupLaw.Points) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  rcases eq_or_ne (z () : v.adicCompletionIntegers K) 0 with h0 | h0
  · have hz : z = 0 := funext fun _ ↦ Subtype.ext h0
    rw [hz, zero_add, formalPoint_of_param_eq_zero hW (z := 0) (by simp), zero_add]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) 0 with h0' | h0'
  · have hz' : z' = 0 := funext fun _ ↦ Subtype.ext h0'
    rw [hz', add_zero, formalPoint_of_param_eq_zero hW (z := 0) (by simp), add_zero]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) (W₀.iotaEval (z ())) with hinv | hinv
  · have hz' : z' = W₀.negPoint z := funext fun _ ↦ Subtype.ext hinv
    rw [hz', W₀.add_negPoint, formalPoint_of_param_eq_zero hW (z := 0) (by simp),
      formalPoint_negPoint hW, add_neg_cancel]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) (z () : v.adicCompletionIntegers K)
    with heqp | hnep
  · have hz' : z' = z := funext fun _ ↦ Subtype.ext heqp
    rw [hz']
    exact formalPoint_add_self hW h0 fun h ↦ hinv (heqp.trans h)
  · exact formalPoint_add_of_ne hW h0 h0'
      (fun h ↦ hnep (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K)) h))
      (fun h ↦ hinv (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K)) h))

def filtration (hW : W₀.map (algebraMap (v.adicCompletionIntegers K)
    (v.adicCompletion K)) = W) (n : ℕ) : AddSubgroup W.Point := by
  refine {
    carrier := {P | match P with
    | .zero => True
    | .some x _ _ => exp (2 * (n + 1) : ℤ) ≤ Valued.v x}
    zero_mem' := trivial, add_mem' := ?cl, neg_mem' := ?nc }
  case nc =>
    intro P hP
    match P with
    | .zero => exact hP
    | .some x y h => rw [Set.mem_ofPred_eq, Point.neg_some]; exact hP
  case cl =>
    intro P Q hP hQ
    match P, Q with
    | .zero, Q =>
      rw [show (Point.zero : W.Point) = 0 from rfl, zero_add]
      exact hQ
    | .some x₁ y₁ h₁, .zero =>
      rw [show (Point.zero : W.Point) = 0 from rfl, add_zero]
      exact hP
    | .some x₁ y₁ h₁, .some x₂ y₂ h₂ =>
      rw [Set.mem_ofPred_eq] at hP hQ
      obtain ⟨z, hz⟩ := exists_formalPoint_eq_some hW h₁
        (le_trans (exp_le_exp.mpr (by lia)) hP)
      obtain ⟨z', hz'⟩ := exists_formalPoint_eq_some hW h₂
        (le_trans (exp_le_exp.mpr (by lia)) hQ)
      have h0 : (z () : v.adicCompletionIntegers K) ≠ 0 := by
        intro h
        rw [formalPoint_of_param_eq_zero hW h] at hz
        exact absurd hz (by simp)
      have h0' : (z' () : v.adicCompletionIntegers K) ≠ 0 := by
        intro h
        rw [formalPoint_of_param_eq_zero hW h] at hz'
        exact absurd hz' (by simp)
      have hx₁ : ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) /
          ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) = x₁ := by
        have hz2 := hz
        rw [formalPoint_of_param_ne_zero hW h0] at hz2
        simp only [Point.some.injEq] at hz2
        exact hz2.1
      have hx₂ : ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) /
          ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) = x₂ := by
        have hz2 := hz'
        rw [formalPoint_of_param_ne_zero hW h0'] at hz2
        simp only [Point.some.injEq] at hz2
        exact hz2.1
      have hzm : (z () : v.adicCompletionIntegers K) ∈
          maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) :=
        (param_pow_iff (z ()).2 h0 n).mpr (by rw [hx₁]; exact hP)
      have hzm' : (z' () : v.adicCompletionIntegers K) ∈
          maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) :=
        (param_pow_iff (z' ()).2 h0' n).mpr (by rw [hx₂]; exact hQ)
      have hsum : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = formalPoint hW (z + z') := by
        rw [formalPoint_add hW, hz, hz']
      have hsm := add_param_mem_pow hzm hzm'
      rcases eq_or_ne (((z + z') ()) : v.adicCompletionIntegers K) 0 with hs0 | hs0
      · rw [Set.mem_ofPred_eq, hsum, formalPoint_of_param_eq_zero hW hs0]
        trivial
      · rw [Set.mem_ofPred_eq, hsum, formalPoint_of_param_ne_zero hW hs0]
        exact (param_pow_iff ((z + z') ()).2 hs0 n).mp hsm

variable {hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W}
  {n : ℕ}

@[simp]
lemma zero_mem_filtration : (0 : W.Point) ∈ filtration hW n := trivial

@[simp]
lemma some_mem_filtration {x y : v.adicCompletion K} {h : W.Nonsingular x y} :
    (.some x y h : W.Point) ∈ filtration hW n ↔ exp (2 * (n + 1) : ℤ) ≤ Valued.v x := Iff.rfl

theorem mem_pow_iff_formalPoint_mem_filtration (z : W₀.formalGroupLaw.Points) (n : ℕ) :
    (z () : v.adicCompletionIntegers K) ∈
        maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) ↔
      formalPoint hW z ∈ filtration hW n := by
  rcases eq_or_ne (z () : v.adicCompletionIntegers K) 0 with h0 | h0
  · simp [h0]
  · rw [formalPoint_of_param_ne_zero hW h0, some_mem_filtration]
    exact param_pow_iff (z ()).2 h0 n

theorem formalPoint_surjective {P : W.Point} (hP : P ∈ filtration hW 0) :
    ∃ z : W₀.formalGroupLaw.Points, formalPoint hW z = P := by
  match P with
  | .zero => exact ⟨0, formalPoint_of_param_eq_zero hW (z := 0) (by simp)⟩
  | .some x y h =>
    rw [some_mem_filtration] at hP
    exact exists_formalPoint_eq_some hW h (le_trans (exp_le_exp.mpr (by lia)) hP)

theorem exists_points_equiv_filtration :
    ∃ θ : W₀.formalGroupLaw.Points ≃+ filtration hW 0,
      ∀ (z : W₀.formalGroupLaw.Points) (n : ℕ),
        ((z () : v.adicCompletionIntegers K) ∈
            maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) ↔
          ((θ z : filtration hW 0) : W.Point) ∈ filtration hW n) := by
  have hmap : ∀ z : W₀.formalGroupLaw.Points, formalPoint hW z ∈ filtration hW 0 :=
    fun z ↦ (mem_pow_iff_formalPoint_mem_filtration z 0).mp (by
      rw [pow_one]
      exact (z ()).2)
  let f : W₀.formalGroupLaw.Points →+ filtration hW 0 :=
    { toFun := fun z ↦ ⟨formalPoint hW z, hmap z⟩
      map_zero' := Subtype.ext (formalPoint_of_param_eq_zero hW (z := 0) (by simp))
      map_add' := fun z z' ↦ Subtype.ext (formalPoint_add hW z z') }
  refine ⟨AddEquiv.ofBijective f
    ⟨fun z z' h ↦ formalPoint_injective hW (congrArg Subtype.val h), fun P ↦ ?_⟩,
    fun z n ↦ ?_⟩
  · obtain ⟨z, hz⟩ := formalPoint_surjective P.2
    exact ⟨z, Subtype.ext hz⟩
  · exact mem_pow_iff_formalPoint_mem_filtration z n

theorem filtration_anti {m n : ℕ} (hmn : m ≤ n) : filtration hW n ≤ filtration hW m := by
  intro P hP
  match P with
  | .zero => trivial
  | .some x y h =>
    rw [some_mem_filtration] at hP ⊢
    refine le_trans (exp_le_exp.mpr ?_) hP
    lia

private lemma sub_mem_filtration_of_slope {x₀ y₀ x y : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (h : W.Nonsingular x y) (hxx : x ≠ x₀)
    (hx₀ : Valued.v x₀ ≤ 1) (hxI : Valued.v x ≤ 1)
    (hs : exp (1 : ℤ) ≤ Valued.v ((y - W.negY x₀ y₀) / (x - x₀))) :
    (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  have ha₁ : Valued.v W.a₁ ≤ 1 := valued_a₁ hW
  have ha₂ : Valued.v W.a₂ ≤ 1 := valued_a₂ hW
  rw [sub_eq_add_neg, Point.neg_some,
    Point.add_some (fun hc ↦ hxx hc.1), some_mem_filtration]
  rw [Affine.slope_of_X_ne hxx, Affine.addX]
  set L : v.adicCompletion K := (y - W.negY x₀ y₀) / (x - x₀) with hL
  have hL1 : (1 : ℤᵐ⁰) < Valued.v L :=
    lt_of_lt_of_le (by rw [← exp_zero, exp_lt_exp]; lia) hs
  have hbig : ∀ c : ℤᵐ⁰, c ≤ 1 → c < Valued.v L ^ 2 := fun c hc ↦
    lt_of_le_of_lt hc (by
      calc (1 : ℤᵐ⁰) < Valued.v L := hL1
        _ = Valued.v L ^ 1 := (pow_one _).symm
        _ < Valued.v L ^ 2 := pow_lt_pow_right₀ hL1 (by lia))
  have hrest : Valued.v (W.a₁ * L - W.a₂ - x - x₀) < Valued.v L ^ 2 := by
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt
      (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt ?_ (hbig _ ha₂))) (hbig _ hxI))) (hbig _ hx₀))
    rw [map_mul]
    calc Valued.v W.a₁ * Valued.v L ≤ 1 * Valued.v L := mul_le_mul' ha₁ le_rfl
      _ = Valued.v L ^ 1 := by rw [one_mul, pow_one]
      _ < Valued.v L ^ 2 := pow_lt_pow_right₀ hL1 (by lia)
  rw [show L ^ 2 + W.a₁ * L - W.a₂ - x - x₀ = L ^ 2 + (W.a₁ * L - W.a₂ - x - x₀) by ring,
    Valuation.map_add_eq_of_lt_left _ (by rw [map_pow]; exact hrest), map_pow]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left' hs 2)
  rw [← exp_nsmul, nsmul_eq_mul]
  norm_num

private lemma exists_level_sub_mem_of_two_torsion {x₀ y₀ : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (hx₀ : Valued.v x₀ ≤ 1) (hψ0 : y₀ - W.negY x₀ y₀ = 0) :
    ∃ s : ℕ, ∀ {x y : v.adicCompletion K} (h : W.Nonsingular x y),
      Valued.v (x - x₀) ≤ exp (-(s : ℤ)) → Valued.v (y - y₀) ≤ exp (-(s : ℤ)) →
      (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  have hφ0 : W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄) ≠ 0 := by
    refine ((W.nonsingular_iff' x₀ y₀).mp h₀).2.resolve_right fun hc ↦ hc ?_
    rw [Affine.negY] at hψ0
    linear_combination hψ0
  obtain ⟨c, hc⟩ : ∃ c : ℤ,
      Valued.v (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) = exp c :=
    ⟨_, (exp_log (by simpa using hφ0)).symm⟩
  set s : ℕ := (1 - c).toNat
  refine ⟨s, fun {x y} h hx hy ↦ ?_⟩
  have hsc : 1 - c ≤ (s : ℤ) := Int.self_le_toNat _
  rcases eq_or_ne x x₀ with heq | hxx
  ·
    have hy0 : y = y₀ := by
      rcases W.Y_eq_of_X_eq h.left h₀.left heq with hy' | hy'
      · exact hy'
      · rw [hy', ← sub_eq_zero, show W.negY x₀ y₀ - y₀ = -(y₀ - W.negY x₀ y₀) by ring,
          hψ0, neg_zero]
    have hPQ : (.some x y h : W.Point) = .some x₀ y₀ h₀ := by subst heq hy0; rfl
    rw [hPQ, sub_self]
    exact zero_mem _
  ·
    have hid : (y - W.negY x₀ y₀) * (y - y₀) = (x - x₀) *
        (x ^ 2 + x * x₀ + x₀ ^ 2 + W.a₂ * (x + x₀) + W.a₄ - W.a₁ * y) := by
      rw [Affine.negY]
      linear_combination (W.equation_iff x y).mp h.left - (W.equation_iff x₀ y₀).mp h₀.left
    have hval := congrArg Valued.v hid
    rw [map_mul, map_mul, valued_num_of_two_torsion hW hx₀ hc hsc hx hy] at hval
    exact sub_mem_filtration_of_slope h₀ h hxx hx₀ (valued_le_one_of_sub hx hx₀)
      (exp_one_le_valued_slope hxx hsc hy hval)

private lemma exists_level_sub_mem_of_ne_negY {x₀ y₀ : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (hx₀ : Valued.v x₀ ≤ 1) (hψ0 : y₀ - W.negY x₀ y₀ ≠ 0) :
    ∃ s : ℕ, ∀ {x y : v.adicCompletion K} (h : W.Nonsingular x y),
      Valued.v (x - x₀) ≤ exp (-(s : ℤ)) → Valued.v (y - y₀) ≤ exp (-(s : ℤ)) →
      (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ, Valued.v (y₀ - W.negY x₀ y₀) = exp c :=
    ⟨_, (exp_log (by simpa using hψ0)).symm⟩
  set s : ℕ := (1 - c).toNat
  refine ⟨s, fun {x y} h hx hy ↦ ?_⟩
  have hsc : 1 - c ≤ (s : ℤ) := Int.self_le_toNat _
  rcases eq_or_ne x x₀ with heq | hxx
  · rcases W.Y_eq_of_X_eq h.left h₀.left heq with hy' | hy'
    · have hPQ : (.some x y h : W.Point) = .some x₀ y₀ h₀ := by subst heq hy'; rfl
      rw [hPQ, sub_self]
      exact zero_mem _
    ·
      exfalso
      rw [hy', show W.negY x₀ y₀ - y₀ = -(y₀ - W.negY x₀ y₀) by ring, Valuation.map_neg,
        hc, exp_le_exp] at hy
      lia
  ·
    have hnum : Valued.v (y - W.negY x₀ y₀) = exp c := by
      rw [show y - W.negY x₀ y₀ = (y₀ - W.negY x₀ y₀) + (y - y₀) by ring,
        Valuation.map_add_eq_of_lt_left, hc]
      refine lt_of_le_of_lt hy ?_
      rw [hc, exp_lt_exp]
      lia
    refine sub_mem_filtration_of_slope h₀ h hxx hx₀ (valued_le_one_of_sub hx hx₀) ?_
    obtain ⟨dx, hdx⟩ : ∃ dx : ℤ, Valued.v (x - x₀) = exp dx :=
      ⟨_, (exp_log (by simpa using sub_ne_zero.mpr hxx)).symm⟩
    rw [map_div₀, hnum, hdx, ← exp_sub, exp_le_exp]
    have hdx' : dx ≤ -(s : ℤ) := by rwa [hdx, exp_le_exp] at hx
    lia

private lemma exists_level_sub_mem {x₀ y₀ : v.adicCompletion K} (h₀ : W.Nonsingular x₀ y₀)
    (hx₀ : Valued.v x₀ ≤ 1) :
    ∃ s : ℕ, ∀ {x y : v.adicCompletion K} (h : W.Nonsingular x y),
      Valued.v (x - x₀) ≤ exp (-(s : ℤ)) → Valued.v (y - y₀) ≤ exp (-(s : ℤ)) →
      (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  rcases eq_or_ne (y₀ - W.negY x₀ y₀) 0 with hψ0 | hψ0
  · exact exists_level_sub_mem_of_two_torsion h₀ hx₀ hψ0
  · exact exists_level_sub_mem_of_ne_negY h₀ hx₀ hψ0

private lemma sfun_add {n : ℕ} {π : v.adicCompletionIntegers K} (hπ0 : π ≠ 0)
    (θ : W₀.formalGroupLaw.Points ≃+ filtration hW 0) {sfun : filtration hW n →
      v.adicCompletionIntegers K}
    (hsmem : ∀ P, sfun P ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hseq : ∀ P, (θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) P) () :
      v.adicCompletionIntegers K) = π ^ n * sfun P) (P Q : filtration hW n) :
    sfun (P + Q) = MvPSeries.eval (Sum.elim (fun _ : Unit ↦ sfun P) fun _ : Unit ↦ sfun Q)
      (W₀.formalGroupLaw.scaledFC (π ^ n) ()) := by
  refine mul_left_cancel₀ (pow_ne_zero n hπ0) ?_
  calc π ^ n * sfun (P + Q)
      = (θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) (P + Q)) () :
          v.adicCompletionIntegers K) := (hseq _).symm
    _ = W₀.addEval (π ^ n * sfun P) (π ^ n * sfun Q) := by
        rw [map_add, map_add, W₀.add_apply_coe_eq_addEval, hseq, hseq]
    _ = π ^ n * MvPSeries.eval (Sum.elim (fun _ : Unit ↦ sfun P) fun _ : Unit ↦ sfun Q)
          (W₀.formalGroupLaw.scaledFC (π ^ n) ()) :=
        ChabautyColeman.eval_F_eq_mul_eval_scaledFC W₀.formalGroupLaw (π ^ n)
          (hsmem P) (hsmem Q)

private lemma sfun_eval_injective {n : ℕ} {π : v.adicCompletionIntegers K}
    (θ : W₀.formalGroupLaw.Points ≃+ filtration hW 0)
    {lhat ehat : MvPowerSeries Unit (v.adicCompletionIntegers K)}
    (hl0 : MvPowerSeries.constantCoeff lhat = 0)
    (hel : MvPowerSeries.subst (fun _ : Unit ↦ lhat) ehat = MvPowerSeries.X ())
    {sfun : filtration hW n → v.adicCompletionIntegers K}
    (hsmem : ∀ P, sfun P ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hseq : ∀ P, (θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) P) () :
      v.adicCompletionIntegers K) = π ^ n * sfun P) {P Q : filtration hW n}
    (h : MvPSeries.eval (fun _ : Unit ↦ sfun P) lhat
      = MvPSeries.eval (fun _ : Unit ↦ sfun Q) lhat) : P = Q := by
  have h1 := congrArg (fun x ↦ MvPSeries.eval (fun _ : Unit ↦ x) ehat) h
  rw [ChabautyColeman.eval_eval_of_subst_eq_X (hsmem P) hl0 hel,
    ChabautyColeman.eval_eval_of_subst_eq_X (hsmem Q) hl0 hel] at h1
  have h2 : θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) P)
      = θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) Q) := by
    funext i
    cases i
    exact Subtype.ext (by rw [hseq P, hseq Q, h1])
  exact AddSubgroup.inclusion_injective _ (θ.symm.injective h2)

private lemma exists_sfun_eval_eq {n : ℕ} {π : v.adicCompletionIntegers K} (hπ0 : π ≠ 0)
    (hmax : maximalIdeal (v.adicCompletionIntegers K) = Ideal.span {π})
    (θ : W₀.formalGroupLaw.Points ≃+ filtration hW 0)
    (hθ : ∀ (z : W₀.formalGroupLaw.Points) (m : ℕ),
      ((z () : v.adicCompletionIntegers K) ∈
          maximalIdeal (v.adicCompletionIntegers K) ^ (m + 1) ↔
        ((θ z : filtration hW 0) : W.Point) ∈ filtration hW m))
    {lhat ehat : MvPowerSeries Unit (v.adicCompletionIntegers K)}
    (he0 : MvPowerSeries.constantCoeff ehat = 0)
    (hle : MvPowerSeries.subst (fun _ : Unit ↦ ehat) lhat = MvPowerSeries.X ())
    {sfun : filtration hW n → v.adicCompletionIntegers K}
    (hseq : ∀ P, (θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) P) () :
      v.adicCompletionIntegers K) = π ^ n * sfun P)
    {w : v.adicCompletionIntegers K} (hw : w ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ∃ P : filtration hW n, MvPSeries.eval (fun _ : Unit ↦ sfun P) lhat = w := by
  have hsw : MvPSeries.eval (fun _ : Unit ↦ w) ehat ∈
      maximalIdeal (v.adicCompletionIntegers K) := ChabautyColeman.eval_unit_mem hw he0
  obtain ⟨z, hzdef⟩ : ∃ z : W₀.formalGroupLaw.Points, z = fun _ ↦
    ⟨π ^ n * MvPSeries.eval (fun _ : Unit ↦ w) ehat, Ideal.mul_mem_left _ _ hsw⟩ := ⟨_, rfl⟩
  have hzpow : (z () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) := by
    have hz : (z () : v.adicCompletionIntegers K)
        = π ^ n * MvPSeries.eval (fun _ : Unit ↦ w) ehat := by rw [hzdef]
    rw [hz, hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hmax ▸ hsw)
    exact ⟨u, by rw [hu, pow_succ]; ring⟩
  refine ⟨⟨((θ z : filtration hW 0) : W.Point), (hθ z n).mp hzpow⟩, ?_⟩
  have hP : θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le)
      ⟨((θ z : filtration hW 0) : W.Point), (hθ z n).mp hzpow⟩) = z := by
    rw [show AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le)
      ⟨((θ z : filtration hW 0) : W.Point), (hθ z n).mp hzpow⟩ = θ z from
        Subtype.ext rfl, θ.symm_apply_apply]
  have hsfun : sfun ⟨((θ z : filtration hW 0) : W.Point), (hθ z n).mp hzpow⟩
      = MvPSeries.eval (fun _ : Unit ↦ w) ehat := by
    refine mul_left_cancel₀ (pow_ne_zero n hπ0) ?_
    rw [← hseq, hP, hzdef]
  rw [hsfun]
  exact ChabautyColeman.eval_eval_of_subst_eq_X hw he0 hle

theorem eq_zero_of_isOfFinAddOrder_of_mem_filtration {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpram : (p : v.adicCompletionIntegers K) ∉
      maximalIdeal (v.adicCompletionIntegers K) ^ (p - 1))
    {P : W.Point} (hP : P ∈ filtration hW 0) (hord : IsOfFinAddOrder P) : P = 0 := by
  by_contra hP0
  obtain ⟨q, hq, hqdvd⟩ := (addOrderOf P).exists_prime_and_dvd
    fun h1 ↦ hP0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  have hQmem : (addOrderOf P / q) • P ∈ filtration hW 0 :=
    AddSubgroup.nsmul_mem _ hP _
  have hQq : q • ((addOrderOf P / q) • P) = 0 := by
    rw [← mul_nsmul, Nat.div_mul_cancel hqdvd]
    exact addOrderOf_nsmul_eq_zero P
  have hQ0 : (addOrderOf P / q) • P ≠ 0 := by
    intro h
    have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
    have hnpos : 0 < addOrderOf P := hord.addOrderOf_pos
    have hmul : addOrderOf P = q * (addOrderOf P / q) := (Nat.mul_div_cancel' hqdvd).symm
    have hm0 : addOrderOf P / q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
    have h2m := Nat.mul_le_mul_right (addOrderOf P / q) hq.two_le
    omega
  obtain ⟨θ, hθ⟩ := exists_points_equiv_filtration (hW := hW)
  have hz : q • θ.symm ⟨(addOrderOf P / q) • P, hQmem⟩ = 0 := by
    rw [← map_nsmul, show q • (⟨(addOrderOf P / q) • P, hQmem⟩ : filtration hW 0) = 0 from
      Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hQq), map_zero]
  have hzz : θ.symm ⟨(addOrderOf P / q) • P, hQmem⟩ = 0 := by
    rcases eq_or_ne q p with rfl | hqp
    · exact points_eq_zero_of_nsmul_residueChar hp hpmem hpram hz
    · exact points_eq_zero_of_nsmul_prime_ne hp hq hpmem hqp hz
  refine hQ0 ?_
  have h1 := congrArg θ hzz
  rw [θ.apply_symm_apply, map_zero] at h1
  simpa using congrArg Subtype.val h1

theorem isOfFinAddOrder.eq_of_sub_mem_filtration {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpram : (p : v.adicCompletionIntegers K) ∉
      maximalIdeal (v.adicCompletionIntegers K) ^ (p - 1))
    {P Q : W.Point} (hP : IsOfFinAddOrder P) (hQ : IsOfFinAddOrder Q)
    (h : P - Q ∈ filtration hW 0) : P = Q :=
  sub_eq_zero.mp (eq_zero_of_isOfFinAddOrder_of_mem_filtration hp hpmem hpram h
    (sub_eq_add_neg P Q ▸ hP.add hQ.neg))

variable [Finite (R ⧸ v.asIdeal)]

private lemma relIndex_filtration_succ_ne_zero (k : ℕ) :
    (filtration hW (k + 1)).relIndex (filtration hW k) ≠ 0 := by
  obtain ⟨θ, hθ⟩ := exists_points_equiv_filtration (hW := hW)

  obtain ⟨par, hpar⟩ : ∃ par : filtration hW k → W₀.formalGroupLaw.Points,
      par = fun P ↦ θ.symm ⟨P.1, filtration_anti (Nat.zero_le k) P.2⟩ := ⟨_, rfl⟩
  have hθpar (P : filtration hW k) : ((θ (par P) : filtration hW 0) : W.Point) = P.1 := by
    rw [hpar, θ.apply_symm_apply]
  have hparam (P : filtration hW k) : ((par P) () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (k + 1) :=
    (hθ _ k).mpr (by rw [hθpar]; exact P.2)
  have hpar_add (P Q : filtration hW k) : par (P + Q) = par P + par Q := by
    simp only [hpar]
    rw [← map_add]
    exact congrArg θ.symm (Subtype.ext rfl)

  have hadd (P Q : filtration hW k) :
      Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ (k + 2))
          ((par (P + Q)) ()) =
        Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ (k + 2))
          ((par P) ()) +
        Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ (k + 2))
          ((par Q) ()) := by
    rw [hpar_add]
    exact mk_add_param (hparam P) (hparam Q)
  obtain ⟨f, hf⟩ : ∃ f : filtration hW k →+ v.adicCompletionIntegers K ⧸
      (maximalIdeal (v.adicCompletionIntegers K) ^ (k + 2)),
      f = AddMonoidHom.mk'
        (fun P ↦ Ideal.Quotient.mk _ (((par P) ()) : v.adicCompletionIntegers K)) hadd :=
    ⟨_, rfl⟩
  have hker : f.ker = (filtration hW (k + 1)).addSubgroupOf (filtration hW k) := by
    ext P
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, hf, AddMonoidHom.mk'_apply,
      Ideal.Quotient.eq_zero_iff_mem, hθ _ (k + 1), hθpar]
  have hfin : Finite (v.adicCompletionIntegers K ⧸
      (maximalIdeal (v.adicCompletionIntegers K) ^ (k + 2))) := finite_quotient_pow (k + 2)
  have hrel : (filtration hW (k + 1)).relIndex (filtration hW k) = f.ker.index :=
    congrArg AddSubgroup.index hker.symm
  rw [hrel, AddSubgroup.index_ker, Nat.card_ne_zero]
  exact ⟨⟨0, 0, map_zero f⟩, Set.Finite.to_subtype (Set.toFinite _)⟩

private lemma exists_finite_integral_cover :
    ∃ P : Set W.Point, P.Finite ∧ ∀ {x y : v.adicCompletion K}
      (h : W.Nonsingular x y), Valued.v x ≤ 1 → Valued.v y ≤ 1 →
      ∃ p ∈ P, (.some x y h : W.Point) - p ∈ filtration hW 0 := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : Set ((v.adicCompletion K) × (v.adicCompletion K)),
      Z = {p | W.Equation p.1 p.2 ∧ Valued.v p.1 ≤ 1 ∧ Valued.v p.2 ≤ 1} := ⟨_, rfl⟩
  have hZcpt : IsCompact Z := by
    rw [hZdef]
    exact isCompact_integralPoints
  have hns : ∀ p : ↥Z, W.Nonsingular p.1.1 p.1.2 := fun ⟨q, hq⟩ ↦
    (W.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp (by
      rw [hZdef] at hq
      exact hq.1)
  have hint : ∀ p : ↥Z, Valued.v p.1.1 ≤ 1 := fun ⟨q, hq⟩ ↦ by
    rw [hZdef] at hq
    exact hq.2.1
  choose sfun hsfun using fun p : ↥Z ↦ exists_level_sub_mem (hns p) (hint p)
  obtain ⟨t, ht⟩ := hZcpt.elim_finite_subcover
    (fun p : ↥Z ↦ {b : v.adicCompletion K | Valued.v (b - p.1.1) ≤ exp (-(sfun p : ℤ))} ×ˢ
      {b : v.adicCompletion K | Valued.v (b - p.1.2) ≤ exp (-(sfun p : ℤ))})
    (fun p ↦ (isOpen_le_ball _ _).prod (isOpen_le_ball _ _))
    (fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, by
      refine Set.mem_prod.mpr ⟨?_, ?_⟩ <;>
        · rw [Set.mem_ofPred, sub_self, map_zero]
          exact zero_le⟩)
  refine ⟨(fun p : ↥Z ↦ (.some p.1.1 p.1.2 (hns p) : W.Point)) '' t,
    t.finite_toSet.image _, fun {x y} h hxI hyI ↦ ?_⟩
  have hqZ : (x, y) ∈ Z := by
    rw [hZdef]
    exact ⟨h.left, hxI, hyI⟩
  obtain ⟨p, hpt, hpU⟩ := Set.mem_iUnion₂.mp (ht hqZ)
  exact ⟨_, Set.mem_image_of_mem _ hpt,
    hsfun p h (Set.mem_prod.mp hpU).1 (Set.mem_prod.mp hpU).2⟩

theorem filtration_zero_finiteIndex (hW : W₀.map (algebraMap (v.adicCompletionIntegers K)
    (v.adicCompletion K)) = W) : (filtration hW 0).FiniteIndex := by
  rw [AddSubgroup.finiteIndex_iff_finite_quotient]
  obtain ⟨P, hPfin, hP⟩ := exists_finite_integral_cover (hW := hW)
  have := hPfin.to_subtype
  refine Finite.of_surjective (α := Option ↥P)
    (fun o ↦ o.elim (0 : W.Point ⧸ filtration hW 0) fun p ↦ QuotientAddGroup.mk p.1)
    fun c ↦ ?_
  obtain ⟨Q, rfl⟩ := QuotientAddGroup.mk_surjective c
  match Q with
  | .zero => exact ⟨none, rfl⟩
  | .some x y h =>
    by_cases hmem : (.some x y h : W.Point) ∈ filtration hW 0
    · exact ⟨none, ((QuotientAddGroup.eq_zero_iff _).mpr hmem).symm⟩
    · have hxpole : ¬ exp (2 : ℤ) ≤ Valued.v x := fun hc ↦ hmem
        ((some_mem_filtration (hW := hW)).mpr (le_trans (exp_le_exp.mpr (by lia)) hc))
      obtain ⟨hxI, hyI⟩ := integral_of_not_mem hW h.left hxpole
      obtain ⟨p, hpP, hd⟩ := hP h hxI hyI
      exact ⟨some ⟨p, hpP⟩, ((QuotientAddGroup.eq_iff_sub_mem).mpr hd).symm⟩

theorem filtration_finiteIndex (hW : W₀.map (algebraMap (v.adicCompletionIntegers K)
    (v.adicCompletion K)) = W) (n : ℕ) : (filtration hW n).FiniteIndex := by
  induction n with
  | zero => exact filtration_zero_finiteIndex hW
  | succ k ih =>
    have h1 : (filtration hW (k + 1)).index ≠ 0 := by
      rw [← AddSubgroup.relIndex_mul_index (filtration_anti (hW := hW) (Nat.le_succ k))]
      exact Nat.mul_ne_zero (relIndex_filtration_succ_ne_zero k) ih.index_ne_zero
    exact ⟨h1⟩

theorem exists_filtration_equiv (hW : W₀.map (algebraMap (v.adicCompletionIntegers K)
    (v.adicCompletion K)) = W) :
    ∃ n, Nonempty (filtration hW n ≃+ v.adicCompletionIntegers K) := by
  obtain ⟨n, π, lhat, ehat, -, hπ0, hmax, hl0, he0, hle, hel, hadd⟩ :=
    exists_scaledLog (v := v) (K := K) W₀.formalGroupLaw
  obtain ⟨θ, hθ⟩ := exists_points_equiv_filtration (hW := hW)

  have hs (P : filtration hW n) : ∃ s ∈ maximalIdeal (v.adicCompletionIntegers K),
      (θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) P) () :
        v.adicCompletionIntegers K) = π ^ n * s := by
    refine exists_pi_pow_factor hmax ((hθ _ n).mpr ?_)
    rw [θ.apply_symm_apply, AddSubgroup.coe_inclusion]
    exact P.2
  choose sfun hsmem hseq using hs
  have hℓmem (P : filtration hW n) : MvPSeries.eval (fun _ : Unit ↦ sfun P) lhat ∈
      maximalIdeal (v.adicCompletionIntegers K) :=
    ChabautyColeman.eval_unit_mem (hsmem P) hl0
  have hbij : Function.Bijective (fun P : filtration hW n ↦
      (⟨MvPSeries.eval (fun _ : Unit ↦ sfun P) lhat, hℓmem P⟩ :
        maximalIdeal (v.adicCompletionIntegers K))) := by
    refine ⟨fun P Q h ↦ sfun_eval_injective θ hl0 hel hsmem hseq ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · rwa [Subtype.mk.injEq] at h
    · obtain ⟨P, hP⟩ := exists_sfun_eval_eq hπ0 hmax θ hθ he0 hle hseq hw
      exact ⟨P, Subtype.ext hP⟩
  obtain ⟨E2⟩ := maximalIdeal_addEquiv hπ0 hmax
  refine ⟨n, ⟨(AddEquiv.ofBijective (AddMonoidHom.mk' _ fun P Q ↦ Subtype.ext ?_)
    hbij).trans E2⟩⟩
  change MvPSeries.eval (fun _ : Unit ↦ sfun (P + Q)) lhat
    = MvPSeries.eval (fun _ : Unit ↦ sfun P) lhat + MvPSeries.eval (fun _ : Unit ↦ sfun Q) lhat
  rw [sfun_add hπ0 θ hsmem hseq P Q]
  exact ChabautyColeman.eval_scaledFC_add W₀.formalGroupLaw hadd (hsmem P) (hsmem Q)

end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R) [DecidableEq (v.adicCompletion K)] [CharZero K]
  [Finite (R ⧸ v.asIdeal)] (W : Affine (v.adicCompletion K)) [W.IsElliptic]

open scoped Classical in

theorem exists_finiteIndex_addSubgroup_equiv_adicCompletionIntegers :
    ∃ U : AddSubgroup W.Point, U.FiniteIndex ∧ Nonempty (U ≃+ (v.adicCompletionIntegers K)) := by
  obtain ⟨C, W₀, hW⟩ := exists_variableChange_map_eq v W
  obtain ⟨n, ⟨e⟩⟩ := exists_filtration_equiv hW
  refine ⟨(filtration hW n).map (Point.equivVariableChange W C : _ →+ _), ⟨?_⟩, ?_⟩
  · rw [AddSubgroup.index_map_equiv]
    exact (filtration_finiteIndex hW n).index_ne_zero
  · exact ⟨((AddEquiv.addSubgroupMap (Point.equivVariableChange W C) _).symm.trans e)⟩

end WeierstrassCurve.Affine

end
end

-- EllipticCurves.Mathlib.RealEtale
section
section

open Polynomial Complex

noncomputable section

open scoped Classical

namespace Units.modPow

def realSign : ℝˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (if 0 < (u : ℝ) then 0 else 1)
  map_one' := by simp
  map_mul' u v := by
    rw [← ofAdd_add]
    refine congrArg _ ?_
    rw [Units.val_mul]
    rcases lt_or_gt_of_ne u.ne_zero with hu | hu <;> rcases lt_or_gt_of_ne v.ne_zero with hv | hv
    · rw [ite_eq_right (asymm hu), ite_eq_right (asymm hv),
        ite_eq_left (mul_pos_of_neg_of_neg hu hv)]; decide
    · rw [ite_eq_right (asymm hu), ite_eq_left hv,
        ite_eq_right (asymm (mul_neg_of_neg_of_pos hu hv))]; decide
    · rw [ite_eq_left hu, ite_eq_right (asymm hv),
        ite_eq_right (asymm (mul_neg_of_pos_of_neg hu hv))]; decide
    · rw [ite_eq_left hu, ite_eq_left hv, ite_eq_left (mul_pos hu hv)]; decide

lemma realSign_surjective : Function.Surjective realSign := by
  have key : ∀ y : Multiplicative (ZMod 2), y ≠ 1 → Multiplicative.ofAdd (1 : ZMod 2) = y := by
    decide
  intro y
  rcases eq_or_ne y 1 with rfl | hy
  · exact ⟨1, map_one _⟩
  · refine ⟨-1, ?_⟩
    rw [realSign, MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_right (by norm_num)]
    exact key y hy

variable {n : ℕ}

lemma range_powMonoidHom_real_eq_ker_realSign (hn : n ≠ 0) (he : Even n) :
    (powMonoidHom n : ℝˣ →* ℝˣ).range = realSign.ker := by
  ext u
  simp only [MonoidHom.mem_range, powMonoidHom_apply, MonoidHom.mem_ker]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨r, rfl⟩ := he
    rw [map_pow, pow_add, ← sq]
    exact (by decide : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1) _
  · intro h
    have hu : 0 < (u : ℝ) := by
      by_contra hc
      rw [realSign, MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_right hc, ofAdd_eq_one] at h
      exact one_ne_zero h
    refine ⟨Units.mk0 ((u : ℝ) ^ (n⁻¹ : ℝ)) (Real.rpow_pos_of_pos hu _).ne', ?_⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Real.rpow_inv_natCast_pow hu.le hn]

def realEquivOfEven (hn : n ≠ 0) (he : Even n) :
    Units.modPow ℝ n ≃* Multiplicative (ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq (range_powMonoidHom_real_eq_ker_realSign hn he)).trans
    (QuotientGroup.quotientKerEquivOfSurjective realSign realSign_surjective)

lemma subsingleton_real_of_odd (ho : Odd n) : Subsingleton (Units.modPow ℝ n) := by
  have hn : n ≠ 0 := by rintro rfl; simp at ho
  refine subsingleton_of_forall_exists_pow fun u ↦ ?_
  rcases lt_or_gt_of_ne u.ne_zero with hu | hu
  · refine ⟨Units.mk0 (-((-(u : ℝ)) ^ (n⁻¹ : ℝ)))
      (neg_ne_zero.mpr (Real.rpow_pos_of_pos (by linarith) _).ne'), ?_⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Odd.neg_pow ho,
      Real.rpow_inv_natCast_pow (by linarith) hn]
    ring
  · refine ⟨Units.mk0 ((u : ℝ) ^ (n⁻¹ : ℝ)) (Real.rpow_pos_of_pos hu _).ne', ?_⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Real.rpow_inv_natCast_pow hu.le hn]

end Units.modPow

namespace Polynomial

variable {p : ℝ[X]} (hp : Irreducible p) (hd : p.natDegree = 2)

def upperRoot : ℂ :=
  let z := (IsAlgClosed.exists_aeval_eq_zero ℂ p (degree_pos_of_irreducible hp).ne').choose
  if 0 < z.im then z else starRingEnd ℂ z

include hp in
lemma aeval_upperRoot : aeval (upperRoot hp) p = 0 := by
  have hz := (IsAlgClosed.exists_aeval_eq_zero ℂ p (degree_pos_of_irreducible hp).ne').choose_spec
  rw [upperRoot]
  split_ifs with h
  · exact hz
  · rw [aeval_conj, hz, map_zero]

include hp hd in
lemma im_ne_zero_of_aeval_eq_zero {z : ℂ} (hz : aeval z p = 0) : z.im ≠ 0 := by
  intro him
  have hz' : z = algebraMap ℝ ℂ z.re := Complex.ext (by simp) (by simp [him])
  rw [hz', aeval_algebraMap_apply, map_eq_zero] at hz
  exact hp.not_isRoot_of_natDegree_ne_one (by omega) hz

include hp hd in
lemma upperRoot_im_pos : 0 < (upperRoot hp).im := by
  have hz := (IsAlgClosed.exists_aeval_eq_zero ℂ p (degree_pos_of_irreducible hp).ne').choose_spec
  have hne := im_ne_zero_of_aeval_eq_zero hp hd hz
  rw [upperRoot]
  split_ifs with h
  · exact h
  · rw [Complex.conj_im]
    exact neg_pos.mpr ((not_lt.mp h).lt_of_ne hne)

lemma finrank_adjoinRoot (hp0 : p ≠ 0) : Module.finrank ℝ (AdjoinRoot p) = p.natDegree := by
  have h := (AdjoinRoot.powerBasis hp0).finrank
  rwa [AdjoinRoot.powerBasis_dim hp0] at h

def evalUpperHom : AdjoinRoot p →ₐ[ℝ] ℂ :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId ℝ ℂ) (upperRoot hp)
    (by have := aeval_upperRoot hp; simpa [aeval_def] using this)

include hp in
lemma evalUpperHom_injective : Function.Injective (evalUpperHom hp) :=
  have : Fact (Irreducible p) := ⟨hp⟩
  (evalUpperHom hp).toRingHom.injective

def evalUpperEquiv : AdjoinRoot p ≃ₐ[ℝ] ℂ :=
  have : Fact (Irreducible p) := ⟨hp⟩
  AlgEquiv.ofBijective (evalUpperHom hp) ⟨evalUpperHom_injective hp, by
    have hsurj : Function.Surjective ⇑(evalUpperHom hp).toLinearMap := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj (evalUpperHom_injective hp), finrank_adjoinRoot hp.ne_zero,
        hd, Complex.finrank_real_complex]
    exact hsurj⟩

variable {f : ℝ[X]}

def etaleTuple (f : ℝ[X]) :
    ({x : ℝ // f.eval x = 0} → ℝ) × ({p : f.Factors // (p : ℝ[X]).natDegree = 2} → ℂ) :=
  (fun x ↦ (x : ℝ), fun p ↦ upperRoot p.1.irreducible)

lemma aeval_etaleTuple_fst (q : ℝ[X]) (x : {x : ℝ // f.eval x = 0}) :
    (aeval (etaleTuple f) q).1 x = q.eval (x : ℝ) := by
  have h := aeval_algHom_apply
    ((Pi.evalAlgHom ℝ (fun _ : {x : ℝ // f.eval x = 0} ↦ ℝ) x).comp (AlgHom.fst ℝ _ _))
    (etaleTuple f) q
  simp only [AlgHom.comp_apply, AlgHom.fst_apply, Pi.evalAlgHom_apply] at h
  rw [← h]
  show aeval ((etaleTuple f).1 x) q = q.eval (x : ℝ)
  simp [etaleTuple, aeval_def, eval₂_id]

lemma aeval_etaleTuple_snd (q : ℝ[X]) (p : {p : f.Factors // (p : ℝ[X]).natDegree = 2}) :
    (aeval (etaleTuple f) q).2 p = aeval (upperRoot p.1.irreducible) q := by
  have h := aeval_algHom_apply
    ((Pi.evalAlgHom ℝ (fun _ : {p : f.Factors // (p : ℝ[X]).natDegree = 2} ↦ ℂ) p).comp
      (AlgHom.snd ℝ _ _)) (etaleTuple f) q
  simp only [AlgHom.comp_apply, AlgHom.snd_apply, Pi.evalAlgHom_apply] at h
  rw [← h]
  rfl

lemma aeval_etaleTuple : aeval (etaleTuple f) f = 0 := by
  have h1 : (aeval (etaleTuple f) f).1 = 0 := by
    funext x; rw [Pi.zero_apply, aeval_etaleTuple_fst]; exact x.2
  have h2 : (aeval (etaleTuple f) f).2 = 0 := by
    funext p
    rw [Pi.zero_apply, aeval_etaleTuple_snd]
    exact (p.1.irreducible.dvd_iff_aeval_eq_zero (aeval_upperRoot p.1.irreducible)).mpr p.1.dvd
  exact Prod.ext h1 h2

def etaleEvalHom (f : ℝ[X]) :
    AdjoinRoot f →ₐ[ℝ]
      ({x : ℝ // f.eval x = 0} → ℝ) × ({p : f.Factors // (p : ℝ[X]).natDegree = 2} → ℂ) :=
  AdjoinRoot.liftAlgHom f (Algebra.ofId ℝ _) (etaleTuple f) (by
    have := aeval_etaleTuple (f := f); rwa [aeval_def] at this)

lemma etaleEvalHom_mk (q : ℝ[X]) : etaleEvalHom f (AdjoinRoot.mk f q) = aeval (etaleTuple f) q := by
  erw [etaleEvalHom, AdjoinRoot.liftAlgHom_mk, Algebra.toRingHom_ofId, ← aeval_def]

@[simp] lemma etaleEvalHom_mk_fst (q : ℝ[X]) (x : {x : ℝ // f.eval x = 0}) :
    (etaleEvalHom f (AdjoinRoot.mk f q)).1 x = q.eval (x : ℝ) := by
  rw [etaleEvalHom_mk, aeval_etaleTuple_fst]

@[simp] lemma etaleEvalHom_mk_snd (q : ℝ[X]) (p : {p : f.Factors // (p : ℝ[X]).natDegree = 2}) :
    (etaleEvalHom f (AdjoinRoot.mk f q)).2 p = aeval (upperRoot p.1.irreducible) q := by
  rw [etaleEvalHom_mk, aeval_etaleTuple_snd]

lemma etaleEvalHom_injective (hf : f ≠ 0) (hsq : Squarefree f) :
    Function.Injective (etaleEvalHom f) := by
  have : Finite f.Factors := Factors.finite hf
  have : Fintype f.Factors := Fintype.ofFinite _
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [AdjoinRoot.mk_eq_zero]
  have hfac (p : f.Factors) : (p : ℝ[X]) ∣ q := by
    rcases eq_or_ne (p : ℝ[X]).natDegree 1 with h1 | h1
    · set x₀ := -(p : ℝ[X]).coeff 0 with hx0
      have hpx : (p : ℝ[X]) = X - C x₀ := by
        conv_lhs => rw [p.monic.eq_X_add_C h1]
        rw [hx0, map_neg, sub_neg_eq_add]
      have hroot : f.eval x₀ = 0 :=
        eval_eq_zero_of_dvd_of_eval_eq_zero p.dvd (by rw [hpx]; simp)
      have hq : q.eval x₀ = 0 := by
        have h := congrArg (·.1 ⟨x₀, hroot⟩) ha
        simpa using h
      rw [hpx]
      exact dvd_iff_isRoot.mpr hq
    · have hd2 : (p : ℝ[X]).natDegree = 2 := by
        have h0 := p.irreducible.natDegree_pos
        have h2 := p.irreducible.natDegree_le_two
        omega
      have hq : aeval (upperRoot p.irreducible) q = 0 := by
        have h := congrArg (·.2 ⟨p, hd2⟩) ha
        simpa using h
      exact (p.irreducible.dvd_iff_aeval_eq_zero (aeval_upperRoot p.irreducible)).mp hq
  exact ((Factors.associated_prod hf hsq).symm.dvd).trans
    (Fintype.prod_dvd_of_coprime (fun _ _ hab ↦ Factors.isCoprime hab) hfac)

lemma sum_natDegree_factors [Fintype f.Factors] (hf : f ≠ 0) (hsq : Squarefree f) :
    ∑ p : f.Factors, (p : ℝ[X]).natDegree = f.natDegree := by
  rw [← natDegree_prod _ _ fun p _ ↦ p.ne_zero]
  exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (Factors.associated_prod hf hsq))

open Finset in
lemma card_realRoots_add_card_deg2 [Fintype {x : ℝ // f.eval x = 0}] [Fintype f.Factors]
    [Fintype {p : f.Factors // (p : ℝ[X]).natDegree = 2}] (hf : f ≠ 0) (hsq : Squarefree f) :
    Fintype.card {x : ℝ // f.eval x = 0} +
      Fintype.card {p : f.Factors // (p : ℝ[X]).natDegree = 2} * 2 = f.natDegree := by
  have hsum : ∑ p : f.Factors, (p : ℝ[X]).natDegree
      = ∑ p : f.Factors, if (p : ℝ[X]).natDegree = 1 then (1 : ℕ) else 2 :=
    Finset.sum_congr rfl fun p _ ↦ by
      have h0 := p.irreducible.natDegree_pos; have h2 := p.irreducible.natDegree_le_two
      split_ifs with h <;> omega
  have hfilter : Finset.univ.filter (fun p : f.Factors ↦ ¬ (p : ℝ[X]).natDegree = 1)
      = Finset.univ.filter (fun p : f.Factors ↦ (p : ℝ[X]).natDegree = 2) :=
    filter_congr fun p _ ↦ by
      have h0 := p.irreducible.natDegree_pos; have h2 := p.irreducible.natDegree_le_two
      omega
  rw [Fintype.card_congr Factors.linearEquivRoots.symm, Fintype.card_subtype,
    Fintype.card_subtype, ← sum_natDegree_factors hf hsq, hsum, Finset.sum_ite, hfilter,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]

open Finset in
lemma finrank_etaleTarget (hf : f ≠ 0) (hsq : Squarefree f) :
    Module.finrank ℝ (({x : ℝ // f.eval x = 0} → ℝ) ×
      ({p : f.Factors // (p : ℝ[X]).natDegree = 2} → ℂ)) = f.natDegree := by
  have : Finite {x : ℝ // f.eval x = 0} := (finite_setOfPred_isRoot hf).to_subtype
  have : Fintype {x : ℝ // f.eval x = 0} := Fintype.ofFinite _
  have : Finite f.Factors := Factors.finite hf
  have : Fintype f.Factors := Fintype.ofFinite _
  have : Fintype {p : f.Factors // (p : ℝ[X]).natDegree = 2} := Fintype.ofFinite _
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, Finset.sum_const, smul_eq_mul, Finset.card_univ]
  exact card_realRoots_add_card_deg2 hf hsq

def etaleEquiv (hf : f ≠ 0) (hsq : Squarefree f) :
    AdjoinRoot f ≃ₐ[ℝ]
      ({x : ℝ // f.eval x = 0} → ℝ) × ({p : f.Factors // (p : ℝ[X]).natDegree = 2} → ℂ) :=
  have : Finite {x : ℝ // f.eval x = 0} := (finite_setOfPred_isRoot hf).to_subtype
  have : Fintype {x : ℝ // f.eval x = 0} := Fintype.ofFinite _
  have : Finite f.Factors := Factors.finite hf
  have : Fintype f.Factors := Fintype.ofFinite _
  have : Fintype {p : f.Factors // (p : ℝ[X]).natDegree = 2} := Fintype.ofFinite _
  AlgEquiv.ofBijective (etaleEvalHom f) ⟨etaleEvalHom_injective hf hsq, by
    have hsurj : Function.Surjective ⇑(etaleEvalHom f).toLinearMap := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj (etaleEvalHom_injective hf hsq), finrank_adjoinRoot hf,
        finrank_etaleTarget hf hsq]
    exact hsurj⟩

end Polynomial

namespace Units.modPow

open QuotientGroup

def mulEquivProdModRangePow (G H : Type*) [CommGroup G] [CommGroup H] (n : ℕ) :
    (G × H) ⧸ (powMonoidHom n).range ≃*
      (G ⧸ (powMonoidHom n).range) × (H ⧸ (powMonoidHom n).range) :=
  let φ : (G × H) →* (G ⧸ (powMonoidHom n).range) × (H ⧸ (powMonoidHom n).range) :=
    (mk' _).prodMap (mk' _)
  liftEquiv (φ := φ) _
    (fun y ↦ ⟨(Quotient.out y.1, Quotient.out y.2), Prod.ext (by simp [φ]) (by simp [φ])⟩) <| by
    ext ⟨g, h⟩
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    show (∃ w, w ^ n = (g, h)) ↔ ((mk' _ g, mk' _ h) : _ × _) = 1
    rw [Prod.mk_eq_one]
    simp only [mk'_apply, eq_one_iff, MonoidHom.mem_range, powMonoidHom_apply]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨⟨w.1, congrArg Prod.fst hw⟩, ⟨w.2, congrArg Prod.snd hw⟩⟩,
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), Prod.ext ha hb⟩⟩

def prodEquiv (A B : Type*) [CommMonoid A] [CommMonoid B] (n : ℕ) :
    Units.modPow (A × B) n ≃* Units.modPow A n × Units.modPow B n :=
  (congrRangePowMonoidHom MulEquiv.prodUnits n).trans (mulEquivProdModRangePow Aˣ Bˣ n)

end Units.modPow

namespace Polynomial

variable {f : ℝ[X]}

def modPowEtaleEquiv (hf : f ≠ 0) (hsq : Squarefree f) :
    Units.modPow (AdjoinRoot f) 2 ≃* ({x : ℝ // f.eval x = 0} → Multiplicative (ZMod 2)) :=
  have : Subsingleton (Units.modPow ℂ 2) := Units.modPow.subsingleton_of_isAlgClosed ℂ two_ne_zero
  have : Subsingleton (Units.modPow ({p : f.Factors // (p : ℝ[X]).natDegree = 2} → ℂ) 2) :=
    (Units.modPow.piEquiv (fun _ : {p : f.Factors // (p : ℝ[X]).natDegree = 2} ↦ ℂ)
      2).toEquiv.subsingleton_congr.mpr inferInstance
  have : Unique (Units.modPow ({p : f.Factors // (p : ℝ[X]).natDegree = 2} → ℂ) 2) :=
    uniqueOfSubsingleton 1
  (Units.modPow.congr (etaleEquiv hf hsq).toMulEquiv 2).trans <|
    (Units.modPow.prodEquiv _ _ 2).trans <|
      (MulEquiv.prodCongr
        ((Units.modPow.piEquiv (fun _ : {x : ℝ // f.eval x = 0} ↦ ℝ) 2).trans
          (MulEquiv.piCongrRight fun _ ↦ Units.modPow.realEquivOfEven two_ne_zero even_two))
        (MulEquiv.refl _)).trans
      MulEquiv.prodUnique

end Polynomial

namespace Units.modPow

lemma realSign_eq_one_iff (u : ℝˣ) : realSign u = 1 ↔ 0 ≤ (u : ℝ) := by
  show Multiplicative.ofAdd (if 0 < (u : ℝ) then (0 : ZMod 2) else 1) = 1 ↔ 0 ≤ (u : ℝ)
  rw [ofAdd_eq_one]
  split_ifs with h
  · exact iff_of_true rfl h.le
  · exact iff_of_false (by decide) (not_le.mpr ((not_lt.mp h).lt_of_ne u.ne_zero))

end Units.modPow

namespace Polynomial

variable {f : ℝ[X]}

lemma modPowEtaleEquiv_mk_apply (hf : f ≠ 0) (hsq : Squarefree f) {a : AdjoinRoot f}
    (ha : IsUnit a) (x : {x : ℝ // f.eval x = 0}) :
    modPowEtaleEquiv hf hsq (QuotientGroup.mk ha.unit) x = 1 ↔ 0 ≤ (etaleEvalHom f a).1 x := by
  rw [show modPowEtaleEquiv hf hsq (QuotientGroup.mk ha.unit) x
        = Units.modPow.realSign (Units.map
            ((Pi.evalMonoidHom (fun _ ↦ ℝ) x).comp (MonoidHom.fst _ _))
            (Units.mapEquiv (etaleEquiv hf hsq).toMulEquiv ha.unit)) from rfl,
    Units.modPow.realSign_eq_one_iff]
  simp only [Units.coe_map, MonoidHom.coe_comp, Function.comp_apply, Pi.evalMonoidHom_apply,
    MonoidHom.coe_fst, Units.coe_mapEquiv, IsUnit.unit_spec]
  rfl

lemma mk_eq_one_iff_forall_eval_nonneg (hf : f ≠ 0) (hsq : Squarefree f) {a : AdjoinRoot f}
    (ha : IsUnit a) :
    (QuotientGroup.mk ha.unit : Units.modPow (AdjoinRoot f) 2) = 1 ↔
      ∀ x : {x : ℝ // f.eval x = 0}, 0 ≤ (etaleEvalHom f a).1 x := by
  rw [← map_eq_one_iff (modPowEtaleEquiv hf hsq) (modPowEtaleEquiv hf hsq).injective, funext_iff]
  exact forall_congr' fun x ↦ by
    rw [Pi.one_apply]; exact modPowEtaleEquiv_mk_apply hf hsq ha x

lemma modPowEtaleEquiv_mk_C_sub_X_apply (hf : f ≠ 0) (hsq : Squarefree f) {x : ℝ}
    (hu : IsUnit (AdjoinRoot.mk f (C x - X))) (e : {x : ℝ // f.eval x = 0}) :
    modPowEtaleEquiv hf hsq (QuotientGroup.mk hu.unit) e = 1 ↔ (e : ℝ) ≤ x := by
  rw [modPowEtaleEquiv_mk_apply, etaleEvalHom_mk_fst]
  simp only [eval_sub, eval_C, eval_X, sub_nonneg]

end Polynomial

namespace Polynomial

lemma minpoly_complex_natDegree_eq_two {z : ℂ} (hz : z.im ≠ 0) : (minpoly ℝ z).natDegree = 2 := by
  have hint : IsIntegral ℝ z := Algebra.IsIntegral.isIntegral z
  refine le_antisymm (minpoly.irreducible hint).natDegree_le_two ?_
  by_contra h
  interval_cases hdeg : (minpoly ℝ z).natDegree
  · exact absurd hdeg (minpoly.natDegree_pos hint).ne'
  · obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one ℝ z
      (by rw [degree_eq_natDegree (minpoly.ne_zero hint), hdeg]; rfl)
    exact hz (by rw [← hr]; simp)

lemma map_minpoly_complex {z : ℂ} (hz : z.im ≠ 0) :
    (minpoly ℝ z).map (algebraMap ℝ ℂ) = (X - C (starRingEnd ℂ z)) * (X - C z) := by
  have hint : IsIntegral ℝ z := Algebra.IsIntegral.isIntegral z
  have hdvd := (minpoly ℝ z).mul_star_dvd_of_aeval_eq_zero_im_ne_zero (minpoly.aeval ℝ z) hz
  have hm2 : ((minpoly ℝ z).map (algebraMap ℝ ℂ)).Monic := (minpoly.monic hint).map _
  have hpm : ((X - C (starRingEnd ℂ z)) * (X - C z)).Monic :=
    (monic_X_sub_C _).mul (monic_X_sub_C _)
  have hdeg : ((X - C (starRingEnd ℂ z)) * (X - C z)).natDegree
      = ((minpoly ℝ z).map (algebraMap ℝ ℂ)).natDegree := by
    rw [natDegree_map, minpoly_complex_natDegree_eq_two hz,
      natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C]
  exact (eq_of_monic_of_associated hpm hm2
    (associated_of_dvd_of_natDegree_le hdvd hm2.ne_zero hdeg.ge)).symm

lemma root_minpoly_complex_eq {z w : ℂ} (hz : z.im ≠ 0) (hw : aeval w (minpoly ℝ z) = 0) :
    w = z ∨ w = starRingEnd ℂ z := by
  rw [aeval_def, ← eval_map, map_minpoly_complex hz] at hw
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hw
  tauto

variable {f : ℝ[X]}

def deg2FactorEquivUpperRoots :
    {p : f.Factors // (p : ℝ[X]).natDegree = 2} ≃ {z : ℂ // aeval z f = 0 ∧ 0 < z.im} where
  toFun p := ⟨upperRoot p.1.irreducible,
    (p.1.irreducible.dvd_iff_aeval_eq_zero (aeval_upperRoot p.1.irreducible)).mpr p.1.dvd,
    upperRoot_im_pos p.1.irreducible p.2⟩
  invFun z :=
    have hint : IsIntegral ℝ (z : ℂ) := Algebra.IsIntegral.isIntegral _
    ⟨⟨minpoly ℝ (z : ℂ), minpoly.monic hint, minpoly.irreducible hint, minpoly.dvd ℝ _ z.2.1⟩,
      minpoly_complex_natDegree_eq_two z.2.2.ne'⟩
  left_inv p := Subtype.ext (Subtype.ext
    (minpoly.eq_of_irreducible_of_monic p.1.irreducible (aeval_upperRoot p.1.irreducible)
      p.1.monic).symm)
  right_inv z := by
    refine Subtype.ext ?_
    have him : (z : ℂ).im ≠ 0 := z.2.2.ne'
    have hirr := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ℝ) (z : ℂ))
    rcases root_minpoly_complex_eq him (aeval_upperRoot hirr) with h | h
    · exact h
    · exfalso
      have hpos : 0 < (starRingEnd ℂ (z : ℂ)).im :=
        h ▸ upperRoot_im_pos hirr (minpoly_complex_natDegree_eq_two him)
      rw [Complex.conj_im] at hpos
      linarith [z.2.2]

end Polynomial

namespace Polynomial

variable {f : ℝ[X]}

lemma norm_etale [Fintype {x : ℝ // f.eval x = 0}]
    [Fintype {p : f.Factors // (p : ℝ[X]).natDegree = 2}] (hf : f ≠ 0) (hsq : Squarefree f)
    (a : AdjoinRoot f) :
    Algebra.norm ℝ a
      = (∏ x : {x : ℝ // f.eval x = 0}, (etaleEquiv hf hsq a).1 x)
        * ∏ p : {p : f.Factors // (p : ℝ[X]).natDegree = 2},
            ((etaleEquiv hf hsq a).2 p).normSq := by
  rw [← Algebra.norm_eq_of_algEquiv (etaleEquiv hf hsq) a, Algebra.norm_prod, Algebra.norm_pi,
    Algebra.norm_pi]
  congr 1
  · exact Finset.prod_congr rfl fun x _ ↦ by rw [Algebra.norm_self]; rfl
  · exact Finset.prod_congr rfl fun p _ ↦ Algebra.norm_complex_apply _

end Polynomial

namespace Units.modPow

lemma realSign_congr {u v : ℝˣ} (h : 0 < (u : ℝ) ↔ 0 < (v : ℝ)) : realSign u = realSign v := by
  show Multiplicative.ofAdd (if 0 < (u : ℝ) then _ else _) = Multiplicative.ofAdd _
  rw [if_congr h rfl rfl]

@[simp] lemma realEquivOfEven_mk {n : ℕ} (hn : n ≠ 0) (he : Even n) (u : ℝˣ) :
    realEquivOfEven hn he (QuotientGroup.mk u) = realSign u := rfl

end Units.modPow

namespace Polynomial

variable {f : ℝ[X]}

lemma normM_eq_prod_modPowEtale [Fintype {x : ℝ // f.eval x = 0}]
    [Fintype {p : f.Factors // (p : ℝ[X]).natDegree = 2}] (hf : f ≠ 0) (hsq : Squarefree f)
    {a : AdjoinRoot f} (ha : IsUnit a) :
    Units.modPow.realEquivOfEven two_ne_zero even_two
        (Units.modPow.map (Algebra.norm ℝ) 2 (QuotientGroup.mk ha.unit))
      = ∏ x : {x : ℝ // f.eval x = 0}, modPowEtaleEquiv hf hsq (QuotientGroup.mk ha.unit) x := by
  rw [Units.modPow.map_unit, Units.modPow.realEquivOfEven_mk,
    show (∏ x : {x : ℝ // f.eval x = 0}, modPowEtaleEquiv hf hsq (QuotientGroup.mk ha.unit) x)
      = Units.modPow.realSign (∏ x : {x : ℝ // f.eval x = 0},
          Units.map ((Pi.evalMonoidHom (fun _ ↦ ℝ) x).comp (MonoidHom.fst _ _))
            (Units.mapEquiv (etaleEquiv hf hsq).toMulEquiv ha.unit)) from
        (map_prod Units.modPow.realSign _ _).symm]
  refine Units.modPow.realSign_congr ?_
  rw [IsUnit.unit_spec, Units.coe_prod]
  simp only [Units.coe_map, MonoidHom.comp_apply, Pi.evalMonoidHom_apply, MonoidHom.coe_fst,
    Units.coe_mapEquiv, IsUnit.unit_spec]
  have hpos : (0:ℝ) < ∏ p : {p : f.Factors // (p : ℝ[X]).natDegree = 2},
      ((etaleEquiv hf hsq a).2 p).normSq := by
    refine Finset.prod_pos fun p _ ↦ Complex.normSq_pos.mpr ?_
    exact ((Prod.isUnit_iff.mp (ha.map (etaleEquiv hf hsq))).2.map (Pi.evalMonoidHom _ p)).ne_zero
  show 0 < Algebra.norm ℝ a ↔ 0 < ∏ x : {x : ℝ // f.eval x = 0}, (etaleEquiv hf hsq a).1 x
  rw [norm_etale hf hsq a, mul_pos_iff_of_pos_right hpos]

lemma prod_modPowEtaleEquiv [Fintype {x : ℝ // f.eval x = 0}]
    [Fintype {p : f.Factors // (p : ℝ[X]).natDegree = 2}] (hf : f ≠ 0) (hsq : Squarefree f)
    (g : Units.modPow (AdjoinRoot f) 2) :
    (∏ x : {x : ℝ // f.eval x = 0}, modPowEtaleEquiv hf hsq g x)
      = Units.modPow.realEquivOfEven two_ne_zero even_two
          (Units.modPow.map (Algebra.norm ℝ) 2 g) := by
  induction g using QuotientGroup.induction_on with
  | H u =>
    have hb := normM_eq_prod_modPowEtale hf hsq u.isUnit
    rw [show u.isUnit.unit = u from Units.ext (IsUnit.unit_spec _)] at hb
    exact hb.symm

lemma prod_val_nonneg_of_map_norm_eq_one [Fintype {x : ℝ // f.eval x = 0}]
    [Fintype {p : f.Factors // (p : ℝ[X]).natDegree = 2}] (hf : f ≠ 0) (hsq : Squarefree f)
    {a : AdjoinRoot f} (ha : IsUnit a)
    (h : Units.modPow.map (Algebra.norm ℝ) 2 (QuotientGroup.mk ha.unit) = 1) :
    0 ≤ ∏ x : {x : ℝ // f.eval x = 0}, (etaleEquiv hf hsq a).1 x := by
  rw [Units.modPow.map_unit, Units.modPow.mk_eq_one_iff_isSquare, IsUnit.unit_spec,
    Real.isSquare_iff, norm_etale hf hsq a] at h
  have hpos : (0:ℝ) < ∏ p : {p : f.Factors // (p : ℝ[X]).natDegree = 2},
      ((etaleEquiv hf hsq a).2 p).normSq := by
    refine Finset.prod_pos fun p _ ↦ Complex.normSq_pos.mpr ?_
    exact ((Prod.isUnit_iff.mp (ha.map (etaleEquiv hf hsq))).2.map (Pi.evalMonoidHom _ p)).ne_zero
  exact (mul_nonneg_iff_of_pos_right hpos).mp h

end Polynomial

lemma card_prodEvalKer_eq {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n] (hn : Fintype.card ι = n)
    (e : ι) :
    Nat.card {s : ι → Multiplicative (ZMod 2) // (∏ i, s i) = 1 ∧ s e = 1}
      = Nat.card {t : Fin n → Multiplicative (ZMod 2) // (∏ i, t i) = 1 ∧ t 0 = 1} := by
  classical
  let τ : ι ≃ Fin n :=
    (Fintype.equivFinOfCardEq hn).trans (Equiv.swap ((Fintype.equivFinOfCardEq hn) e) 0)
  have hτe : τ e = 0 := by simp [τ, Equiv.trans_apply, Equiv.swap_apply_left]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr τ (Equiv.refl _)) fun s ↦ ?_)
  have hp : (∏ j, (Equiv.arrowCongr τ (Equiv.refl _) s) j) = ∏ i, s i := by
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp, id_eq]
    exact Equiv.prod_comp τ.symm s
  have hz : (Equiv.arrowCongr τ (Equiv.refl _) s) 0 = s e := by
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp, id_eq]
    rw [show (0 : Fin n) = τ e from hτe.symm, τ.symm_apply_apply]
  rw [hp, hz]

lemma card_prodEvalKer_three {ι : Type*} [Fintype ι] (hn : Fintype.card ι = 3) (e : ι) :
    Nat.card {s : ι → Multiplicative (ZMod 2) // (∏ i, s i) = 1 ∧ s e = 1} = 2 := by
  rw [card_prodEvalKer_eq hn e, Nat.card_eq_fintype_card]; decide

lemma card_prodEvalKer_one {ι : Type*} [Fintype ι] (hn : Fintype.card ι = 1) (e : ι) :
    Nat.card {s : ι → Multiplicative (ZMod 2) // (∏ i, s i) = 1 ∧ s e = 1} = 1 := by
  rw [card_prodEvalKer_eq hn e, Nat.card_eq_fintype_card]; decide

lemma exists_eq_one_of_prod_eq_one_of_odd {ι : Type*} [Fintype ι]
    (s : ι → Multiplicative (ZMod 2)) (hodd : Odd (Fintype.card ι)) (hprod : ∏ i, s i = 1) :
    ∃ i, s i = 1 := by
  by_contra h
  simp only [not_exists] at h
  have hz : ∀ z : Multiplicative (ZMod 2), z ≠ 1 → z = Multiplicative.ofAdd 1 := by decide
  rw [Finset.prod_congr rfl (fun i _ ↦ hz _ (h i)), Finset.prod_const, Finset.card_univ,
    ← ofAdd_nsmul] at hprod
  have hc : (Fintype.card ι : ZMod 2) = 0 := by
    simpa [nsmul_eq_mul] using congrArg Multiplicative.toAdd hprod
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨m, hm⟩ := (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mp hc
  omega

end
end
end
